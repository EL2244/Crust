import MoulinTables.Proof.Engine.Layer.Plan
import MoulinTables.Proof.Engine.Opened.Spent
import MoulinTables.Proof.Engine.Runs.Local
import MoulinCores.Proof.Engine.Runs.Ports
import Common.KeyOnly.Proof.Whole
import Common.KeyOnly.Proof.Fixed
import Common.Tools.OracleTable

/-! # One family of random oracles in place of a host and private oracles, and runs under an invariant -/
noncomputable section
namespace MoulinTables.Layer
open Function Classical Common Common.Prog
open MoulinTables.Run.Local (leaves_bind leaves_seq bind_leaves)
open scoped ENNReal
variable {Q Q' Z Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Families of oracles -/
/-- The distributions of two families. -/
def both (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
/-- A host as code that draws its answers. The second family passes. -/
def drawing (h : (x : Q) → σ → PMF (R x × σ)) : (c : Q ⊕ Z) → σ → Prog Z V (Two R V c × σ)
  | .inl c, s => sample (h c s)
  | .inr z, s => (·, s) <$> call z
theorem lazy_sample (ν : (z : Z) → PMF (V z)) (l : PMF α) (f : α → Prog Z V β) (T) :
    lazy ν (sample l >>= f) T = l.bind fun a => lazy ν (f a) T := rfl
theorem keeps_left (ν : (z : Z) → PMF (V z)) (g : (x : Q) → σ → PMF (R x × σ)) (x : Q) (T : Tab V) (s : σ) :
    under g (keeps ν) (.inl x) (T, s) = (g x s).map fun r => (r.1, T, r.2) := by
  show (lawWith g ((·, T) <$> call x) s).map _ = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_right (ν : (z : Z) → PMF (V z)) (g : (x : Q) → σ → PMF (R x × σ)) (z : Z) (T : Tab V) (s : σ) :
    under g (keeps ν) (.inr z) (T, s) = (ro ν z T).map fun r => (r.1, r.2, s) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, PMF.map_comp]
    simp only [Common.under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some ν h, PMF.pure_map]
    simp only [Common.under, keeps, h]; exact PMF.pure_map ..
theorem mean_lazy (ν : (z : Z) → PMF (V z)) (x : Prog Z V α) (T) (φ : α → ℝ≥0∞) :
    mean (lazy ν x T) φ = mean (lawWith (ro ν) x T) fun r => φ r.1 := by rw [lazy_eq_lawWith, mean_map]; rfl
/-- A program with private oracles under a host is a program on these oracles that draws the answers of the host. -/
theorem host_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (y : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    (lawWith h (aside ν y) s).map Prod.fst = lazy ν (Prod.fst <$> y.serve (drawing h) s) fun _ => none := by
  refine ext_mean fun φ => ?_
  rw [mean_map, aside, mean_lawWith_map, mean_lazy, mean_lawWith_map]
  refine (mean_lawWith_serve h (keeps ν) y _ s fun r => φ r.1.1).trans (Eq.trans ?_ (mean_lawWith_serve (ro ν) (drawing h) y s _ fun r => φ r.1.1).symm)
  refine ((congrArg (mean · fun r => φ r.1) (lawWith_abs (h := under h (keeps ν)) (h' := under (ro ν) (drawing h)) Prod.swap ?_ y (fun _ => none, s))).symm.trans
    (mean_map ..)).symm
  rintro (x | z) ⟨T, t⟩
  · rw [keeps_left, PMF.map_comp]
    show _ = (lawWith (ro ν) (sample (h x t)) T).map _
    rw [lawWith_sample, PMF.map_comp]; rfl
  · rw [keeps_right, PMF.map_comp]
    show _ = (lawWith (ro ν) ((·, t) <$> call z) T).map _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem law_aside (W : Env Q R) (ν : (z : Z) → PMF (V z)) (y : Prog (Q ⊕ Z) (Two R V) α) :
    W.law (aside ν y) = W.start.bind fun s => lazy ν (Prod.fst <$> y.serve (drawing W.answer) s) fun _ => none :=
  congrArg W.start.bind (funext fun s => host_aside ν W.answer y s)
/-- Calls may move to other inputs, one to one. -/
theorem lazy_rename (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z' → Z) (inj : Injective e) (c : ∀ z, V (e z) → V' z)
    (law : ∀ z, ν' z = (ν (e z)).map (c z)) (x : Prog Z' V' α) :
    lazy ν (x.via fun z => c z <$> call (e z)) (fun _ => none) = lazy ν' x fun _ => none := by
  refine ext_mean fun φ => ?_
  rw [mean_lazy, mean_lazy, lawWith_via]
  have := lawWith_abs (h := fun z T => lawWith (ro ν) (c z <$> call (e z)) T) (h' := ro ν') (fun (T : Tab V) z => (T (e z)).map (c z)) ?_ x fun _ => none
  · exact ((congrArg (mean · fun r => φ r.1) this).symm.trans (mean_map ..)).symm
  intro z T
  rw [lawWith_map, lawWith_call, PMF.map_comp]
  rcases h : T (e z) with _ | v
  · rw [ro_none ν h, ro_none ν' (by simp [h]), law, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    by_cases d : y = z
    · subst d; simp
    · simp only [comp_apply, update_of_ne d, update_of_ne (inj.ne d)]
  · rw [ro_some ν h, ro_some ν' (v := c z v) (by simp [h]), PMF.pure_map]; rfl
theorem upd_ne {ι : Type} {γ : ι → Type} {d : DecidableEq ι} {f : (i : ι) → γ i} {a b : ι} {v : γ a} (h : b ≠ a) : @update ι γ d f a v b = f b :=
  update_of_ne h v f
/-- Private oracles beside random oracles are one family. -/
theorem lazy_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (y : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' y) (fun _ => none) = lazy (both ν ν') y fun _ => none := by
  refine ext_mean fun φ => ?_
  rw [mean_lazy, aside, mean_lawWith_map, mean_lazy]
  refine (mean_lawWith_serve (ro ν) (keeps ν') y _ _ fun r => φ r.1.1).trans ?_
  let join (u : Tab V' × Tab V) : Tab (Two V V') | .inl z => u.2 z | .inr z => u.1 z
  have e : join (fun _ => none, fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
  rw [← e, ← lawWith_abs (h := under (ro ν) (keeps ν')) (h' := ro (both ν ν')) join ?_ y (fun _ => none, fun _ => none), mean_map]
  rintro (x | z) ⟨T', T⟩
  · rw [keeps_left, PMF.map_comp]
    rcases h : T x with _ | v
    · rw [ro_none ν h, ro_none (both ν ν') (z := .inl x) h, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
      rcases y with y | y
      · by_cases d : y = x
        · subst d; simp [join]
        · simp only [comp_apply, join, update_of_ne d]; rw [upd_ne (by simpa using d)]
      · simp only [comp_apply, join]; rw [upd_ne (by simp)]
    · rw [ro_some ν h, ro_some (both ν ν') (z := .inl x) h, PMF.pure_map]; rfl
  · rw [keeps_right, PMF.map_comp]
    rcases h : T' z with _ | v
    · rw [ro_none ν' h, ro_none (both ν ν') (z := .inr z) h, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
      rcases y with y | y
      · simp only [comp_apply, join]; rw [upd_ne (by simp)]
      · by_cases d : y = z
        · subst d; simp [join]
        · simp only [comp_apply, join, update_of_ne d]; rw [upd_ne (by simpa using d)]
    · rw [ro_some ν' h, ro_some (both ν ν') (z := .inr z) h, PMF.pure_map]; rfl
theorem map_aside (ν : (z : Z) → PMF (V z)) (f : α → β) (x : Prog (Q ⊕ Z) (Two R V) α) : f <$> aside ν x = aside ν (f <$> x) := by
  simp only [aside, serve_map, Functor.map_map]
theorem aside_bind (ν : (z : Z) → PMF (V z)) (x : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Q R β) :
    aside ν x >>= f = aside ν (x >>= fun a => (f a).via fun c => call (R := Two R V) (.inl c)) := by
  simp only [aside, serve_seq, bind_map_left, map_bind, serve_via, serve_call, keeps]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_still call, via_self, Functor.map_map, id_map']

/-! ## Runs under an invariant -/
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem serve_through {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : p.serve h' (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ _ hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, e x s hs, bind_map_left, map_bind]
    exact bind_leaves (keep x s hs) fun r hr => ih _ _ hr
theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {x : Prog Z V α} (h : Leaves P x) : ∀ a ∈ (fixed g x).support, P a := by
  induction x with
  | ret a => intro b hb; exact (PMF.mem_support_pure_iff ..).1 hb ▸ h
  | draw l k ih => intro b hb; obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih y (h y) b hy
  | ask z k ih => exact ih _ (h _)
/-- The same under fixed oracles, where the two hosts need only agree in distribution. -/
theorem fixed_through (g : (z : Z) → V z) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → fixed g (h' x (φ s)) = (fixed g (h x s)).map fun r => (r.1, φ r.2))
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : Inv s) :
    fixed g (p.serve h' (φ s)) = (fixed g (p.serve h s)).map fun r => (r.1, φ r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r => (r.1, φ r.2)) (a, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s hs)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show fixed g (h' x (φ s) >>= fun r => (k r.1).serve h' r.2) = (fixed g (h x s >>= fun r => (k r.1).serve h r.2)).map _
    rw [KeyOnly.fixed_bind, KeyOnly.fixed_bind, e x s hs, PMF.bind_map, PMF.map_bind]
    exact bind_congr_support _ fun r hr => ih r.1 r.2 (fixed_leaves g (keep x s hs) r hr)
/-- A bound under all fixed functions holds under random oracles. -/
theorem lazy_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {x y : Prog Z V Prop} (h : ∀ g, fixed g x True ≤ fixed g y True) :
    lazy ν x (fun _ => none) True ≤ lazy ν y (fun _ => none) True := by
  have z (g : (z : Z) → V z) : fixed g (pure False : Prog Z V Prop) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : Prog Z V Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  simpa [z'] using KeyOnly.Whole.lift ν x y (pure False) (pure False) 1 0 fun g => by simpa [z] using h g
theorem fixed_each (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    rw [each_succ, KeyOnly.fixed_bind, h, PMF.pure_bind, KeyOnly.fixed_bind, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)

theorem spent_each {w : Q → ℕ} {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (hf : ∀ i, (f i).Spent w (a i)) : (each n f).Spent w (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Opened.Spend.bind (hf 0) (fun _ => Opened.Spend.last (ih fun i => hf i.succ) fun _ => trivial) (Fin.sum_univ_succ a).ge
/-- A host may spend a stock that its state holds. -/
theorem spent_stock {w : Q → ℕ} {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Φ : σ → ℕ)
    (hh : ∀ x s m (γ : Type) (f : R x × σ → Prog Q' R' γ), (∀ r, (f r).Spent w' (m + Φ r.2)) → (h x s >>= f).Spent w' (w x + m + Φ s))
    {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) (s : σ) : (p.serve h s).Spent w' (m + Φ s) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Opened.Spend.mono (hh x s (m - w x) _ _ fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
/-- The usual case: the stock stays. -/
theorem stock_stays {w' : Q' → ℕ} {x : Prog Q' R' α} {c m : ℕ} {Φ : α → ℕ} {φ : ℕ} (hx : x.Spent w' c) (l : Leaves (Φ · ≤ φ) x) {f : α → Prog Q' R' β}
    (hf : ∀ r, (f r).Spent w' (m + Φ r)) : (x >>= f).Spent w' (c + m + φ) := by
  induction x generalizing c with
  | ret a => exact Opened.Spend.mono (hf a) (by have : Φ a ≤ φ := l; omega)
  | draw q k ih => exact fun b => ih b (hx b) (l b)
  | ask z k ih => exact ⟨hx.1.trans (by omega), fun r => Opened.Spend.mono (ih r (hx.2 r) (l r)) (by have := hx.1; omega)⟩

/-! ## Draws that come once -/
namespace Scheme
variable {B : Scheme}
/-- `Once`, with a condition on the result and the indices that were drawn. -/
def OnceTo : B.Code α → Set (Σ t, B.Cj t) → (α → Set (Σ t, B.Cj t) → Prop) → Prop
  | .ret a, U, P => P a U
  | .draw _ k, U, P => ∀ b, OnceTo (k b) U P
  | .ask (.inr (.inr (j, _))) k, U, P => j ∉ U ∧ ∀ r, OnceTo (k r) (insert j U) P
  | .ask _ k, U, P => ∀ r, OnceTo (k r) U P
theorem OnceTo.once {x : B.Code α} {U P} (h : OnceTo x U P) : Once x U := by
  induction x generalizing U with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with z | l | ⟨j, u⟩
    exacts [fun r => ih r (h r), fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem OnceTo.bind {x : B.Code α} {f : α → B.Code β} {U P P'} (h : OnceTo x U P) (h' : ∀ a U, P a U → OnceTo (f a) U P') : OnceTo (x >>= f) U P' := by
  induction x generalizing U with
  | ret a => exact h' a U h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with z | l | ⟨j, u⟩
    exacts [fun r => ih r (h r), fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem OnceTo.quiet {x : B.Code α} {U} {P : α → Set (Σ t, B.Cj t) → Prop} (h : x.Calls B.draws 0) (l : Leaves (P · U) x) : OnceTo x U P := by
  induction x with
  | ret a => exact l
  | draw l' k ih => exact fun b => ih b (h b) (l b)
  | ask c k ih =>
    rcases c with z | y | ⟨j, u⟩
    exacts [fun r => ih r (h.2 r) (l r), fun r => ih r (h.2 r) (l r), absurd h.1 (by simp [draws])]
theorem OnceTo.draw {j u U} (h : j ∉ U) : OnceTo (call (R := Two B.V (Want.Ans B)) (.inr (.inr (j, u)))) U fun _ U' => U' = insert j U :=
  ⟨h, fun _ => rfl⟩
theorem OnceTo.serve {h : (x : Q) → σ → B.Code (R x × σ)} {J : σ → Set (Σ t, B.Cj t) → Prop}
    (hh : ∀ x s U, J s U → OnceTo (h x s) U fun r U => J r.2 U) (p : Prog Q R α) {s U} (j : J s U) : OnceTo (p.serve h s) U fun r U => J r.2 U := by
  induction p generalizing s U with
  | ret a => exact j
  | draw l k ih => exact fun b => ih b j
  | ask x k ih => exact OnceTo.bind (hh x s U j) fun r U e => ih r.1 e
end Scheme

end MoulinTables.Layer
