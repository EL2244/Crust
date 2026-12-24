import Ml87.Glaze.Game.Statement.GeneratedRuns
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
-- A copy of `Glaze.Game.Proof.Generated.RunsTools` at the constants of ML-DSA-87.
/-! # Honest key generation: what all results of a run meet, loops, and early draws -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Q Q' α β γ σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

/-- Each result of the run meets `P`, with the last state of the host. -/
def Sat (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop :=
  ∀ r ∈ (lawWith h p s).support, P r.1 r.2
section Sat
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {P P' : α → σ → Prop}
theorem Sat.mono (a : Sat h p s P) (i : ∀ a s, P a s → P' a s) : Sat h p s P' := fun r hr => i _ _ (a r hr)
theorem Sat.and (a : Sat h p s P) (b : Sat h p s P') : Sat h p s fun x t => P x t ∧ P' x t := fun r hr => ⟨a r hr, b r hr⟩
theorem sat_true : Sat h p s fun _ _ => True := fun _ _ => trivial
theorem sat_pure {a : α} : Sat h (pure a) s P ↔ P a s := by simp [Sat]
theorem sat_bind {f : α → Prog Q R β} {P : β → σ → Prop} : Sat h (p >>= f) s P ↔ Sat h p s fun a t => Sat h (f a) t P := by
  simp only [Sat, mem_lawWith_seq]
  exact ⟨fun a x hx r hr => a r ⟨x, hx, hr⟩, fun a r ⟨x, hx, hr⟩ => a x hx r hr⟩
theorem sat_map {f : α → β} {P : β → σ → Prop} : Sat h (f <$> p) s P ↔ Sat h p s fun a t => P (f a) t := by
  simp only [Sat, mem_lawWith_map]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sat_sample {l : PMF α} (a : ∀ x, P x s) : Sat h (sample l) s P := fun r hr => (mem_lawWith_sample.1 hr).2 ▸ a r.1
theorem Sat.bind {f : α → Prog Q R β} {P' : β → σ → Prop} (a : Sat h p s P) (b : ∀ x t, P x t → Sat h (f x) t P') :
    Sat h (p >>= f) s P' := sat_bind.2 (a.mono b)
theorem sat_call {x : Q} {P : R x → σ → Prop} : Sat h (call x) s P ↔ ∀ r ∈ (h x s).support, P r.1 r.2 := by rw [Sat, lawWith_call]
theorem sat_serve {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {t : τ} {P : α × σ → τ → Prop} :
    Sat g (p.serve k s) t P ↔ Sat (Common.under g k) p (s, t) fun a u => P (a, u.1) u.2 := by
  simp only [Sat, lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
theorem sat_under {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} {t : τ}
    {P : R x → σ × τ → Prop} : Sat (Common.under g k) (call x) (s, t) P ↔ Sat g (k x s) t fun a u => P a.1 (a.2, u) := by
  simp only [Sat, lawWith_call, Common.under, PMF.mem_support_map_iff]
  exact ⟨fun a x hx => a _ ⟨x, hx, rfl⟩, fun a r ⟨x, hx, e⟩ => e ▸ a x hx⟩
/-- A loop: step `k` gives `P k`, and the other steps keep it. -/
theorem sat_each {f : Fin n → Prog Q R β} (I : σ → Prop) (P : Fin n → β → σ → Prop)
    (step : ∀ k s, I s → Sat h (f k) s fun b t => I t ∧ P k b t ∧ ∀ j ≠ k, ∀ c, P j c s → P j c t) (hs : I s) :
    Sat h (each n f) s fun v t => I t ∧ ∀ k, P k (v k) t := by
  induction n generalizing I s with
  | zero => exact sat_pure.2 ⟨hs, fun k => k.elim0⟩
  | succ n ih =>
    refine (step 0 s hs).bind fun b t ⟨a, c, _⟩ => sat_bind.2 ((ih (fun t => I t ∧ P 0 b t) (fun k => P k.succ) (fun k s i =>
      (step k.succ s i.1).mono fun _ _ e => ⟨⟨e.1, e.2.2 0 (Fin.succ_ne_zero k).symm _ i.2⟩, e.2.1,
        fun j ne => e.2.2 _ fun c => ne (Fin.succ_injective _ c)⟩) ⟨a, c⟩).mono fun v t e => sat_pure.2 ⟨e.1.1, fun k => ?_⟩)
    exact Fin.cases e.1.2 e.2 k
theorem sat_across [Fintype ι] {f : ι → Prog Q R β} (I : σ → Prop) (P : ι → β → σ → Prop)
    (step : ∀ k s, I s → Sat h (f k) s fun b t => I t ∧ P k b t ∧ ∀ j ≠ k, ∀ c, P j c s → P j c t) (hs : I s) :
    Sat h (across f) s fun v t => I t ∧ ∀ k, P k (v k) t := by
  refine sat_map.2 ((sat_each I (fun k => P ((Fintype.equivFin ι).symm k)) (fun k s i => (step _ s i).mono fun _ _ e =>
    ⟨e.1, e.2.1, fun j ne => e.2.2 _ fun c => ne ((Fintype.equivFin ι).symm.injective c)⟩) hs).mono fun v t e => ⟨e.1, fun k => ?_⟩)
  simpa using e.2 (Fintype.equivFin ι k)
/-- The run gives `a` and leaves the state. -/
abbrev Gives (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (a : α) : Prop := Sat h p s fun b t => b = a ∧ t = s
theorem Gives.sat {a : α} (g : Gives h p s a) (e : P a s) : Sat h p s P := g.mono fun _ _ c => c.1 ▸ c.2 ▸ e
theorem gives_each {f : Fin n → Prog Q R β} {v : Fin n → β} (a : ∀ k, Gives h (f k) s (v k)) : Gives h (each n f) s v :=
  (sat_each (· = s) (fun k b _ => b = v k) (fun k _ e => by subst e; exact (a k).sat ⟨rfl, rfl, fun _ _ _ => id⟩) rfl).mono fun _ _ e => ⟨funext e.2, e.1⟩
theorem gives_across [Fintype ι] {f : ι → Prog Q R β} {v : ι → β} (a : ∀ k, Gives h (f k) s (v k)) : Gives h (across f) s v :=
  (sat_across (· = s) (fun k b _ => b = v k) (fun k _ e => by subst e; exact (a k).sat ⟨rfl, rfl, fun _ _ _ => id⟩) rfl).mono fun _ _ e => ⟨funext e.2, e.1⟩
/-- A preorder that each allowed call keeps holds across the run. -/
theorem sat_only {ok : Q → Prop} {G : σ → σ → Prop} (rf : ∀ s, G s s) (tr : ∀ a b c, G a b → G b c → G a c)
    (one : ∀ x s, ok x → ∀ r ∈ (h x s).support, G s r.2) (hp : Only ok p) : Sat h p s fun _ t => G s t := by
  induction p generalizing s with
  | ret a => exact sat_pure.2 (rf s)
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact tr _ _ _ (one x s hp.1 y hy) (ih y.1 (hp.2 _) r hr)
end Sat

/-- The run lies beside a draw from `L`, and `P` ties the drawn value to the result and the last state. -/
def Via (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (L : PMF γ) (P : γ → α → σ → Prop) : Prop :=
  ∀ (φ : α × σ → ℝ≥0∞) (g : γ → ℝ≥0∞), (∀ a r, P a r.1 r.2 → φ r ≤ g a) → mean (lawWith h p s) φ ≤ mean L g
section Via
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {L : PMF γ} {P P' : γ → α → σ → Prop} {S : α → σ → Prop}
theorem Via.mono (v : Via h p s L P) (i : ∀ a x t, P a x t → P' a x t) : Via h p s L P' := fun φ g e => v φ g fun a r c => e a r (i _ _ _ c)
theorem Via.and (v : Via h p s L P) (b : Sat h p s S) : Via h p s L fun a x t => P a x t ∧ S x t := fun φ g e =>
  (mean_congr (g' := fun r => if S r.1 r.2 then φ r else 0) _ fun r hr => (if_pos (b r hr)).symm).trans_le <| v _ g fun a r c => by
    split
    exacts [e a r ⟨c, ‹_›⟩, zero_le]
theorem Via.sat (v : Via h p s L P) : Sat h p s fun x t => ∃ a, P a x t := fun r hr => by
  by_contra no
  have := v (fun x => ind (x = r)) (fun _ => 0) fun a x c => (ind_neg fun e : x = r => no ⟨a, e ▸ c⟩).le
  rw [mean_ind_eq] at this
  exact hr (by simpa using this)
theorem Sat.via (a : Sat h p s S) : Via h p s L fun _ => S := fun _ _ e => mean_le _ fun r hr => le_mean _ fun c _ => e c r (a r hr)
theorem Sat.bind_via {f : α → Prog Q R β} {P : γ → β → σ → Prop} (a : Sat h p s S) (b : ∀ x t, S x t → Via h (f x) t L P) :
    Via h (p >>= f) s L P := fun φ g e => (mean_lawWith_seq ..).trans_le (mean_le _ fun r hr => b _ _ (a r hr) φ g e)
theorem Via.bind {f : α → Prog Q R β} {P' : γ → β → σ → Prop} (v : Via h p s L P) (b : ∀ a x t, P a x t → Sat h (f x) t (P' a)) :
    Via h (p >>= f) s L P' := fun φ g e => (mean_lawWith_seq ..).trans_le (v _ g fun a r c => mean_le _ fun y hy => e a y (b _ _ _ c y hy))
theorem via_draw {f : γ → Prog Q R α} (a : ∀ c, Sat h (f c) s (P c)) : Via h (sample L >>= f) s L P := fun _ _ e =>
  (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun c _ => mean_le _ fun r hr => e c r (a c r hr))
theorem via_fmap {f : α → β} {P : γ → β → σ → Prop} (v : Via h p s L fun a x t => P a (f x) t) : Via h (f <$> p) s L P := fun φ g e =>
  (mean_lawWith_map ..).trans_le (v _ g fun a r c => e a (f r.1, r.2) c)
theorem via_served {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {t : τ} {P : γ → α × σ → τ → Prop}
    (v : Via (Common.under g k) p (s, t) L fun c a u => P c (a, u.1) u.2) : Via g (p.serve k s) t L P := fun φ g e =>
  (mean_lawWith_serve ..).trans_le (v _ g fun a r c => e a ((r.1, r.2.1), r.2.2) c)
end Via
/-- Draws for the indices of a list, in turn. -/
def turns (L : PMF γ) : List (Fin n) → (Fin n → γ) → PMF (Fin n → γ)
  | [], a => .pure a | i :: l, a => L.bind fun b => turns L l (update a i b)
theorem mean_turns (L : PMF γ) {l : List (Fin n)} (nd : l.Nodup) (a g) :
    mean (turns L l a) g = mean (each n fun _ => L) fun v => g fun i => if i ∈ l then v i else a i := by
  induction l generalizing a with
  | nil => simp [turns]
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    rw [turns, mean_bind, mean_each_update _ i]
    refine congrArg _ (funext fun b => (ih nd _).trans (congrArg _ (funext fun v => congrArg g (funext fun j => ?_))))
    by_cases e : j = i
    · subst e; simp [ni]
    · simp [e]
theorem pmf_eq {p q : PMF α} (le : ∀ a, p a ≤ q a) : p = q := PMF.ext fun a => le_antisymm (le a) (not_lt.1 fun lt => by
  simpa using ENNReal.tsum_lt_tsum (by simp) le lt)
theorem le_of_not {p : PMF α} {q : PMF β} {E : α → Prop} {E' : β → Prop}
    (h : mean p (fun a => ind ¬ E a) ≤ mean q fun b => ind ¬ E' b) : mean q (fun b => ind (E' b)) ≤ mean p fun a => ind (E a) := by
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top q fun b => ¬ E' b)).1 ?_
  rw [mean_ind_add_not, ← mean_ind_add_not p E]
  gcongr

section Only
variable {P : Q → Prop} {p : Prog Q R α}
theorem only_pure {a : α} : Only P (pure a : Prog Q R α) := trivial
theorem only_sample {l : PMF α} : Only P (sample l : Prog Q R α) := fun _ _ => trivial
theorem only_call {x : Q} (h : P x) : Only P (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem only_bind {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {f : α → β} (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
theorem only_all (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_each {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_across [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (across f) := only_map (only_each fun _ => h _)
theorem only_ite {c : Prop} [Decidable c] {p' : Prog Q R α} (h : Only P p) (h' : Only P p') : Only P (if c then p else p') := by
  split; exacts [h, h']
theorem only_elim {o : Option β} {f : β → Prog Q R α} (h : Only P p) (h' : ∀ x, Only P (f x)) : Only P (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem only_serve {P' : Q' → Prop} (h : Only P p) {f : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, P x → Only P' (f x s)) (s : σ) : Only P' (p.serve f s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact only_bind (e x s h.1) fun r => ih r.1 (h.2 r.1) r.2
end Only
theorem serve_each {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α} {s : σ}
    (e : ∀ k, (f k).serve h s = (·, s) <$> g k) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih fun k => e k.succ, serve_pure, map_bind, map_pure]

/-! ## Tables -/
section Tables
variable {Z O u : Type} {V : Z → Type} {RO : O → Type} {ν : (z : Z) → PMF (V z)} {T : Tab V}
/-- `T'` keeps the values of `T`. -/
def Keeps (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem ro_keeps {z : Z} {r} (hr : r ∈ (ro ν z T).support) : Keeps T r.2 ∧ r.2 z = some r.1 ∧ ∀ y ≠ z, r.2 y = T y := by
  obtain ⟨a, b⟩ := mem_ro _ hr
  refine ⟨fun y v e => ?_, by rw [a, update_self], fun y ne => by rw [a, update_of_ne ne]⟩
  rw [a]; by_cases c : y = z
  · subst c; rw [update_self, b v e]
  · rwa [update_of_ne c]
theorem keeps_run (p : Prog Z V α) : Sat (ro ν) p T fun _ T' => Keeps T T' :=
  sat_only (fun _ _ _ => id) (fun _ _ _ a b z v e => b z v (a z v e)) (fun _ _ _ _ hr => (ro_keeps hr).1) (only_all p)
/-- **Early draws.** A program that runs first does not change what a later program returns. -/
theorem early (q : Prog Z V β) (p : Prog Z V α) (φ : α → ℝ≥0∞) (T : Tab V) : mean (lawWith (ro ν) p T) (fun r => φ r.1) =
    mean (lawWith (ro ν) q T) fun b => mean (lawWith (ro ν) p b.2) fun r => φ r.1 := by
  induction q generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ← ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ← ih]
    rcases e : T z with _ | v
    · rw [ro_none _ e, mean_map]; exact ro_early ν z p T e fun _ _ _ => rfl
    · rw [ro_some _ e, mean_pure]
/-- A loop whose steps read new points of the table gives independent draws. -/
theorem law_each {f : Fin n → Prog Z V β} {L : Fin n → PMF β} (New : Fin n → Tab V → Prop)
    (law : ∀ k T φ, New k T → mean (lawWith (ro ν) (f k) T) (fun r => φ r.1) = mean (L k) φ)
    (keep : ∀ j k T, j ≠ k → New k T → Sat (ro ν) (f j) T fun _ T' => New k T') (hT : ∀ k, New k T) (φ) :
    mean (lawWith (ro ν) (each n f) T) (fun r => φ r.1) = mean (each n L) φ := by
  induction n generalizing T with
  | zero => exact (mean_pure ..).trans (mean_pure ..).symm
  | succ n ih =>
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_pure, mean_bind', mean_pure']
    refine .trans (mean_congr _ fun r hr => ?_) (law 0 T (fun a => mean (each n fun k => L k.succ) fun v => φ (Fin.cons a v)) (hT 0))
    exact ih (fun k => New k.succ) (fun k => law k.succ) (fun j k T ne => keep _ _ T fun c => ne (Fin.succ_injective _ c))
      (fun k => keep 0 k.succ T (Fin.succ_ne_zero k).symm (hT _) r hr) fun v => φ (Fin.cons r.1 v)
theorem law_across [Fintype ι] {f : ι → Prog Z V β} {L : ι → PMF β} (New : ι → Tab V → Prop)
    (law : ∀ k T φ, New k T → mean (lawWith (ro ν) (f k) T) (fun r => φ r.1) = mean (L k) φ)
    (keep : ∀ j k T, j ≠ k → New k T → Sat (ro ν) (f j) T fun _ T' => New k T') (hT : ∀ k, New k T) (φ) :
    mean (lawWith (ro ν) (across f) T) (fun r => φ r.1) = mean (indep L) φ := by
  rw [across, mean_lawWith_map, indep, mean_map]
  exact law_each (fun k => New ((Fintype.equivFin ι).symm k)) (fun k => law _)
    (fun j k T ne => keep _ _ T fun c => ne ((Fintype.equivFin ι).symm.injective c)) (fun k => hT _) fun v => φ (v ∘ Fintype.equivFin ι)
variable (ν) (H : (x : O) → u → PMF (RO x × u))
/-- The first family of calls, answered by draws. -/
def beneath : (c : O ⊕ Z) → u → Prog Z V (Two RO V c × u) | .inl x, s => sample (H x s) | .inr z, s => (·, s) <$> call z
/-- The host of both families. -/
def base : (c : O ⊕ Z) → u × Tab V → PMF (Two RO V c × u × Tab V) := Common.under (ro ν) (beneath H)
theorem mean_aside (p : Prog (O ⊕ Z) (Two RO V) α) (s : u) (φ : α → ℝ≥0∞) :
    mean (lawWith H (aside ν p) s) (fun r => φ r.1) = mean (lawWith (base ν H) p (s, fun _ => none)) fun r => φ r.1 := by
  have := lawWith_abs (h := Common.under H (keeps ν)) (h' := base ν H) Prod.swap (fun x t => ?_) p (fun _ => none, s)
  · rw [aside, mean_lawWith_map, mean_lawWith_serve]
    change _ = mean (lawWith (base ν H) p (Prod.swap (fun _ => none, s))) _
    rw [← this, mean_map]
  · refine ext_mean fun ψ => ?_
    rcases x with x | z
    · simp only [Common.under, base, keeps, beneath, mean_map, mean_lawWith_map, lawWith_call, mean_lawWith_sample]; rfl
    · simp only [Common.under, base, keeps, beneath, mean_map, mean_lawWith_map, lawWith_call]
      rcases e : t.1 z with _ | v
      · rw [ro_none ν (T := t.swap.2) e]; simp only [mean_lawWith_map, mean_lawWith_sample, mean_map]; rfl
      · rw [ro_some ν (T := t.swap.2) e]; simp only [mean_lawWith_pure, mean_pure]
theorem early_base (q : Prog Z V β) (p : Prog (O ⊕ Z) (Two RO V) α) (φ : α → ℝ≥0∞) (s : u) (T : Tab V) :
    mean (lawWith (base ν H) p (s, T)) (fun r => φ r.1) =
      mean (lawWith (ro ν) q T) fun b => mean (lawWith (base ν H) p (s, b.2)) fun r => φ r.1 := by
  have e (T) := mean_lawWith_serve (ro ν) (beneath H) p s T fun r => φ r.1.1
  simp only [base, ← e]
  exact early q _ (fun r : α × u => φ r.1) T
end Tables

end Glaze.Game.Generated.Runs
