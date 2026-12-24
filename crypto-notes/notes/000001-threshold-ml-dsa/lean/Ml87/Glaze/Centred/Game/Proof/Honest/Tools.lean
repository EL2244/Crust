import Ml87.Glaze.Centred.Game.Statement.Honest
import Ml87.Glaze.Common.Tools.CoupledDist
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.Fixed
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
-- A copy of `Glaze.Centred.Game.Proof.Honest.Tools` at the constants of ML-DSA-87.
/-! # The honest run: exact couplings, loops with a state, and code with one value -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Q Q' α β γ α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

/-! ## Exact couplings -/
abbrev Cpl (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q
namespace Cpl
variable {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β}
theorem imp (c : Cpl Rel p q) (h : ∀ a b, Rel a b → Rel' a b) : Cpl Rel' p q := c.mono h le_rfl le_rfl
theorem bind {Rel₂ : α' → β' → Prop} {f : α → PMF α'} {f' : β → PMF β'} (c : Cpl Rel p q)
    (c₂ : ∀ a b, Rel a b → Cpl Rel₂ (f a) (f' b)) : Cpl Rel₂ (p.bind f) (q.bind f') := by simpa using Coupled.bind c c₂
theorem trans {r : PMF γ} {Rel₂ : β → γ → Prop} (c : Cpl Rel p q) (c₂ : Cpl Rel₂ q r) :
    Cpl (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) p r := by simpa using Coupled.trans c c₂
theorem right {P : β → Prop} (c : Cpl Rel p q) (h : ∀ b ∈ q.support, P b) : Cpl (fun a b => Rel a b ∧ P b) p q := fun F F' h1 hF => by
  refine (c F (fun b => if P b then F' b else 1) h1 fun a b r => ?_).trans (le_of_eq ?_)
  · split_ifs with e
    · exact hF a b ⟨r, e⟩
    · exact h1 a
  · congr 2; exact mean_congr _ fun b hb => if_pos (h b hb)
theorem self (p : PMF α) : Cpl (fun a b => a = b ∧ b ∈ p.support) p p := right (Coupled.refl p) fun _ h => h
/-- A draw on the left alone, or on the right alone. -/
theorem draw_left {Rel : α' → β → Prop} (l : PMF α) {f : α → PMF α'} (c : ∀ a ∈ l.support, Cpl Rel (f a) q) : Cpl Rel (l.bind f) q :=
  fun F F' h1 hF => by rw [mean_bind]; exact mean_le _ fun a ha => c a ha F F' h1 hF
theorem draw_right {Rel : α → β' → Prop} (l : PMF β) {f : β → PMF β'} (c : ∀ b ∈ l.support, Cpl Rel p (f b)) : Cpl Rel p (l.bind f) :=
  fun F F' h1 hF => by rw [mean_bind, one_mul, add_zero]; exact le_mean _ fun b hb => by simpa using c b hb F F' h1 hF
/-- The same draw on both sides. -/
theorem draw {Rel : α' → β' → Prop} (l : PMF α) {f : α → PMF α'} {f' : α → PMF β'} (c : ∀ a ∈ l.support, Cpl Rel (f a) (f' a)) :
    Cpl Rel (l.bind f) (l.bind f') := (self l).bind fun a b e => e.1 ▸ c a (e.1 ▸ e.2)
theorem bind_left {Rel₂ : α' → β → Prop} {f : α → PMF α'} (c : Cpl Rel p q) (c₂ : ∀ a b, Rel a b → Cpl Rel₂ (f a) (.pure b)) :
    Cpl Rel₂ (p.bind f) q := by simpa using c.bind c₂
theorem skip {Rel : α → Unit → Prop} {Rel₂ : α' → β → Prop} {f : α → PMF α'} (c : Cpl Rel p (.pure ()))
    (c₂ : ∀ a, Rel a () → Cpl Rel₂ (f a) q) : Cpl Rel₂ (p.bind f) q := by simpa using c.bind (f' := fun _ => q) fun a _ => c₂ a
theorem of_left (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Cpl Rel p q := fun F F' _ hF => by
  rw [one_mul, add_zero]; exact mean_le _ fun a ha => le_mean _ fun b _ => hF a b (h a ha b)
theorem map_left {Rel : α' → β → Prop} {f : α → α'} (c : Cpl (fun a b => Rel (f a) b) p q) : Cpl Rel (p.map f) q := by
  simpa [PMF.map_id] using Coupled.map (g := id) c
theorem map_right {Rel : α → β' → Prop} {f : β → β'} (c : Cpl (fun a b => Rel a (f b)) p q) : Cpl Rel p (q.map f) := by
  simpa [PMF.map_id] using Coupled.map (f := id) c
theorem graph (q : PMF β) (f : β → α) (h : ∀ b ∈ q.support, Rel (f b) b) : Cpl Rel (q.map f) q :=
  map_left ((self q).imp fun a b e => e.1 ▸ h a (e.1 ▸ e.2))
theorem support (c : Cpl Rel p q) {a} (ha : a ∈ p.support) : ∃ b, Rel a b := by
  by_contra no
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x b r => (ind_neg fun (e : x = a) => no ⟨b, e ▸ r⟩).le
  rw [mean_ind_eq] at this
  exact ha (by simpa using this)
theorem eq {p q : PMF α} (c : Cpl Eq p q) : p = q := by
  have le (a) : p a ≤ q a := by simpa using c.ratioLe a
  refine PMF.ext fun a => le_antisymm (le a) (not_lt.1 fun lt => ?_)
  have := ENNReal.tsum_lt_tsum (by simp) le lt
  simp at this
theorem map_eq {f : α → γ} {f' : β → γ} (c : Cpl (fun a b => f a = f' b) p q) : p.map f = q.map f' := eq (Coupled.map c)
end Cpl

/-! ## Loops -/
theorem each_succ_state (m : Fin (n + 1) → StateT σ PMF β) (s : σ) : each (n + 1) m s =
    (m 0 s).bind fun r => (each n (fun i => m i.succ) r.2).map fun v => (Fin.cons r.1 v.1, v.2) := rfl
theorem each_succ_pmf (q : Fin (n + 1) → PMF β) : each (n + 1) q = (q 0).bind fun a => (each n fun i => q i.succ).map (Fin.cons a) := rfl
/-- Two loops, step by step. -/
theorem cpl_each₂ (m : Fin n → StateT σ PMF β) (m' : Fin n → StateT τ PMF β) (Rel : ℕ → σ → τ → Prop)
    (step : ∀ (i : Fin n) s t, Rel i s t → Cpl (fun r r' => r.1 = r'.1 ∧ Rel (i + 1) r.2 r'.2) (m i s) (m' i t)) {s t} (h : Rel 0 s t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel n r.2 r'.2) (each n m s) (each n m' t) := by
  induction n generalizing Rel s t with
  | zero => exact Coupled.pure ⟨rfl, h⟩
  | succ n ih =>
    rw [each_succ_state, each_succ_state]
    refine (step 0 s t h).bind fun r r' e => Coupled.map ?_
    exact (ih _ _ (fun k => Rel (k + 1)) (fun i => step i.succ) e.2).imp fun v v' e' => ⟨by rw [e.1, e'.1], e'.2⟩
/-- A loop with a state beside independent draws. Step `i` needs `P i` and gives `T i`, and the other steps keep both. -/
theorem cpl_each (m : Fin n → StateT σ PMF β) (q : Fin n → PMF γ) (P : Fin n → σ → Prop) (T : Fin n → γ → β → σ → Prop) (I : σ → Prop)
    (Fr : Fin n → σ → σ → Prop) (step : ∀ i s, I s → P i s → Cpl (fun r a => T i a r.1 r.2 ∧ I r.2 ∧ Fr i s r.2) (m i s) (q i))
    (keepP : ∀ i j s s', i ≠ j → Fr i s s' → P j s → P j s') (keepT : ∀ i j s s' a y, i ≠ j → Fr i s s' → T j a y s → T j a y s')
    {s} (hI : I s) (hP : ∀ i, P i s) : Cpl (fun r a => (∀ i, T i (a i) (r.1 i) r.2) ∧ I r.2) (each n m s) (each n q) := by
  induction n generalizing I s with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, hI⟩
  | succ n ih =>
    rw [each_succ_state, each_succ_pmf]
    refine (step 0 s hI (hP 0)).bind fun r a e => Coupled.map ?_
    refine (ih _ _ (fun i => P i.succ) (fun i => T i.succ) (fun s => I s ∧ T 0 a r.1 s) (fun i => Fr i.succ)
      (fun i s hI hP => (step i.succ s hI.1 hP).imp fun r' a' e' => ⟨e'.1, ⟨e'.2.1, keepT _ _ _ _ _ _ (Fin.succ_ne_zero i) e'.2.2 hI.2⟩, e'.2.2⟩)
      (fun i j s s' ne => keepP _ _ s s' fun h => ne (Fin.succ_injective _ h))
      (fun i j s s' a y ne => keepT _ _ s s' a y fun h => ne (Fin.succ_injective _ h)) ⟨e.2.1, e.1⟩
      fun i => keepP _ _ _ _ (Fin.succ_ne_zero i).symm e.2.2 (hP _)).imp fun v b e' => ⟨fun i => ?_, e'.2.1⟩
    exact Fin.cases e'.2.2 e'.1 i
/-- One program under two hosts. -/
theorem cpl_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {ok : Q → Prop}
    (step : ∀ x s t, ok x → Rel s t → Cpl (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (p : Prog Q R α) (hp : Only ok p) {s t} (hs : Rel s t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact Cpl.draw l fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    refine (step x s t hp.1 hs).bind fun r r' e => ?_
    have := ih r.1 (hp.2 r.1) e.2
    rwa [e.1] at this ⊢
theorem fixed_serve (g : (x : Q') → R' x) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (Common.Threshold.Witness.fixed_bind g _ _).trans (congrArg (PMF.bind _) (funext fun r => ih r.1 r.2))
theorem lawWith_serve' (h : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith h (p.serve k s) t = (lawWith (under h k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve k p s t
/-- A loop of programs with a state, under a host. -/
theorem lawWith_each_state (h : (x : Q) → τ → PMF (R x × τ)) (f : Fin n → StateT σ (Prog Q R) β) (s : σ) (t : τ) :
    (lawWith h (each n f s) t).map (fun r => (r.1.1, r.1.2, r.2)) =
      each (M := StateT (σ × τ) PMF) n (fun i u => (lawWith h (f i u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) (s, t) := by
  induction n generalizing s t with
  | zero => exact PMF.pure_map ..
  | succ n ih =>
    rw [each_succ_state, PMF.bind_map]
    change PMF.map _ (lawWith h (f 0 s >>= fun r => each n (fun i => f i.succ) r.2 >>= fun v => pure ((Fin.cons r.1 v.1 : Fin (n + 1) → β), v.2)) t) = _
    rw [lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [lawWith_seq, PMF.map_bind, Function.comp, ← ih, PMF.map_comp]
    simp only [lawWith_pure, PMF.pure_map]
    rfl
/-- A loop whose steps leave the host's state as it is. -/
theorem lawWith_each_still (h : (x : Q) → σ → PMF (R x × σ)) (f : Fin n → Prog Q R β) (q : Fin n → PMF β) (s : σ)
    (e : ∀ i, lawWith h (f i) s = (q i).map (·, s)) : lawWith h (each n f) s = (each n q).map (·, s) := by
  induction n with
  | zero => exact (PMF.pure_map (·, s) Fin.elim0).symm
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, each_succ_pmf, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [Function.comp, lawWith_seq, ih _ _ fun i => e i.succ, PMF.bind_map, PMF.map_comp]
    rfl
theorem fixed_each (g : (x : Q) → R x) (f : Fin n → Prog Q R β) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each_succ, Common.Threshold.Witness.fixed_bind, each_succ_pmf]
    refine congrArg _ (funext fun a => ?_)
    rw [Common.Threshold.Witness.fixed_bind, ih]; rfl

/-! ## Calls that a program makes -/
section Only
variable {P : Q → Prop}
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_via {P' : Q' → Prop} {p : Prog Q R α} (h : Only P p) {f : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, P x → Only P' (f x)) :
    Only P' (p.via f) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact only_bind (e x h.1) fun r => ih r (h.2 r)
theorem only_serve {P' : Q' → Prop} {p : Prog Q R α} (h : Only P p) {f : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, P x → Only P' (f x s)) (s : σ) : Only P' (p.serve f s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact only_bind (e x s h.1) fun r => ih r.1 (h.2 r.1) r.2
end Only

/-! ## A property of code that sequences keep -/
/-- `D m a` says that the code `m` may be read as giving `a`. -/
structure Reads (M : Type → Type 1) [Monad M] (D : ∀ {α : Type}, M α → α → Prop) : Prop where
  pure : ∀ {α} (a : α), D (pure a) a
  bind : ∀ {α β} {m : M α} {f : α → M β} {a b}, D m a → D (f a) b → D (m >>= f) b
  map : ∀ {α β} {m : M α} (f : α → β) {a}, D m a → D (f <$> m) (f a)
variable (H : Bytes → Out)
/-- `μ` and the pick, for a fixed hash. -/
def muAt (k : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H k.encode) ++ msg))
def pickAt (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Option Pick :=
  let y j := H (mu ++ w1Encode (R.high k x j)); let c j := sampleInBall (H (List.ofFn (seedOf (y j))))
  (R.pick k x c).map fun j => ⟨R.offset k x, R.high k x j, take 64 (y j), c j⟩
namespace Reads
variable {M : Type → Type 1} [Monad M] {D : ∀ {α : Type}, M α → α → Prop} (r : Reads M D) {H}
include r
theorem each {f : Fin n → M β} {v : Fin n → β} (h : ∀ i, D (f i) (v i)) : D (each n f) v := by
  induction n with
  | zero => exact Subsingleton.elim v Fin.elim0 ▸ r.pure _
  | succ n ih => exact r.bind (h 0) (r.bind (ih fun i => h i.succ) (Fin.cons_self_tail v ▸ r.pure _))
theorem members {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : β} {f : Party Γ.ρ → M β} {v : Party Γ.ρ → β} (h : ∀ i ∈ S, D (f i) (v i)) :
    D (forMembers S d f) fun i => if i ∈ S then v i else d := r.each fun i => by
  split_ifs with e; exacts [h i e, r.pure _]
variable {hash : Bytes → M Out} (h : ∀ x, D (hash x) (H x))
include h
theorem digest (k : PK) (msg : Bytes) : D (digest hash k msg) (muAt H k msg) := r.bind (h _) (r.bind (h _) (r.pure _))
theorem steered (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : D (steered R hash k mu x) (pickAt H R k mu x) :=
  r.bind (r.each fun _ => h _) (r.bind (r.each fun _ => r.map _ (h _)) (r.pure _))
end Reads
/-- Code that gives one value and leaves the host's state. -/
theorem reads_still (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) : Reads (Prog Q R) fun p a => lawWith h p s = .pure (a, s) where
  pure _ := rfl
  bind e e' := by rw [lawWith_seq, e, PMF.pure_bind, e']
  map f _ e := by rw [lawWith_map, e, PMF.pure_map]
theorem reads_fixed (g : (x : Q) → R x) : Reads (Prog Q R) fun p a => fixed g p = .pure a where
  pure _ := rfl
  bind e e' := by rw [Common.Threshold.Witness.fixed_bind, e, PMF.pure_bind, e']
  map f _ e := by rw [Common.Threshold.Witness.fixed_map, e, PMF.pure_map]
theorem run_bind (m : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) :
    (m >>= f).run = m.run >>= fun o => o.elim (pure none) fun a => (f a).run := by
  change (m.run >>= _) = _
  congr 1; funext o; cases o <;> rfl
theorem reads_option (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    Reads (OptionT (Prog Q R)) fun p a => lawWith h p.run s = .pure (some a, s) where
  pure _ := rfl
  bind e e' := by rw [run_bind, lawWith_seq, e, PMF.pure_bind]; exact e'
  map f _ e := by rw [← bind_pure_comp, run_bind, lawWith_seq, e, PMF.pure_bind]; rfl

end Glaze.Game.Run
