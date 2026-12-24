import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Proof.EndProblems
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Problems
open Common
noncomputable section
namespace Rime.Bound.Idle
open Classical Function Shared.Games Common
variable {I Q Q' I' Z α β α' σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def Only (S : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only S P (k b)
  | .ask x k => S x ∧ ∀ r, Only S P (k r)
variable {S : Q → Prop} {S' : Q' → Prop} {P : α → Prop} {P' : β → Prop}
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only S P p) (h' : ∀ a, P a → Only S P' (f a)) : Only S P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {p : Prog Q R α} {f : α → β} (h : Only S P p) (h' : ∀ a, P a → P' (f a)) : Only S P' (f <$> p) := h.bind h'
theorem Only.mono {S₁ : Q → Prop} {P₁ : α → Prop} {p : Prog Q R α} (h : Only S P p) (s : ∀ x, S x → S₁ x) (e : ∀ a, P a → P₁ a) :
    Only S₁ P₁ p := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨s x h.1, fun r => ih r (h.2 r)⟩
theorem only_all (p : Prog Q R α) : Only (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_sample (q : PMF α) : Only S (fun _ => True) (sample q : Prog Q R α) := fun _ => trivial
theorem only_call {x : Q} (h : S x) : Only S (fun _ => True) (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only S (fun _ => True) (f i)) : Only S (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
theorem Only.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Only S P p) (h' : ∀ x, S x → Only S' (fun _ => True) (r x)) :
    Only S' P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (h' x h.1).bind fun y _ => ih y (h.2 y)
theorem Only.serve {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {K : σ → Prop} (h : Only S P p)
    (h' : ∀ x s, S x → K s → Only S' (K ·.2) (g x s)) {s : σ} (k : K s) : Only S' (fun r => P r.1 ∧ K r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, k⟩
  | draw q f ih => exact fun b => ih b (h b) k
  | ask x f ih => exact (h' x s h.1 k).bind fun y e => ih y.1 (h.2 y.1) e
abbrev Below (S : Q → Prop) : Q ⊕ Z → Prop := Sum.elim S fun _ => True
theorem Only.aside {p : Prog (Q ⊕ Z) (Two R V) α} (ν : (z : Z) → PMF (V z)) (h : Only (Below S) P p) : Only S P (Common.aside ν p) := by
  refine (h.serve (K := fun _ => True) (fun x s hx _ => ?_) trivial).map fun _ e => e.1
  rcases x with x | z
  · exact ⟨hx, fun _ => trivial⟩
  · simp only [keeps]; split
    · trivial
    · exact fun _ => trivial
theorem only_side (p : Prog Z V α) : Only (Below S) (fun _ => True) (p.via fun z => call (R := Two R V) (Sum.inr z)) :=
  (only_all p).via fun _ _ => only_call trivial
theorem Only.side {p : Prog Z V α} {S₀ : Z → Prop} (h : Only S₀ P p) : Only (Below S) P (p.via fun z => call (R := Two R V) (Sum.inr z)) :=
  h.via fun _ _ => only_call trivial
theorem run_only (L : Layer I R α I' R' α') {B : I → Prog Q R α} {P'' : α' → Prop} (K : L.σ → Prop) (i : I')
    (first : Only (Below S') (K ·.2) (L.first i)) (inner : ∀ j, Only S P (B j))
    (host : ∀ x s, S x → K s → Only (Below S') (K ·.2) (L.host x s)) (last : ∀ a s, P a → K s → Only (Below S') P'' (L.last a s)) :
    Only S' P'' (L.run B i) :=
  Only.aside _ (first.bind fun y k => ((inner y.1).serve host k).bind fun r e => last r.1 r.2 e.1 e.2)
theorem run_quiet (L : Layer I R α I' R' α') {B : I → Prog Q R α} {P'' : α' → Prop} (K : L.σ → Prop) (i : I')
    (first : Only (Below S') (K ·.2) (L.first i)) (inner : ∀ j, Only (fun _ => False) P (B j))
    (last : ∀ a s, P a → K s → Only (Below S') P'' (L.last a s)) : Only S' P'' (L.run B i) :=
  run_only L K i first inner (fun _ _ h => h.elim) last

theorem fixed_zero {p : Prog Z V α} {S₀ : Z → Prop} {a : α} (g : (z : Z) → V z) (h : Only S₀ (· ≠ a) p) : fixed g p a = 0 := by
  induction p with
  | ret b => exact (PMF.pure_apply _ _).trans (if_neg (Ne.symm h))
  | draw q k ih => simp only [fixed, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask x k ih => exact ih _ (h.2 _)
theorem lazy_zero {p : Prog Z V α} {S₀ : Z → Prop} {a : α} (ν : (z : Z) → PMF (V z)) (h : Only S₀ (· ≠ a) p) (T) : lazy ν p T a = 0 := by
  induction p generalizing T with
  | ret b => exact (PMF.pure_apply _ _).trans (if_neg (Ne.symm h))
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask x k ih =>
    unfold lazy; split
    · exact ih _ (h.2 _) _
    · simp only [PMF.bind_apply, ih _ (h.2 _), mul_zero, tsum_zero]
theorem law_zero {p : Common.P α} {S₀ : Bytes → Prop} {a : α} (h : Only S₀ (· ≠ a) p) (T) : law p T a = 0 := by
  induction p generalizing T with
  | ret b => exact (PMF.pure_apply _ _).trans (if_neg (Ne.symm h))
  | draw q k ih => simp only [law, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask x k ih =>
    unfold law; split
    · exact ih _ (h.2 _) _
    · simp only [PMF.bind_apply, ih _ (h.2 _), mul_zero, tsum_zero]
abbrev Any {Q : Type} : Q → Prop := fun _ => True
theorem odds_zero {p : Prog Empty Nothing Bool} (h : Only Any (· = false) p) : odds p = 0 := by
  rw [odds, fixed_zero _ (h.mono (fun _ e => e) fun _ e => by simp [e])]; rfl
theorem pr_zero {p : Common.P Prop} (h : Only Any (¬ ·) p) : Pr p = 0 := by
  rw [Pr, law_zero (h.mono (fun _ e => e) fun _ e u => e (u ▸ trivial))]; rfl

theorem mlwe_zero {χ : PMF Pair} {D} (h : ∀ x, Only Any (· = false) (D x)) : mlweAt χ D = 0 := by
  rw [mlweAt, odds_zero ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => h _),
    odds_zero ((only_sample _).bind fun _ _ => h _), sub_zero, abs_zero]
theorem selfTarget_zero {B} (h : ∀ x, Only Any (·.1 = []) (B x)) : selfTarget B = 0 :=
  pr_zero ((only_sample _).bind fun _ _ => (h _).bind fun y e => (only_all _).bind fun _ _ => (only_all _).bind fun _ _ u => by
    have := u.1; rw [e] at this; cases this)
theorem msis_zero {B} (h : ∀ x, Only Any (· = 0) (B x)) : Strong.msis B = 0 :=
  pr_zero ((only_sample _).bind fun _ _ => (h _).bind fun _ e u => u.1 e)
theorem euf_zero {L : Scheme} {B : Forger L} (h : ∀ x, Only Any (· = none) (B x)) : euf L B = 0 :=
  odds_zero ((only_sample _).bind fun _ _ => ((h _).serve (K := Any) (fun _ _ _ _ => only_all _) trivial).bind fun y e => by
    show decide _ = false; rw [e.1]; simp)
theorem cca_zero {K : Kem} {D} (h : ∀ x, Only Any (· = false) (D x)) : cca K D = 0 := by
  have e (real : Bool) : odds (do
      let k := K.gen (← sample (unif Dig)); let c := K.enc k.1 (← sample (unif Key)); let u ← sample (unif Key)
      (D (k.1, c.1, if real then c.2 else u)).via fun y => pure (if y = c.1 then none else some (K.dec k.2 y))) = 0 :=
    odds_zero ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ =>
      (h _).via fun _ _ => only_all _)
  exact (congrArg₂ (|· - ·|) (e true) (e false)).trans (by simp)
theorem prf_zero {F : Prf} {D} (h : Only Any (· = false) D) : prf F D = 0 := by
  rw [prf, odds_zero ((only_sample _).bind fun _ _ => h.via fun _ _ => only_all _),
    lazy_zero _ (h.mono (fun _ e => e) fun _ e => by simp [e])]; simp
theorem streams_zero {F : Prf} {D} (h : Only Any (· = false) D) : streams F D = 0 := by
  rw [streams, odds_zero (h.via fun _ _ => (only_sample _).map fun _ _ => trivial), odds_zero (h.via fun _ _ => only_sample _)]; simp
end Rime.Bound.Idle
