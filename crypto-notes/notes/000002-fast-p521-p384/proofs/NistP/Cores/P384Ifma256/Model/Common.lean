import NistP.Cores.P384Ifma256.Model.Defs
import NistP.OverScript.Sound
import NistP.OverScript.Text
import NistP.Scalar.CombThm
import NistP.Formulas.Repr
import NistP.Spec.P384
/-! # What the proofs of the models share -/
namespace NistP.P384Ifma256
open Sched OverScript

abbrev F := P384.F
abbrev a : ℤ := -3
abbrev b : ℤ := params384.b
abbrev Pt' := Pt ((a : ℤ) : F) ((b : ℤ) : F)

theorem two_ne : (2 : F) ≠ 0 := by
  have : ((2 : ℕ) : ZMod P384.p) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; decide +kernel
  exact_mod_cast this

/-- A statement about the curve may be proved with its coefficients written as integers. -/
theorem transfer {M : ∀ a b : F, Pt a b → Prop}
    (h : (∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) → ∀ Q : Pt', M _ _ Q) (Q : P384.Point) : M _ _ Q := by
  have ea : (-3 : F) = ((a : ℤ) : F) := by simp
  have eb : ((P384.b : ℕ) : F) = ((b : ℤ) : F) := by simp; rfl
  have k : ∀ Q : P384.Point, Q ≠ 0 → addOrderOf Q = P384.n := fun _ => P384.addOrderOf_eq
  revert Q
  unfold Curve.Point at *
  generalize (-3 : F) = a', ((P384.b : ℕ) : F) = b' at *
  subst ea eb
  exact h k

theorem orders {A : Type*} [AddCommGroup A] {n : ℕ} (h : ∀ Q : A, Q ≠ 0 → addOrderOf Q = n) : Orders A n :=
  fun Q _ hQ => by rw [← h Q hQ, addOrderOf_dvd_iff_zsmul_eq_zero]

theorem length_picks {R : Type} [Neg R] (Tx Ty : ℕ → ℕ → R) (x : ℕ) (ss : List Step) :
    (picks Tx Ty x ss).length = 2 * (lookFacts (.const 1) ss 0 0).length := by
  have : ∀ i q, (picks Tx Ty x ss).length = 2 * (lookFacts (.const 1) ss i q).length := by
    induction ss with
    | nil => simp [picks, lookFacts]
    | cons s ss ih => intro i q; cases s <;> simp only [picks, lookFacts, List.length_cons, ← ih, mul_add]
  exact this 0 0

theorem eval_length {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] (t : Chain) (x : List R) :
    (t.eval x).length = t.outs.length := by simp [Chain.eval]

/-- The table lookups of a layout stay within tables of `2 ^ w` entries. -/
def looksOk (S : Schedule) : Bool := S.steps.all fun
  | .look tab _ low => tab < S.tables.length && low.length == (S.tables.getD tab default).low.length
  | _ => true

theorem looksOk_spec {S : Schedule} (h : looksOk S = true) {tab top low} (hm : Step.look tab top low ∈ S.steps) :
    tab < S.tables.length ∧ low.length = (S.tables.getD tab default).low.length := by
  simpa using List.all_eq_true.1 h _ hm

/-- The stored coordinates are those of the multiples of `G` that the schedule names. -/
def TablesAff {a b : F} (S : Schedule) (G : Pt a b) (Tx Ty : ℕ → ℕ → F) : Prop :=
  ∀ m < S.tables.length, ∀ i < 2 ^ (S.tables.getD m default).low.length,
    IsAff ((S.tables.getD m default).entry i • G) (Tx m i) (Ty m i)

theorem TablesAff.given {S : Schedule} {G : Pt'} {Tx Ty : ℕ → ℕ → F} (hT : TablesAff S G Tx Ty) (hl : looksOk S = true)
    {x : ℕ} (safe : S.Safe (fun m i => (S.tables.getD m default).entry i • G) x) :
    All (fun i => (picks Tx Ty x S.steps).getD i 0) (Sched.run (fun m i => (S.tables.getD m default).entry i • G) x [] S.steps)
      (lookFacts (.const 1) S.steps 0 0 ++ schedNz S) := by
  refine All.append ?_ (schedNz_holds safe _)
  have := lookFacts_hold (S := S) (Tx := Tx) (Ty := Ty) (x := x) (f := .const 1)
    (T := fun m i => (S.tables.getD m default).entry i • G) [] fun tab top low hm i hi => by
      obtain ⟨e1, e2⟩ := looksOk_spec hl hm
      exact .of_isAff (hT tab e1 i (e2 ▸ hi)) (by simp [ev]) (by simp [ev])
  rwa [List.append_nil] at this

end NistP.P384Ifma256
