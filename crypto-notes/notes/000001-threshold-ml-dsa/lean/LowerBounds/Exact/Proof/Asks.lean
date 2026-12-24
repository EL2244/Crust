import LowerBounds.Exact.Statement
import Common.Tools.Calls
/-! # The reduction asks the stock signer at most once for each message -/
noncomputable section
namespace LowerBounds.Exact
open Classical Common

theorem up_calls (W : World) {α : Type} (p : W.Prog α) (m : ℕ) : (up W p).Calls Sum.isRight m := by
  have := Prog.Calls.via (Q := W.Q) (Q' := W.Q ⊕ Bytes) (R' := Two W.R fun _ => Option Sig) (o := fun _ => false)
    (o' := Sum.isRight) (k := 0) (m := 0) (g := fun y => call (Sum.inl y))
    (fun x => Prog.Calls.call_zero rfl _) (Prog.Calls.none p 0)
  exact this.mono (by simp)

theorem tuned_calls (W : World) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) :
    (tuned W L a t m).Calls Sum.isRight 1 := by
  unfold tuned
  refine Prog.Calls.bind_le (a := 0) (b := 1) (up_calls W _ 0) (fun mu => ?_) le_rfl
  refine Prog.Calls.bind_le (a := 0) (b := 1) (up_calls W _ 0) (fun z => ?_) le_rfl
  dsimp only
  split
  · exact Prog.Calls.bind_le (a := 1) (b := 0) (Prog.Calls.call_one _) (fun x => up_calls W _ 0) le_rfl
  · exact up_calls W _ 1

theorem asks : Asks := by
  intro W full L N B hB pk
  have h := Prog.Calls.serve (o := Sum.isRight) (o' := Sum.isRight) (k := 1) (h := inStock W L pk) (fun x s => ?_)
    (hB (pk.1, shown full pk.2)) ()
  · exact (Prog.Calls.map (f := Prod.fst) h).mono (by simp)
  · cases x with
    | inl y => exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
    | inr m => exact Prog.Calls.map ((tuned_calls W L pk.1 pk.2 m).mono (by simp))

section Hashes
variable {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls (fun _ => true) 1)
  (t : Vec 6 Fq) (mu : Bytes)
include hh

theorem simulate_calls : (simulate hash t mu).Calls (fun _ => true) 2 :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _) (fun _ => Prog.Calls.pure _ _) le_rfl
theorem allFail_calls (n : ℕ) : (allFail hash t mu n).Calls (fun _ => true) (n * 2) :=
  (Prog.Calls.firstSome (simulate_calls hh t mu).map n).map
theorem round_calls (L : ℕ) : (round hash L t mu).Calls (fun _ => true) (2 * L + 2) := by
  refine Prog.Calls.sample_bind fun b => Prog.Calls.ite ?_ (Prog.Calls.sample_bind fun i => ?_)
  · exact Prog.Calls.bind_le (b := L * 2) (allFail_calls hh t mu 1)
      (fun _ => Prog.Calls.ite (allFail_calls hh t mu L).map (Prog.Calls.pure _ _)) (by omega)
  · exact (allFail_calls hh t mu i).map.mono (by have := i.2; omega)
theorem failing_calls : (failing hash t mu).Calls (fun _ => true) (128 * 2) :=
  (Prog.Calls.firstSome (simulate_calls hh t mu).map 128).map
end Hashes

theorem up_hashes (W : World) {α : Type} {p : W.Prog α} {m : ℕ} (h : p.Calls (fun _ => true) m) :
    (up W p).Calls (!·.isRight) m := by
  have := Prog.Calls.via (Q := W.Q) (Q' := W.Q ⊕ Bytes) (R' := Two W.R fun _ => Option Sig) (o := fun _ => true)
    (o' := (!·.isRight)) (k := 1) (g := fun y => call (Sum.inl y)) (fun x => Prog.Calls.call_one _) h
  exact this.mono (by omega)

theorem hashes : Hashes := by
  intro W full L N n B hh hB hn pk
  have last : ∀ mu (x : Option Sig), (up W (x.elim ((·, none) <$> failing W.hash pk.2 mu) (shownOf W.hash pk.1.2 pk.2))).Calls
      (!·.isRight) 256 := fun mu x => up_hashes W <| by
    cases x with
    | none => exact (failing_calls hh _ _).map
    | some s => exact Prog.Calls.bind_le (b := 0) (hh _) (fun _ => Prog.Calls.pure _ _) (by omega)
  have h := Prog.Calls.serve_two (o := Sum.isRight) (o' := (!·.isRight)) (k := 600 * L + 858) (k' := 1) (h := inStock W L pk)
    (fun x s => ?_) (hB (pk.1, shown full pk.2)) (hn _) ()
  · exact (Prog.Calls.map (f := Prod.fst) h).mono (by omega)
  cases x with
  | inl y => exact Prog.Calls.map (Prog.Calls.call_one _)
  | inr m =>
    refine Prog.Calls.map ?_
    unfold tuned
    refine Prog.Calls.bind_le (b := 300 * (2 * L + 2) + 256) (up_hashes W (Prog.Calls.digest hh _ _)) (fun mu => ?_)
      (by simp only [Sum.isRight_inr, if_true]; omega)
    refine Prog.Calls.bind (up_hashes W (Prog.Calls.firstSome (round_calls hh _ mu L) 300)) fun z => ?_
    dsimp only
    split
    · exact Prog.Calls.bind_le (a := 0) (Prog.Calls.call_zero rfl _) (last mu) le_rfl
    · exact last mu none

end LowerBounds.Exact
