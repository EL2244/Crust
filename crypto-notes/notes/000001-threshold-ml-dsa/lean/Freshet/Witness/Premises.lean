import Freshet.Main
/-! # Witnesses: the premises of Lemmas 2 and 3 and of the bounds can be met

Small instances over the field of seven elements, one for each claim whose premises `Witness.Locks` does not meet. Each
witness applies the top theorem to the instance, so the premises are checked against the theorem's own hypotheses: a
digest with `D` honest votes (`OneFull`), a list of `N - f` parties with at most `f` corrupt ones (`CertifiedSalt`),
rows for a digest and for another with other multipliers (`KeyHidden`), and nested releases on a linear test at which the
bound of `LinearRelease` is met with equality. -/
open Finset
open scoped BigOperators
namespace Freshet.Witness.Premises
open Freshet.Locks Freshet.Bounds QuorumLock

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Four parties at the points 1 to 4 of the field of seven elements. -/
def x4 : Fin 4 → ZMod 7 := fun i => ((i : ℕ) : ZMod 7) + 1
/-- Two honest votes, of parties 1 and 2, for one digest; party 0 is corrupt. -/
def vote4 : Fin 4 → Option Unit := fun i => if i = 1 ∨ i = 2 then some () else none

/-- **Witness for `OneFull`.** At four parties with one corrupt and `f = 1`, two honest votes make a digest full. -/
theorem full_met : Locks.Full (Party := Fin 4) ({0} : Finset (Fin 4)) 1 vote4 () := by
  unfold Locks.Full vote4; decide

/-- The claim applies to it. -/
theorem oneFull_applies : () = () :=
  Locks.oneFull (Party := Fin 4) Unit 1 {0} (by decide) (by decide) vote4 () () full_met full_met

/-- **Witness for `CertifiedSalt`.** Three listed parties of four, one of them corrupt, meet the premises. -/
theorem certifiedSalt_applies (φ : Fin 2 → ZMod 7) : φ = φ :=
  Locks.certifiedSalt (F := ZMod 7) (Party := Fin 4) x4 1 {0} {0, 1, 2} (by unfold x4; decide) (by decide) (by decide)
    (by decide) φ φ (fun _ _ _ => rfl)

/-- **Witness for `KeyHidden`.** With `D = 2` and one multiplier, one honest row for the digest `0` and one for the digest
`1` with another multiplier meet every premise, so the key of `0` is hidden. -/
theorem keyHidden_applies :
    tensor (D := 2) (mult ((fun g : Fin 2 => fun _ : Fin 1 => ((g : ℕ) : ZMod 7)) 0)) 0 ∉
      Submodule.span (ZMod 7) {v | ∃ i g, (some i : Option (Fin 2)) = some g ∧
        v = tensor (D := 2) (mult ((fun g : Fin 2 => fun _ : Fin 1 => ((g : ℕ) : ZMod 7)) g)) (((i : ℕ) : ZMod 7) + 1)} :=
  Locks.keyHidden (F := ZMod 7) (Fin 2) (Fin 2) 1 2 (fun i => ((i : ℕ) : ZMod 7) + 1)
    (fun g _ => ((g : ℕ) : ZMod 7)) (fun i => some i) 0 (by decide) (by decide) (by decide) (by decide)
    (by intro i g _ hg h; exact hg (by have := congrFun h 0; revert this; revert hg; decide +revert))

/-- **Witness for `LinearRelease`, met with equality.** Two challenges with images `0` and `1` in `F^1` and the states `1`
and `0`: the first state releases on the first challenge alone, the second on both, and `m = 2 = n + 1`. -/
theorem linearRelease_tight : 2 ≤ 1 + 1 :=
  Bounds.linearRelease (ZMod 7) 1 2 (![![0], ![1]]) (![![1], ![0]]) (by decide)

end Freshet.Witness.Premises
