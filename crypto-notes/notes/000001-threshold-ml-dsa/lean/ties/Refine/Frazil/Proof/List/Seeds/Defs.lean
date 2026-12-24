import Refine.Frazil.Proof.List.Pads
/-! # What a Release reads of the kits that wait -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)

/-- x holds the values of the kit of w for the signers S at holder j, with those of the keepers' keys if it is the first. -/
structure IsSeeds (p : Profile) (j S : ℕ) (first : Prop) (x : Seeds) (w : Waiting) : Prop where
  points : elsK x.points.val = (rising S).flatMap fun l =>
    [w.σ.pointK (seedAt w.index l) w.kit.slot.val (2 ^ l), w.σ.pointK (seedAt w.index l + 2) w.kit.slot.val (2 ^ l)]
  own : elsK x.own.val = [w.σ.ownK (seedAt w.index j) (2 ^ j), w.σ.ownK (seedAt w.index j + 2) (2 ^ j)]
  blinds : RedSix x.blinds.val ∧ elsSix x.blinds.val = ((rising S).take (late p + 1)).map (fun g => w.σ.pointSix (keeperBlindAt w.index g) 0) ++
    if first then ((rising S).take (late p + 1)).map fun g => w.σ.pointSix (keeperKeyAt w.index g) (2 ^ g) else []
  key : first → j ∈ (rising S).take (late p + 1) → IsSix x.own_key (w.σ.ownSix (keeperKeyAt w.index j) (2 ^ j))
def AreSeeds (p : Profile) (j S : ℕ) (v : List Seeds) (l : List Waiting) : Prop :=
  v.length = l.length ∧ ∀ n (h : n < v.length) (h' : n < l.length), IsSeeds p j S (n = 0) v[n] l[n]

theorem isSix_at {l : List (Array U64 6#usize)} {m : List Six} (h : RedSix l) (e : elsSix l = m) {i : ℕ} (hi : i < l.length) {y : Six}
    (hy : m[i]? = some y) : IsSix l[i] y := by
  subst e
  refine ⟨h _ (List.getElem_mem hi), ?_⟩
  simpa [elsSix, List.getElem?_eq_getElem hi] using hy
theorem elK_at {l : List seed_engine.k.K} {m : List K} (e : elsK l = m) {i : ℕ} (hi : i < l.length) {y : K} (hy : m[i]? = some y) :
    elK l[i] = y := by
  subst e
  simpa [elsK, List.getElem?_eq_getElem hi] using hy
theorem keepers_length {p : Profile} {j S : ℕ} (hp : Served p) (hS : Signs p j S) : ((rising S).take (late p + 1)).length = late p + 1 := by
  have := wide_sizes hp
  rw [List.length_take, hS.1]; omega

end Refine.Frazil.Proof.Lists
