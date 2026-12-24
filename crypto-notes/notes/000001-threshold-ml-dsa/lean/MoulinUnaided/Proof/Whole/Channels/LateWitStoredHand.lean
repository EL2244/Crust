import MoulinUnaided.Proof.Whole.Channels.LateWitSignRun
open MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open Moulin.Proof.Late.Wit.Later
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}

theorem zero_piece : (0 : Piece) ≠ 1 := fun e => by
  have := (ZMod.natCast_eq_zero_iff 1 _).1 (Nat.cast_one.trans e.symm)
  exact absurd (Nat.le_of_dvd one_pos this) (by decide +kernel)
variable (k ρ₀ dr sl) in
def planOn (t : Engine.Task (E G)) (a : Hold (E G) (Item G)) (pv : Piece × MoulinUnaided.Whole.LatticeCommit.Bits) (cap : ∀ i j, 0 < k.N.cap i j) : Plan k :=
  let name := (k.A.digest (a.chain k.A (stack k idle)), (0 : Piece × ℕ × ℕ))
  let nm := MoulinUnaided.Whole.DigestLayer.named (stack k idle) t name
  let sl' (j i : MoulinUnaided.Box.Party G) : MoulinUnaided.Whole.Pairwise.Slot k.N := if h : j ∉ G.C ∧ i ∉ G.C ∧ j ≠ i then ⟨⟨(j, i), h⟩, ⟨0, cap j i⟩⟩ else sl j i
  ⟨t, name, (seatsOf (G := G) ρ₀).length, pv, fun j i => if Keyed t j i then MoulinUnaided.Whole.Pairwise.paired (T := T G) k.K (k.A.through k.f) dr
    (sl' j i) (if Reshares t then .inr nm else .inl nm.roster) (dr.table (sl' i j)).1 else key k ρ₀ dr sl j i, sl'⟩
end Moulin.Proof.Late.Wit
