import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgFrame
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramPackedModel
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedProgram
import MoulinMajority.Proof.Packed.SizeSized
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

def entryOf (t : MoulinMajority.Task G) (V : Dealt) (cov : ℕ → Fp) (r : Broadcast G) (n : ℕ) : List Fp :=
  (List.range (openedIn t n)).map fun j =>
    ((showsAt t r n)[j]?.elim 0 fun x => onPoints (MoulinMajority.read V) (x.pairs, x.l)) - cov (coverOf t r n j)
def recStart (c : program.Program) (f : ℕ) : ℕ := ((c.claims.val.take f).map (·.len.val)).sum

structure Boardable (c : packed.program.Packed) (t : MoulinMajority.Task G) (seat : Bool) (V : Dealt) (γ : ℕ → Broadcast G) (n : ℕ) (mw : Prog) : Prop where
  claims : ∀ ys, (mw.board (mw.path ys)).drop mw.landed = (showsAt t (γ 3) n).map (evalP V)
  count : mw.count = mw.landed + openedIn t n
  named : ∀ e ∈ c.named.val.drop c.next.val, ∃ j0, e.1.val = placesTo t n + j0 ∧
    (∀ x < e.2.1.covers.val.length, Named t n (j0 + x) ∧ kindAt t (γ 3) n (j0 + x) = e.2.1.kind ∧
      (e.2.1.covers.val.getD x 0#u32).val = coverOf t (γ 3) n (j0 + x)) ∧
    ∃ f, c.wide.received.val ≤ f ∧ recStart c.wide f = e.1.val ∧ (c.wide.claims.val[f]?.map (·.len.val)) = some e.2.1.covers.val.length
  all : ∀ j < openedIn t n, Named t n j → ∃ e ∈ c.named.val.drop c.next.val,
    e.1.val ≤ placesTo t n + j ∧ placesTo t n + j < e.1.val + e.2.1.covers.val.length

def Aloft (c : packed.program.Packed) (t : MoulinMajority.Task G) (seat keeps : Bool) (V : Dealt) (vq : ℕ → Fq)
    (cov : ℕ → Fp) (γ : ℕ → Broadcast G) (n : ℕ) (mw ms : Prog) : Prop :=
  ∃ c0 r c1 ms0, Is c0 t seat keeps V vq cov γ n mw ms0 ∧ Boardable c0 t seat V γ n mw ∧ n ≤ 11 ∧ c0.schedule = .ok (r, c1) ∧
    c = { c1 with summed := c.summed } ∧ Prog.Is c.summed ms ∧ ms.Fine (ptsS t V) ∧ Keeps ms0 ms

def Agrees (t : MoulinMajority.Task G) (n : ℕ) (V V' : Dealt) : Prop := ∀ b j, j < place t b n → V' b j = V b j
def landW (t : MoulinMajority.Task G) (seat : Bool) (V : Dealt) (r : Broadcast G) (n : ℕ) (mw : Prog) : Prog :=
  let m := mw.land ((List.range (openedIn t n)).map (landedAt t V r n))
  if n = 3 then (m.given (roots t) (if seat then (List.range (roots t)).map
    (fun j => V false (place t false 3 + roots t + j)) else [])).2 else m

def Room (t : MoulinMajority.Task G) : Prop := (count t false).1 + (count t true).1 + coverCount t + placesTo t 12 < 2 ^ 31 ∧
  (count t true).2 < 2 ^ 31 ∧ 0 < t.slots ∧ t.slots ≤ 256 ∧ mixing t + tied t < 2 ^ 31

theorem room_of_ok (ht : Ok t) : Room t := by
  have hz := sized ht
  obtain ⟨⟨hf, hk2, hk63, hd, hold, -⟩, -, ⟨-, hkt, -, hq, hpf, hcov, -⟩, -, hcl⟩ := hz
  have hw : Packed.width t ≤ 128 := by unfold Packed.width; omega
  have hwp : 0 < Packed.width t := by unfold Packed.width; unfold deg at hd; omega
  have hcc : coverCount t ≤ Packed.width t * coverDealings t := by
    unfold coverCount coverDealings
    have e : Packed.width t * (mixing t + tied t + ceilDiv (start t 12) (Packed.width t)) =
        Packed.width t * (mixing t + tied t) + Packed.width t * ceilDiv (start t 12) (Packed.width t) := by ring
    have := le_per_mul (start t 12) (Packed.width t) hwp
    rw [e]
    have : start t 12 ≤ Packed.width t * ceilDiv (start t 12) (Packed.width t) := this
    omega
  have hpl : placesTo t 12 ≤ 2 ^ 22 := by
    have e : placesTo t 12 = openedIn t 3 + ∑ n ∈ Finset.Icc 4 11, openedIn t n := by
      unfold placesTo
      rw [show Finset.Ico 3 12 = insert 3 (Finset.Icc 4 11) by decide, Finset.sum_insert (by decide)]
    have h3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    omega
  have hmt : mixing t + tied t ≤ coverDealings t := by unfold coverDealings; omega
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  have : Packed.width t * coverDealings t ≤ 128 * 2 ^ 21 := Nat.mul_le_mul hw hcov
  omega

end Refine.MoulinMajorityFull.Packed
