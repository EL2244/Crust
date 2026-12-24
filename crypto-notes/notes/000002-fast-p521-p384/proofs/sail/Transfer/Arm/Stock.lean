import Transfer.Arm.Signed
import SailArm.SignsStock
/-! # With QARMA5, addresses of 48 bits and the top byte ignored, the premises of Signed on the words hold -/
noncomputable section
namespace SailArm.Code
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.Link Compose Compose.Arm

def stock (σ : St) (a sp : W) : W := sign' (qarma a sp (get σ APIAKeyHi_EL1) (get σ APIAKeyLo_EL1)) (a.setWidth 48)
theorem stock_gives (b : Stock p2 fp σ) {a : W} (h : a.toNat < 2 ^ 48) (sp : W) : Gives T σ a sp (stock σ a sp) := by
  have : sign' 0#64 (a.setWidth 48) = a := by rw [← e0]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_append]; simp; omega
  have k := stock_signs (T := T) b (a.setWidth 48) sp
  rw [this] at k; exact .inr k
theorem stock_low (a sp : W) : (stock σ a sp).toNat % 2 ^ 48 = a.toNat % 2 ^ 48 := by simpa [stock] using congrArg BitVec.toNat (sLow (qarma a sp (get σ APIAKeyHi_EL1) (get σ APIAKeyLo_EL1)) (a.setWidth 48))
/-- Words that keep the low n bits are not the addresses of other instructions. -/
theorem apart_low {Z : Plan} {I : Isa.Image} {base r w : W} {ws : Nat → W} (L : Inj p (places I base)) (low : ∀ i < p.code.length, (places I base (.code i)).toNat < 2 ^ n)
    (k : ∀ i, (ws i).toNat % 2 ^ n = (places I base (.code i)).toNat % 2 ^ n) (o : Out p (places I base) r) (lr : r.toNat < 2 ^ n) (kw : w.toNat % 2 ^ n = r.toNat % 2 ^ n) :
    Inj p (Z.placed (places I base) ws) ∧ Out p (Z.placed (places I base) ws) w := by
  have e i (hi : i < p.code.length) : (Z.placed (places I base) ws (.code i)).toNat % 2 ^ n = (places I base (.code i)).toNat := by
    simp only [Plan.placed]; split
    · rw [k, Nat.mod_eq_of_lt (low i hi)]
    · exact Nat.mod_eq_of_lt (low i hi)
  exact ⟨fun i hi j hj q => L i hi j hj (BitVec.eq_of_toNat_eq (by rw [← e i hi, q, e j hj])), fun i hi q => o i hi (BitVec.eq_of_toNat_eq (by rw [← e i hi, ← q, kw, Nat.mod_eq_of_lt lr]))⟩
theorem Checked.out (h : Checked p O t m n) (r : Placed p (O.link c) base) (w : Away (O.link c) base a) : Out p (places (O.link c) base) a := fun i hi e => by
  have := (h.room r hi).1; have := (h.short c).1.1; have := w.2
  rw [e, show places (O.link c) base (.code i) = base + BitVec.ofNat 64 (O.labels.getD i 0) from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this; omega
theorem Checked.stock {Z : Plan} (h : Checked p O t m n) (l : Placed p (O.link c) base) (lo : base.toNat < 2 ^ 47) (b : Stock p2 fp σ) (w : Away (O.link c) base r) (lr : r.toNat < 2 ^ 48) (sp : W) :
    let ws i := stock σ (places (O.link c) base (.code i)) (sp - .ofNat 64 Z.depth)
    Inj p (Z.placed (places (O.link c) base) ws) ∧ Out p (Z.placed (places (O.link c) base) ws) (stock σ r sp) ∧ Gives T σ r sp (stock σ r sp) ∧
      ∀ i < p.code.length, Gives T σ (places (O.link c) base (.code i)) (sp - .ofNat 64 Z.depth) (ws i) :=
  have low i (hi : i < p.code.length) : (places (O.link c) base (.code i)).toNat < 2 ^ 48 := by
    have := (h.room l hi).1; have := (h.short c).1.1
    show (base + BitVec.ofNat 64 (O.labels.getD i 0)).toNat < _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k := apart_low (Z := Z) (inj (h.linked l)) low (fun _ => stock_low _ _) (h.out l w) lr (stock_low (σ := σ) r sp)
  ⟨k.1, k.2, stock_gives b lr sp, fun i hi => stock_gives b (low i hi) _⟩

end SailArm.Code
