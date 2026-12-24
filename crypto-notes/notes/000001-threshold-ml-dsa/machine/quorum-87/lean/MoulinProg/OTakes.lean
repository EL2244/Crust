import MoulinProg.OAid
import MoulinProg.OOpen
import MoulinProg.OMask
/-! The public tests of a request. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The request inp on msg passes. -/
def Takes (U : Setup) (P : SP) (own : Bool) (inp msg : Bytes) : Prop :=
  (inp.length % 2 = 0 ∧ Shape (codesOf (inp.drop 32)) ∧ ∀ a ∈ codesOf (inp.drop 32), a ∈ P.unused) ∧ Masks U P.hd P.i (inp.take 32) ∧
    (own ↔ P.i ∈ inMask (inp.take 32) 16) ∧ msg.headD 255 ≠ 255
theorem request_cut {inp : Vec} (h : 32 ≤ inp.size) : (slice inp 32 (inp.size - 32)).toList = inp.toList.drop 32 ∧
    (slice inp 0 32).toList = inp.toList.take 32 ∧ inMask (slice inp 0 16).toList 0 = inMask (inp.toList.take 32) 0 ∧
    inMask (slice inp 16 16).toList 0 = inMask (inp.toList.take 32) 16 ∧ (inp.toList.take 32).length = 32 := by
  have l : (inp.toList.take 32).length = 32 := by rw [List.length_take, length_toList']; omega
  have a : Has inp 0 (inp.toList.take 32) := ⟨by omega, by rw [l]; rfl⟩
  exact ⟨by rw [toList_slice]; exact List.take_of_length_le (by rw [List.length_drop, length_toList']), toList_slice_zero ..,
    mask_slice (z := 0) a (by omega), mask_slice (z := 16) a (by omega), l⟩
theorem head_some {l : Bytes} : l.headD 255 ≠ 255 ↔ l ≠ [] ∧ l.head? ≠ some 255 := by cases l <;> simp
theorem head_255 {msg : Vec} : msg.toList.headD 255 ≠ 255 ↔ msg.size ≠ 0 ∧ rd msg 0 ≠ 255 := by
  rw [← getD_toList, ← length_toList']
  cases msg.toList <;> simp
theorem own_bit {q : Prop} [Decidable q] (own : Bool) : bit q = own.toNat ↔ (own ↔ q) := by
  cases own <;> by_cases q <;> simp [bit, *]
theorem takes_other {pub inp msg : Vec} {n : Nat} (h4 : rd pub 0 ≠ 4) : j_takes.Does O [n] [pub, inp, msg] fun r _ => r = 0 := by
  vc_start
  vc_step 1
  vc_split
  · vc_split
    · exact absurd hc h4
    · vc
      all_goals first | rfl | assumption
  · vc
    all_goals first | rfl | assumption
theorem takes_spec {U : Setup} {P : SP} {k : Key} {w : Nat → Fq} {V : List Nat} {pub inp msg sx : Vec} (own : Bool) (c : PCtx U P k w pub (slice pub 8736 608))
    (h : Shown U P V pub) (x : HCtx U P (slice pub 8736 608) sx) (h4 : rd pub 0 = 4) (bi : Bnd inp 256) (bm : Bnd msg 256)
    (hh : rd (slice pub 8736 608) 344 = (U.com P.hd.desc).t ∧ rd (slice pub 8736 608) 347 = (U.com P.hd.desc).b ∧ (U.com P.hd.desc).T = 2 * (U.par P.hd).f + 1) :
    j_takes.Does O [own.toNat] [pub, inp, msg] fun r _ => r = bit (Takes U P own inp.toList msg.toList) := by
  have sz := c.size
  have bp := c.bnd
  have me : rd pub 8738 = P.i.val := (c.copy 2 (by omega)).trans x.nums.1
  have lo := c.ok.S_old _ c.batch.2
  have ob := Bool.toNat_le own
  vc_start
  vc_step 1
  vc_split
  · have l32 : 32 ≤ inp.size := by omega
    obtain ⟨e1, -, e2, e3, e4⟩ := request_cut l32
    have m0 : (slice inp 0 16).size = 16 ∧ Bnd (slice inp 0 16) 256 := ⟨size_slice (by omega), bi.slice⟩
    have m1 : (slice inp 16 16).size = 16 ∧ Bnd (slice inp 16 16) 256 := ⟨size_slice (by omega), bi.slice⟩
    have N1 := fresh_spec O (inp := slice inp 32 (inp.size - 32)) c h bi.slice
    have N2 := inside_spec O x m0
    have N3 := inside_spec O x m1
    have N4 := broad_spec O (L := inMask (inp.toList.take 32) 0) x m0 m1 hh (fun j => by rw [e2]) e3
    have N5 := bit_spec O m1 lo
    rw [e1, size_slice (by omega)] at N1
    rw [e2] at N2
    rw [e3] at N3 N5
    rw [← me] at N5
    have fin : Takes U P own inp.toList msg.toList ↔ ((((((inp.size - 32) % 2 = 0 ∧ Shape (codesOf (inp.toList.drop 32)) ∧
        ∀ a ∈ codesOf (inp.toList.drop 32), a ∈ P.unused) ∧ inMask (inp.toList.take 32) 0 ⊆ (U.par P.hd).S) ∧
        inMask (inp.toList.take 32) 16 ⊆ (U.par P.hd).S) ∧ Wide U P.hd P.i (inp.toList.take 32) (inMask (inp.toList.take 32) 0)) ∧
        bit (P.i ∈ inMask (inp.toList.take 32) 16) = own.toNat) ∧ (msg.size ≠ 0 ∧ rd msg 0 ≠ 255) := by
      rw [Takes, Masks, own_bit, ← head_255, length_toList', show ((inp.size - 32) % 2 = 0) = (inp.size % 2 = 0) from propext (by omega)]
      exact ⟨fun ⟨a, ⟨_, b, c, d⟩, e, f⟩ => ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => ⟨a, ⟨e4, b, c, d⟩, e, f⟩⟩
    clear c h x hh
    vc_split
    · vc_call N1
      vc_call N2
      vc_call N3
      vc_step 1
      vc_call N4
      vc_call N5
      vc_step 1
      vc_split
      · vc
        subst_vars
        simp only [bit_both]
        exact bit_congr (fin.trans (and_congr_right fun _ => ⟨fun a => a.2, fun a => ⟨hc, a⟩⟩)).symm
      · vc
        rw [bit_neg fun a => hc (fin.1 a).2.1]
        all_goals first | rfl | assumption
    · exact absurd rfl hc
  · vc
    have : ¬ Takes U P own inp.toList msg.toList := fun g => by
      have := g.2.1.1
      rw [List.length_take, length_toList'] at this
      omega
    rw [bit_neg this]
    all_goals first | rfl | assumption
end Threshold.JPf
