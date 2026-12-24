import Refine.Frazil.Proof.List.Alone
import Refine.Frazil.Proof.Keys
import Refine.Frazil.Proof.Stock
import Refine.Frazil.Proof.View
import Refine.Frazil.Proof.Profile.Served
import Refine.Frazil.Proof.Sources
import Refine.Frazil.Proof.Garble.Terms
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Keys
/-! # Sets of signers, rows, and the calls of other files -/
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
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem mem_rising {U j : ℕ} : j ∈ rising U ↔ j < 32 ∧ U.testBit j := by simp [rising]
theorem rising_sorted (U : ℕ) : (rising U).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem rising_nodup (U : ℕ) : (rising U).Nodup := List.nodup_range.filter _
theorem umax (W : Words64) : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]; norm_num

/-- The sizes of a row. -/
theorem wide_sizes {p : Profile} (h : Served p) : 1 ≤ late p ∧ 2 * late p + 1 ≤ p.t.val ∧ p.t.val ≤ 21 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    1 ≤ p.slots.val ∧ p.slots.val ≤ 9 ∧ 2 ≤ lanes p ∧ lanes p ≤ 11 ∧ bundles p ≤ 640 ∧ p.n.val + p.slots.val ≤ 2 ^ deg p ∧
    0 < m₀ p ∧ m₀ p < 2 ^ 49 ∧ cells p ≤ 128 ∧ 0 < cells p := by
  have := h.sizes; have := h.late_eq; have := h.lanes_le; have := h.bundles_le; have := h.degree.2; have := m₀_le p; have := P_eq; have := cells_mem p
  omega
theorem row_sizes {p : Profile} (h : Listed p) : 1 ≤ p.f.val ∧ 2 * p.f.val + 1 ≤ p.t.val ∧ p.t.val ≤ 17 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    1 ≤ p.slots.val ∧ p.slots.val ≤ 9 ∧ 2 ≤ lanes p ∧ lanes p ≤ 9 ∧ bundles p ≤ 640 ∧ p.n.val + p.slots.val ≤ 2 ^ deg p ∧
    0 < m₀ p ∧ m₀ p < 2 ^ 49 ∧ cells p ≤ 128 ∧ 0 < cells p := by
  have := wide_sizes h.served; have := h.sizes; have := h.lanes_le
  omega
theorem _root_.Refine.Frazil.SignerOn.mono {R S : Profile → Prop} {K K'} {s : Signer} (h : SignerOn R K s) (e : S s.share.group.profile)
    (k : K' s.keys) : SignerOn S K' s := ⟨h.share.mono e, ⟨k, h.keys.2⟩, h.layer, h.table, h.turns, h.second, h.own⟩
theorem seeds_eq (s : Signer) : Signer.seeds s = ok (seedKeys s) := by unfold Signer.seeds seedKeys; rcases s.second with _ | ⟨_, _⟩ <;> rfl
theorem gamma_eq (s : Signer) : Signer.gamma s = ok (working s).gamma.deref := by unfold Signer.gamma working; rcases s.second with _ | ⟨_, _⟩ <;> rfl
theorem _root_.Refine.Frazil.ServedSigner.seeded {s : Signer} (h : ServedSigner s) :
    Seeded (seedKeys s) ∧ Serves (seedKeys s).terms s.share.group.profile := by
  have := h.second
  unfold seedKeys
  cases e : s.second with
  | none => exact ⟨h.keys.1, h.keys.2.1⟩
  | some x => rw [e] at this; exact ⟨this.2.1, this.2.2.1⟩
theorem _root_.Refine.Frazil.ServedSigner.gamma {s : Signer} (h : ServedSigner s) (e3 : Three s.share.group.profile) :
    Sized 128 P (working s).gamma.val := by
  have := h.second
  unfold working
  cases e : s.second with
  | none => exact h.share.vectors.gamma
  | some x => rw [e] at this; exact this.2.2.2.2 e3
instance {s : Signer} : Coe (FitSigner s) (ServedSigner s) := ⟨fun h => h.mono h.share.group.row.served h.keys.1.seeded⟩
theorem signs_lt {p : Profile} {j S l : ℕ} (h : Signs p j S) (hl : l ∈ rising S) : l < p.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.2.1.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))
  simp [(mem_rising.1 hl).2] at this
theorem signs_mem {p : Profile} {j S : ℕ} (hp : Served p) (h : Signs p j S) : j ∈ rising S := by
  refine mem_rising.2 ⟨?_, h.2.2.1⟩
  by_contra c
  have := wide_sizes hp
  have := Nat.testBit_lt_two_pow (h.2.1.trans_le (Nat.pow_le_pow_right two_pos (show p.n.val ≤ j by omega)))
  simp [h.2.2] at this
theorem serves_deg {p : Profile} {t : seed_engine.keys.Terms} (h : Serves t p) : degreeOf t = deg p := by
  rw [degreeOf, deg, h.1, h.2.2]

theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem shl_one (j : Usize) (h : j.val < 32) : 1#u32 <<< j ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right one_lt_two h
  step as ⟨r, hr⟩
  rw [hr, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt this
theorem grown {a b : List U8} {x : Bytes} (h : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length h

variable [X : Ext]
@[step] theorem members_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = rising U.val ⦄ :=
  rising_spec U
theorem holds_eq (s : Signer) (rule : U64) : Signer.holds s rule = ok true := rfl
@[step] theorem holds_spec (s : Signer) (rule : U64) : Signer.holds s rule ⦃ r => r = true ⦄ := by rw [holds_eq, spec_ok]
/-- A wanted value lies under block 2^40, in a slot of the keys. -/
def Wanted (k : seed_engine.keys.Keys) (l : List sources.Want) : Prop :=
  l.length < 2 ^ 16 ∧ ∀ w ∈ l, w.block.val < 2 ^ 40 ∧ w.slot.val < k.terms.slots.val
theorem expand_spec {aes} (hX : Real X aes) (k : seed_engine.keys.Keys) (hk : Seeded k) (rid : Digest) (a b : Slice sources.Want) (without : U64)
    (ha : Wanted k a.val) (hb : Wanted k b.val) : let σ := ofBatch aes k (bytes rid.val)
    sources.expand_under k rid a b without ⦃ r =>
      elsK r.k.val = a.val.map (fun w => σ.pointK w.block.val w.slot.val w.owner.val) ∧
      elsK r.own_k.val = a.val.map (fun w => σ.ownK w.block.val w.owner.val) ∧
      RedSix r.p.val ∧ elsSix r.p.val = b.val.map (fun w => σ.pointSix w.block.val w.owner.val) ∧
      RedSix r.own_p.val ∧ elsSix r.own_p.val = b.val.map fun w => σ.ownSix w.block.val w.owner.val ⦄ :=
  have place {l} (h : Wanted k l) : Placed l := ⟨h.1.trans (by norm_num), fun w hw => (h.2 w hw).1.trans (by norm_num)⟩
  spec_mono ((expands_holds X aes hX k rid a b hk (place ha) (place hb) fun w hw => (ha.2 w hw).2).2 without)
    fun _ h => ⟨h.k, h.ownK, h.p.1, h.p.2, h.ownP.1, h.ownP.2⟩
/-- The streams of the code give these tapes from place i on. -/
def Reading (v : List (mldsa.keccak.Stream × Bool)) (pads : List (Tape × Bool)) (i : ℕ) : Prop :=
  List.Forall₂ (fun a t => Gives a.1 t.1 i ∧ a.2 = t.2) v pads
theorem terms_spec (W : Words64) (p : Profile) (hp : Served p) (me : Usize) (a : items.Attempt) (steps : Slice U32) (x : garble.Answer)
    (v : Slice (mldsa.keccak.Stream × Bool)) (out : alloc.vec.Vec U8) {pads y} (h2 : ¬ Three p) (hS : Signs p me.val x.signers.val)
    (hG : (rising x.garblers.val).length = late p + 1 ∧ x.garblers.val < 2 ^ p.n.val) (hv : x.v.val < M₀ p) (ha : FitAttempt p a)
    (hs : Sized (52 * p.n.val) (M₀ p) steps.val) (hr : Reading v.val pads 0) (ho : out.val.length < 2 ^ 50)
    (e : bodyTerms p me.val x.signers.val x.garblers.val x.v.val (nats a.labels.val) (nats steps.val) pads = some y) :
    garble.terms p me (a, steps) x v out ⦃ _ r => bytes r.val = bytes out.val ++ y ∧ y.length = termsBytes p ⦄ :=
  have h : InTwo p := ⟨hp, h2⟩
  spec_mono (Proof.terms_spec W h me a steps x v pads out (signs_lt hS (signs_mem hp hS)) hS.2.1 hG.2 hG.1 hv ha hs (by omega) hr e)
    fun _ hr => ⟨hr.1, bodyTerms_length h hG.1 e⟩

end Refine.Frazil.Proof.Lists
