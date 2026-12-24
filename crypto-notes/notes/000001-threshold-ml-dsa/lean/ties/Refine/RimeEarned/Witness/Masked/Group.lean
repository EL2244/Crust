import Refine.RimeEarned.Witness.Masked.Desk
import Refine.RimeEarned.Witness.Session.Group
import Refine.RimeEarned.Proof.Pieces.Shares
/-! # The group at row 5 and seven of its ten parties -/
noncomputable section
namespace Refine.RimeEarned.Masked
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Plain Witness
open Refine.Mldsa (Poly AllRed rq vq IsMatrix)
open RimeCappedAny (bitset whole)
set_option maxRecDepth 100000

def grp : Group := ⟨five, Z 64, Z 64, .replicate _ (zero _), Z 1952, Z 64, 0, []⟩
/-- All pieces, noises and keys are zero. -/
def nothing : Pieces.Shares := ⟨0, 0, Z 32, fun _ => Z 32⟩
def party (i : ℕ) : Signer := Pieces.signer grp i nothing
theorem toy_sized : Sized toy := ⟨Witness.toy_sized.1, Witness.toy_sized.2, Witness.toy_sized.3, Witness.toy_sized.4, Witness.toy_sized.5⟩
theorem five_mem : five ∈ rows := List.getElem_mem _
theorem members_eq : ∀ l < 7, (grp.ρ.members 127)[l]! = l + 1 ∧ l + 1 ∈ grp.ρ.members 127 := by decide +kernel
theorem quorum : grp.ρ.Quorum 127 := ⟨by decide +kernel, by decide +kernel⟩
variable [rime_earned.Ext]

/-! ## On the specification -/
theorem bare : Bare grp where
  toFair := fair
  gid := rfl
  A := rfl
  pk := rfl
  lenA := encA_length five_mem (List.length_replicate ..)
  decA := decA_encA five_mem ⟨List.length_replicate .., fun p _ => by
    have := ((rows_sizes _ five_mem).grid (p % grp.ρ.nP)).1
    rw [at_zeros]; exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul_left 16 this)⟩
  lenB := encB_length five_mem (List.length_replicate ..)
  decB := decB_encB five_mem ⟨List.length_replicate .., fun e h => by rw [List.eq_of_mem_replicate h]; decide⟩
theorem party_ok {l : ℕ} (hl : l < 7) : Party (party (l + 1)) := ⟨bare, quorum, (members_eq l hl).2, by
  have e (S) : nothing.rest five (l + 1) S = 0 ∧ nothing.answer five (l + 1) S = 0 :=
    ⟨funext fun p => by simp [Pieces.Shares.rest, nothing], funext fun p => by simp [Pieces.Shares.answer, nothing, show whole 0 p = 0 from rfl]⟩
  show nothing.formed five (l + 1) _ = _
  rw [Pieces.Shares.formed, if_neg fun c => absurd c.1 (by decide), (e _).1, (e _).2]⟩
theorem ask_short (k : ℕ) (hk : 3 ≤ k) : (ask grp k).length < 2 ^ 31 := by
  have l : grp.ρ.lenB ≤ 256 := (rows_sizes _ five_mem).len.2
  have t : grp.ρ.T = 7 := rfl
  rw [ask_length]
  unfold body
  split <;> simp only [List.length_append, Z_length, nine_length, bare.lenB, List.length_cons, List.length_nil] <;> omega
theorem reply_short (k : ℕ) : (reply grp k).length ≤ 2 ^ 32 - 1 := by
  have l : grp.ρ.lenA ≤ 2432 ∧ grp.ρ.lenB ≤ 256 := (rows_sizes _ five_mem).len
  have t : grp.ρ.T = 7 := rfl
  have := answer_length
  unfold reply rest
  split <;> simp only [List.length_append, Z_length, nine_length, bare.lenA, bare.lenB, List.length_cons, List.length_nil] <;> omega

/-! ## In the code's types -/
theorem group_exists : ∃ x, IsGroup x grp := zero_group 5#u8 (m := 0) rfl (by decide +kernel) rfl
open Pieces Pieces.Sh in
/-- The party keeps its 130 vectors in memory, as this row asks. -/
theorem signer_exists (C : Computes toy) {x} (h : IsGroup x grp) {l : ℕ} (hl : l < 7) :
    ∃ j y, IsSigner ⟨x, j, .Pieces y⟩ (party (l + 1)) := by
  have facts : ∀ l < 7, (five.held (l + 1)).length = 84 ∧ (setsOf five (l + 1)).length = 130 ∧
      ∀ S ∈ setsOf five (l + 1), bitset S < 1024 ∧ S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j := by decide +kernel
  obtain ⟨f1, f2, f3⟩ := facts l hl
  let j : U16 := ⟨BitVec.ofNat _ (l + 1)⟩
  have ej : j.val = l + 1 := Nat.mod_eq_of_lt (show l + 1 < 2 ^ 16 by omega)
  let zero : Array I32 256#usize := Array.repeat 256#usize 0#i32
  let y : pieces.shares.Shares := ⟨j, x.gid, vecOf ((setsOf five (l + 1)).map fun S => ⟨BitVec.ofNat _ (bitset S)⟩),
    vecOf (List.replicate 130 0#usize), vecOf [], 84#usize, vecOf [], vecOf (List.replicate 1430 zero), toArray _ (Z 32),
    toVec (Z (32 * 10)), toArray _ (Z 32), toArray _ (Z 32)⟩
  have e1 : y.sets.val = _ := vecOf_val (by rw [List.length_map, f2]; norm_num)
  have e2 : y.kept.val = _ := vecOf_val (by rw [List.length_replicate]; norm_num)
  have e3 : bytes y.pairs.val = _ := toVec_bytes (big (by simp))
  obtain ⟨mark, em, -⟩ := spec_imp_exists (held_returns C y h.row y.kept.deref
    (by rw [e1, List.length_map, f2]; exact (congrArg _ (vecOf_val (by simp))).trans List.length_replicate)
    (by rw [e1, List.length_map, f2]; norm_num) (by rw [← bytes_length, e3]; simp)
    (by rw [show y.seeds.val = [] from vecOf_val (by simp)]; simp) (by rw [deref_val, e2, List.length_replicate]; norm_num))
  obtain ⟨tiny, et⟩ := brief_returns C y h.row (by rw [← bytes_length, e3]; simp)
  suffices H : IsShares { y with «seal» := mark, short := tiny } x.row x.gid five (l + 1) nothing from
    ⟨_, _, ej ▸ Pieces.signer_spec h rfl j (ej.symm ▸ H)⟩
  refine ⟨⟨ej, by omega, show l + 1 ≤ 10 by omega⟩, ⟨?_, f1.symm⟩,
    ⟨toArray_bytes (Z_length _), e3.trans (flat_Z (l := List.range' 1 10) (f := nothing.pair) fun _ _ => rfl).symm, fun _ => Z_length _⟩, fun a out ha ho => ?_,
    ⟨fun _ _ _ _ => by simp [nothing], fun _ _ _ _ => by simp [nothing]⟩, fun _ e e' => (held_congr _ _ e e').trans em,
    fun _ e e' => (brief_congr _ e e').trans et⟩
  · show AreSets y.sets.val (setsOf five (l + 1))
    rw [e1, AreSets, List.forall₂_map_left_iff, List.forall₂_same]
    exact fun S hS => let ⟨a, b, c⟩ := f3 S hS; .of_val (Nat.mod_eq_of_lt (a.trans (by decide))) b c
  · change a.val < (setsOf five (l + 1)).length at ha
    change out.val.length = 11 at ho
    have := @usize_big
    have e2 : y.kept.val.length = 1430 ∧ y.kept.val = _ := ⟨by rw [e2, List.length_replicate], e2⟩
    have el : out.len.val = 11 := by simp [ho]
    unfold pieces.shares.Shares.vector
    step as ⟨e, he⟩
    rw [if_neg fun c => by have := congrArg List.length (show y.kept.val = [] by simpa [c] using he); rw [e2.1] at this; cases this]
    refine spec_bind (Usize.mul_spec (by rw [el]; omega)) fun i1 h1 => ?_
    step as ⟨i3, h3⟩
    refine spec_bind (Usize.mul_spec (by rw [el, h3]; omega)) fun i4 h4 => ?_
    rw [el] at h1 h4
    refine spec_bind (vec_slice y.kept i1 i4 11 (by omega) (by omega)) fun s1 e1 => ?_
    have H : s1.val = List.replicate 11 zero := by
      rw [e1, e2.2, List.slice, List.drop_replicate, List.take_replicate, Nat.add_sub_cancel_left, min_eq_left (by omega)]
    have := congrArg List.length H
    rw [List.length_replicate] at this
    step as ⟨w, hw⟩
    rw [hw, H, Shares.vectors, both_at _ _ _ _ (setsOf_length ▸ ha)]
    split <;> exact holds_zero 11
end Refine.RimeEarned.Masked
