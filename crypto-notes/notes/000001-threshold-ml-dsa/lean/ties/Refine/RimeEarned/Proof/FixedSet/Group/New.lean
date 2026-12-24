import Refine.RimeEarned.Proof.FixedSet.Describe
import Refine.RimeEarned.Proof.FixedSet.Group.Parts
import Refine.RimeEarned.Proof.FixedSet.Group.Load
import Refine.RimeEarned.Proof.Group
import Refine.RimeEarned.Proof.Pack
/-! # The group of a description -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

variable {u : describe.Description} {d : Description}
theorem key_name_spec (C : Computes φ) (pid view) (pub : Slice U8) (h : pub.length ≤ 2 ^ 30) :
    record.key_name pid view pub ⦃ a => bytes a.val = keyName φ (bytes pid.val) (bytes view.val) (bytes pub.val) ⦄ := by
  have := @usize_big
  unfold record.key_name
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "group" (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_spec a0 _ (by simp [l0]; omega)) fun f1 ⟨a1, l1⟩ => ?_
  refine spec_bind (part_spec a1 _ (by simp [l1, l0]; omega)) fun f2 ⟨a2, l2⟩ => ?_
  refine spec_bind (hk_spec _ "public" (by decide) (by decide)) fun f3 ⟨a3, l3⟩ => ?_
  refine spec_bind (part_spec a3 _ (by rw [l3]; omega)) fun f4 ⟨a4, _⟩ => ?_
  refine spec_bind (public_spec C a4 _) fun a ha => ?_
  refine spec_bind (part_spec a2 _ (by simp [l2, l1, l0]; omega)) fun f5 ⟨a5, _⟩ => ?_
  refine spec_mono (public_spec C a5 _) fun r hr => ?_
  simp only [Array.val_to_slice] at hr
  rw [hr, ha]; rfl
theorem certified_spec (C : Computes φ) (gid) (i : U16) (box : Slice U8) (h : box.length ≤ 2 ^ 30) :
    record.certified gid i box ⦃ a => bytes a.val = certified φ (bytes gid.val) i.val (bytes box.val) ⦄ := by
  have := @usize_big
  unfold record.certified
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "certify" (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_spec a0 _ (by simp [l0]; omega)) fun f1 ⟨a1, l1⟩ => ?_
  have l1' : f1.input.length = 136 := by simp [l1, l0]
  refine spec_bind (word_spec a1 _ (by omega)) fun f2 ⟨a2, l2⟩ => ?_
  refine spec_bind (part_spec a2 _ (by omega)) fun f3 ⟨a3, _⟩ => ?_
  refine spec_mono (public_spec C a3 _) fun r hr => ?_
  simp only [Array.val_to_slice] at hr
  rw [hr]; rfl
theorem box_len_spec (t : Usize) (h : t.val ≤ 17) : record.box_len t ⦃ r => r.val = boxLen t.val ⦄ := by
  have := @usize_big
  unfold record.box_len boxLen
  step*
omit [rime_earned.Ext] in
theorem pk_take (P : Params) (rho : Bytes) (h : rho.length = 32) (t) : (pkEncode P rho t).take 32 = rho := by
  rw [pkEncode, List.take_left' h]
theorem made_new_spec (C : Computes φ) (h : IsDescription φ u d) (view) (pub : Slice U8) (hp : pub.length = publicLen d.ρ) :
    record.Made.new u view pub ⦃ (Gives (fun y m => IsMade y m ∧ m.g.ρ = d.ρ) · (d.made φ (bytes view.val) (bytes pub.val))) ⦄ := by
  have := @usize_big
  have hT := h.row.sizes.T
  have hr := h.row
  have hi := imageLen_range hr.sizes
  unfold publicLen at hp
  have small : 32 * d.ρ.T * (d.ρ.T + 1) ≤ 32 * 17 * 18 := Nat.mul_le_mul (by omega) (by omega)
  have small' : imageLen d.ρ * d.ρ.T ≤ 5888 * 17 := Nat.mul_le_mul (by omega) (by omega)
  have lp : pub.val.length = pub.length := rfl
  unfold record.Made.new Description.made
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, a1, b1⟩
  step as ⟨s2, a2⟩
  refine spec_bind (read_images_spec hr pub (by omega)) fun ⟨images, fine⟩ ⟨i1, i2, i3⟩ => ?_
  dsimp only at i1 i2 i3 ⊢
  rw [Rust.bytes_length, lp]
  change (if fine = true then _ else _) ⦃ _ ⦄
  split
  case isFalse c => rw [need_neg (fun e => c (i2.2 e))]; exact (spec_ok _).2 rfl
  rename_i c
  have c := i2.1 c
  rw [need_pos c, except_ok_bind]
  have er : bytes ((Array.repeat 32#usize 0#u8).from_slice s2).val = (bytes pub.val).take 32 := by
    rw [Array.from_slice_val _ _ (by rw [a2]; simpa using b1), a2, a1, ← bytes_take]; simp [List.slice]
  generalize (Array.repeat 32#usize 0#u8).from_slice s2 = rho at er ⊢
  have im : List.Forall₂ (fun v t => v.length = d.ρ.k ∧ AllRed v.val d.ρ.k ∧ vq v.val d.ρ.k = t) images.val ((List.range d.ρ.T).map fun l =>
      modq (polys d.ρ.k (unpacked 23 (part (bytes pub.val) (pub.length - imageLen d.ρ * (l + 1)) (imageLen d.ρ))))) := by
    have li : images.val.length = d.ρ.T := i1
    refine List.forall₂_iff_get.2 ⟨by simp [li], fun l h1 h2 => ?_⟩
    have := i3 l (li ▸ h1)
    rw [getElem!_pos images.val l h1] at this
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact ⟨this.1, this.2.1.2 (c l (li ▸ h1)), this.2.2⟩
  refine spec_bind (public_key_spec hr.set rho images.deref (deref_val images ▸ im)) fun ⟨pk, low⟩ ⟨k1, k2, k3⟩ => ?_
  simp only [uncurry_apply_pair] at k1 k2 k3 ⊢
  refine spec_bind (key_name_spec C _ _ pub (by omega)) fun gid hg => ?_
  refine spec_bind (group_new_spec hr u.pid gid pk.deref (by simpa using k1) low ⟨k3, fun p _ => (low_range _).1⟩ images
    (by rw [if_pos h.fixed]; simp) im) fun r hr' => ?_
  rw [deref_val, k2, pk_take _ _ (by simp), er, hg, h.pid] at hr'
  unfold matrix
  generalize must Why.nobody (expandA d.ρ.P real Mldsa.used ((bytes pub.val).take 32)) = o at hr' ⊢
  cases o with
  | error w =>
    cases r with
    | Ok _ => exact hr'.elim
    | Err z => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, leave]; exact (spec_ok _).2 hr'
  | ok A =>
  cases r with
  | Err _ => exact hr'.elim
  | Ok m =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (digest_at_spec pub _ (by show 32 + 64 ≤ _; omega)) fun sid hs => ?_
  refine spec_bind (t_spec h) fun t ht => ?_
  refine spec_bind (read_ids_spec pub t (by omega) (by rw [ht]; omega)) fun ids hi => (spec_ok _).2 ?_
  rw [ht] at hi
  refine ⟨⟨hr', h.fixed, by rw [hs, Basics.bytes_part]; rfl, hi, ?_⟩, rfl⟩
  have total : ∀ t ≤ 17, ∀ l < t, 64 * ∑ m ∈ range l, (t - m) + 64 * (t - l) ≤ 32 * t * (t + 1) := by decide +kernel
  show List.map _ (List.map _ _) = _
  rw [List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have := total _ (by omega : d.ρ.T ≤ 17) l (List.mem_range.1 hl)
  simp only [Function.comp, part, List.length_take, List.length_drop, Rust.bytes_length]
  show min _ _ = 64 * (d.ρ.T - l)
  omega
end Refine.RimeEarned.FixedSet
