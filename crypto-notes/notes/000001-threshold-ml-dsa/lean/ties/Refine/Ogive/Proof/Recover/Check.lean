import Refine.Ogive.Proof.Recover.Record
/-! # Check -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen

theorem read_boxes_spec (hX : Computes φ) {x d} (h : IsDescription φ x d) (gid) (b : Slice U8)
    (hb : b.val.length = (d.τ.parties.map d.τ.certLen).sum) : record.read_boxes x gid b ⦃ v fine =>
      let box (j : ℕ) := part (bytes b.val) (before j d.τ.certLen) (d.τ.secretLen j + 64)
      Sames v (d.τ.parties.map box) ∧ (fine = true ↔ ∀ j ∈ d.τ.parties, d.Signed φ j "certify" (certified φ (bytes gid.val) j (box j))
        (part (bytes b.val) (before j d.τ.certLen + (d.τ.secretLen j + 64)) 4627)) ⦄ := by
  have t := h.terms
  have := usize_big; have := t.fit.N
  have sg := signature_val
  unfold record.read_boxes record.read_boxes_loop
  refine spec_bind (last_spec t) fun n hn => span_loop steps16 _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Bool × Usize) =>
    owned z.1.val = (List.range' 1 (k - 1)).map (fun j => part (bytes b.val) (before j d.τ.certLen) (d.τ.secretLen j + 64)) ∧
      (z.2.1 = true ↔ ∀ j ∈ List.range' 1 (k - 1), d.Signed φ j "certify"
        (certified φ (bytes gid.val) j (part (bytes b.val) (before j d.τ.certLen) (d.τ.secretLen j + 64)))
        (part (bytes b.val) (before j d.τ.certLen + (d.τ.secretLen j + 64)) 4627)) ∧
      z.2.2.val = before k d.τ.certLen) _ _ _ _ ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro j it it' ⟨v, fine, a⟩ h1 h2 e ⟨hv, hf, ha⟩
    dsimp only at hv hf ha
    have h1 : 1 ≤ j.val := h1
    have m := before_mono d.τ.certLen (j := j.val + 1) (k := d.τ.N + 1) (by omega) (by omega)
    rw [before_succ _ h1, before_all, ← hb, Terms.certLen] at m
    have := b.property
    have lv : v.val.length = j.val - 1 := by simpa using congrArg List.length hv
    simp only [record.read_boxes_loop.body, e, bind_tc_ok]
    refine spec_bind (secret_len_spec t j) fun c ⟨hc, _⟩ => ?_
    step as ⟨c1, e1⟩
    step as ⟨c2, e2⟩
    refine spec_bind (slice_range rfl a c2 (n := d.τ.secretLen j.val + 64) (by omega) (by rw [bytes_length]; omega)) fun s hs => ?_
    step as ⟨c3, e3⟩
    refine spec_bind (slice_range rfl c2 c3 (n := 4627) (by omega) (by rw [bytes_length]; omega)) fun g hg => ?_
    rw [ha] at hs
    rw [show c2.val = before j.val d.τ.certLen + (d.τ.secretLen j.val + 64) by omega] at hg
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ fine = true ∧
      d.Signed φ j.val "certify" (certified φ (bytes gid.val) j.val (bytes s.val)) (bytes g.val)) ?_ fun y hy => ?_
    · split
      · next c =>
        simp only [lift, bind_tc_ok]
        refine spec_bind (description_key_spec h j (Terms.mem_parties.2 ⟨h1, by omega⟩)) fun k hk =>
          spec_bind (certified_spec hX gid j s) fun w hw => ?_
        refine spec_mono (identity_verify_spec hX "certify" _ _ _ _ hk (lit_bytes (by decide)) (by decide)) fun r hr => ?_
        rw [hr, to_slice_val, hw]; simp [c]
      · next c => exact (spec_ok _).2 (by simp [c])
    refine spec_bind (vec_bytes hs) fun w hw => ?_
    step as ⟨v', hv'⟩
    step as ⟨a', ha'⟩
    refine .inl ⟨_, rfl, by rw [hv', owned_push, hv, map_succ _ h1, hw], ?_, by rw [before_succ _ h1, Terms.certLen]; dsimp only; omega⟩
    rw [hy, hf, hs, hg, show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat, List.forall_mem_append,
      show 1 + 1 * (j.val - 1) = j.val by omega, List.forall_mem_singleton]
  · rintro it it' ⟨v, fine, a⟩ e ⟨hv, hf, -⟩
    simp only [record.read_boxes_loop.body, e, bind_tc_ok]
    rw [hn, max_eq_right (by simp)] at hv hf
    exact (spec_ok _).2 ⟨_, rfl, hv, hf⟩
omit X in
theorem readDescription_bytes {b : Bytes} {d} (h : readDescription b = .ok d) : d.bytes = b := by
  rw [readDescription_eq] at h
  unfold need at h
  split at h
  swap
  · cases h
  cases e : headTerms b <;> simp only [e, step_ok, step_err] at h
  · cases h
  split at h <;> cases h
  rfl
omit X in
theorem part_drop {α : Type} (l : List α) (a b n : ℕ) : part (l.drop a) b n = part l (a + b) n := by simp [Fips204.part, List.drop_drop]
theorem check_spec (hX : Computes φ) (description data : Slice U8) : record.check description data ⦃ r =>
    Gave (fun y z => IsDescription φ y.description z.1 ∧ IsGroup y.g z.2.1 ∧ z.2.1.τ = z.1.τ ∧
      Sames y.boxes (z.1.τ.parties.map z.2.2) ∧ ∀ j ∈ z.1.τ.parties, (z.2.2 j).length = z.1.τ.secretLen j + 64) r
      (check φ (bytes description.val) (bytes data.val)) ⦄ := by
  have := usize_big
  unfold record.check check
  refine spec_bind (description_read_spec hX _) fun r hr => try_gave hr (fun _ => residual_err _ _) fun x d hx ed => ?_
  have t := hx.terms
  have := t.fit.N; have := t.fit.blocks_le
  have ld : description.val.length < 2 ^ 16 := by have := hx.bytes.2; rwa [readDescription_bytes ed, bytes_length] at this
  have b1 := before_le _ t.fit.idsLen_le (d.τ.N + 1)
  have b2 := before_le _ t.fit.certLen_le (d.τ.N + 1)
  rw [before_all] at b1 b2
  have lp : d.τ.publicLen ≤ 2 ^ 16 := by unfold Terms.publicLen; omega
  simp only [lift, bind_tc_ok]
  have c4 : (UScalar.cast .U32 description.len).val = (bytes description.val).length := by rw [bytes_length]; scalar_tac
  refine spec_bind (join_bytes (arr_bytes (u32_to_le _)) rfl (by simp; omega)) fun head hh => ?_
  rw [c4] at hh
  rw [← hh]
  have lh : head.val.length = 4 + description.val.length := by simpa using length_of hh
  split
  · rw [need_neg fun q => by have := q.length_le; simp only [bytes_length] at this; scalar_tac]; exact (spec_ok _).2 rfl
  have l1 : head.val.length ≤ data.val.length := by scalar_tac
  refine spec_bind (slice_to rfl _ (by simpa using l1)) fun s hs => spec_bind (same_bytes hs (deref_bytes rfl)) fun b hb => ?_
  rw [vec_len_val, ← bytes_length head.val, eq_comm (b := bytes head.val), ← List.prefix_iff_eq_take] at hb
  split
  swap
  · next c => rw [need_neg fun q => c (hb.2 q)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (hb.1 c), step_ok, bytes_length, bytes_length]
  step as ⟨a, ha⟩
  refine spec_bind (public_len_spec t) fun p hp => ?_
  step as ⟨z, hz⟩
  refine spec_bind (certified_len_spec t) fun k hk => ?_
  step as ⟨y, hy⟩
  have ha : a.val = head.val.length + 64 := by simpa using ha
  split
  · rw [need_neg fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  have l2 : data.val.length = head.val.length + 64 + d.τ.publicLen + (d.τ.parties.map d.τ.certLen).sum := by scalar_tac
  rw [need_pos l2, step_ok]
  simp only [Array.to_slice_mut]
  step as ⟨a', ha'⟩
  refine spec_bind (slice_range rfl a' a (n := 64) (by omega) (by rw [bytes_length]; omega)) fun u hu => ?_
  have lu : u.val.length = 64 := by rw [length_of hu, part_length _ (by rw [bytes_length]; omega)]
  step as ⟨u', hu'⟩
  refine spec_bind (slice_range rfl a z (n := d.τ.publicLen) (by omega) (by rw [bytes_length]; omega)) fun w hw => ?_
  refine spec_bind (key_name_spec hX _ _ w) fun gid hgid => ?_
  rw [Array.from_slice_val _ _ (by simp [hu', lu]), hu', hu, hw, ha, show a'.val = head.val.length by omega, hx.did] at hgid
  refine spec_bind (slice_from rfl z (by rw [bytes_length]; omega)) fun o ho => ?_
  refine spec_bind (read_boxes_spec hX hx gid o (by rw [length_of ho]; simp; omega)) fun ⟨v, fine⟩ ⟨h1, h2⟩ => ?_
  simp only [ho, part_drop, hgid, show z.val = head.val.length + 64 + d.τ.publicLen by omega, ← Nat.add_assoc] at h1 h2
  show (if fine = true then _ else _ : Result _) ⦃ _ ⦄
  split
  · next c =>
    rw [need_pos (by simpa only [← Nat.add_assoc] using h2.1 c), step_ok]
    refine spec_bind (slice_range rfl a z (n := d.τ.publicLen) (by omega) (by rw [bytes_length]; omega)) fun w hw => ?_
    refine spec_bind (record_read_spec hX hx _ w (by rw [length_of hw, part_length _ (by rw [bytes_length]; omega)])) fun r hr => ?_
    rw [Array.from_slice_val _ _ (by simp [hu', lu]), hu', hu, hw, ha, show a'.val = head.val.length by omega] at hr
    refine try_gave hr (fun _ => residual_err _ _) fun gx g ⟨hg, eτ⟩ _ => ?_
    refine (spec_ok _).2 ⟨hx, hg, eτ, h1, fun j hj => part_length _ ?_⟩
    have hj := Terms.mem_parties.1 hj
    have m := before_mono d.τ.certLen (j := j + 1) (k := d.τ.N + 1) (by omega) (by dsimp only at hj; omega)
    rw [before_succ _ hj.1, before_all, Terms.certLen] at m
    rw [bytes_length]; omega
  · next c => rw [need_neg fun q => c (h2.2 (by simpa only [← Nat.add_assoc] using q))]; exact (spec_ok _).2 rfl
theorem group_spec (hX : Computes φ) (description data : Slice U8) : record.group description data ⦃ r =>
    Gave IsGroup r ((check φ (bytes description.val) (bytes data.val)).map (·.2.1)) ⦄ := by
  unfold record.group
  refine spec_bind (check_spec hX _ _) fun r hr => ?_
  rcases hr.cases with ⟨a, b, rfl, e, h⟩ | ⟨e, rfl, e'⟩
  · rw [e, branch_ok, bind_tc_ok]; exact (spec_ok _).2 h.2.1
  · rw [e', branch_err, bind_tc_ok]; exact leave_spec rfl
end Refine.Ogive
