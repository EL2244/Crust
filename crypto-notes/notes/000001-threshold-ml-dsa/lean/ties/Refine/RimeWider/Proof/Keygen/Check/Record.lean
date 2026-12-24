import Refine.RimeWider.Proof.Keygen.Setup.Whole
/-! # CheckRecord -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
namespace Describing
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem certified_spec {x : keygen.Setup} {d : Description} (h : IsKeys φ x d) (kid : Array U8 64#usize) (c : Slice U8)
    (hc : c.val.length = 64 + 4627 * d.ρ.N) : keygen.certified x kid c ⦃ b => b = true ↔ ∀ j ∈ d.ρ.parties,
      d.Verifies φ (bytes kid.val) 8 j [] (part (bytes c.val) (64 + 4627 * (j - 1)) 4627) ⦄ := by
  have big := usize_big
  have hN := (setup_length h).2
  have hn := h.row.sizes.2.2.1
  unfold keygen.certified keygen.certified_loop
  step as ⟨stop, hs⟩
  refine span_loop steps16 _ (fun k (y : Bool) => y = true ↔ ∀ j, 1 ≤ j → j < k →
    d.Verifies φ (bytes kid.val) 8 j [] (part (bytes c.val) (64 + 4627 * (j - 1)) 4627)) _ _ _ _
    ⟨fun _ j h1 h2 => by simp at h2; omega, fun _ => rfl⟩ ?_ ?_
  · intro j it it' y j1 j2 e hy
    have j1 : 1 ≤ j.val := j1
    simp only [keygen.certified_loop.body, e, bind_tc_ok, SIGNATURE_val]
    split_ifs with c1
    · step as ⟨i, hi⟩
      simp only [lift, bind_tc_ok]
      have := from16 i
      step as ⟨a, ha⟩
      step as ⟨s, es⟩
      refine spec_bind (hX.entry _ _ _ _ _) fun msg hm => ?_
      refine spec_bind (identity_spec h j (mem_parties.2 (by omega))) fun key hk => ?_
      step as ⟨t, et⟩
      refine spec_bind (range_part c s t (n := 4627) (by simp [et]) (by omega)) fun sig eg => ?_
      refine spec_bind (hX.verify _ _ _ _) fun z hz => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [hk, to_slice_val, to_slice_val, CONTEXT_val, hm, h.did, eg, bytes_part,
        show s.val = 64 + 4627 * (j.val - 1) by omega] at hz
      have now : z = true ↔ d.Verifies φ (bytes kid.val) 8 j.val [] (part (bytes c.val) (64 + 4627 * (j.val - 1)) 4627) := by
        rw [hz]; rfl
      rw [now]
      refine ⟨fun k l l1 l2 => ?_, fun k => k _ j1 (by omega)⟩
      by_cases c2 : l = j.val
      exacts [c2 ▸ k, hy.1 c1 l l1 (by omega)]
    · refine (spec_ok _).2 (.inl ⟨_, rfl, ⟨fun k => absurd k (by simp), fun k => absurd (hy.2 fun l l1 l2 => k l l1 (by omega)) c1⟩⟩)
  · intro it it' y e hy
    simp only [keygen.certified_loop.body, e, bind_tc_ok]
    rw [show max (1#u16 : U16).val stop.val = d.ρ.N + 1 by rw [hs, hn]; simp] at hy
    refine (spec_ok _).2 ⟨_, rfl, hy.trans ⟨fun k j hj => ?_, fun k j j1 j2 => k j (mem_parties.2 (by omega))⟩⟩
    exact have := mem_parties.1 hj; k j this.1 (by omega)
omit [rime_wider.Ext] hX in
/-- A copy of a slice into an array of its length. -/
theorem copied {N : Usize} (a : Array U8 N) (s : Slice U8) (h : s.val.length = N.val) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 a.to_slice_mut.1 s ⦃ y => (a.from_slice y).val = s.val ⦄ := by
  refine spec_mono (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [Array.to_slice_mut, h])) fun y hy => ?_
  rw [hy]; simp [Array.from_slice_val, h]
theorem checked_spec {x : keygen.Setup} {s : Description} (h : IsKeys φ x s) {y : params.Row} (hy : IsRow y s.row)
    (record certificate : Slice U8) :
    keygen.checked x y record certificate ⦃ (Gives (IsGroup φ) · (s.check φ (bytes record.val) (bytes certificate.val))) ⦄ := by
  have big := usize_big
  have hN := (setup_length h).2
  unfold keygen.checked Description.check
  refine spec_bind (comes_from_spec hX hy record x.did) fun r hr => ?_
  rw [h.did] at hr
  obtain ⟨_, _, rfl, e2, -⟩ | ⟨w, rfl, e2⟩ := hr.cases
  swap
  · rw [e2, error_bind, branch_err, bind_tc_ok]
    dsimp only
    rw [from_err]
    exact (spec_ok _).2 rfl
  have lr : 101 ≤ record.val.length := by
    have := (need_ok (k := fun _ => _) e2).1.1
    rw [bytes_length, Group.tail] at this; omega
  rw [e2, ok_bind, branch_ok, bind_tc_ok]
  dsimp only
  refine spec_bind (parties_spec h.row) fun n hn => ?_
  rw [SIGNATURE_val]
  step as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  split_ifs with c3
  · rw [need_bind_neg fun k => by rw [bytes_length] at k; scalar_tac]
    exact (spec_ok _).2 rfl
  have hl : certificate.val.length = 64 + 4627 * s.ρ.N := by scalar_tac
  rw [need_bind_pos (by rwa [bytes_length])]
  simp only [lift, bind_tc_ok]
  refine spec_bind (range_to certificate 64#usize (by simp; omega)) fun s5 e5 => ?_
  refine spec_bind (copied (Array.repeat 64#usize 0#u8) s5 (by rw [e5]; simp; omega)) fun s6 e6 => ?_
  refine spec_bind NAME_spec fun m em => ?_
  step as ⟨m1, em1⟩
  step as ⟨m2, em2⟩
  refine spec_bind (range_part record m2 m1 (n := 32) (by omega) (by omega)) fun s8 e8 => ?_
  refine spec_bind (copied (Array.repeat 32#usize 0#u8) s8 (by rw [e8]; exact part_length _ (by omega))) fun s9 e9 => ?_
  refine spec_bind (id_spec hX y record) fun gid eg => ?_
  refine spec_bind (hX.kid _ _ _ _) fun kid hk => spec_bind (certified_spec hX h kid certificate hl) fun b hb => ?_
  have ek : bytes kid.val = s.kid φ ((bytes certificate.val).take 64) ⟨s.row, bytes record.val⟩ := by
    rw [hk, e6, e9, e5, e8, bytes_take, bytes_part, h.did, eg, em2, ← part_take _ 69 (show 32 ≤ 1952 by omega)]; rfl
  rw [ek] at hb
  split_ifs with c4
  · rw [need_bind_pos (hb.1 c4)]
    exact read_row_spec hX (row_fills h.fills) record hy
  · rw [need_bind_neg fun k => c4 (hb.2 k)]
    exact (spec_ok _).2 rfl
theorem check_call (d record certificate : Slice U8) (hd : Served φ (bytes d.val)) : keygen.check_record d record certificate
    ⦃ (Gives (IsGroup φ) · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄ := by
  unfold keygen.check_record checkRecord
  refine spec_bind (setup_keys_spec hX _ hd) fun r hr => ?_
  obtain ⟨x, s, rfl, e1, h⟩ | ⟨w, rfl, e1⟩ := hr.cases
  · rw [e1, ok_bind, branch_ok, bind_tc_ok]
    simp only [Rows.clone_row, bind_tc_ok]
    exact checked_spec hX h (by rw [Description.row, (described_nine e1).2]; exact h.row) record certificate
  · rw [e1, error_bind, branch_err, bind_tc_ok]
    dsimp only
    rw [from_err]
    exact (spec_ok _).2 rfl
end Describing
end Refine.RimeWider
