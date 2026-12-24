import Refine.FrazilRobust.Proof.Audit.Openings
/-! # Sums in bytes -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
variable {p : Profile}

/-- The fields of s stand in b one after another, for m planes. -/
structure Lined (m : ℕ) (b : Bytes) (s : Totals) : Prop where
  first : 136 * m ≤ b.length ∧ unpack 17 (64 * m) (b.take (136 * m)) = some s.first
  second : 128 * m ≤ (b.drop (136 * m)).length ∧ ∃ l ∈ unpack 16 (64 * m) ((b.drop (136 * m)).take (128 * m)), l.map (2 * ·) = s.second
  mu : 32 ≤ ((b.drop (136 * m)).drop (128 * m)).length ∧ ∃ l ∈ unpackQ 11 (((b.drop (136 * m)).drop (128 * m)).take 32), fOf l = s.mu
  keys : (((b.drop (136 * m)).drop (128 * m)).drop 32).length = 32 ∧ kOf (((b.drop (136 * m)).drop (128 * m)).drop 32) = s.keys

theorem lined_iff {m : ℕ} {b : Bytes} {s : Totals} : Lined m b s ↔ s.Fits m ∧ (∀ x ∈ s.second, Even x) ∧ s.bytes = b := by
  constructor
  · rintro ⟨⟨-, e1⟩, ⟨-, l, e2, hl⟩, ⟨-, u, e3, hu⟩, l4, e4⟩
    obtain ⟨-, a1, a2, a3⟩ := unpack_some e1
    obtain ⟨-, b1, b2, b3⟩ := unpack_some e2
    obtain ⟨-, c1, c2, c3⟩ := unpackQ_some e3
    refine ⟨⟨⟨a1, a2⟩, by rw [← hl, List.length_map, b1], fun x hx => ?_⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hl ▸ hx)
      have := b2 y hy; omega
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hl ▸ hx)
      exact even_two_mul y
    · rw [Totals.bytes, a3, ← hl, ← hu, ← e4, kBytes_kOf l4, fBytes, Rings.fCoeffs_fOf c1 c2, c3, List.map_map,
        show ((· / 2) ∘ (2 * ·) : ℕ → ℕ) = id from funext fun x => by simp, List.map_id, b3]
      simp only [List.append_assoc, List.take_append_drop]
  · rintro ⟨⟨⟨a1, a2⟩, b1, b2⟩, ev, e⟩
    obtain ⟨c1, c2, c3⟩ := Batch.fCoeffs_spec s.mu
    simp only [Totals.bytes, List.append_assoc] at e
    obtain ⟨f1, f2, e⟩ := cut (n := 136 * m) (by rw [pack_length, a1]; omega) e
    obtain ⟨g1, g2, e⟩ := cut (n := 128 * m) (by rw [pack_length, List.length_map, b1]; omega) e.symm
    obtain ⟨k1, k2, e⟩ := cut (Batch.fBytes_length _) e.symm
    refine ⟨⟨f1, by rw [f2, ← a1, unpack_pack a2]⟩, ⟨g1, s.second.map (· / 2), ?_, ?_⟩, ⟨k1, _, by rw [k2, fBytes, ← c1]; exact unpackQ_pack c2, c3⟩,
      by rw [e]; exact ⟨le_length .., Batch.Proof.Terms.kOf_kBytes _⟩⟩
    · rw [g2, ← b1, ← List.length_map (· / 2)]
      refine unpack_pack fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := b2 y hy; omega
    · rw [List.map_map]
      exact (List.map_congr_left fun x hx => Nat.two_mul_div_two_of_even (ev x hx)).trans (List.map_id _)
theorem Lined.same {m b} {s s' : Totals} (h : Lined m b s) (h' : Lined m b s') : s = s' := by
  obtain ⟨⟨-, e1⟩, ⟨-, l, e2, hl⟩, ⟨-, u, e3, hu⟩, -, e4⟩ := h
  obtain ⟨⟨-, f1⟩, ⟨-, l', f2, hl'⟩, ⟨-, u', f3, hu'⟩, -, f4⟩ := h'
  obtain rfl := Option.some.inj (e2.symm.trans f2)
  obtain rfl := Option.some.inj (e3.symm.trans f3)
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := s'
  simp only [Totals.mk.injEq]
  exact ⟨Option.some.inj (e1.symm.trans f1), hl.symm.trans hl', hu.symm.trans hu', e4.symm.trans f4⟩
theorem totals_some {m : ℕ} {b : Bytes} {s : Totals} (h : Lined m b s) : totalsOf m b = some s := by
  have e : ∃ s : Totals, s.Fits m ∧ (∀ x ∈ s.second, Even x) ∧ s.bytes = b := ⟨s, lined_iff.1 h⟩
  rw [totalsOf, dif_pos e, (lined_iff.2 e.choose_spec).same h]
theorem totals_none {m : ℕ} {b : Bytes} (h : ∀ s, ¬ Lined m b s) :
    (ok (.Err .Malformed) : Result (core.result.Result audit.Sums Abort)) ⦃ r => Matches IsTotals r (orElse .Malformed (totalsOf m b)) ⦄ :=
  (spec_ok _).2 (Take.refuse (dif_neg fun ⟨s, hs⟩ => h s (lined_iff.2 hs)))

theorem sums_val : audit.SUMS.val = 64 := by simp [audit.SUMS]
/-- The count of points in the planes of a part. -/
theorem count_spec (hp : Robust p) {β : Type} (k : Usize → Result β) (P : β → Prop) (h : ∀ c : Usize, c.val = 64 * deg p → k c ⦃ P ⦄) :
    (do let s ← Profile.small p; let c ← s.m * audit.SUMS; k c) ⦃ P ⦄ := by
  have := (degree_le hp).2.1
  have := usize_big
  have s := sums_val
  refine spec_bind (Frazil.Proof.small_on hp.tabled) fun e he => ?_
  exact spec_bind (Usize.mul_spec (by rw [he.2.1, s]; omega)) fun c hc => h c (by rw [hc, he.2.1, s, Nat.mul_comm])

theorem sums_bytes (W : Words64) (hp : Robust p) : audit.Sums.bytes p ⦃ r => r.val = totalsSize p ⦄ := by
  have := (degree_le hp).2.1
  have := usize_big
  unfold audit.Sums.bytes totalsSize
  refine count_spec hp _ _ fun c hc => spec_bind (SeedEngine.Proof.bytes_spec W c 17#usize (by omega) (by simp)) fun a ha => ?_
  refine count_spec hp _ _ fun d hd => spec_bind (SeedEngine.Proof.bytes_spec W d 16#usize (by omega) (by simp)) fun b hb => ?_
  replace ha : a.val = (c.val * 17 + 7) / 8 := ha
  replace hb : b.val = (d.val * 16 + 7) / 8 := hb
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  omega

theorem double_spec (x : Slice U64) (h : ∀ y ∈ nats x.val, y < 2 ^ 16) : audit.double x ⦃ r => nats r.val = (nats x.val).map (2 * ·) ⦄ := by
  unfold audit.double audit.double_loop
  refine spec_mono (each_loop _ (fun i (y : U64) => y.val = 2 * (x.val[i]!).val) _ _ (by simp) ?_ ?_) fun r ⟨l, e, _⟩ =>
    Draw.nats_ext (by simpa using l) fun j hj => ?_
  · intro i it it' y hi nx l ey
    have hi : i.val < x.val.length := by simpa using hi
    have := h _ (at_mem hi)
    simp only [audit.double_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), ey]
    step as ⟨c, hc, _⟩
    step as ⟨z, hz⟩
    refine ⟨c, ?_, by rw [hz]⟩
    rw [hc, Nat.shiftLeft_eq, U64.size, U64.numBits]
    show _ * 2 ^ 1 % 2 ^ 64 = _
    omega
  · intro it it' y nx
    simp [audit.double_loop.body, nx]
  · rw [Draw.Add.nth_eq, e j (by simpa [l] using hj), Draw.map_at _ (by simpa [l] using hj), nats_at]

theorem sums_take (W : Words64) (hp : Robust p) (b : Slice U8) :
    audit.Sums.take p b ⦃ r => Matches IsTotals r (orElse .Malformed (totalsOf (deg p) (bytes b.val))) ⦄ := by
  have := (degree_le hp).2.1
  unfold audit.Sums.take
  refine count_spec hp _ _ fun c hc => spec_bind (SeedEngine.Proof.bytes_spec W c 17#usize (by omega) (by simp)) fun n hn => ?_
  replace hn : n.val = 136 * deg p := hn.trans (by show (c.val * 17 + 7) / 8 = _; omega)
  obtain ⟨l, e⟩ | ⟨y, r1, e, l1, hy, h1⟩ := take_rest 0#usize b n ⟨by simp, List.drop_zero⟩ <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => absurd h.first.1 (not_le.2 (hn ▸ l))
  rw [hn] at l1 hy h1
  refine spec_bind (take_wide_spec W y c 17#usize (by omega) (by simp)) fun r hr => ?_
  rw [hy, hc] at hr
  obtain ⟨rfl, u⟩ | ⟨v1, u1, rfl, q1, hv1⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => nomatch u.symm.trans h.first.2
  refine spec_bind (SeedEngine.Proof.bytes_spec W c 16#usize (by omega) (by simp)) fun m hm => ?_
  replace hm : m.val = 128 * deg p := hm.trans (by show (c.val * 16 + 7) / 8 = _; omega)
  obtain ⟨l, e⟩ | ⟨y2, r2, e, l2, hy2, h2⟩ := take_rest r1 b m h1 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => absurd h.second.1 (not_le.2 (hm ▸ l))
  rw [hm] at l2 hy2 h2
  refine spec_bind (take_wide_spec W y2 c 16#usize (by omega) (by simp)) fun r hr => ?_
  rw [hy2, hc] at hr
  obtain ⟨rfl, u⟩ | ⟨v2, u2, rfl, q2, hv2⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => let ⟨_, e, _⟩ := h.second.2; nomatch u.symm.trans e
  simp only [Draw.mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (double_spec v2.slice (show ∀ y ∈ nats v2.val, _ from hv2 ▸ (unpack_some q2).2.2.1)) fun d hd => ?_
  obtain ⟨l, e⟩ | ⟨y3, r3, e, l3, hy3, h3⟩ := take_rest r2 b 32#usize h2 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => absurd h.mu.1 (not_le.2 l)
  refine spec_bind (take_f_spec W y3) fun r hr => ?_
  rw [hy3] at hr
  obtain ⟨rfl, u⟩ | ⟨v3, u3, rfl, q3, hv3⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => let ⟨_, e, _⟩ := h.mu.2; nomatch u.symm.trans e
  obtain ⟨l, e⟩ | ⟨y4, r4, e, l4, hy4, h4, e4⟩ := take_rest r3 b 32#usize h3 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact totals_none fun o h => absurd h.keys.1.ge (not_le.2 l)
  have ly : y4.val.length = 32 := by rw [← bytes_length, hy4, List.length_take]; exact min_eq_left l4
  refine spec_bind (decodeK_spec y4 ly.ge) fun k hk => ?_
  have left := congrArg List.length e4
  rw [List.length_drop, List.length_drop, bytes_length] at left
  rw [end_eq]
  generalize hz : (((bytes b.val).drop (136 * deg p)).drop (128 * deg p)).drop (32#usize : Usize).val = z at *
  simp only [show (32#usize : Usize).val = 32 from rfl] at left l4 hy4 hz
  split <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · have lz : z.length = 32 := by omega
    rw [hy4, List.take_take, min_self, List.take_of_length_le lz.le] at hk
    refine (spec_ok _).2 (Take.accept (b := totalsIn _) (totals_some ?_) ⟨rfl, fun x hx => (unpackQ_some q3).2.2.1 _ (hv3 ▸ List.mem_map_of_mem hx)⟩)
    exact ⟨⟨l1, q1.trans (congrArg some hv1.symm)⟩, ⟨l2, u2, q2, (hd.trans (congrArg _ hv2)).symm⟩, ⟨l3, u3, q3, congrArg fOf hv3.symm⟩, hz ▸ ⟨lz, hk.symm⟩⟩
  · exact totals_none fun o h => by have := hz ▸ h.keys.1; omega

theorem sums_put (W : Words64) (hp : Robust p) (s : audit.Sums) (y : Totals) (out : alloc.vec.Vec U8) (h : IsTotals s y) (hy : y.Fits (deg p))
    (ho : out.val.length < 2 ^ 50) : audit.Sums.put s out ⦃ r => bytes r.val = bytes out.val ++ y.bytes ⦄ := by
  have := (degree_le hp).2.1
  have big := usize_max W
  obtain ⟨rfl, red⟩ := h
  unfold audit.Sums.put audit.Sums.put_loop
  simp only [bind_tc_ok, aget s.x 0#usize (by simp), aget s.x 1#usize (by simp)]
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := (s.x.val[1]!).slice) fun _ _ => rfl)
  rw [show alloc.vec.CloneVec.clone core.clone.CloneU64 s.x.val[(1#usize : Usize).val]! = ok s.x.val[1]! by
    show alloc.vec.CloneVec.clone _ s.x.val[1]! = _; simp only [alloc.vec.CloneVec.clone, ec, ← hc, bind_tc_ok], bind_tc_ok]
  refine spec_bind (Roots.rewrite_loop _ (fun j v => v.val = ((s.x.val[1]!).val[j]!).val / 2) _ _ (by simp) ?_ ?_) fun v ⟨lv, hv⟩ => ?_
  · rintro i it it' z hi nx l ez
    simp only [audit.Sums.put_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vmut z i (by omega), ez]
    step as ⟨u, hu, _⟩
    exact ⟨u, by rw [hu, Nat.shiftRight_eq_div_pow], rfl⟩
  · rintro it it' z nx
    simp [audit.Sums.put_loop.body, nx]
  have ev : nats v.val = (totalsIn s).second.map (· / 2) := Draw.nats_ext (by simpa [totalsIn] using lv) fun j hj => by
    rw [Draw.Add.nth_eq, hv j (lv ▸ hj), Draw.map_at _ (by simpa [totalsIn, lv] using hj), ← nats_at]; rfl
  refine spec_bind (put_under W out _ 17#usize rfl (by simp) (by omega) (by omega) hy.1) fun o1 ⟨h1, l1⟩ => ?_
  refine spec_bind (put_under (c := 64 * deg p) W o1 v 16#usize rfl (by simp) (by omega) (by omega) ⟨by rw [ev, List.length_map, hy.2.1], fun x hx => ?_⟩)
    fun o2 ⟨h2, l2⟩ => spec_bind (put_f_spec W o2 s.mu (by omega) red) fun o3 h3 => ?_
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (ev ▸ hx)
    have := hy.2.2 z hz
    show z / 2 < 2 ^ 16
    omega
  have l3 : o3.val.length = o2.val.length + 32 := by rw [← bytes_length, h3, List.length_append, Batch.fBytes_length, bytes_length]
  refine spec_mono (encodeK_spec s.keys o3 (by omega)) fun r hr => ?_
  rw [hr, h3, h2, h1, ev]
  simp only [List.append_assoc, Totals.bytes]; rfl

theorem answers : Answers := fun W p hp => ⟨sums_bytes W hp, sums_take W hp, fun s h => ⟨by
  simp only [Totals.bytes, List.length_append, pack_length, List.length_map, h.1.1, h.2.1, Batch.fBytes_length, Batch.kBytes_length, totalsSize]; omega,
  fun e => totals_some (lined_iff.2 ⟨h, e, rfl⟩)⟩, sums_put W hp⟩

end Refine.FrazilRobust.Proof.Values
