import Refine.MoulinCore.Proof.All.Further
import Refine.MoulinCore.Proof.All.Shamir
import Refine.MoulinCore.Proof.All.Stops
import Refine.MoulinCore.Proof.Encode.As
import Refine.MoulinCore.Proof.Field.RootsCode
import Refine.MoulinCore.Proof.Field.WeighSpec
import Refine.MoulinCore.Proof.Field.Wide
import Refine.MoulinCore.Proof.Fips.Expand
import Refine.MoulinCore.Proof.Fips.Sign
import Refine.MoulinCore.Proof.Hadamard.Base
import Refine.MoulinCore.Proof.Pack.Forms
import Refine.MoulinCore.Proof.Params.Law
import Refine.MoulinCore.Proof.Params.Sets
import Refine.MoulinCore.Proof.Pick.Join
import Refine.MoulinCore.Proof.Pick.Table
import Refine.MoulinCore.Proof.Sponge.Base
import Refine.MoulinCore.Proof.Sponge.Read
import Refine.MoulinCore.Proof.Statistic.Cells
import Refine.MoulinCore.Proof.Statistic.On
/-! # The claims hold -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin

theorem eq_of {α : Type} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h
  exact e

theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x <;> simp_all
theorem fields : Fields := by
  letI := Keccak.standard
  exact ⟨⟨fpLaws, f4ElemLaws, rfl, rfl, rfl, rfl, rfl⟩, ⟨fqLaws, f8ElemLaws, rfl, rfl, rfl, rfl, rfl⟩,
    fun L _ _ _ _ _ A r a b h8 hr h => weigh_spec L A (Nat.pos_of_ne_zero fun e => by
      subst e; exact zero_ne_one (A.coords.injective (Subsingleton.elim ..))) h8 r a b hr
      (fun x m => h x (List.mem_append_left _ m)) fun x m => h x (List.mem_append_right _ m),
    fun a b x ha hb hx => ⟨f4_of_spec x hx, f4_scale_spec a x ha hx, spec_bind (f4_matrix_spec a ha) fun m hm =>
      spec_mono (f4_under_spec b m hb fun c s => (hm c s).1) fun r h => ⟨h.1, Small.vals4.injective (funext fun c => by
        rw [h.2 c, Extension.vals_mul]; exact Finset.sum_congr rfl fun s _ => by rw [(hm c s).2]; rfl)⟩⟩,
    fp_reduce_sum_spec, fp_times_spec, fp_centred_spec, fun x => ⟨fp_from_i64_spec x, fq_from_i64_spec x⟩,
    ⟨fun a => eq_of (fp_value_spec a), fun a => eq_of (fq_value_spec a)⟩, ⟨fp_pow_spec, fq_pow_spec⟩,
    fun v h => spec_mono (inverse_roots_spec v h) fun _ e => ⟨e.2, e.1.trans (List.map_congr_left fun x _ => by
      unfold invRootOf; split <;> rfl)⟩⟩
theorem maps : Maps := by
  letI := Keccak.standard
  exact ⟨residue_spec, spread_spec, phase_spec, fun a f h => ⟨Circ.forward_spec a f h, Circ.inverse_spec a f h⟩,
    fun x n f h => ⟨Circ.forward_each_spec x n f h, Circ.inverse_each_spec x n f h, Circ.on_blocks_spec x n f h⟩⟩
theorem encodings : Encodings := by
  letI := Keccak.standard
  exact ⟨encode_spec', encode_owned_spec', spans_most_spec, spans_spec, spans_as_spec, fun a b _ => Code.of_spec a b, digest_spec⟩
theorem bits_le {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {b : U32} (h : I.BITS = ok b) : b.val ≤ 64 := by
  obtain ⟨M, -, e⟩ := spec_imp_exists L.modulus
  have a := L.bits
  rw [h, spec_ok] at a
  have : 2 ^ (b.val - 1) < 2 ^ 64 := a.1.trans (e ▸ M.bv.isLt)
  have := (Nat.pow_lt_pow_iff_right (by decide)).1 this
  omega
theorem packing : Packing := by
  letI := Keccak.standard
  refine ⟨fun L b e x g f => Bits.write_values_spec L e (bits_le L e) x g f, fun L => Bits.vector_write_values_spec L,
    fun L b e p y f => ⟨Bits.read_values_spec L e (bits_le L e) p y f, fun out room => Bits.read_into_spec L e (bits_le L e) p y out f room⟩,
    fun n => ⟨?_, ?_, rfl, fun I b m e e' => by simp only [pack.Vector.of, e, e', bind_tc_ok]⟩, Bits.wire_len_spec, fun l b h h' => Bits.fits_spec l b h h'⟩
  · obtain ⟨M, e, h⟩ := spec_imp_exists fpLaws.modulus
    obtain rfl : M = 16476570255361#u64 := UScalar.eq_of_val_eq h
    unfold pack.Vector.values field.Fp.Insts.Moulin_coreFieldScalar.BITS
    exact (congrArg (· >>= _) e).trans (bind_tc_ok ..)
  · obtain ⟨M, e, h⟩ := spec_imp_exists fqLaws.modulus
    obtain rfl : M = 8380417#u64 := UScalar.eq_of_val_eq h
    unfold pack.Vector.values_q field.Fq.Insts.Moulin_coreFieldScalar.BITS
    exact (congrArg (· >>= _) e).trans (bind_tc_ok ..)
theorem reads (X : moulin_core.Ext) : Reads X :=
  ⟨fun _ p => g_spec p, fun k _ p => g_under_spec k p, fun k _ p => prf_spec k p, fun k _ p => prf_owned_spec k p, seeded_spec,
    fun p => ⟨shake256_spec p, shake128_spec p⟩, four_new_spec, four_of_spec,
    fun _ _ f h => ⟨fun out => Keccak.fill_flows ⟨f, h⟩ out, fun N => Keccak.bytes_flows N ⟨f, h⟩⟩, fun _ _ => Unread.is,
    fun _ _ out h => fill_spec h out, fun N _ _ h => bytes_spec N h, fun _ y => eq_of (hash_long_spec y)⟩
theorem draws (X : moulin_core.Ext) : Draws X := by
  refine ⟨fun N s t m bits h hN h1 h2 => ?_, fun L _ _ w h => value_spec L h rfl rfl w,
    fun L streams count into starts adds t w => draws_into_xof L w streams count into starts adds t⟩
  unfold hash.Stream.draw
  split
  · next e =>
    have e' : ∃ i, t.word bits.val N.val i < m.val := e.imp fun _ h => h.2
    have same : Nat.find e = Nat.find e' := le_antisymm
      (Nat.find_le ⟨(Nat.find_min' e' (Nat.find_spec e).2).trans_lt (Nat.find_spec e).1, Nat.find_spec e'⟩) (Nat.find_min' e' (Nat.find_spec e).2)
    refine spec_bind (draw_within_spec N h m bits 1026#usize hN h1 h2 e' (same ▸ (Nat.find_spec e).1)) ?_
    rintro ⟨i, s1, r⟩ ⟨a, b, -⟩
    exact (spec_ok _).2 (same ▸ ⟨a, b⟩)
  · next e =>
    refine spec_bind (draw_within_none N h m bits 1026#usize hN h1 h2 fun i hi c => e ⟨i, hi, c⟩) ?_
    rintro ⟨i, s1, r⟩ ⟨a, b⟩
    exact (spec_ok _).2 ⟨a, b⟩
theorem gaussians (X : moulin_core.Ext) : Gaussians X := by
  refine ⟨fun streams law count t h a b _ => Draw.sample_spec streams law count (fun j hj => by rw [h j hj]; exact ⟨rfl, rfl⟩) a b,
    fun whole f h1 h2 d hd e => ?_, Draw.wide_law_spec⟩
  have n := Draw.narrowed_thin whole f rfl ⟨h1, h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact spec_mono (n.1 e) fun law a => ⟨a, Draw.thin_fits (d := Draw.chainOf law) ⟨h1, h2⟩ (by simp [a])⟩
  · exact spec_mono (n.2 e) fun law a => ⟨a, Draw.thin_fits (d := Draw.chainOf law) ⟨h1, h2⟩ (by simp [a])⟩
open Refine.Moulin.Fips in
theorem products : Products := by
  letI := Keccak.standard
  exact ⟨fun _ _ _ => ntt_spec, fun _ _ _ => inverse_ntt_spec, fun _ _ _ c j c' j' h => entry_spec h c j c' j',
    fun _ _ _ _ _ h v => ⟨apply_spec h v, times_spec h v⟩, fun _ _ => Fips.of_spec, fun _ _ _ _ _ h => challenge_times_spec h,
    fun _ _ _ _ _ h t => new_spec h t, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => sigOf_sigEncode⟩
open Refine.Moulin.Fips in
theorem steps (X : moulin_core.Ext) : Steps X :=
  ⟨fun rho _ => expand_spec rho, fun ct => ⟨ball_spec ct, Fips.sample_spec ct⟩, fun mu _ _ => ctilde_spec mu, fun _ _ _ _ => tr_spec,
    fun _ _ _ _ M h => mu_spec h M, fun _ _ _ _ M sig h => verifies_spec h M sig,
    fun _ _ _ _ mu c _ _ _ _ h hz hx h1 => signature_spec h mu c hz hx h1⟩
theorem map_eq {α β : Type} {x : Result α} {f : α → β} {b : β} (h : x ⦃ a => f a = b ⦄) : f <$> x = ok b := by
  obtain ⟨a, rfl, rfl⟩ := spec_imp_exists h
  exact map_pure f a
theorem sets : Sets := by
  letI := Keccak.standard
  obtain ⟨a, e, -⟩ := spec_imp_exists param_sets_spec
  obtain ⟨x, y, ex, ey, -, -, n⟩ := narrow_spec
  refine ⟨fips_small_spec, fips_large_spec, fun c b => spec_mono (class_scale_spec c b) fun _ e => by rw [e]; split_ifs <;> first | rfl | omega,
    fun c g => spec_mono (class_lift_spec c g) fun _ e => by rw [e]; split_ifs <;> first | rfl | omega, ?_, ?_,
    ⟨a, e, ?_, named_spec e, fun key n => by convert for_signers_spec e key n⟩, x, y, ex, ey, n⟩
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨map_eq ?_, map_eq ?_, map_eq ?_, map_eq ?_, map_eq ?_, map_eq ?_⟩
    all_goals
      first | unfold params.FIPS_SMALL | unfold params.FIPS_LARGE | unfold params.WIDE_SMALL | unfold params.WIDE_LARGE
            | unfold params.FIPS_SMALL_NARROW | unfold params.FIPS_LARGE_NARROW
      unfold gauss.Gaussian.plus
      step*
      simp [numbers, Rust.ints, Rust.nats, *, U64.size, U64.numBits]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      first | unfold params.FIPS_SMALL | unfold params.FIPS_LARGE | unfold params.WIDE_SMALL | unfold params.WIDE_LARGE
            | unfold params.FIPS_SMALL_NARROW | unfold params.FIPS_LARGE_NARROW
      unfold gauss.Gaussian.plus
      step*
      simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, *,
        show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], show (20#usize).val = 20 by simp, show (19#usize).val = 19 by simp]
      decide +kernel
  · unfold params.PARAM_SETS at e
    obtain ⟨p, e1, e⟩ := of_bind e
    obtain ⟨p1, e2, e⟩ := of_bind e
    obtain ⟨p2, e3, e⟩ := of_bind e
    obtain ⟨p3, e4, e⟩ := of_bind e
    rw [e1, e2, e3, e4, ← Result.ok.injEq.mp e]; rfl
theorem constants : Constants := by
  letI := Keccak.standard
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ := law_counts
  refine ⟨⟨by unfold dist.M Rust.IntsAre; decide +kernel, by unfold dist.V Rust.IntsAre; decide +kernel⟩, by unfold dist.THRESHOLDS; decide +kernel,
    ⟨by simp [Rust.nats, *], k, eq_of (spec_mono law_block_spec fun _ h => UScalar.eq_of_val_eq h),
      eq_of (spec_mono law_attempts_spec fun _ h => UScalar.eq_of_val_eq h), eq_of (spec_mono law_top_bits_spec fun _ h => UScalar.eq_of_val_eq h)⟩,
    ⟨by unfold dist.ALPHA; rfl, eq_of ?_⟩, by unfold params.WIDE_S1; rfl, by unfold params.WIDE_S2; rfl⟩
  unfold dist.NOISE_SCALE dist.ALPHA
  exact spec_mono (U64.mul_spec (by scalar_tac)) fun _ h => UScalar.eq_of_val_eq h
theorem statistic : Statistic := by
  letI := Keccak.standard
  exact ⟨fun _ _ _ _ h e => Gate.admitted_spec h e, fun g _ _ _ _ _ _ _ h s a b c d => Gate.factors_on_spec g h s a b c d,
    fun g _ _ h a b c => ⟨Gate.weights_spec g h a b c, Gate.to_scale_free_spec g h b⟩⟩
theorem picks (X : moulin_core.Ext) : Picks X :=
  ⟨fun _ _ _ => Steer.new_spec, fun _ _ _ _ mu x _ a b c => Steer.steer_spec a b c mu x, Steer.shift_spec⟩
theorem secrets : Secrets := by
  letI := Keccak.standard
  exact ⟨weigh_push, Code.secret_extend_spec⟩
theorem claim : Claim := ⟨Keccak.sponged, ⟨fields, maps⟩, ⟨encodings, packing⟩, sharing, fun X => ⟨reads X, draws X, gaussians X⟩,
  ⟨products, steps⟩, ⟨sets, constants, statistic, picks⟩, ⟨cubic, words, fun X => ⟨singles X, keys X⟩⟩, joined, secrets, refusals⟩
end Refine.MoulinCore
