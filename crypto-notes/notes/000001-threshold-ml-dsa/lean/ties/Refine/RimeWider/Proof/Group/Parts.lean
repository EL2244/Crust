import Refine.RimeWider.Proof.Group.Record
import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Sets
/-! # The parts of a record -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (fill_list copies_spec unpackAt_add unpackAt_part unpackAt_lt flat_apply hat_toMat replicate_get)

namespace Ports
theorem low_part_spec (b : Slice U8) (hb : 2496 ≤ b.val.length) : group.low_part b ⦃ v => v.val.length = 6 ∧
    flat 6 v.val = fun p => (4096 : ℤ) - unpackAt (bytes b.val) 0 13 p.val ⦄ := by
  unfold group.low_part group.low_part_loop
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  have lo : o.val.length = 6 := by rw [ho, List.length_replicate, K_val]; rfl
  rw [K_val]
  refine spec_mono (fill_list (·.val) _ (fun l (a : SignedPoly) => ∀ j < 256,
    (a.val[j]!).val = (4096 : ℤ) - unpackAt (bytes b.val) 0 13 (256 * l + j)) _ _ o (by simp) (by simp [lo]) ?_ ?_) ?_
  · intro l it it' s _ hl e hs _ _
    have hl' : l.val < 6 := by simpa using hl
    unfold group.low_part_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨lw, h3, h4⟩
    step as ⟨a, ha⟩
    step as ⟨u', back, hu, hback⟩
    refine ⟨_, a, fun j hj => ?_, by rw [hback]; simp, rfl⟩
    have k2 := Fips204.bitUnpack_get (Fips204.part (bytes b.val) i.val (32 * 13)) (2 ^ 13 - 1 - 4096) 4096 ⟨j, hj⟩
    rw [show 2 ^ 13 - 1 - 4096 + 4096 = 2 ^ 13 - 1 from rfl, Refine.Mldsa.bitlen_mask] at k2
    replace k2 := k2.trans (congrArg (fun n : ℕ => ((4096 : ℕ) : ℤ) - n) (unpackAt_part (bytes b.val) i.val 13 j hj))
    have lt := unpackAt_lt (bytes b.val) i.val 13 j
    rw [show 256 * l.val = 8 * (32 * l.val) by ring, unpackAt_add, show 0 + 13 * (32 * l.val) = i.val by omega,
      ← Refine.Mldsa.si_getElem a j hj, ha, Refine.Mldsa.centre1, Vector.getElem_map, h4, Fips204.toRq, Vector.getElem_map]
    refine (congrArg (fun z : ℤ => modpm ((z : Fq).val : ℤ) q) k2).trans ?_
    exact Fips204.modpm_cast _ (by omega)
  · intro it it' s e
    simp [group.low_part_loop.body, e]
  · rintro r ⟨hl, h, -⟩
    refine ⟨hl.trans lo, funext fun i => ?_⟩
    have := i.isLt
    rw [flat_apply, AllLive.Tie.int, h _ (by simp) (by simp; omega) _ (by omega), Nat.div_add_mod]
/-- The vector 2^13 + t0 has the low part t0. -/
theorem low_t0 (g : Group) : low (modq fun p => 2 ^ 13 + g.t0 p) = g.t0 := by
  funext p
  have lt := unpackAt_lt g.bytes 2021 13 p.val
  have e : (((2 ^ 13 + g.t0 p : ℤ) : Fq).val : ℤ) = 2 ^ 13 + g.t0 p := by
    rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt (by simp only [Group.t0]; omega) (by simp only [Group.t0, q]; omega)
  simp only [low_form, modq, e, modpm]
  simp only [Group.t0]
  split_ifs <;> omega
theorem fraction_spec (grid : U32) (b : Slice U8) (hg : grid.val = 10 ∨ grid.val = 0) (hb : 352 * grid.val ≤ b.val.length) :
    group.fraction grid b ⦃ v => v.val.length = 5 ∧ AllRed v.val 5 ∧
      fqs 5 v.val = (2 ^ grid.val : Fq)⁻¹ • unpackQ 5 (bytes b.val) 0 grid.val ⦄ := by
  unfold group.fraction
  rw [L_val]
  split
  · rename_i c
    have g0 : grid.val = 0 := by scalar_tac
    refine spec_mono (copies_spec _ (fun _ => rfl) _ _) fun o ho => ?_
    have z (p : ℕ) (hp : p < 256 * 5) : word o.val p = 0 := by
      rw [word, ho, replicate_get _ _ _ (by simp; omega), Array.repeat_val, replicate_get _ _ _ (by simp; omega)]; rfl
    have lo : o.val.length = 5 := by rw [ho]; simp
    refine ⟨lo, AllLive.Tie.allRed_of lo.ge fun p hp => by rw [z p hp]; decide, funext fun p => ?_⟩
    have := unpackAt_lt (bytes b.val) 0 0 p.val
    simp only [fqs, z p.val p.isLt, g0, Pi.smul_apply, unpackQ, show unpackAt (bytes b.val) 0 0 p.val = 0 by omega]
    simp
  · rename_i c
    have g10 : grid.val = 10 := by rcases hg with g | g; exact g; exact absurd (by scalar_tac) c
    have G : params.GRID = 10#u32 := by unfold params.GRID; rfl
    rw [G]
    refine spec_bind (take_spec b _ _ (by simp) (by simp) (by simp; omega)) fun o ⟨lo, uo, vo⟩ => ?_
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi, _⟩
    have ei : i.val = 1024 := by rw [hi]; simp [U32.size, U32.numBits]
    have Q := Refine.Mldsa.Q_val
    step as ⟨i1, hi1⟩
    refine spec_bind (power_spec i i1 (by rw [ei]; decide)) fun w ⟨wq, ew⟩ => ?_
    have lo : o.slice.val.length = 5 := lo
    have ro : AllRed o.slice.val o.slice.val.length := by
      rw [lo]; exact ⟨lo.ge, fun l hl j hj => (uo.2 l hl j hj).trans (by decide)⟩
    refine spec_bind (scale_by_spec o.slice w ro wq) fun y ⟨ly, ry, vy⟩ => (spec_ok _).2 ⟨ly.trans lo, lo ▸ ry, funext fun p => ?_⟩
    have hp := p.isLt
    show (word y.val p.val : Fq) = _
    rw [vy _ (by omega), ew, hi1, Q, ei, show 8380417 - 2 = q - 2 from rfl, pow_inv, g10, Pi.smul_apply, unpackQ, smul_eq_mul]
    exact congrArg₂ (· * ·) (congrArg (·⁻¹) (by norm_num)) (congrArg _ (vo _ hp))
theorem trials_spec [rime_wider.Ext] {x : params.Row} {ρ : Row} (h : IsRow x ρ) : group.trials x ⦃ t =>
    ∀ z nom tilt off nb, ρ.test = .own z nom tilt off nb → Rime.Tie.TrialsAre t (64 * ρ.D ^ 2 * ρ.V) ⦄ := by
  have ht := h.test
  have ⟨l1, l2, _⟩ := (tame h.listed).L
  have ⟨v1, v2, _⟩ := (tame h.listed).session
  unfold group.trials
  split
  · rename_i e
    refine (spec_ok _).2 fun z nom tilt off nb k => ?_
    rw [e, k] at ht; exact ht.elim
  · rename_i e
    have small : 2 ^ 30 ≤ 64 * ρ.D ^ 2 * ρ.V ∧ 64 * ρ.D ^ 2 * ρ.V < 2 ^ 60 ∧ ρ.D ≤ 60 := by
      obtain ⟨ρ, hm, z₀, rfl⟩ := rows_cases h.listed
      rw [e] at ht
      simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> first | exact ht.elim | decide
    refine spec_bind (scale_spec h) fun i hi => ?_
    simp only [lift, bind_tc_ok]
    have ed : (IScalar.hcast .U64 i).val = ρ.D := by
      rw [IScalar.hcast_val_eq, hi, Int.emod_eq_of_lt (by omega) (by simp; omega), Int.toNat_natCast]
    generalize IScalar.hcast .U64 i = d at ed
    have ev := h.session.1
    have big : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    refine spec_bind (U64.mul_spec (by simp; omega)) fun i1 h1 => ?_
    have h1 : i1.val = 64 * ρ.D := by rw [h1, ed]; rfl
    have b2 : 64 * ρ.D * ρ.D ≤ 64 * 60 * 60 := Nat.mul_le_mul (by omega) small.2.2
    refine spec_bind (U64.mul_spec (by rw [h1, ed]; omega)) fun i2 h2 => ?_
    have e3 : i2.val * x.variance.val = 64 * ρ.D ^ 2 * ρ.V := by rw [h2, h1, ed, ev]; ring
    refine spec_bind (U64.mul_spec (by rw [e3]; omega)) fun i3 h3 => ?_
    refine spec_mono (Rime.Tie.trials_spec i3 (by omega) (by omega)) fun t k _ _ _ _ _ _ => ?_
    rwa [h3, e3] at k
  · rename_i e
    rw [e] at ht; split at ht <;> simp_all
theorem expand_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (pk : Slice U8) (hl : pk.val.length = 1952) :
    group.expand pk ⦃ o => (o.isSome ↔ φ.whole ((bytes pk.val).take 32)) ∧ ∀ k ∈ o, k.set = .MlDsa65 ∧
      IsPublicOn k (bytes pk.val) (hat (φ.mat ((bytes pk.val).take 32))) (take 64 (φ.fips (bytes pk.val))) ∧
      IsMat k.a (φ.mat ((bytes pk.val).take 32)) ⦄ := by
  unfold group.expand
  refine spec_bind (cut_spec _ _ _ (by simp [hl])) fun w hw => ?_
  have rho : bytes w.val = (bytes pk.val).take 32 := by rw [hw, ← bytes_take]; rfl
  refine spec_bind (hX.matrix w) ?_
  rintro ⟨a, good⟩ ⟨ha, hg⟩
  rw [rho] at ha hg
  show (if good = true then _ else _) ⦃ _ ⦄
  split
  · rename_i c
    simp only [lift, bind_tc_ok]
    refine spec_bind (hX.h _ _) fun tr etr => ?_
    rw [show (Std.Array.empty U8).to_slice.val = [] from List.eq_nil_of_length_eq_zero (by simp), bytes_nil, List.append_nil] at etr
    obtain ⟨A, hA, eA⟩ := ha
    refine spec_mono (Refine.Mldsa.with_matrix_spec _ _ _ _) fun o ⟨s1, s2⟩ => ⟨?_, fun k hk => ?_⟩
    · exact ⟨fun _ => hg ▸ c, fun _ => s1.2 ⟨by rw [hl]; rfl, hA.1, hA.2.1⟩⟩
    · obtain ⟨k1, k2, k3⟩ := s2 k hk
      have k4 := k3 A hA
      rw [etr, ← hat_toMat A, eA] at k4
      exact ⟨k1, k4, A, k2 ▸ hA, eA⟩
  · rename_i c
    exact (spec_ok _).2 ⟨⟨fun k => absurd k (by simp), fun k => absurd (hg ▸ k) c⟩, fun _ k => absurd k (by simp)⟩
end Ports
end Refine.RimeWider
