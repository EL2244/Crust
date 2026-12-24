import Refine.RimeWider.Witness.Dealt
import Refine.AllLive.Witness.Session
/-! # The steps of a session on the zero key -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine
open AllLive.Tie (pickedAt steerAt polys hat toVec_polys)
open Fips204 (ml65)

/-! ## Steer and Combine -/
/-- The opened sum of t cells of zero. -/
def middle (t : ℕ) : Vec 6 Fq := fun _ => ((t * q / 2 ^ 11 : ℕ) : Fq)
theorem cells_zero {t : ℕ} (ht : t ≤ 7) (hid : ℕ) :
    (Rime.cells 0 hid (middle t)).w1 0 = 0 ∧ (Rime.cells 0 hid (middle t)).o 0 = fun _ => 256 * (t : ℤ) := by
  have a (p) : Rime.phase (middle t) p = (32 * t : ℕ) := by
    simp only [Rime.phase, middle]; interval_cases t <;> decide +kernel
  have v (κ p) : ((Rime.phases 0 (middle t)).a κ p + (Rime.phases 0 (middle t)).b κ p + 2048).val = 32 * t + 2048 := by
    simp only [Rime.Phases.a, Rime.Phases.b, Rime.phases, Rime.Witness.phase_zero, Fin.getElem_fin, Vector.getElem_ofFn,
      Pi.zero_apply, Rime.Witness.turn_zero, a]
    interval_cases t <;> decide +kernel
  have f (n o p) : Rime.flip n o 0 p = 0 := by simp [Rime.flip]
  unfold Rime.cells
  constructor <;> funext p <;> simp only [f, Fin.getElem_fin, Vector.getElem_ofFn, v] <;> interval_cases t <;> simp
theorem choose_zero {r : AllLive.Row} (hh : r.hid ≤ 30000) {X : Rime.Cells} {n : ℕ} (hn : n ≤ 7)
    (e : X.o 0 = fun _ => 256 * (n : ℤ)) {c} (a : AllLive.Filter c) :
    r.choose (modq fun _ => 2 ^ 13 + 0) X (fun _ => c) = some 0 := by
  have t : (fun p : Fin (6 * 256) => (Common.low (modq fun _ => 2 ^ 13 + 0) p * 2 ^ 19 + q / 2) / q) = 0 := by
    funext p; simp only [Common.low_form, modq, Pi.zero_apply]; decide +kernel
  have k : (r.hid * 24 / 10 * 2 ^ 19 / q : ℕ) ≤ 5000 := by unfold q; omega
  unfold AllLive.Row.choose
  rw [List.filter_eq_self.2 fun _ _ => decide_eq_true a, t, List.finRange_succ]
  simp only [Rime.Live.Sign.scale_zero]
  generalize (r.hid * 24 / 10 * 2 ^ 19 / q : ℕ) = r2 at k
  refine Rime.Witness.least_first _ _ _ fun m _ => ?_
  simp only [e]
  refine le_trans (le_of_eq (Finset.sum_eq_zero fun p _ => ?_)) (Finset.sum_nonneg fun p _ => ?_)
  · have (d : ℤ) (hd : 14592 ≤ d) : max ((r2 : ℤ) - d) 0 = 0 := max_eq_right (by omega)
    interval_cases n <;> norm_num [this]
  · split
    · positivity
    · exact Rime.Witness.score_pos (Int.natCast_nonneg _) (abs_nonneg _)
variable {ρ : Row}
def mu₀ : Bytes := take 64 fine
def pick₀ (ρ : Row) : Picked := pickedAt (fun _ => fine) (Rime.cells 0 ρ.hid (middle ρ.T)) mu₀ 0
theorem combine₀ (h : Calm ρ) : ((group₀ ρ).combine (toy ρ) (pick₀ ρ) (Rime.shiftOf (pick₀ ρ).C.shift)).isSome := by
  have w : (pick₀ ρ).C.w1 (pick₀ ρ).j = 0 := (cells_zero h.sizes.2.1 _).1
  have c : (pick₀ ρ).c = Rime.Live.fineBall := by rw [← Rime.Live.fine_ball]; unfold pick₀ pickedAt fine; rfl
  have p : AllLive.Tie.pkBytes AllLive.Tie.Witness.record₀ = zeros 1952 := by
    refine (PK.encode_form ⟨AllLive.Tie.Witness.record₀.rho, 0, AllLive.Tie.Witness.record₀.t1⟩).trans ?_
    show List.ofFn (0 : Fin 32 → Fin 256) ++ bitPack 10 (fun _ : Fin (6 * 256) => 0) = _
    rw [bitPack_zero, show (0 : Fin 32 → Fin 256) = fun _ => 0 from rfl, List.ofFn_const, ← List.replicate_add]
  rw [Group.combine, if_pos (by rw [c]; exact Rime.Live.fine_weight), w, pk₀ h.listed, ← p]
  unfold Refine.Mldsa.assembleOn
  generalize (pick₀ ρ).C.shift = κ
  generalize Vector.ofFn (pick₀ ρ).c = c
  generalize (pick₀ ρ).ct = ct
  have v : Fips204.toVec (Fips204.approximation ml65 (hat ((group₀ ρ).A (toy ρ))) (Fips204.centre (polys (Rime.shiftOf κ))) c
      (Fips204.pkDecode ml65 (AllLive.Tie.pkBytes AllLive.Tie.Witness.record₀)).2) = 0 := by
    refine (Fips204.toVec_sub _ _).trans ?_
    rw [← Fips204.app_toMat, ← Fips204.scale_toPK (hat (AllLive.Tie.Witness.O₀.mat AllLive.Tie.Witness.record₀.rho)),
      AllLive.Tie.toPK_pkBytes, AllLive.Tie.toMat_hat, show (group₀ ρ).A (toy ρ) = 0 from rfl]
    funext i
    simp [AllLive.Tie.pkOf, AllLive.Tie.Witness.record₀, AllLive.Witness.head₀, Mat.app, scale, ringMul]
  generalize Fips204.approximation ml65 _ _ _ _ = x at v
  have h : Fips204.toVec (Fips204.hintFor ml65 (polys fun i => (((0 : Vec 6 (ZMod 16)) i).val : ℤ)) x) = fun _ => false := by
    funext i
    have e : x[i.divNat.val][i.modNat.val] = 0 := congrFun v i
    have p := congrFun (toVec_polys fun i => (((0 : Vec 6 (ZMod 16)) i).val : ℤ)) i
    simp only [Fips204.toVec, Fin.getElem_fin] at p
    simp only [Fips204.toVec, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith, e, p]
    exact (by decide +kernel : decide (Fips204.highBits ml65 0 ≠ ((0 : ZMod 16).val : ℤ)) = false)
  dsimp only
  generalize Fips204.hintFor ml65 _ x = y at h
  refine Option.isSome_iff_exists.2 ⟨_, if_pos ⟨AllLive.Tie.Witness.vec_ext ?_, ?_, ?_⟩⟩
  · funext i
    have e : x[i.divNat.val][i.modNat.val] = 0 := congrFun v i
    have f : y[i.divNat.val][i.modNat.val] = false := congrFun h i
    rw [toVec_polys]
    simp only [Fips204.toVec, Fin.getElem_fin, Vector.getElem_zipWith, e, f, Pi.zero_apply]
    decide +kernel
  · rw [Fips204.norm_eq_size, Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys]; exact AllLive.Witness.shift_small κ
  · rw [← Fips204.weight_toVec, h]; simp [weight]
theorem pad₀ (g : Group) (j sd k p) : g.pad (toy ρ) j sd k p = 0 := by
  rw [Group.pad, flow_mute (by decide)]; simp [AllLive.Tie.Stream.unpack]
theorem steer₀ (h : Calm ρ) {S : Parties} (hS : S.card = ρ.T) (m seeds k) :
    (group₀ ρ).steer (toy ρ) mu₀ ((group₀ ρ).opened (toy ρ) S (zeros m) seeds k) = some (pick₀ ρ) := by
  have w : (group₀ ρ).opened (toy ρ) S (zeros m) seeds k = middle ρ.T := funext fun p => by
    simp only [Group.opened, pad₀, unpackAt_zeros, hS, show (group₀ ρ).ρ.bits = 10 from h.sizes.2.2.1, middle]
    rw [show ((2 * ((((0 : ℕ) : ℤ) - ∑ _j ∈ S, ((0 : ℕ) : ℤ)) % 2 ^ 10) + ρ.T) * q / 2 ^ (10 + 1) : ℤ) = (ρ.T * q / 2 ^ 11 : ℕ) by simp,
      Int.cast_natCast]
  have c (C) : (fun j => (pickedAt (toy ρ).fips C mu₀ j).c) = fun _ => sampleInBall fine := rfl
  have := (tame h.listed).session
  rw [Group.steer, w, t0₀ h.listed, steerAt, c, show (group₀ ρ).A (toy ρ) = 0 from rfl]
  simp only [Pi.zero_apply]
  rw [choose_zero (by show ρ.hid ≤ _; omega) h.sizes.2.1 (cells_zero h.sizes.2.1 _).2 AllLive.Witness.fine_filter]
  rfl
theorem mu_empty (g : Group) : g.mu (toy ρ) [] [] = .ok mu₀ := by rw [Group.mu, need_ok (by decide)]; rfl
theorem idx_lt {S : Parties} {j : ℕ} (h : j ∈ S) : (members S).idxOf j < S.card :=
  members_length S ▸ List.idxOf_lt_length_of_mem (mem_members.2 h)
theorem digestOf_zeros {S : Parties} {j : ℕ} (h : j ∈ S) : Group.digestOf S (zeros (64 * S.card)) j = zeros 64 :=
  part_zeros (by have := idx_lt h; omega)
theorem opens₀ (g : Group) {S : Parties} (seeds) : blame (members S) (g.Opens (toy ρ) S (zeros (64 * S.card)) seeds) = .ok () :=
  blame_ok fun _ hj => (H_mute ..).trans (digestOf_zeros (mem_members.1 hj)).symm

/-! ## A party -/
def owner₀ (ρ : Row) (i : ℕ) : Owner := ⟨zeros 64, i, ρ⟩
def committed₀ (ρ : Row) (i : ℕ) : Committed := ⟨owner₀ ρ i, zeros 64, 0, zeros 48, zeros 64⟩
def revealed₀ (ρ : Row) (S : Parties) (i : ℕ) : Revealed :=
  ⟨committed₀ ρ i, S, mu₀, zeros 64, zeros (64 * ρ.T), zeros (group₀ ρ).sumLen⟩
def flagged₀ (ρ : Row) (S : Parties) (i : ℕ) : Flagged := ⟨owner₀ ρ i, zeros 64, S, 0, 0, fun _ => some (pick₀ ρ), fun _ => true⟩
/-- The Reveal request and the Respond request. -/
def ask₀ (ρ : Row) (S : Parties) : Bytes := le 8 (bitset S) ++ zeros (64 * ρ.T) ++ zeros (group₀ ρ).sumLen
def ask₂ : Bytes := le 2 0 ++ le 2 1
theorem owns₀ (i : ℕ) : (signer₀ ρ i).Owns (toy ρ) (owner₀ ρ i) := ⟨(gid₀ _).symm, rfl⟩
variable (h : Calm ρ) {S : Parties} (hS : ρ.Quorum S) {i : ℕ}
include h
theorem commit₀ (fresh : Bytes) :
    (signer₀ ρ i).commit (toy ρ) fresh = .ok (committed₀ ρ i, zeros (64 + (group₀ ρ).sumLen)) := by
  unfold Signer.commit
  dsimp only
  rw [every_zero fun k => by rw [flow_nonce]; exact sample_quiet h.draws.2.2]
  show Except.ok _ = _
  rw [H_mute "token", H_mute "seed", H_mute "commit", gid₀, packed_zero _ _ fun p => by
    rw [pad₀, Pi.zero_apply, Common.image_zero, entry_zero]; simp [Group.cell], ← List.replicate_add]
  exact congrArg (fun n => Except.ok (committed₀ ρ i, zeros (64 + n))) (by unfold Group.sumLen; dsimp only [signer₀]; ring)
include hS
theorem set_back : setOf (num (ask₀ ρ S) 0 8) = S := by
  have s : S ⊆ Finset.Icc 1 64 := hS.2.trans (Finset.Icc_subset_Icc_right (tame h.listed).sizes.2.2.1)
  rw [num, part, List.drop_zero, ask₀, List.append_assoc, List.take_left' (le_length ..), number_le,
    Nat.mod_eq_of_lt (show _ < 256 ^ 8 from bitset_lt s), setOf_bitset s]
theorem reveal₀ (hi : i ∈ S) :
    (signer₀ ρ i).reveal (toy ρ) (committed₀ ρ i) (ask₀ ρ S) [] [] = .ok (revealed₀ ρ S i, zeros 48) := by
  have l : (ask₀ ρ S).length = 8 + 64 * ρ.T + (group₀ ρ).sumLen := by simp [ask₀, Nat.add_assoc]
  have a : part (ask₀ ρ S) 8 (64 * ρ.T) = zeros (64 * ρ.T) := by
    rw [part, ask₀, List.append_assoc, List.drop_left' (le_length ..), List.take_left' List.length_replicate]
  have b : (ask₀ ρ S).drop (8 + 64 * ρ.T) = zeros (group₀ ρ).sumLen := List.drop_left' (by simp)
  have s := set_back h hS
  have d : Group.digestOf S (zeros (64 * ρ.T)) i = zeros 64 := hS.1 ▸ digestOf_zeros hi
  refine need_then (owns₀ i) (need_then (by omega) (need_then (s.symm ▸ ⟨hS, hi⟩) (need_then l (need_then ?_
    (ok_then (mu_empty _) ?_)))))
  · show Group.digestOf _ (part _ 8 (64 * ρ.T)) i = _
    rw [s, a, d]; rfl
  · show Except.ok (Revealed.mk _ _ _ _ (part _ 8 (64 * ρ.T)) (List.drop (8 + 64 * ρ.T) _), _) = _
    rw [s, a, b, H_mute "session"]; rfl
theorem flag₀ : (signer₀ ρ i).flag (toy ρ) (revealed₀ ρ S i) (zeros (48 * ρ.T)) = .ok (flagged₀ ρ S i, bitBytes ρ.K fun _ => true) := by
  have p (k) := steer₀ h hS.1 (group₀ ρ).sumLen (zeros (48 * ρ.T)) k
  have o : ∀ j ∈ members S, (group₀ ρ).Opens (toy ρ) S (zeros (64 * S.card)) (zeros (48 * ρ.T)) j :=
    fun _ hj => (H_mute ..).trans (digestOf_zeros (mem_members.1 hj)).symm
  have r : Signer.rest (toy ρ) (signer₀ ρ i) S = 0 := rest₀ ..
  have s : Signer.share (toy ρ) (signer₀ ρ i) S = 0 := share₀ ..
  rw [hS.1] at o
  refine need_then (owns₀ i) (need_then List.length_replicate (need_then o (must_then
    (every_zero fun n => by rw [flow_pad]; exact sample_quiet AllLive.Witness.pad_zero) ?_)))
  have e {lb x pick bit} (h1 : lb = zeros 64) (h2 : x = 0) (h3 : pick = fun _ => some (pick₀ ρ)) (h4 : bit = fun _ => true) :
      (Except.ok (⟨owner₀ ρ i, lb, S, 0, x, pick, bit⟩, bitBytes ρ.K bit) : Except Why (Flagged × Bytes)) =
        .ok (flagged₀ ρ S i, bitBytes ρ.K fun _ => true) := by rw [h1, h2, h3, h4]; rfl
  refine e (H_mute ..) ?_ (funext p) (funext fun k => decide_eq_true ⟨_, p k, ?_⟩)
  · show _ • modq (Signer.share (toy ρ) (signer₀ ρ i) S).1 = 0
    rw [s, Prod.fst_zero, Common.modq_zero, smul_zero]
  · show Accepts ρ 0 _ (Signer.rest (toy ρ) (signer₀ ρ i) S) (0 + 2 ^ 14 * 0 + 2 ^ 28 * 0 + 2 ^ 42 * 0) (part ((toy ρ).H "coin" _ _) _ _)
    rw [r, H_mute "coin", part, List.drop_replicate, List.take_replicate]
    exact h.accept _ _
omit hS in
theorem respond₀ : (signer₀ ρ i).respond (toy ρ) (flagged₀ ρ S i) ask₂ = .ok (zeros (3680 * 2)) := by
  have k := h.sizes.2.2.2
  have w : wanted ρ.K ask₂ = some [0, 1] := by
    have e : (List.range (ask₂.length / 2)).map (fun m => num ask₂ (2 * m) 2) = [0, 1] := by decide +kernel
    rw [wanted, e, if_pos ⟨.inr rfl, by decide, by simp; omega⟩]
  have z (k c) : (signer₀ ρ i).response (toy ρ) (flagged₀ ρ S i) k c = 0 := by
    simp only [Signer.response, H_mute "mask", tens_zeros, smul_zero, Finset.sum_const_zero, flagged₀, Pi.zero_apply, Prod.fst_zero,
      Common.modq_zero, Common.scale_zero, add_zero]
  refine need_then (owns₀ i) (must_then w (need_then (fun _ _ => rfl) ?_))
  simp only [z, packed_zero 23 5 (entry_zero 5)]
  show Except.ok (List.flatMap (fun _ => zeros 3680) [0, 1]) = _
  rw [flatMap_const]; rfl
end Refine.RimeWider.Witness
