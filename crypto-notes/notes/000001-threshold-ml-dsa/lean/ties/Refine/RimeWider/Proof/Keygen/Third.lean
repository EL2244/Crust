import Refine.RimeWider.Proof.Keygen.Split
import Refine.RimeWider.Proof.Keygen.Third.Unseal
import Refine.RimeWider.Proof.Keygen.Third.Agreed
/-! # Seeds, their digests and their comparison -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index vec_range slice_range)
open Early

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {w : Run} (v : Values)
include hX
/-- All seeds that other parties dealt to this one. -/
theorem Early.unseal_all (h : Ready φ x w 2 v.val) : keygen.KeyGen.take_seeds_loop0 ⟨1#u16, x.i⟩ x v ⦃ y =>
    ∃ s : alloc.vec.Vec U8, y = { x with seeds := s } ∧ s.val.length = 32 * (w.held φ).length ∧
      ∀ m ∈ w.held φ, part (bytes s.val) (32 * (w.held φ).idxOf m) 32 = (w.third φ).1.seeds m ⦄ := by
  have hc := h.core
  have hρ := hc.setup.row.listed
  have ⟨ei, hi⟩ := hc.party
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have vl := h.closed.length
  unfold keygen.KeyGen.take_seeds_loop0
  refine span_loop steps16 _ (fun k (y : keygen.KeyGen) => ∃ s : alloc.vec.Vec U8, y = { x with seeds := s } ∧
    s.val.length = 32 * (w.held φ).length ∧ ∀ m ∈ w.held φ,
      (w.d.ρ.Deals φ w.i m ∨ (members (w.d.ρ.holders φ)[m]!).head! < k) →
        part (bytes s.val) (32 * (w.held φ).idxOf m) 32 = (w.third φ).1.seeds m) _ _ _ _
    ⟨x.seeds, rfl, hc.seeds.1, fun m hm c => ?_⟩ ?_ ?_
  rotate_left
  · rintro j it it' _ j1 j2 e ⟨s, rfl, g1, g2⟩
    have j1 : 1 ≤ j.val := j1
    have hj : j.val ∈ w.d.ρ.parties := mem_parties.2 ⟨j1, by omega⟩
    have ⟨c1, c2⟩ := h.closed.get hj
    simp only [keygen.KeyGen.take_seeds_loop0.body, e, bind_tc_ok]
    refine less_one j j1 fun a ea => spec_bind (slice_index v a (by omega)) fun b eb => ?_
    rw [ea] at eb
    refine spec_bind (unseal_spec hX hc s g1 j (mem_others.2 ⟨hj, by omega⟩) _ (by rw [deref_val, eb, c2]; rfl)) ?_
    rintro _ ⟨s', rfl, r1, r2⟩
    refine (spec_ok _).2 (.inl ⟨_, rfl, s', rfl, by omega, fun m hm c => ?_⟩)
    obtain ⟨-, -, d3⟩ := dealer_of hc.setup.fills hρ hm
    rw [r2 m hm, deref_val, eb, c1]
    split_ifs with q
    · have q' := (d3 _).1 (mem_dealt.1 q).2.2
      simp only [Run.third]
      rw [← q', if_neg (by omega)]
    · refine g2 m hm (c.imp_right fun c => ?_)
      have : (members (w.d.ρ.holders φ)[m]!).head! ≠ j.val := fun k => q (mem_dealt.2 ⟨hm, by omega, (d3 _).2 k.symm⟩)
      omega
  · rintro it it' _ e ⟨s, rfl, g1, g2⟩
    simp only [keygen.KeyGen.take_seeds_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, s, rfl, g1, fun m hm => g2 m hm ?_⟩
    obtain ⟨-, d2, d3⟩ := dealer_of hc.setup.fills hρ hm
    rw [show max (1#u16).val x.i.val = w.i by rw [ei]; exact max_eq_right a1]
    exact d2.eq_or_lt.imp_left fun k => (d3 _).2 k.symm
  · obtain ⟨d1, -, d3⟩ := dealer_of hc.setup.fills hρ hm
    have d : w.d.ρ.Deals φ w.i m := c.resolve_right (not_lt.2 (mem_parties.1 d1).1)
    rw [hc.seeds.2 m hm (.inr d)]
    simp only [Run.third]
    rw [if_pos ((d3 _).1 d).symm]

theorem take_seeds_spec (h : Ready φ x w 2 v.val) : keygen.KeyGen.take_seeds x v ⦃ b x' => Made φ x w 3 x' b (w.third φ) ⦄ := by
  have hc := h.core
  have few : (w.held φ).length ≤ 735471 := held_few hc.setup.row.listed w.i
  have big := usize_big
  have hl : x.held.val.length = (w.held φ).length := by rw [← hc.held, nats_length]
  unfold keygen.KeyGen.take_seeds
  refine spec_bind (unseal_all hX v h) ?_
  rintro _ ⟨s, rfl, s1, s2⟩
  have hz : Core φ { x with seeds := s } (w.third φ).1 3 :=
    ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin, ⟨s1, fun m hm _ => s2 m hm⟩, fun c => by omega,
      fun _ => hc.pairs le_rfl, fun _ => (hc.first le_rfl).trans (view_same (u := w) (u' := (w.third φ).1) rfl rfl 1).symm,
      fun _ => hc.coins le_rfl, fun c => by omega, fun c => by omega, fun c => by omega⟩
  rw [SEED_DIGEST_val]
  refine spec_bind (Usize.mul_spec (by simp only [vec_len_val, hl]; scalar_tac)) fun room _ => ?_
  refine spec_bind (Pₘ := fun (z : keygen.Setup × alloc.vec.Vec U8 × alloc.vec.Vec U8) => z.1 = x.s ∧ z.2.1 = s ∧
    z.2.2.val.length < 2 ^ 31 ∧ bytes z.2.2.val = (w.third φ).2) ?_
    fun ⟨_, _, b⟩ ⟨r1, r2, r3, r4⟩ => by cases r1; cases r2; exact (spec_ok _).2 ⟨r4, r3, hz, rfl, rfl⟩
  unfold keygen.KeyGen.take_seeds_loop1
  refine index_loop _ (fun a (z : alloc.vec.Vec U8 × alloc.vec.Vec U8) => z.1 = s ∧ z.2.val.length = 64 * a ∧ bytes z.2.val =
    ((w.held φ).take a).flatMap fun m => φ.H "seed-digest" [w.d.did φ, w.view φ 1, le 8 m, (w.third φ).1.seeds m])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨z, b⟩ ha e ⟨rfl, g1, g2⟩
    have ha : a.val < (w.held φ).length := by simpa [hl] using ha
    have ea := nats_get hc.held ha
    have ix : (w.held φ).idxOf (w.held φ)[a.val] = a.val := (held_nodup w.i).idxOf_getElem _ ha
    have sd := s2 _ (List.getElem_mem ha)
    dsimp only at g1 g2 s1 sd
    simp only [keygen.KeyGen.take_seeds_loop1.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (vec_range z i i2 (by omega) (by omega)) fun seed es => spec_bind (vec_index _ a (by omega)) fun i3 e3 => ?_
    refine spec_bind (hX.seedDigest _ _ i3 seed) fun d ed => ?_
    rw [es, bytes_part, show i2.val - i.val = 32 by omega, e0, ← ix, sd, e3, ea, hc.setup.did, hc.first le_rfl] at ed
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec b _ (by simp; omega)) fun b' eb => (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩
    · dsimp only; rw [eb, List.length_append]; simp; omega
    · dsimp only; rw [eb, bytes_append, g2, flatMap_take_succ _ _ ha, to_slice_val, ed]; rfl
  · rintro it it' ⟨z, b⟩ e ⟨rfl, g1, g2⟩
    simp only [keygen.KeyGen.take_seeds_loop1.body, e, bind_tc_ok]
    rw [vec_len_val, hl] at g1 g2
    rw [List.take_length] at g2
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by dsimp only at g1 ⊢; omega, g2⟩

omit hX in
theorem compare_spec (h : Ready φ x w 3 v.val) : keygen.KeyGen.compare x v
    ⦃ (Gives (Made φ x w 4 x) · (do need (w.Agrees φ) .nobody; pure (w, w.draw φ "coin" 0))) ⦄ := by
  have hc := h.core
  have hl : x.held.val.length = (w.held φ).length := by rw [← hc.held, nats_length]
  unfold keygen.KeyGen.compare keygen.KeyGen.compare_loop
  refine spec_bind (all_loop _ (fun a => ∀ l ∈ (w.d.ρ.holders φ)[(w.held φ)[a]!]!,
    listed φ w l (w.held φ)[a]! = listed φ w w.i (w.held φ)[a]!) _ _ _ (by simp) ?_ ?_) fun same hs => ?_
  · rintro a it it' same - ha e
    have ha : a.val < (w.held φ).length := by simpa [hl] using ha
    simp only [keygen.KeyGen.compare_loop.body, e, bind_tc_ok]
    refine spec_bind (agreed_spec v h a ha) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb, getElem!_pos (w.held φ) a.val ha]
  · intro it it' same e
    simp only [keygen.KeyGen.compare_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have agrees : same = true ↔ w.Agrees φ := by
    rw [hs, vec_len_val, hl]
    refine ⟨fun k m hm => ?_, fun k => ⟨rfl, fun a _ ha => k _ (by rw [getElem!_pos _ a ha]; exact List.getElem_mem ha)⟩⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hm
    have := k.2 a (by simp) ha
    rwa [getElem!_pos (w.held φ) a ha] at this
  split_ifs with c
  · rw [need_bind_pos (agrees.1 c)]
    simp only [lift, bind_tc_ok]
    refine spec_bind (to_vec_spec _) fun b eb => (spec_ok _).2 ⟨?_, by rw [eb]; simp, ?_, rfl, rfl⟩
    · rw [Same, eb, to_slice_val, hc.coin]
    · exact ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin, ⟨hc.seeds.1, fun m hm _ => hc.seeds.2 m hm (.inl le_rfl)⟩,
        fun c => by omega, fun _ => hc.pairs (by omega), fun _ => hc.first (by omega), fun _ => hc.coins (by omega),
        fun c => by omega, fun c => by omega, fun c => by omega⟩
  · rw [need_bind_neg fun k => c (agrees.2 k)]
    exact (spec_ok _).2 rfl
end Refine.RimeWider
