import Refine.Frazil.Proof.Draw.Base
import Refine.Frazil.Proof.Families
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Large.Field
import Refine.SeedEngine.Proof.Pieces
import Refine.Frazil.Proof.Sources.Weights
import Refine.Frazil.Proof.Sources.Primes
/-! # What the draw reads of other modules -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)

theorem inP : Large.InP := Large.inP_holds
theorem largeFields : Large.Fields := Large.fields_holds
theorem members_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = rising U.val ⦄ := by
  unfold seed_engine.program.members seed_engine.program.members_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter U.val.testBit) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < 32 := hj
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c : b.val = (U.val.testBit j.val).toNat := by
      rw [hb, UScalar.val_and, ha]
      show U.val >>> j.val &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    split <;> rename_i d
    · have : U.val.testBit j.val = true := by
        have : b.val = 1 := by rw [d]; rfl
        cases g : U.val.testBit j.val <;> simp_all
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, this, nats]⟩
    · have : U.val.testBit j.val = false := by
        cases g : U.val.testBit j.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
      exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, this]⟩
  · intro it it' v e hv
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem name_spec (rid : Digest) : sources.name rid ⦃ r => bytes r.val = digest "frazil/pieces" (bytes rid.val) ⦄ := Sources.name_spec rid
theorem attempt_spec (W : Words64) (y : Usize) (h : y.val < 2 ^ 20) : sources.attempt y ⦃ r => r.val = attemptAt y.val ⦄ :=
  Sources.attempt_spec W y (by omega)
theorem kit_spec (W : Words64) (y : Usize) (h : y.val < 2 ^ 20) : sources.kit y ⦃ r => r.val = kitAt y.val ⦄ := Sources.kit_spec W y (by omega)
theorem step_spec (W : Words64) (i : Usize) (h : i.val < 2 ^ 20) : sources.step i ⦃ r => r.val = stepAt i.val ⦄ := Sources.step_spec W i (by omega)
variable [X : Ext]
theorem overQ_new (W : Words64) (k : seed_engine.keys.Keys) (hk : Seeded k) (s : Usize) (hs : s.val ≤ 32) :
    sources.OverQ.new k s ⦃ WeighsQ k s.val ⦄ := Sources.overQ_spec hk s hs
theorem overP_new (W : Words64) (k : seed_engine.keys.Keys) (hk : Seeded k) : sources.OverP.new k ⦃ WeighsP k ⦄ := Sources.overP_spec hk
/-- mend turns the words of a stream into the strings with their spares. -/
theorem mend_spec {aes} (R : Real X aes) (σ : Source) (ha : σ.aes = aes) (hk : Seeded σ.keys) (x : seed_engine.pieces.Pieces)
    (hx : Opens x σ.keys σ.title) (a block : Usize) (h : a.val < σ.keys.sets.val.length) (words : Slice U64) (bound : U64) (m : ℕ)
    (hm : 2 ^ 26 ≤ m ∧ m < 2 ^ 49) (hb : bound.val = room m) (hl : block.val < 2 ^ 56 ∧ words.val.length < 2 ^ 56)
    (hw : ∀ j < words.val.length, nth words.val j = number (read (σ.tape a.val) (16 * block.val + 8 * j) 8)) :
    sources.mend x a block words bound ⦃ r => r.val.length = words.val.length ∧
      ∀ j < words.val.length, nth r.val j = σ.eight m a.val (4 * block.val + 2 * j) ⦄ := by
  have big : 2 ^ 63 ≤ bound.val := by
    have := Nat.div_add_mod (2 ^ 64 - 1) m
    have := Nat.mod_lt (2 ^ 64 - 1) (show 0 < m by omega)
    rw [hb, room, Nat.mul_comm]; omega
  refine spec_mono (Sources.mend_spec R hk hx a block words bound h hl.1 hl.2 big) fun r e => ⟨by simpa using congrArg List.length e, fun j hj => ?_⟩
  have := hw j hj
  rw [nth, getElem!_pos _ _ (by simpa using hj)] at this
  rw [nth, e, getElem!_pos _ _ (by simpa using hj), List.getElem_mapIdx, this, hb, Source.eight, ← ha,
    show 4 * (4 * block.val + 2 * j) = 16 * block.val + 8 * j by omega]

omit X in
theorem Good.gar {σ : Source} {p : Profile} (h : Good σ p) (τ y : ℕ) : (rising (gar p τ y)).length = late p + 1 ∧ gar p τ y < 2 ^ p.n.val := by
  unfold Draw.gar
  split
  · obtain ⟨-, lt, card⟩ := h.signers ‹_›
    have := h.listed.late_eq
    have := h.listed.sizes
    have len : (rising p.signers.val).length = p.t.val := by rw [Proof.rising_length, card]
    refine ⟨by rw [Proof.rising_length, signedGarblers, Proof.card_arcIn (by omega)], Nat.lt_pow_two_of_testBit _ fun j hj => ?_⟩
    rw [signedGarblers, Proof.testBit_arcIn, decide_eq_false_iff_not]
    rintro ⟨i, -, e⟩
    have m := Nat.mod_lt (τ + y * (late p + 1) + i) (show 0 < (rising p.signers.val).length by omega)
    rw [getElem!_pos (rising p.signers.val) _ m] at e
    have := Proof.rising_lt lt (List.getElem_mem m)
    omega
  · have L : Loose p := ⟨h.listed, ‹_›⟩
    exact ⟨L.late ▸ (Proof.length_garblers L τ y).1, Proof.garblers_lt L _ _⟩
omit X in
theorem Good.garblers {σ : Source} {p : Profile} (h : Good σ p) (τ y : Usize) (hτ : τ.val < 2 ^ 20) (hy : y.val < 2 ^ 20) :
    Profile.garblers p τ y ⦃ r => r.val = Draw.gar p τ.val y.val ⦄ := by
  have := usize_big
  unfold Draw.gar
  split
  · exact (Proof.circles_holds h.words p h.listed (h.signers ‹_›) τ y 0#usize (by omega) (by omega) (by simp)).2.1
  · exact Proof.garblers_on τ y ⟨h.listed, ‹_›⟩ (by omega)
omit X in
/-- The numbers of the profile. -/
theorem Good.sizes {σ : Source} {p : Profile} (h : Good σ p) : 2 ≤ lanes p ∧ lanes p ≤ 11 ∧ p.n.val ≤ 25 ∧ 1 ≤ late p ∧ late p ≤ 10 ∧
    2 * p.f.val + 1 ≤ p.n.val ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ 9 ∧ σ.keys.sets.val.length ≤ 2 ^ 22 ∧ σ.me < p.n.val ∧ σ.deg = deg p ∧
    Degree σ.deg ∧ (17 ≤ ringBits p 0 ∧ ringBits p 0 ≤ 19) ∧ (Three p → ringBits p 0 = 17 ∨ ringBits p 0 = 18) ∧ 2 ^ 26 ≤ M₀ p ∧ M₀ p < 2 ^ 28 ∧
    (∀ a < σ.keys.sets.val.length, σ.set a < 2 ^ p.n.val ∧ σ.set a &&& 2 ^ σ.me = 0) ∧
    ∀ τ y, (rising (Draw.gar p τ y)).length = late p + 1 ∧ (rising (Draw.gar p τ y)).Nodup ∧ ∀ j ∈ rising (Draw.gar p τ y), j < p.n.val := by
  have L := h.listed
  have ⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10⟩ := L.sizes
  have := L.late_eq
  have en : σ.keys.terms.n.val = p.n.val := congrArg _ h.serves.1
  have me : σ.me < p.n.val := en ▸ h.fit.me
  have d : σ.deg = deg p := h.serves.deg
  have := Proof.ringBits_le p
  refine ⟨L.lanes_le.1, L.lanes_le.2, a5, by omega, by omega, by omega, a7, a10, h.fit.seeds.2, me, d, d ▸ L.degree.1, by omega,
    fun e => by have := (L.cells_three e).2.2; have := Proof.half_le p; omega, (Proof.M₀_le p).1.le, (Proof.M₀_le p).2, fun a ha => ?_,
    fun τ y => ⟨(h.gar τ y).1, Proof.rising_nodup _, fun j => Proof.rising_lt (h.gar τ y).2⟩⟩
  exact en ▸ h.fit.sets _ (by rw [Source.set, getElem!_pos _ _ (by simpa using ha)]; exact List.getElem_mem _)

end Refine.Frazil.Draw
