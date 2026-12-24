import Refine.Yedoma.Statement.Key
import Refine.Yedoma.Proof.Basics
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Sealed.Process
/-! # Plain and sealed salts -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys name.Salt Abort)
open Refine.SeedEngine (Either)
open Refine.SeedEngine.Seal (delta saltAt)

theorem tag_of_bytes {a : Tag} {b : Common.Bytes} (h : bytes a.val = b) : a = tagOf b := by
  rw [← h]
  exact (Std.Array.ext _ _ (bytes_injective ((bytes_arr 64#usize (fix 64 (bytes a.val))).trans (ofFn_fix 64 _ (by simp))))).symm
/-- The call gives the salt on plain keys. -/
theorem plainSalt_spec (k : keys.Keys) (kid fresh : Tag) : seed_engine.name.Salt.draw k kid fresh ⦃ s => s = ⟨kid, saltSetup k (bytes fresh.val),
    tagOf (SeedEngine.digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val)), none⟩ ⦄ := by
  have setup : seed_engine.name.Salt.draw k kid fresh ⦃ s => s.setup = saltSetup k (bytes fresh.val) ⦄ := by
    simp only [seed_engine.name.Salt.draw, lift, ct.open, bind_tc_ok, SeedEngine.Proof.blank_eq, decide_eq_true_eq, saltSetup]
    step with SeedEngine.Proof.digest_spec "seed-engine/salt" _ ⟨by decide, by decide⟩ as ⟨d, hd⟩
    split
    · simp only [bind_assoc]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [hy, hx, getElem!_pos _ _ (by simp)]
    · simp
  obtain ⟨⟨a, b, c, d⟩, e, rfl, -, h, rfl⟩ := spec_imp_exists (SeedEngine.Proof.drawSalt_spec k kid fresh)
  rw [e] at setup ⊢
  exact (spec_ok _).2 (by rw [← tag_of_bytes h, ← (spec_ok _).1 setup])
/-- On these bytes, which are not all zero, a salt names the set-up of its keys. -/
theorem saltSetup_one (k : keys.Keys) : saltSetup k (bytes (tagOf [1]).val) = k.«name» :=
  if_neg fun e => absurd ((bytes_arr 64#usize (fix 64 [1])).symm.trans e) (by decide +kernel)
/-- The call gives the salt and the keys of the step, or refuses and leaves the keys. -/
theorem sealedSalt_spec (k : keys.Keys) (kid share fresh : Tag) : seed_engine.name.Salt.sealed k kid share fresh ⦃ r k' =>
    match sealedSalt k kid share (bytes fresh.val) with
    | .ok y => r = .Ok y.1 ∧ k' = y.2
    | .error e => r = .Err e ∧ k' = k ⦄ := by
  refine spec_mono (SeedEngine.Proof.Sealed.salts_holds k kid share fresh) ?_
  rintro ⟨r, k'⟩ h
  unfold sealedSalt
  simp only [uncurry'_pair] at h ⊢
  generalize e : Option.filter _ k.«seal» = o at h ⊢
  cases o with
  | none => exact h
  | some s =>
    obtain ⟨⟨a, b, c, d⟩, z, rfl, rfl, h1, -, rfl, rfl, h2, h3⟩ := h
    have es : k.«seal» = some s := (Option.filter_eq_some_iff.1 e).1
    have : z = ⟨.ofNat _ (s.drawn.val + 1)⟩ := by rw [← h1]; cases z; simp [UScalar.val]
    refine ⟨?_, by rw [this]⟩
    rw [← tag_of_bytes h3]
    simp only [SeedEngine.saltPrint, SeedEngine.printOf, es] at h2
    obtain ⟨⟨x⟩, rfl, h4⟩ := Option.map_eq_some_iff.1 (h2.trans (Option.map_some ..))
    rw [show x = s.print from Std.Array.ext _ _ (bytes_injective h4)]
/-- A draw changes the count alone. -/
theorem sealedSalt_ok {k kid share fresh x k'} (h : sealedSalt k kid share fresh = .ok (x, k')) : ∃ s ∈ k.«seal», ∃ z : U64,
    z.val = s.drawn.val + 1 ∧ k' = { k with «seal» := some { s with drawn := z } } ∧ x.kid = kid ∧
      bytes x.bytes.val = saltAt k s (bytes kid.val) (bytes share.val) fresh := by
  unfold sealedSalt at h
  split at h
  · cases h
  · next s e =>
    cases h
    obtain ⟨es, few⟩ := Option.filter_eq_some_iff.1 e
    have := s.drawn.hBounds
    refine ⟨s, es, _, ?_, rfl, rfl, (bytes_arr 64#usize _).trans (ofFn_fix 64 _ (by simp [saltAt, Mldsa.read]))⟩
    simp only [UScalarTy.numBits, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this few
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega))
theorem sealedSalt_keeps {k kid share fresh x k'} (h : sealedSalt k kid share fresh = .ok (x, k')) :
    (Either k → Either k') ∧ delta k' = delta k ∧ k'.me = k.me ∧ k'.terms = k.terms ∧ k'.«name» = k.«name» ∧
      k'.«seal».isSome = k.«seal».isSome := by
  obtain ⟨s, e, z, -, rfl, -⟩ := sealedSalt_ok h
  have e : k.«seal» = some s := e
  refine ⟨fun F => ⟨F.fit, ?_, fun _ => ?_⟩, ?_, rfl, rfl, rfl, by simp [e]⟩
  · rintro _ ⟨⟩; exact F.marks.1 s e
  · simpa [SeedEngine.markOf, e] using F.marks.2 (by simp [e])
  · simp only [delta, e]; rfl

end Refine.Yedoma
