import Refine.NunatakCores.Statement.Keys
import Refine.NunatakCores.Proof.Profile.Chains
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Small
import Refine.Mldsa.Proof.Parts
/-! # Lengths, and the calls on profiles as the stored forms need them -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

namespace Keys
theorem slots_val : key.SLOTS.val = 256 := by unfold key.SLOTS; rfl
theorem poly_val : key.POLY.val = 736 := by unfold key.POLY; rfl
theorem umax (W : Words64) : Usize.max = 2 ^ 64 - 1 := Take.usize_max W
@[step] theorem group_bytes_spec : key.GROUP_BYTES ⦃ r => r.val = 4580 ⦄ := by
  unfold key.GROUP_BYTES
  have := poly_val
  have := @usize_big
  step*
theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem polyBytes_length (v : List Mldsa.Poly) : (polyBytes v).length = 736 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have : a.val.length = 256 := a.property
    rw [polyBytes, List.flatMap_cons, List.length_append, ← polyBytes, ih, pack_length, nats_length, this, List.length_cons]; omega
theorem fBytes_elF {a : seed_engine.fq.F} (h : Red a.val) : fBytes (elF a) = pack 23 (nats a.val) := by rw [fBytes, fCoeffs_elF a h]
theorem bytesF_length {v : List seed_engine.fq.F} (h : RedF v) : (bytesF v).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have : a.val.length = 11 := a.property
    have e : bytesF (a :: v) = fBytes (elF a) ++ bytesF v := rfl
    rw [e, List.length_append, ih fun x hx => h x (List.mem_cons_of_mem _ hx), fBytes_elF (h a List.mem_cons_self), pack_length,
      nats_length, this, List.length_cons]; omega
theorem bytesK_length (v : List seed_engine.k.K) : (bytesK v).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have e : bytesK (a :: v) = kBytes (elK a) ++ bytesK v := rfl
    rw [e, List.length_append, ih, kBytes, le_length, List.length_cons]; omega
theorem sizes {p : Profile} (h : Row p) : 2 * p.f.val < p.n.val ∧ p.n.val ≤ 31 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ 16 ∧
    p.n.val + p.slots.val - 1 < 2 ^ deg p ∧ allWords p ≤ 400 := by
  obtain ⟨h1, h2, -⟩ := h.holders
  have h3 := h.slots
  refine ⟨h1, h2, by omega, by omega, ?_, ?_⟩
  · unfold deg degree; split_ifs <;> omega
  · have : ∀ i, (4 * (p.stages.val * (inSlot p (block p) i).length) + 255) / 256 ≤ 24 := fun i => by
      have a : (inSlot p (block p) i).length ≤ block p := (List.length_filter_le ..).trans (by simp)
      have b : p.stages.val * block p ≤ 1536 := Nat.mul_div_le ..
      have := Nat.mul_le_mul_left p.stages.val a
      omega
    have := Finset.sum_le_card_nsmul (Finset.range p.slots.val) _ 24 fun i _ => this i
    simp only [Finset.card_range, smul_eq_mul] at this
    unfold allWords words; omega
theorem vectors_length {sh : Share} (h : FitShare sh) : (vectors sh).length = vectorBytes sh.group.profile := by
  simp only [vectors, List.length_append, polyBytes_length, bytesK_length, bytesF_length h.tag.2, bytesF_length h.tags.2,
    bytesF_length h.sigmas.2, h.s1.1, h.s2.1, h.tag.1, h.tags.1, h.sigmas.1, h.bitTag, h.bitTags, vectorBytes]
  ring
theorem vectorBytes_le {p : Profile} (h : Row p) : vectorBytes p < 2 ^ 20 := by
  obtain ⟨-, a, -, -, -, b⟩ := sizes h
  have := Nat.mul_le_mul a (show 512 + allWords p ≤ 912 by omega)
  rw [vectorBytes, Nat.mul_assoc 32]; omega

/-! ## Profiles -/
theorem valid' (W : Words64) (p : Profile) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := validRow_spec W p
theorem encode' (_ : Words64) {p : Profile} (h : Row p) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := encodeRow_spec h
theorem profile_inj (_ : Words64) {p p' : Profile} (h : Row p) (h' : Row p') (e : profileBytes p = profileBytes p') : p = p' :=
  profileBytes_inj h h' e
theorem words' (W : Words64) {p : Profile} (h : Row p) :
    Profile.words p ⦃ r => nats r.val = (List.range (p.slots.val + 1)).map (words p) ⦄ := words_spec W h
theorem small' (_ : Words64) {p : Profile} (h : Row p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := small_spec h
theorem slot' (_ : Words64) {p : Profile} (h : Row p) (s : Usize) (hs : s.val < p.slots.val) :
    Profile.slot p s ⦃ r => IsE (deg p) r (slotE p s.val) ⦄ := slotE_spec s h hs
theorem profile_of' (W : Words64) (b : Slice U8) : key.profile_of b ⦃ r => match r with
    | .Ok p => Row p ∧ profileBytes p = bytes b.val
    | .Err e => e = (if b.val.length = 4 then .Order else .Malformed) ∧ ¬ ∃ p, Row p ∧ profileBytes p = bytes b.val ⦄ := profile_of_spec W b
theorem fits' (p : Profile) (t : seed_engine.keys.Terms) : Profile.fits p t ⦃ r => (r = true ↔ Serves t p) ⦄ := fits_spec p t
/-- The last entry of words, as the calls read it. -/
theorem all_words (W : Words64) {p : Profile} (h : Row p) {β : Type} (f : Usize → Result β) (post : β → Prop)
    (hf : ∀ w : Usize, w.val = allWords p → f w ⦃ post ⦄) :
    (do let v ← Profile.words p
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v p.slots
        f w) ⦃ post ⦄ := by
  step with words' W h as ⟨v, hv⟩
  have hl : v.val.length = p.slots.val + 1 := by simpa using congrArg List.length hv
  step as ⟨w, hw⟩
  refine hf w ?_
  have := congrArg (·[p.slots.val]!) hv
  simp only [Residue.nats_get] at this
  rw [hw, ← getElem!_pos v.val, this]; simp [allWords]
@[step] theorem vector_bytes_spec (W : Words64) (p : Profile) (h : Row p) : key.vector_bytes p ⦃ r => r.val = vectorBytes p ⦄ := by
  unfold key.vector_bytes
  refine all_words W h _ _ fun w hw => ?_
  obtain ⟨-, a, -, -, -, b⟩ := sizes h
  have := umax W
  have := slots_val
  have := poly_val
  have := Nat.mul_le_mul (show 32 * p.n.val ≤ 32 * 31 by omega) (show 512 + allWords p ≤ 912 by omega)
  step*
  all_goals simp only [vectorBytes, Nat.reduceMul, *] at *
  all_goals omega
end Keys

end Refine.NunatakCores.Proof
