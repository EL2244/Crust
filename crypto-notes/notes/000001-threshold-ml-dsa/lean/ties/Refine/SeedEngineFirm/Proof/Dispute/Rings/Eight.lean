import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngine.Proof.Gr.Weights
import Refine.SeedEngine.Proof.ImageWeights
import Refine.SeedEngine.Proof.Keys.Terms
/-! # The words of small values of bits and modulo 2^22 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
namespace Two
/-- Word c of a small value. -/
abbrev wd (a : Array U64 8#usize) (c : ℕ) : ℕ := (nats a.val)[c]!
theorem nats8 (a : Array U64 8#usize) : (nats a.val).length = 8 := (nats_length _).trans a.property
theorem wd_past (a : Array U64 8#usize) {c : ℕ} (h : 8 ≤ c) : wd a c = 0 := getElem!_neg _ _ (by rw [nats8]; omega)
theorem wd_ext {a : Array U64 8#usize} {l : List ℕ} (hl : l.length = 8) (h : ∀ c < 8, wd a c = l[c]!) : nats a.val = l :=
  List.ext_getElem (by rw [nats8, hl]) fun c h1 h2 => by
    have := h c (hl ▸ h2)
    rwa [wd, getElem!_pos _ c h1, getElem!_pos l c h2] at this
theorem pad_get (l : List ℕ) (n c : ℕ) : (l ++ List.replicate n 0)[c]! = l[c]! := by
  by_cases h : c < l.length
  · simp [List.getElem?_append_left h]
  · simp [List.getElem?_append_right (not_lt.1 h), List.getElem?_replicate, List.getElem?_eq_none (not_lt.1 h)]
    split <;> rfl
theorem wd_at (a : Array U64 8#usize) (c : Usize) (h : c.val < 8) : Array.index_usize a c ⦃ r => r.val = wd a c.val ⦄ := by
  rw [Gr.aget a c h, spec_ok, wd, Gr.nats_at]
theorem pt_words (a : U32) : field.pt a ⦃ r => ∀ c, wd r c = if c = 0 then a.val else 0 ⦄ := by
  unfold field.pt
  simp only [lift, bind_tc_ok, spec_ok]
  intro c
  have : (UScalar.cast .U64 a).val = a.val := by simp
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | c <;> simp [wd, nats, Array.make, this]
theorem is_wide {c : firm.pads.Class} (h : c = .Wide) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq c .Wide = ok true := by
  subst h; simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq]
theorem not_wide {c : firm.pads.Class} (h : c = .Bits) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq c .Wide = ok false := by
  subst h; simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem cut_wide {b : field.Base} (hb : b.«class» = .Wide) (a) (n : Usize) (hn : n.val < 64) :
    field.Base.cut b a n ⦃ r => ∀ c, wd r c = wd a c % 2 ^ n.val ⦄ := by
  unfold field.Base.cut field.Base.cut_loop
  simp only [is_wide hb, bind_tc_ok, if_true]
  refine spec_mono (fill_loop _ (fun c (v : U64) => v.val = wd a c % 2 ^ n.val) _ _ a (by simp) (by simp) ?_ ?_) fun r h c => ?_
  · intro i it it' x _ hi e _ hx
    simp only [field.Base.cut_loop.body, e, bind_tc_ok]
    refine spec_bind (Gr.mask_spec n hn) fun k hk => spec_bind (wd_at x i hi) fun v hv => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    rw [UScalar.val_and, hk, hv, Nat.and_two_pow_sub_one_eq_mod, wd, wd, Gr.nats_at, Gr.nats_at, hx _ (.inr le_rfl)]
  · intro it it' x e
    simp [field.Base.cut_loop.body, e]
  · by_cases hc : c < 8
    · rw [wd, Gr.nats_at]; exact h.1 c (by simp) hc
    · rw [wd_past _ (by omega), wd_past _ (by omega), Nat.zero_mod]
theorem bits_val : field.BITS.val = 22 := by unfold field.BITS; rfl

variable {R T : Type} [CommRing R] {C : Dead R T}
theorem pt_iff {a y} (h8 : C.parts ≤ 8) (e : ∀ l l' : List ℕ, (∀ c < C.parts, l[c]! = l'[c]!) → C.ofCoords l = C.ofCoords l') :
    C.IsPt a y ↔ (∀ c < C.parts, wd a c < C.top) ∧ (∀ c, C.parts ≤ c → wd a c = 0) ∧ C.ofCoords (nats a.val) = y := by
  constructor
  · rintro ⟨l, ⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun c hc => ?_, fun c hc => ?_, h3 ▸ e _ _ fun c _ => by rw [h4, pad_get]⟩
    · rw [wd, h4, pad_get, getElem!_pos l c (h1 ▸ hc)]; exact h2 _ (List.getElem_mem _)
    · rw [wd, h4, pad_get, getElem!_neg l c (by omega)]; rfl
  · rintro ⟨h1, h2, h3⟩
    have g (c) (hc : c < C.parts) : ((nats a.val).take C.parts)[c]! = wd a c := by simp [wd, hc]
    refine ⟨(nats a.val).take C.parts, ⟨by simp [h8], fun x hx => ?_, h3 ▸ e _ _ g⟩, wd_ext (by simp; omega) fun c _ => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
      have hc' : c < C.parts := by simp at hc; omega
      rw [← getElem!_pos _ c hc, g c hc']; exact h1 c hc'
    · rw [pad_get]
      by_cases hc : c < C.parts
      · rw [g c hc]
      · rw [h2 c (by omega), getElem!_neg _ _ (by simp; omega)]; rfl
theorem coords_of (u : ∀ l l' y, C.Coords l y → C.Coords l' y → l = l') (l y) (h : C.Coords l y) : C.coords y = l :=
  (if_pos ⟨l, h⟩).trans (u _ _ y (epsilon_spec (p := (C.Coords · y)) ⟨l, h⟩) h)
end Two

end Refine.SeedEngineFirm.Dispute
