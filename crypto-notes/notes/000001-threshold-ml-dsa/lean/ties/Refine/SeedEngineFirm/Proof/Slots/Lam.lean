import Refine.SeedEngineFirm.Proof.Slots.Lam.Rows
import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Rings.Lanes
/-! # The laws in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable {n : ℕ}

theorem embed32 {m : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (h : n ≤ 32) {z : Slice lam.Lam} (hz : ArePowersL m 32 z.val) (a : Array U64 8#usize) :
    lam.Lam.embed z a 32#usize ⦃ r => elL n r = embedL hm h1 (elG m n a) ⦄ :=
  spec_mono (down_is h (y := intoL m 32 (elG m 32 a)) (lam_embed hm z a 32#usize (by simp) (by simp) hz)) fun r e => by
    rw [e, elG, intoL_along hm (by norm_num), along_map, down_zeta hm h1, elG, embedL_along]
theorem lagrange_ok {t : keys.Terms} (hP : Valid t) (h1 : 1 ≤ n) (h : n ≤ 32) {e} (he : IsSmall e (degreeOf t)) (U : U32) (j : Usize) (a : U8)
    (hU : U.val < 2 ^ t.n.val) (hj : j.val < t.n.val) {s : ℕ} (hs : s < t.slots.val) (ha : a.val = Refine.SeedEngine.Batch.Words.Rings.slotNum t s) :
    gr.lagrange e U j a ⦃ r => embedL he.1 h1 (elG (degreeOf t) n r) = weightZ t n U.val j.val s ⦄ := by
  have d := (degree_of hP).2
  have := hP.2.2.1
  refine spec_mono (Gr.lagrange_spec (n := n) (by omega) he t.n.val U j a (by omega) hU (ha ▸ Refine.SeedEngine.Batch.Words.Rings.slotNum_lt hP hs) hj (by omega)) fun r hr => ?_
  rw [Gr.elG_eq, hr.2, embedL_weight he.1 h1 (k := t.n.val) (by omega) hU hj, ha, ← Refine.SeedEngine.Batch.Words.Rings.slotG_eq, embedL_slot, weightZ]
theorem embed_inverse {m : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (y : GR m n) : embedL hm h1 (Ring.inverse y) = Ring.inverse (embedL hm h1 y) := by
  by_cases c : IsUnit y
  · exact map_unit_inverse _ c
  · rw [Ring.inverse_non_unit _ c, map_zero, Ring.inverse_non_unit]
    rwa [unit_L h1, red_embedL, ← unit_G]

theorem weighsL (W : Words64) (P : Plan) {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 32) :
    Weighs (fieldL (deg P) n) P lam.Lam.Insts.Seed_engineCheckSlotsWeighed where
  toLevels := levelsL W _ h1 h
  apart r := by rintro ⟨k, rfl, -⟩ e; cases e
  unshifted := ⟨fun e => (by cases e), rfl⟩
  cross s x hP hs g hg := spec_mono (cross_law h1 h hs hg W hP.terms) fun _ e => ⟨e.1, fun _ _ => trivial, e.2⟩
  fold s x hP hs g hg a next u v ha _ _ hn hu hv := spec_mono (fold_law h1 h hs hg W hP.terms a next ha u v hu hv) <| by
    rintro ⟨u', v'⟩ ⟨e1, e2⟩
    have e : next.val.map (elL n) = [1] := hn.resolve_right fun k => by cases k.1
    have l : next.val.length = 1 := by simpa using congrArg List.length e
    dsimp only
    rw [show next.val.map (fieldL (deg P) n).el = [1] from e, l, upto_one, blend_one (by simp), blend_one (by simp)]
    exact ⟨⟨fun _ _ => trivial, e1⟩, fun _ _ => trivial, e2⟩
  second _ _ _ _ _ _ k := by cases k
  lower w r hr _ hw := spec_mono (lower_law W _ h w hw hr) fun _ e => ⟨fun _ _ => trivial, e⟩
  rows s x hP hs L w all hL _ hw low := spec_mono (rows_law h1 hP hs hL W h w all hw low) fun _ e => ⟨trivial, e⟩
  starred s x hP hs L w u v hL _ hw hu hv := starred_law W h1 h hP hs hL w u v hw hu hv
  joined s x _ _ L d _ _ _ hL ok hd := by
    obtain ⟨k, ring, -⟩ := hL.ring
    have := (ok.2.1 d hd).1.1
    rw [ring] at this; simp at this
  dots L d hL ok := by
    obtain ⟨k, ring, -⟩ := hL
    have := ok.1
    rw [ring] at this; simp at this
  weight U j s hP hU hj hs := spec_bind (small_spec _ hP) fun e he => spec_bind (basis_spec he) fun z hz =>
    spec_bind (Refine.SeedEngine.Batch.Words.Rings.slot_val _ s hP hs) fun a ha => spec_bind (lagrange_ok hP h1 h he U j a hU hj hs ha) fun y hy =>
      spec_mono (embed32 he.1 h1 h (by simpa using hz) y) fun r er => ⟨trivial, er.trans hy⟩
/-- The inverse of the weight at 0, as Spread::values forms it. -/
theorem over_spec (_ : Words64) {P : Plan} {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 32) (hP : Valid P.terms) (U : U32) (j : Usize)
    (hU : U.val < 2 ^ P.terms.n.val) (hj : j.val < P.terms.n.val) {e} (he : IsSmall e (deg P)) {z : Slice lam.Lam} (hz : ArePowersL (deg P) 32 z.val) :
    (do let a ← gr.lagrange e U j 0#u8; gr.inverse e a) ⦃ a => lam.Lam.embed z a 32#usize ⦃ r =>
      elL n r = Ring.inverse (weightZ P.terms n U.val j.val 0) ⦄ ⦄ :=
  spec_bind (lagrange_ok hP h1 h he U j 0#u8 hU hj hP.2.2.2.2.1 rfl) fun y hy => spec_mono (Gr.inverse_spec (n := n) (by omega) he y) fun a ha =>
    spec_mono (embed32 he.1 h1 h hz a) fun r er => by rw [er, Gr.elG_eq, ha.2, embed_inverse, ← hy, Gr.elG_eq]; rfl

end Refine.SeedEngineFirm.Slots
