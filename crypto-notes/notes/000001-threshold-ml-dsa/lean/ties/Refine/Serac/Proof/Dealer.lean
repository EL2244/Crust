import Refine.Serac.Proof.Dealer.Handed
import Refine.Serac.Proof.Dealer.Holds
import Refine.Serac.Proof.Dealer.Strings
import Refine.Serac.Proof.Dealer.Take
/-! # The claims on a dealer's key -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)
open _root_.MoulinCores (cross KeyTest)

theorem hold_flat {v : List SignedPoly} {s : List ℤ} (h : Hold v 5 (s[·]!)) : flat v = firstPart s := funext fun i => h.2 i.val i.isLt
theorem hold_small {v : List SignedPoly} {n x} (h : Hold v n x) (hb : ∀ k, |x k| ≤ 4) : ∀ a ∈ v, ∀ i, |coeffs a i| ≤ 4 := fun a ha i => by
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
  have := h.2 (256 * l + i.val) (by have := h.1; omega)
  rw [show (256 * l + i.val) / 256 = l by omega, show (256 * l + i.val) % 256 = i.val by omega, getElem!_pos v l hl] at this
  rw [coeffs, this]; exact hb _

theorem dealt_spec (W : Words64) (p : Profile) (holders setup d fresh : Array U8 64#usize) (h : Row p) {t s i}
    (ht : t = oracle "serac/deal" (bytes fresh.val ++ profileBytes p ++ bytes holders.val ++ bytes setup.val ++ bytes d.val)) (e : smalls t 2816 0 = some (s, i))
    {post : _ → Prop} (fail : ¬ KeyTest (firstPart s) ∨ expandA ml65 real used (read t i 32) = none → post (.Err .Test))
    (pass : KeyTest (firstPart s) → expandA ml65 real used (read t i 32) ≠ none → ∃ D, draws p t (i + 96) = some D ∧ ∀ all g,
      all.val.length = N p → g.profile = p → g.holders = holders → g.setup = setup → bytes g.kid.val = read t (i + 32) 64 → rho g = read t i 32 →
      tOf g = keyT (rho g) s → (∀ j (h : j < all.val.length), ∃ sh : Share, sh.group = g ∧ DealtShare s t D j sh ∧
        bytes all.val[j].val.val = sentString g sh) → post (.Ok all)) :
    dealer.dealt p holders setup d fresh ⦃ post ⦄ := by
  obtain ⟨ls, hb⟩ := smalls_facts e
  obtain ⟨k, d1, d2⟩ := smalls_split 1280 1536 0 e
  unfold dealer.dealt
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, ct.open]
  step with encodeRow_spec h as ⟨a, ha⟩
  step with oracle_spec "serac/deal" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, hs⟩
  have ej : joined (Array.make 5#usize [fresh.to_slice, a.to_slice, holders.to_slice, setup.to_slice, d.to_slice]).to_slice =
      bytes fresh.val ++ profileBytes p ++ bytes holders.val ++ bytes setup.val ++ bytes d.val := by simp [joined, parts, Array.make, ha]
  rw [ej, ← ht] at hs
  have l5 : (Array.repeat 5#usize (Array.repeat 256#usize 0#i32)).to_slice.val.length = 5 := by simp
  have l6 : (Array.repeat 6#usize (Array.repeat 256#usize 0#i32)).to_slice.val.length = 6 := by simp
  step with smalls_spec W st _ (by rw [l5]; decide) hs (by rw [l5]; exact d1) as ⟨st1, u, hu, hs1⟩
  step with smalls_spec W st1 _ (by rw [l6]) hs1 (by rw [l6]; exact d2) as ⟨st2, v, hv, hs2⟩
  rw [l5] at hu
  rw [l6] at hv
  generalize hA : Array.from_slice _ u = A
  generalize hB : Array.from_slice _ v = B
  have eA : A.val = u.val := by rw [← hA, Array.from_slice_val _ _ hu.1]
  have eB : B.val = v.val := by rw [← hB, Array.from_slice_val _ _ hv.1]
  have hA' : Hold A.val 5 (s[·]!) := eA ▸ ⟨hu.1, fun k hk => (hu.2 k hk).trans (by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show k < 1280 from hk)])⟩
  have hB' : Hold B.val 6 fun k => s[1280 + k]! := eB ▸ ⟨hv.1, fun k hk => (hv.2 k hk).trans (by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop])⟩
  step with correlation_five A.to_slice (by rw [to_slice_val]; exact hA'.1) (by rw [to_slice_val]; exact hold_small hA' hb) as ⟨gamma, hg⟩
  rw [to_slice_val, hold_flat hA'] at hg
  step with meets_spec gamma _ (fun k => hb k.val) hg as ⟨b, test⟩
  split
  swap
  · exact (spec_ok _).2 (fail (.inl fun c => ‹¬ b = true› (test.2 c)))
  have kt := test.1 ‹_›
  step with lift_spec A.to_slice (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice (by rw [to_slice_val]; exact hA') (by simp) hb
    as ⟨x, x1, x2, x3⟩
  step with lift_spec B.to_slice (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice (by rw [to_slice_val]; exact hB') (by simp)
    (fun k => hb _) as ⟨y, y1, y2, y3⟩
  generalize hX : Array.from_slice _ x = X
  generalize hY : Array.from_slice _ y = Y
  have eX : X.val = x.val := by rw [← hX, Array.from_slice_val _ _ x1]
  have eY : Y.val = y.val := by rw [← hY, Array.from_slice_val _ _ y1]
  rw [← eX] at x2 x3
  rw [← eY] at y2 y3
  step with group_of_spec p holders setup X Y st2 h x2 y2 hs2 as ⟨r, st3, hr⟩
  cases r with
  | Err z =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact hr.1 ▸ fail (.inr hr.2)
  | Ok g =>
    obtain ⟨g0, fit, rfl, g2, g3, g4, g5, hs3, g6⟩ := hr
    obtain ⟨D, hD, done⟩ := pass kt g0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with Mldsa.vector_ntt_spec X.to_slice 5#usize (by rw [to_slice_val]; exact x2) as ⟨u', u1, u2, u3⟩
    step with Mldsa.vector_ntt_spec Y.to_slice 6#usize (by rw [to_slice_val]; exact y2) as ⟨v', v1, v2, v3⟩
    have lu : u'.val.length = 5 := u3.1.trans (by simp)
    have lv : v'.val.length = 6 := v3.1.trans (by simp)
    rw [to_slice_val] at u2 v2
    step with strings_spec W g A gamma (X.from_slice u') (Y.from_slice v') st3 s fit hA' hg hb
      (by rw [Array.from_slice_val _ _ lu]; exact u1) (by rw [Array.from_slice_val _ _ lv]; exact v1)
      (by rw [Array.from_slice_val _ _ lu]; exact u2.trans (congrArg _ x3)) (by rw [Array.from_slice_val _ _ lv]; exact v2.trans (congrArg _ y3))
      hs3 hD as ⟨all, _, a1, a2⟩
    exact done all g a1 rfl g2 g3 g4 g5 (by rw [g6, x3, y3]; rfl) a2

end Refine.Serac.Proof.Dealer
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result serac

/-- The tests before the first draw. -/
theorem deal_gate (W : SeedEngine.Words64) {p terms kems} (setup d fresh) (few : NunatakCores.FewKeys kems) (h : Row p) (h0 : p.sealed = false)
    (h1 : NunatakCores.Serves terms p.cores) (h2 : NunatakCores.Lists terms kems) {post} (z : fresh.val = List.replicate 64 0#u8 → post (.Err .Malformed))
    (go : fresh.val ≠ List.replicate 64 0#u8 → dealer.dealt p terms.holders setup d fresh ⦃ post ⦄) : dealer.deal p terms kems (setup, d) fresh ⦃ post ⦄ := by
  unfold dealer.deal
  simp only [uncurry_apply_pair]
  step with valid_spec W p as ⟨b, hb⟩
  rw [if_pos (hb.2 h), if_neg (by simp [h0])]
  step with fits_spec p terms as ⟨b1, hb1⟩
  rw [if_pos (hb1.2 h1), NunatakCores.Proof.lists_eq W _ few, bind_tc_ok, if_pos (by simpa using h2)]
  simp only [lift, bind_tc_ok]
  step as ⟨b3, hb3⟩
  replace hb3 : b3 = true ↔ fresh.val = List.replicate 64 0#u8 := by
    simpa only [Array.val_to_slice, Array.repeat_val, show (64#usize : Usize).val = 64 from rfl] using hb3
  split
  · exact (spec_ok _).2 (z (hb3.1 ‹_›))
  · exact go fun c => ‹¬ b3 = true› (hb3.2 c)
theorem deals_holds : Deals := by
  intro W p terms kems setup d fresh few
  refine ⟨fun h => ?_, fun ⟨h, h0, h1, h2⟩ z => deal_gate W setup d fresh few h h0 h1 h2 (fun _ => rfl) (absurd z),
    fun s i ⟨h, h0, h1, h2⟩ z e => ⟨fun c => ?_, fun D kt ex hD => ?_⟩⟩
  · unfold dealer.deal
    simp only [uncurry_apply_pair]
    step with valid_spec W p as ⟨b, hb⟩
    split
    swap
    · exact (spec_ok _).2 rfl
    split
    · exact (spec_ok _).2 rfl
    step with fits_spec p terms as ⟨b1, hb1⟩
    split
    swap
    · exact (spec_ok _).2 rfl
    rw [NunatakCores.Proof.lists_eq W _ few, bind_tc_ok, if_neg fun c => h ⟨hb.1 ‹_›, by simp_all, hb1.1 ‹_›, by simpa using c⟩]
    exact (spec_ok _).2 rfl
  · refine deal_gate W setup d fresh few h h0 h1 h2 (absurd · z) fun _ => ?_
    exact Dealer.dealt_spec W p _ setup d fresh h rfl e (fun _ => rfl) fun kt ex => (c.elim (· kt) ex).elim
  · refine deal_gate W setup d fresh few h h0 h1 h2 (absurd · z) fun _ => ?_
    exact Dealer.dealt_spec W p _ setup d fresh h rfl e (fun c => (c.elim (· kt) ex).elim) fun _ _ =>
      ⟨D, hD, fun all g a1 a2 a3 a4 a5 a6 a7 a8 => ⟨all, g, rfl, a1, a2, a3, a4, a5, a6, a7, a8⟩⟩
theorem takesString_holds : TakesString := Dealer.takesString
theorem holdsString_holds : HoldsString := Dealer.holdsString
theorem handsDigest_holds : HandsDigest := Dealer.handsDigest

end Refine.Serac.Proof
