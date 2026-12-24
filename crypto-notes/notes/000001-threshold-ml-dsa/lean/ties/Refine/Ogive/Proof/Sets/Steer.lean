import Common.Tools.Encoding
import Refine.Ogive.Proof.Sets.Grid
import Refine.Ogive.Proof.Sets.Tight
import Refine.Ogive.Proof.Sets.Sets
/-! # Steering -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly AllRed AllUnder read)
open AllLive.Tie (word fqs)
open Rime.Tie (Sized pair In In1 vz vq pz coef co1 Chal Is65 TrialsAre key dig array_index slice_index vec_index)
open AllLive (shift)
variable [X : ogive.Ext] {φ : Fns}

omit X in
/-- The matrix in the form that Rime's lemmas read. -/
theorem IsMat.rime {a : mldsa.ring.Matrix} {A : Mat} (h : IsMat a A) : Rime.Tie.IsMat a A := by
  obtain ⟨B, hB, rfl⟩ := h
  have : (Vector.ofFn fun r : Fin 6 => Vector.ofFn fun s : Fin 5 => Fips204.ntt (Vector.ofFn fun k => Fips204.toMat B r s k)) = B := by
    refine Vector.ext fun l hl => Vector.ext fun s hs => ?_
    simp only [Vector.getElem_ofFn]
    rw [← Fips204.ntt_intt B[l][s]]
    exact congrArg _ (Vector.ext fun k hk => by simp only [Vector.getElem_ofFn]; rfl)
  unfold Rime.Tie.IsMat
  rwa [this]
omit X in
theorem isMat_of_rime {a : mldsa.ring.Matrix} {A : Mat} (h : Rime.Tie.IsMat a A) : IsMat a A :=
  ⟨_, h, by funext r s k; simp only [Fips204.toMat, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]⟩
omit X in
theorem chal_of {c : SignedPoly} (h1 : ∀ k, |pz c k| ≤ 1) (h2 : ∑ k, |pz c k| ≤ 49) : Chal 49 c := by
  refine ⟨h1, ?_⟩
  have : ((Rime.Tie.terms (pz c) : ℕ) : ℤ) ≤ ∑ k, |pz c k| := by
    rw [Rime.Tie.terms, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with e
    · exact Int.one_le_abs e
    · exact abs_nonneg _
  omega
theorem tight_steer (hX : Computes φ) {g : Group} (hf : g.τ.form = .three) {t : all_live.steer.Table}
    (ht : AllLive.Tie.Steer.IsTable t g.A g.t) (hid : U64) (hh : hid.val = g.τ.row.hid) (small : g.τ.row.hid < 2 ^ 15)
    (mu : Array U8 64#usize) (w : Slice Poly) {W : Vec 6 Fq} (hw : IsImage w.val W) : (do
      let o ← all_live.steer.steer t hid mu w
      match o with
      | none => ok none
      | some p =>
        let a ← mldsa.ring.centred p.c
        ok (some ({ offset := p.offset, w1 := p.w1, ctilde := p.hash, c := a } : group.Pick)))
      ⦃ r => Option.Rel (IsPick g.τ) r (g.steer (bytes mu.val) W) ⦄ := by
  obtain ⟨hl, hr, rfl⟩ := hw
  refine spec_bind (Tight.steer_at hX.steer t hid mu w (r := ⟨.stock, 0, 0, 0, 0, 0, g.τ.row.hid, 0, 0, [], 0, []⟩) ht hh small hl hr)
    fun o ho => ?_
  have e : g.steer (bytes mu.val) (fqs 6 w.val) = (AllLive.Tie.steerAt fips ⟨.stock, 0, 0, 0, 0, 0, g.τ.row.hid, 0, 0, [], 0, []⟩ g.A g.t
      (bytes mu.val) (fqs 6 w.val)).map fun p => ⟨p.C.shift, p.C.w1 p.j, p.ct, p.c⟩ := by
    simp only [Group.steer, AllLive.Tie.steerAt, if_pos hf, Option.map_map, AllLive.Tie.pickedAt, Function.comp_def]
  rw [e]
  generalize hs : AllLive.Tie.steerAt _ _ _ _ _ _ = y at ho
  cases ho with
  | none => exact (spec_ok _).2 .none
  | @some p y h =>
    refine spec_bind (AllLive.Tie.Steer.centred_chal p.c h.c.1) fun a ha => (spec_ok _).2 (.some ?_)
    have ec : pz a = y.c := by rw [← h.c.2]; exact funext ha
    have sh := AllLive.Tie.steerAt_short hs
    refine ⟨h.offset, ⟨h.w1.1, h.w1.2.1, fun i => ?_⟩, h.hash, ⟨ec, chal_of (ec ▸ sh.1) (ec ▸ sh.2)⟩,
      fun _ => (AllLive.Tie.steerAt_some hs).2.2.2⟩
    have := congrArg (fun v => v[i.divNat][i.modNat]) h.w1.2.2
    simp only [Refine.Mldsa.vi, Refine.Mldsa.ri, AllLive.Tie.polys, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
      AllLive.Tie.Steer.pair_self] at this
    exact_mod_cast this
theorem wide_steer (hX : Computes φ) {g : Group} (hf : g.τ.form ≠ .three) {t : rime.steer.Table}
    (ht : Rime.Tie.IsTable t g.A g.t) (hid : U64) (hh : hid.val = g.τ.row.hid) (small : g.τ.row.hid < 2 ^ 15)
    (mu : Array U8 64#usize) (w : Slice SignedPoly) {W : Vec 6 Fq} (hw : Rime.Tie.IsVq 6 w.val W) :
    ogive.rime.parts.steer 65#u8 t hid mu w ⦃ r => Option.Rel (fun (x : rime.parts.Pick) (p : Pick) => x.shift.val = p.offset.val ∧
      x.w1.val.length = 6 ∧ (∀ i : Fin (6 * 256), coef x.w1.val i = (p.w1 i).val) ∧ bytes x.ctilde.val = p.ctilde ∧
      x.ctilde.val.length = 48 ∧ pz x.c = p.c ∧ Chal 49 x.c) r (g.steer (bytes mu.val) W) ⦄ := by
  unfold ogive.rime.parts.steer
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.steer_spec hX.rime l t hid _ _ mu w hl ht (by omega) hl.filter rfl hw)
    fun o ho => ?_
  have hF : Rime.Tie.hashAt (shakes φ) = fips := by funext y i; simp [Rime.Tie.hashAt, Rime.Encoding.Stream.cut, fips, Shake.h]
  rw [hF, hh, Rime.Tie.steerAt] at ho
  have e : g.steer (bytes mu.val) W = (Rime.Tie.chosen fips g.A g.t g.τ.row.hid (bytes mu.val) W).map fun j =>
      ⟨(Rime.cells g.A g.τ.row.hid W).shift, (Rime.cells g.A g.τ.row.hid W).w1 j,
        (Rime.Tie.pickOf fips (bytes mu.val) ((Rime.cells g.A g.τ.row.hid W).w1 j)).ctilde,
        (Rime.Tie.pickOf fips (bytes mu.val) ((Rime.cells g.A g.τ.row.hid W).w1 j)).c⟩ := by
    simp only [Group.steer, Rime.Tie.chosen, if_neg hf, Rime.Tie.pickOf]
  rw [e]
  generalize Rime.Tie.chosen _ _ _ _ _ _ = y at ho
  generalize Rime.cells _ _ _ = C at ho
  cases y with
  | none => cases ho; exact (spec_ok _).2 .none
  | some j =>
    cases ho with
    | @some p _ h =>
      obtain ⟨l1, j', h1, h2⟩ := h.w1
      have := h.c.2
      simp only [Rime.admissible, Bool.and_eq_true, decide_eq_true_eq, ← h.c.1] at this
      have e1 : C.w1 j = C.w1 j' := w1Encode_injective (List.append_cancel_left h2)
      have ch : Chal 49 p.c := ⟨this.1.1, this.1.2.le⟩
      have ec := h.c.1
      refine (spec_ok _).2 (.some ⟨h.shift, l1, fun i => (h1 i).trans (by simp only [e1]), h.ctilde.1, h.ctilde.2, ?_, ch⟩)
      dsimp only
      rw [ec]
@[step] theorem steer_spec (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup x g) (mu : Array U8 64#usize) (w : Slice Poly)
    {W : Vec 6 Fq} (hw : IsImage w.val W) :
    group.Group.steer x mu w ⦃ r => Option.Rel (IsPick g.τ) r (g.steer (bytes mu.val) W) ⦄ := by
  obtain ⟨a, t0, ha, l0, e0, hs⟩ := hg.steering
  have hh := hg.terms.row.fields.2.2.2.2.2.1
  have small := hg.terms.row.tame.hid
  unfold group.Group.steer
  cases c : x.steering with
  | Tight t =>
    rw [c] at hs
    obtain ⟨B, hB, eB⟩ := ha
    have := AllLive.Tie.Steer.table_spec a t0 (key := g.t) hB l0 fun p => congrFun e0 p
    rw [hs.2, spec_ok, eB] at this
    exact tight_steer hX hs.1 this _ hh small mu w hw
  | Wide t =>
    rw [c] at hs
    have := Rime.Tie.table_spec a t0 ha.rime.columns l0 e0
    rw [hs.2, spec_ok] at this
    obtain ⟨hl, hr, rfl⟩ := hw
    refine spec_bind (signed_spec w) fun v ⟨v1, v2⟩ => ?_
    have cv (i : ℕ) (hi : i < 256 * 6) : coef v.val i = word w.val i ∧ word w.val i < q := by
      have lt : word w.val i < q := hr.2 _ (by omega) _ (by omega)
      refine ⟨?_, lt⟩
      obtain ⟨z, e, hz⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I32 ((w.val[i / 256]!).val[i % 256]!)
        (by unfold word at lt; simp only [q] at lt; scalar_tac))
      simp only [lift, ok.injEq] at e
      rw [coef, co1, v2 _ (by omega) _ (by omega), e, hz]; rfl
    refine spec_bind (wide_steer hX hs.1 this _ hh small mu _ (W := fqs 6 w.val) ⟨by rw [deref_val, v1, hl], ?_, ?_⟩) fun o ho => ?_
    · rw [deref_val]
      exact Rime.Tie.in_iff.2 fun i hi => by have := cv i (by omega); omega
    · rw [deref_val]
      exact funext fun i => by rw [vq, (cv i (by have := i.isLt; omega)).1]; simp [fqs]
    generalize g.steer _ _ = y at ho
    cases ho with
    | none => exact (spec_ok _).2 .none
    | @some p y h =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨s, es⟩
      · simp [h5]
      refine spec_bind (unsigned_spec _) fun u ⟨u1, u2⟩ => (spec_ok _).2 (.some ?_)
      rw [deref_val] at u1 u2
      have cu (i : Fin (6 * 256)) : word u.val i.val = (y.w1 i).val := by
        have lt := ZMod.val_lt (y.w1 i)
        have := h3 i
        rw [word, u2 _ (by have := i.isLt; omega) _ (by omega), IScalar.hcast_val_eq]
        rw [coef, co1] at this
        rw [this, Int.emod_eq_of_lt (by omega) (by show _ < (2 : ℤ) ^ 32; omega)]; rfl
      refine ⟨h1, ⟨u1.trans h2, ⟨(u1.trans h2).ge, fun l hl k hk => ?_⟩, cu⟩, ?_, ⟨h6, h7⟩, fun f => absurd f hs.1⟩
      · have := cu ⟨256 * l + k, by omega⟩
        rw [word, show (256 * l + k) / 256 = l by omega, show (256 * l + k) % 256 = k by omega] at this
        rw [this]; exact ZMod.val_lt _
      · rw [Array.from_slice_val _ _ (by rw [es, deref_val]; exact h5), es, deref_val, h4]
end Refine.Ogive
