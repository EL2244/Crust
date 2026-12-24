import Refine.MoulinBlock.Statement.Code
import Refine.MoulinUnaided.Proof.Lifting
import Refine.MoulinUnaided.Proof.OpenW
import Refine.MoulinUnaided.Proof.OpenV
import Refine.MoulinUnaided.Proof.CoreGauss
/-! # Lifting and the online rounds at the sets of blocks -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open _root_.MoulinUnaided hiding Fetched Slot packed
open Refine.MoulinUnaided hiding ParamsAre LoadedIs settingOf OpenV OpenCheck Lifting rowOf openV openCheck lifting
open _root_.Block (Fetched packed)
open MoulinTracked.Signer (Slot)

theorem exists_set (k : Size) : ∃ p, MoulinUnaided.ParamsAre p k := by
  cases k
  · have : moulin_core.params.FIPS_SMALL ⦃ _ => True ⦄ := by
      unfold moulin_core.params.FIPS_SMALL moulin_core.gauss.Gaussian.plus; step*
    exact (spec_imp_exists this).imp fun _ h => h.1
  · have : moulin_core.params.FIPS_LARGE ⦃ _ => True ⦄ := by
      unfold moulin_core.params.FIPS_LARGE moulin_core.gauss.Gaussian.plus; step*
    exact (spec_imp_exists this).imp fun _ h => h.1
/-- A set of blocks is the set of a batch with another number and the kit's window. -/
theorem base {p k} (h : ParamsAre p k) : ∃ b i w, MoulinUnaided.ParamsAre b k ∧ p = { b with id := i, window := w } ∧
    nats w.val = [(rowOf k).lo, (rowOf k).hi] := by
  obtain ⟨b, hb⟩ := exists_set k
  cases k
  · unfold ParamsAre moulin_block.suite.SMALL at h
    rw [show moulin_core.params.FIPS_SMALL = ok b from hb, bind_tc_ok] at h
    exact ⟨b, _, _, hb, (Result.ok_injective h).symm, rfl⟩
  · unfold ParamsAre moulin_block.suite.LARGE at h
    rw [show moulin_core.params.FIPS_LARGE = ok b from hb, bind_tc_ok] at h
    exact ⟨b, _, _, hb, (Result.ok_injective h).symm, rfl⟩
theorem exists_params (k : Size) : ∃ p, ParamsAre p k := by
  obtain ⟨b, hb⟩ := exists_set k
  cases k
  · unfold ParamsAre moulin_block.suite.SMALL
    rw [show moulin_core.params.FIPS_SMALL = ok b from hb, bind_tc_ok]; exact ⟨_, rfl⟩
  · unfold ParamsAre moulin_block.suite.LARGE
    rw [show moulin_core.params.FIPS_LARGE = ok b from hb, bind_tc_ok]; exact ⟨_, rfl⟩
theorem admitted_spec {p k} (h : ParamsAre p k) {v : U64} {x : Fp} (hv : Word v x) :
    moulin_core.statistic.admitted p v ⦃ a => ∀ j < 120, (a.val[j]! = true ↔ Admitted (rowOf k) x j) ⦄ := by
  obtain ⟨b, i, w, hb, rfl, hw⟩ := base h
  have is : Refine.Moulin.Gate.RowIs { b with id := i, window := w }
      ⟨k.row.g₁, k.row.g₂, 0, 0, 0, 0, (rowOf k).lo, (rowOf k).hi, 122, (0, 0), (0, 0)⟩ := And.intro (row_is hb).1 hw
  exact Refine.Moulin.Gate.admitted_spec is hv
/-- The factors of v read the scales alone. -/
theorem vCoef_row (k : Size) : vCoef (rowOf k) = vCoef k.row := by
  funext c d x; rcases x with (x | x) | x | x | x <;> rfl
theorem vConst_row (k : Size) : vConst (rowOf k) = vConst k.row := by funext c d; rw [vConst, vCoef_row]; rfl
/-- One attempt of a block, as each attempt of a batch. -/
def single [Grade] (me : Fetched) (a : Slot) : _root_.MoulinUnaided.Fetched :=
  ⟨me.keying, (me.batch.1, me.batch.2.1, fun _ => me.batch.2.2 a), me.wide, (fun _ => me.pads.1 a, me.pads.2), fun _ => me.dithers a,
    me.dealt, fun _ => me.pub a⟩

theorem scale_up_same (b : moulin_core.params.Params) (i w x pad) :
    batch.lifting.scale_up x pad { b with id := i, window := w } = batch.lifting.scale_up x pad b := rfl
theorem hide_same (b : moulin_core.params.Params) (i w) :
    batch.lifting.hide_commitment { b with id := i, window := w } = batch.lifting.hide_commitment b := by
  funext m r z e e'; unfold batch.lifting.hide_commitment; simp only [scale_up_same]
theorem attempt_same (b : moulin_core.params.Params) (i w) :
    batch.lifting.attempt { b with id := i, window := w } = batch.lifting.attempt b := by
  funext r y s; unfold batch.lifting.attempt; simp only [scale_up_same]
theorem loaded_same (k) (b p : moulin_core.params.Params) (s) :
    batch.lifting.loaded k p s = batch.lifting.loaded k b s >>= fun l => ok { l with params := p } := by
  unfold batch.lifting.loaded
  simp only [Std.lift, alloc.vec.Vec.deref_mut, LawfulMonad.bind_assoc, bind_tc_ok]
  refine bind_congr fun _ => bind_congr fun _ => ?_
  show (_ >>= _) = (_ >>= _) >>= _
  simp only [LawfulMonad.bind_assoc, bind_tc_ok]
variable [X : Ext]
theorem open_v_same (s) (l : online.Loaded) (b : moulin_core.params.Params) (i w mu v) :
    online.open_v s { l with params := { b with id := i, window := w } } mu v = online.open_v s { l with params := b } mu v := rfl

theorem lifting : Lifting := fun {g} me party first pk d dw a params hk => by
  obtain ⟨b, i, w, hb, rfl, -⟩ := base hk
  have h := MoulinUnaided.lifting (single me a) party first g.size pk d dw 0 b hb
  refine ⟨hide_same b i w ▸ h.1, attempt_same b i w ▸ h.2.1, fun key sums hkey hs => ?_⟩
  rw [loaded_same key b]
  exact spec_bind (h.2.2 key sums hkey hs) fun l hl => (spec_ok _).2 ⟨hl.key, hl.table, hk, hl.slots, hl.gram⟩
theorem openV : OpenV := fun H hH c s l mu v W hs hl hv => by
  obtain ⟨b, i, w, hb, e, -⟩ := base hl.params
  have h := MoulinUnaided.openV H hH c s { l with params := b } mu v W hs ⟨hl.key, hl.table, hb, hl.slots, hl.gram⟩ hv
  rw [← open_v_same s l b i w, ← e] at h
  simpa only [Attempt.openV, vCoef_row, vConst_row] using h
omit X in
theorem admitted_factors {ρ : Row} {a : Array Bool 120#usize} {x : Fp}
    (ha : ∀ j < 120, (a.val[j]! = true ↔ Admitted ρ x j)) (s : alloc.vec.Vec moulin_core.field.F3) (hs : s.val = []) :
    online.open_check_loop ⟨0#usize, moulin_core.dist.CELLS⟩ a s ⦃ f =>
      Elts f.val fun j : Fin 120 => open Classical in if Admitted ρ x j.val then 1 else 0 ⦄ := by
  unfold online.open_check_loop
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ cells_val hs
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.elts
  · simp only [online.open_check_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    have iff := ha i lt
    rw [getElem!_pos a.val i.val (by simpa using lt), ← hb] at iff
    split
    · refine spec_bind f3_one fun f hf => ?_
      exact spec_bind (alloc.vec.Vec.push_spec p f (by scalar_tac)) fun p' hp' =>
        (spec_ok _).2 ⟨p', f, rfl, hp', hf.congr (if_pos (iff.1 ‹_›)).symm⟩
    · exact spec_bind (alloc.vec.Vec.push_spec p _ (by scalar_tac)) fun p' hp' =>
        (spec_ok _).2 ⟨p', _, rfl, hp', f3_zero.congr (if_neg fun c => ‹¬ _› (iff.2 c)).symm⟩
  · simp only [online.open_check_loop.body, e, bind_tc_ok]; rfl
theorem openCheck : OpenCheck := by
  intro c H mu W' p s params v v' hs hp hv
  obtain ⟨C, hC, cell⟩ := hs.cells
  obtain ⟨T, f, hT, key, dual⟩ := hs.v
  obtain ⟨S, hS, -, phi⟩ := hs.last.cover
  unfold online.open_check
  refine spec_bind (admitted_spec hp hv) fun a ha => ?_
  refine spec_bind (admitted_factors ha _ rfl) fun fs hfs => ?_
  refine spec_bind f3_one fun one h1 => ?_
  refine spec_bind (f3_neg h1) fun neg hn => ?_
  simp only [Std.lift, bind_tc_ok, secret_deref, secret_new]
  refine spec_bind (combine_spec hC (y₀ := fun _ => -1)
    (a := fun _ j => open Classical in if Admitted (rowOf c.k) v' j.val then 1 else 0) (c := (Array.make 1#usize [neg]).to_slice)
    (by rw [Array.val_to_slice]; exact List.Forall₂.cons hn .nil) (hfs.congr (funext fun j =>
      congrArg (fun k : Fin 120 => open Classical in if Admitted (rowOf c.k) v' k.val then (1 : F) else 0)
        (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm : j = Fin.modNat (m := 1) j)))) fun acc hacc => ?_
  refine spec_bind (element_spec (l := s.w_check.deref) (i := 0#usize) (by rw [deref_val]; exact hs.w) (by decide)) fun d1 h1 => ?_
  replace h1 := h1.congr (group_coords _)
  refine spec_bind (check_spec hT (x := ![v', 0, 0]) (by
    have := Elt.of_words hv fp_zero fp_zero
    rwa [Elt, LinearEquiv.apply_symm_apply, ← Array.val_to_slice] at this)) fun d2 h2 => ?_
  refine spec_bind (f3_add h1 h2) fun d3 h3 => ?_
  refine spec_bind (check_zero_spec hacc) fun d4 h4 => ?_
  refine spec_bind (f3_add h3 h4) fun δ hδ => ?_
  refine spec_bind (rows_mask hS (r := 0#usize) (k := 0#usize) (by simp) (by simp)) fun m0 g0 => ?_
  refine spec_bind (rows_mask hS (r := 1#usize) (k := 0#usize) (by simp) (by simp)) fun m1 g1 => ?_
  refine spec_bind (rows_mask hS (r := 2#usize) (k := 0#usize) (by simp) (by simp)) fun m2 g2 => ?_
  have hφ : Elt (Array.make 3#usize [m0, m1, m2]) c.a.rows.2.1 :=
    Elt.make (g0.congr (phi 0).symm) (g1.congr (phi 1).symm) (g2.congr (phi 2).symm)
  refine spec_bind (f3_sub hδ hφ) fun r hr => (spec_ok _).2 ⟨⟨hs.pick, hs.last⟩, hr.congr ?_⟩
  unfold Attempt.openCheck Shares.masked
  rw [sum_rows]
  refine congrArg (· - c.a.rows.2.1) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_)
  · have g : group (m := 3 * 1) ![v', 0, 0] (0 : Fin 1) = el v' := by
      refine coords.injective (funext fun a => ?_)
      rw [coords_group _ a (by omega), el, coords_algebraMap]; exact congrArg _ (Fin.ext (by simp))
    rw [Fin.sum_univ_one, held_check, g]
    simp only [Claim.check, attemptClaims, vCoef_row, vConst_row, dual, ← key, el, map_sub]
    rfl
  · rw [Fin.sum_univ_one, held_check, cell, neg_neg]; exact check_inst _ _ _ _
/-- The two dithers of a set, from four unread streams. -/
theorem dither_sample {p k} (hp : ParamsAre p k) {s : Array moulin_core.hash.Stream 4#usize} {f : ℕ → Wire.Stream}
    (hs : s.val = (List.range 4).map fun j => moulin_core.hash.opened 136#usize (f j)) :
    (∃ g, p.dithers.index_usize 0#usize = ok g ∧ moulin_core.gauss.sample s g 1280#usize ⦃ v =>
      IntsAre v.val (fun i : Fin (5 * 256) => Wire.wideDraw k.row.d₁ f i) ∧ size (fun i : Fin (5 * 256) => Wire.wideDraw k.row.d₁ f i) ≤ 2 ^ 62 ⦄) ∧
    ∃ g, p.dithers.index_usize 1#usize = ok g ∧ moulin_core.gauss.sample s g 1536#usize ⦃ v =>
      IntsAre v.val (fun i : Fin (6 * 256) => Wire.wideDraw k.row.d₂ f i) ∧ size (fun i : Fin (6 * 256) => Wire.wideDraw k.row.d₂ f i) ≤ 2 ^ 62 ⦄ := by
  obtain ⟨b, i, w, hb, rfl, -⟩ := base hp
  exact Wire.dither_sample (p := b) hb hs
end Refine.MoulinBlock
