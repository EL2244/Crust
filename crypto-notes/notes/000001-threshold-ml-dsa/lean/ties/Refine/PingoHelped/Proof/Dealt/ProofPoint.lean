import Refine.PingoHelped.Proof.Dealt.ProverParts
/-! # A checker's point of a proof -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open AdjoinRoot (of)
open dealt ControlFlow

namespace Pt
variable (hw : Words64)
include hw
theorem body_points {A st b y} {μ : Slice fp.Fp} {u} (hA : IsPublic A st) (hb : IsBody b y) (hu : AreFp μ.val u) (lu : u.length = 462) :
    let x := List.zipWith (· + ·) y.masked u
    Runs (relation.Body.points b st μ) (gaps "pingo/dealt-rows" (opening A (y.bytes.take 3090)) ((y.bytes.drop 3090).take 960)
      ((List.range 291).map fun i => x[i]! - centre i) (x.drop 309) y.sums) fun r g =>
      AreFp r.1.val.val x ∧ bytes r.2.1.val = g.1 ∧ AreFp r.2.2.val.val g.2 ∧ g.2.length = 96 := by
  intro x
  obtain ⟨e1, e2, e3, -, e5⟩ := hb
  obtain ⟨l1, l2, l3, -⟩ := body_facts e5
  have l1 : b.bytes.val.length = 4980 := by rw [← bytes_length, e1, l1]; rfl
  have := @usize_big
  have EN : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  have WR : relation.at.WRAP.val = 291 := by simp [relation.at.WRAP]
  have RO : relation.at.ROWS.val = 309 := by simp [relation.at.ROWS]
  have BY : fp.BYTES.val = 10 := by simp [fp.BYTES]
  have lx : x.length = 405 := by simp only [x, List.length_zipWith]; omega
  unfold relation.Body.points
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (P₀ := fun r => r.1 = b ∧ AreFp r.2.val.val x) ?_ ?_)
  · unfold relation.Body.points_loop0
    refine append_loop _ (fun i => y.masked[i]! + u[i]!) _ _ _ rfl ?_ ?_
    · intro i it it' o hi en ho
      simp only [relation.Body.points_loop0.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with vec_get e2 i _ rfl (by omega) as ⟨f, hf⟩
      step with slice_get hu i _ rfl (by omega) as ⟨f1, h1⟩
      step with fadd hw hf h1 as ⟨f2, h2⟩
      step with vec_push ho h2 (by simp; omega) as ⟨o', h'⟩
      exact ⟨_, rfl, h'⟩
    · intro it it' o en ho
      simp only [relation.Body.points_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      rwa [show x = (List.range relation.ENTRIES.val).map fun i => y.masked[i]! + u[i]! from List.ext_getElem (by simp [lx, EN]) fun j h1 h2 => by
        simp [x, List.getElem?_eq_getElem (show j < y.masked.length by omega), List.getElem?_eq_getElem (show j < u.length by omega)]]
  rintro ⟨b', x1⟩ ⟨eb, hx⟩
  dsimp only at hx eb
  subst b'
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (P₀ := fun r => AreFp r.val.val ((List.range 291).map fun i => x[i]! - centre i)) ?_ fun sh hsh => ?_)
  · unfold relation.Body.points_loop1
    refine append_loop _ (fun i => x[i]! - centre i) _ _ _ rfl ?_ ?_
    · intro i it it' o hi en ho
      simp only [relation.Body.points_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
      step with vec_get hx i _ rfl (by omega) as ⟨f, hf⟩
      step with Pr.centre_spec' i as ⟨c, hc⟩
      have bc : 0 ≤ centre i.val ∧ centre i.val ≤ 2 ^ 18 := by unfold centre; split_ifs <;> omega
      step with fsmall hw (IScalar.hcast .U64 c) (centre i.val) (by rw [uc _ (by omega) (by omega) (by decide), hc]) as ⟨f1, h1⟩
      step with fsub hw hf h1 as ⟨f2, h2⟩
      step with vec_push ho h2 (by simp; omega) as ⟨o', h'⟩
      exact ⟨_, rfl, h'⟩
    · intro it it' o en ho
      simp only [relation.Body.points_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, WR ▸ ho⟩
  refine Runs.step ?_
  step as ⟨cut, ec⟩
  rw [BY, RO] at ec
  refine Runs.step ?_
  step as ⟨fin, ef⟩
  rw [BY, EN] at ef
  refine Runs.step ?_
  step as ⟨s, es, ls⟩
  have vs : bytes s.val = y.bytes.take 3090 := by rw [es, ← e1, ← bytes_take]; simp [List.slice, ec]
  refine Runs.step (spec_mono (opening_spec hA s (by simp only [Short]; omega)) fun fixed hf => ?_)
  refine Runs.step ?_
  step as ⟨s1, es1, ls1⟩
  have vs1 : bytes s1.val = (y.bytes.drop 3090).take 960 := by rw [es1, ← e1, ← bytes_drop, ← bytes_take]; simp [List.slice, ec, ef]
  refine Runs.step ?_
  have lx1 := hx.length_eq
  step as ⟨s3, es3, _⟩
  rw [← vs, ← vs1, ← e3, ← Option.map_id_apply (x := gaps ..), ← deref_val b.sums]
  refine Runs.map (gaps_runs hw hf s1 (by omega) _ (by rw [deref_val]; exact hsh) (by rw [es3, RO]; exact List.forall₂_drop 309 hx) (by simp)
    (by rw [List.length_drop]; omega) (by have := congrArg List.length e3; simp only [ints_length] at this; simp only [Slice.length, deref_val]; omega)) ?_
  rintro ⟨h, g⟩ z - q
  exact (spec_ok _).2 ⟨hx, q⟩
theorem proof_point {n A a st b y} {μ κ tw : Slice fp.Fp} {u k t} (hu : AreFp μ.val u) (hk : AreFp κ.val k) (ht : AreFp tw.val t) (lk : k.length = 128)
    (hn : IsNumbers n a) (hA : IsPublic A st) (hb : IsBody b y) (lu : u.length = 462) (lt : t.length = 13) :
    Runs (relation.point a st b μ κ tw) (pointOf n A y u k t) IsK := by
  have := @usize_big
  obtain ⟨e1, -, -, e4, e5⟩ := id hb
  obtain ⟨l1, l2, -, l4, -⟩ := body_facts e5
  have l1 : b.bytes.val.length = 4980 := by rw [← bytes_length, e1, l1]; rfl
  have EN : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  have BY : fp.BYTES.val = 10 := by simp [fp.BYTES]
  have FO : relation.FOLD.val = 19 := by simp [relation.FOLD]
  have RO : relation.rule.ROWS.val = 29 := by simp [relation.rule.ROWS]
  have LE : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  unfold relation.point pointOf
  refine Runs.bind (body_points hw hA hb hu lu) ?_
  rintro ⟨x, h, g⟩ gp - ⟨hx, hh, hg, lg⟩
  dsimp only at hx hh hg
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Runs.step (spec_mono (P₀ := fun s => bytes s.val = (y.bytes.drop 4050).take 360 ∧ s.length = 360) ?_ fun s ⟨vs, ls⟩ => ?_)
  · unfold relation.Body.impl.sums
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    rw [BY, EN] at ei ei1
    step with proof_scale as ⟨c, hc⟩
    step with scale_len_spec hc as ⟨i2, ei2⟩
    have : i2.val = 360 := ei2
    step as ⟨i3, ei3⟩
    step as ⟨s, es, ls⟩
    exact ⟨by rw [es, ← e1, ← bytes_drop, ← bytes_take, List.slice, show i.val = 4050 by omega, show i3.val - 4050 = 360 by omega], by omega⟩
  rw [← hh, ← vs]
  refine Runs.bind (proof_weights hw h s (by simp only [Short]; omega)) ?_
  rintro ⟨h1, γ⟩ w - ⟨q1, q2, q3⟩
  dsimp only at q1 q2
  simp only [uncurry_apply_pair]
  unfold relation.MASKS
  simp only [bind_assoc]
  refine Runs.step ?_
  step as ⟨j, ej⟩
  refine Runs.step ?_
  step as ⟨j1, ej1⟩
  refine Runs.step ?_
  step as ⟨j2, ej2⟩
  refine Runs.step (spec_mono (kat hw hu j2 459 (by omega) (by omega)) fun e he => ?_)
  generalize hX : List.zipWith (· + ·) y.masked u = X at hx ⊢
  have lX : X.length = 405 := by rw [← hX, List.length_zipWith]; omega
  refine Runs.step (spec_mono (claim_spec hw (γ := w.2) (u := X) hn hA (by rw [deref_val]; exact q2) (by rw [deref_val]; exact hx) hk ht he (by omega) (by omega) lk lt)
    fun c ⟨hc, c1, c2⟩ => ?_)
  have lγ := q2.length_eq
  refine Runs.step ?_
  step as ⟨s3, es3, _⟩
  refine Runs.step (spec_mono (less_spec hw hc (γ := w.2.drop 29) (w := gp.2) (by rw [es3, RO]; exact List.forall₂_drop 29 q2) (by rw [deref_val]; exact hg)
    (by rw [List.length_drop]; omega)) fun c' hc' => ?_)
  have lμ := hu.length_eq
  refine Runs.step ?_
  step as ⟨s6, es6, _⟩
  rw [← q1, ← LE]
  exact (folds' hw _ _ (by unfold relation.FOLDING; exact named _ (by simp)) relation.LEVELS c' _ h1 s6 (u.drop 405) (by omega) hc'
    (by rw [es6, EN]; exact List.forall₂_drop 405 hu) (by rw [List.length_drop]; omega) (by rw [LE]; exact c1.le.trans (by norm_num))
    (by rw [LE]; exact c2.le.trans (by norm_num))).2 _ _ _ _ _ (by rw [deref_val]; exact e4) (by omega) rfl
end Pt

end Refine.PingoHelped.Dealt
