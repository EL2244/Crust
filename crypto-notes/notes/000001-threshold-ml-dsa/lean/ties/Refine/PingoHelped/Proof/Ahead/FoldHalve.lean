import Refine.PingoHelped.Proof.Ahead.Defs
import Refine.PingoHelped.Proof.Low
/-! # Helpers ahead: halvings on any count of levels -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead field ControlFlow
open Folding (Triple)
open Refine.Pingo.Cl (V push_is small_is signed_is neg_is grow)

/-- c holds the triple t, which is zero from place m on. -/
def Spans (c : relation.Claim) (t : Triple F) (m : ℕ) : Prop := c.x.val.length = m ∧ c.y.val.length = m ∧ Upto c.x.val m t.X ∧ Upto c.y.val m t.Y ∧
  Is c.z t.Z ∧ ∀ i, m ≤ i → t.X i = 0 ∧ t.Y i = 0
theorem spans_of {c t} (h : IsClaim c t) : Spans c t 437 := by
  obtain ⟨x, y, cx, cy, lx, ly, ex, ey, cz⟩ := h
  have up : ∀ {l u} {U : ℕ → F}, Holds l u → u.length = 437 → (∀ i, U i = u.getD i 0) → Upto l 437 U := fun {l u U} h lu e =>
    (lu ▸ h.upto).congr le_rfl fun i hi => by rw [e, List.getD_eq_getElem _ _ (by omega), getElem!_pos u i (by omega)]
  exact ⟨cx.length.trans lx, cy.length.trans ly, up cx lx ex, up cy ly ey, cz, fun i hi => by
    rw [ex, ey, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; exact ⟨rfl, rfl⟩⟩
theorem upto_holds {l n} {X : ℕ → F} (h : Upto l n X) (hl : l.length = n) : Holds l ((range n).map X) :=
  Upto.holds (X := X) (by simpa using h) (by simpa using hl) fun i hi => by simp
theorem holds_upto {l n} {X : ℕ → F} (h : Holds l ((range n).map X)) : l.length = n ∧ Upto l n X :=
  ⟨by simpa using h.length, (show Upto l n _ by simpa using h.upto).congr le_rfl fun i hi => by simp [hi]⟩
theorem Spans.claim {c t} (h : Spans c t 437) : IsClaim c t := by
  obtain ⟨lx, ly, ux, uy, cz, z⟩ := h
  have e : ∀ {U : ℕ → F}, (∀ i, 437 ≤ i → U i = 0) → ∀ i, U i = ((range 437).map U).getD i 0 := fun {U} z i => by
    by_cases c : i < 437
    · simp [List.getD_eq_getElem?_getD, c]
    · rw [List.getD_eq_default _ _ (by simp; omega), z i (by omega)]
  exact ⟨_, _, upto_holds ux lx, upto_holds uy ly, by simp, by simp, e fun i hi => (z i hi).1, e fun i hi => (z i hi).2, cz⟩

theorem fold_named : Named fold.LABEL "pingo/fold" := by
  unfold fold.LABEL; exact named _ (by simp)
theorem ofFn_read (f : Flow) : ofFn (fix 64 (Mldsa.read f 0 64)) = Mldsa.read f 0 64 := by
  have h : (Mldsa.read f 0 64).length = 64 := by simp [Mldsa.read]
  generalize Mldsa.read f 0 64 = l at h
  exact List.ext_getElem (by simp [h]) fun i _ b => by rw [List.getElem_ofFn]; simp [fix, List.getD_eq_getElem?_getD, b]
theorem level_is (hw : Words64) (l : Usize) (hl : l.val < 255) (h : Digest) {a b x y} (ha : Is a x) (hb : Is b y) :
    fold.level l h a b ⦃ c h' => Is c (level l.val (bytes h.val) x y).2 ∧ bytes h'.val = (level l.val (bytes h.val) x y).1 ⦄ := by
  have e : fold.level l h a b = relation.level l h a b := by unfold fold.level relation.level fold.LABEL relation.LABEL; rfl
  rw [e]
  refine spec_mono (level_spec (laws hw) l hl h ha hb) fun ⟨c, g⟩ ⟨h1, h2⟩ => ?_
  simp only [lvl, folds, ofFn_dig] at h1 h2
  refine ⟨h1, ?_⟩
  show bytes g.val = _
  rw [← ofFn_dig g, h2]
  exact ofFn_read _
theorem pow_spec (n : Usize) (hn : n.val ≤ 9) : 1#usize <<< n ⦃ w => w.val = 2 ^ n.val ⦄ := by
  step as ⟨w, hw⟩
  · rcases System.Platform.numBits_eq with e | e <;> omega
  · have : 2 ^ n.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hn
    rw [hw, Nat.shiftLeft_eq, Usize.size, Usize.numBits, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> simp <;> omega
theorem shr_spec {n : ℕ} (w j : Usize) (hw : w.val = 2 ^ n) (hn : n ≤ 9) (hj : j.val ≤ n) : w >>> j ⦃ m => m.val = 2 ^ (n - j.val) ⦄ := by
  step as ⟨m, hm⟩
  · rcases System.Platform.numBits_eq with e | e <;> omega
  · rw [hm, hw, Nat.shiftRight_eq_div_pow, Nat.pow_div hj (by norm_num)]
theorem resize_is {v : V} {m X} (hl : v.val.length = m) (h : Upto v.val m X) (z : ∀ i, m ≤ i → X i = 0) (w : Usize) (hw : m ≤ w.val) :
    alloc.vec.Vec.resize Fe.Insts.CoreCloneClone v w Fe.ZERO ⦃ r => Upto r.val w.val X ⦄ := by
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone v w Fe.ZERO rfl as ⟨r, hr⟩
  rw [hr]
  refine (upto_resize (upto_holds h hl) w.val (by simpa)).2.congr le_rfl fun i _ => ?_
  by_cases c : i < m
  · simp [List.getD_eq_getElem?_getD, c]
  · rw [List.getD_eq_default _ _ (by simp; omega), z i (by omega)]

theorem halve_any (hw : Words64) {c t m} (hc : Spans c t m) (n : ℕ) (hn : n ≤ 9) (hm : m ≤ 2 ^ n) (h : Digest) (masks : Slice Fe) {μ : List F}
    (um : Upto masks.val (2 * n) (μ[·]!)) (lm : masks.length = 2 * n) :
    fold.halve c h masks ⦃ y => Holds y.val (halved μ n 0 t.X t.Y (bytes h.val)) ⦄ := by
  obtain ⟨lx, ly, ux, uy, -, z⟩ := hc
  unfold fold.halve
  have := @usize_big
  step as ⟨lv, hlv⟩
  have hlv : lv.val = n := by rw [hlv]; simp [lm]
  step with pow_spec lv (by omega) as ⟨w, hw'⟩
  rw [hlv] at hw'
  step as ⟨i2, _⟩
  step with resize_is lx ux (fun i hi => (z i hi).1) w (by omega) as ⟨v, hv⟩
  step with resize_is ly uy (fun i hi => (z i hi).2) w (by omega) as ⟨v1, hv1⟩
  rw [hw'] at hv hv1
  refine spec_bind (Pₘ := fun r => ∃ X' pre, Upto r.1.val 1 X' ∧ halved μ n 0 t.X t.Y (bytes h.val) = pre ++ [X' 0] ∧ pre.length = 2 * n ∧
    Holds r.2.val pre) ?_ ?_
  · unfold fold.halve_loop0
    refine index_loop _ (fun k (s : V × V × Digest × V) => ∃ X' Y' pre, Upto s.1.val (2 ^ (n - k)) X' ∧ Upto s.2.1.val (2 ^ (n - k)) Y' ∧
      halved μ n 0 t.X t.Y (bytes h.val) = pre ++ halved μ (n - k) k X' Y' (bytes s.2.2.1.val) ∧ pre.length = 2 * k ∧ Holds s.2.2.2.val pre)
      _ _ _ _ (by simp) ⟨t.X, t.Y, [], hv, hv1, rfl, rfl, by simp [Holds, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rintro i it it' ⟨a, b, g, o⟩ hi e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      dsimp only at ha hb he ho
      rw [hlv] at hi
      obtain ⟨k, ek⟩ : ∃ k, n - i.val = k + 1 := ⟨n - i.val - 1, by omega⟩
      simp only [fold.halve_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step with shr_spec w j hw' hn (by omega) as ⟨q, hq⟩
      rw [show n - j.val = k by omega] at hq
      rw [ek, pow_succ', ← hq] at ha hb
      rw [show @fold.halve_loop0_loop0 = @relation.fold_down_loop0_loop0 from rfl]
      step with sums_spec q ha hb as ⟨a2, b2, s0, s2, _, _, ha2, hb2, h0, h2⟩
      step as ⟨k2, e2⟩
      step with um.slice k2 (by omega) as ⟨f, hf⟩
      step with sub_is h0 hf as ⟨f1, hf1⟩
      step as ⟨f2, hf2⟩
      step with push_is ho (by omega) (hf2 ▸ hf1) as ⟨o1, ho1⟩
      step as ⟨k4, e4⟩
      step as ⟨k5, e5⟩
      step with um.slice k5 (by omega) as ⟨f3, hf3⟩
      step with sub_is h2 hf3 as ⟨f4, hf4⟩
      step as ⟨f5, hf5⟩
      step with push_is ho1 (by simp; omega) (hf5 ▸ hf4) as ⟨o2, ho2⟩
      generalize hu : Folding.dot q.val X' Y' - μ[k2.val]! = u at ho2
      generalize hu' : Folding.dot q.val _ _ - μ[k5.val]! = u' at ho2
      have uo := ho2.upto
      step as ⟨k8, e8⟩
      step with uo.read k8 (by simp; omega) as ⟨f6, hf6⟩
      step as ⟨k9, e9⟩
      step as ⟨k10, e10⟩
      step with uo.read k10 (by simp; omega) as ⟨f7, hf7⟩
      have q1 : Is f6 u := hf6.congr (by simp [e8, ← hp])
      have q2 : Is f7 u' := hf7.congr (by rw [e10, e9, ← hp]; simp)
      step with level_is hw i (by omega) g q1 q2 as ⟨cn, g1, hcn, hg1⟩
      rw [show @fold.halve_loop0_loop1 = @relation.fold_down_loop0_loop1 from rfl]
      step with halves_spec q hcn ha2 hb2 as ⟨a4, b4, _, _, ha4, hb4⟩
      have e8' : 2 ^ (n - (i.val + 1)) = q.val := by rw [hq]; congr 1; omega
      refine ⟨_, rfl, _, _, pre ++ [u] ++ [u'], e8' ▸ ha4, e8' ▸ hb4, ?_, by simp [hp]; omega, ho2⟩
      have a1 : ∑ j ∈ Finset.range (2 ^ k), X' j * Y' j - μ[2 * i.val]! = u := by rw [← hu, hq, e2]; rfl
      have a2 : ∑ j ∈ Finset.range (2 ^ k), half (2 ^ k) 2 X' j * half (2 ^ k) 2 Y' j - μ[2 * i.val + 1]! = u' := by
        rw [← hu', hq, e5, e4, Folding.dot]
        exact congrArg (· - _) (Finset.sum_congr rfl fun j _ => by simp only [half]; ring)
      rw [he, ek, show n - (i.val + 1) = k by omega, hg1, halved]
      simp only [a1, a2, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rintro it it' ⟨a, b, g, o⟩ e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      simp only [fold.halve_loop0.body, e, bind_tc_ok]
      rw [hlv] at ha he hp
      rw [Nat.sub_self] at ha he
      exact (spec_ok _).2 ⟨_, rfl, X', pre, ha, he, hp, ho⟩
  · rintro ⟨a, o⟩ ⟨X', pre, ha, he, hp, ho⟩
    dsimp only at ha ho ⊢
    step with ha.read 0#usize (by simp) as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    rw [he]
    exact push_is ho (by omega) (hf1 ▸ hf)

section
variable (v μ : List F) (one : F) (h : Bytes) (z : F)
/-- The digests, the coins and the values Z from level to level, and the weights of the places after k levels from the last of n. -/
def digestAt : ℕ → Bytes
  | 0 => h
  | l + 1 => (level l (digestAt l) v[2 * l]! v[2 * l + 1]!).1
def coinOf (l : ℕ) : F := (level l (digestAt v h l) v[2 * l]! v[2 * l + 1]!).2
def zOf : ℕ → F
  | 0 => z
  | l + 1 => let t := coinOf v h l; let g0 := v[2 * l]! * one + μ[2 * l]!
    (t - 1) * (t - 2) / 2 * g0 - t * (t - 2) * (zOf l - g0) + t * (t - 1) / 2 * (v[2 * l + 1]! * one + μ[2 * l + 1]!)
def weightOf' (n : ℕ) (s : ℕ → F) : ℕ → ℕ → F
  | 0, _ => 1
  | k + 1, i => if i < 2 ^ k then weightOf' n s k i - weightOf' n s k i * s (n - 1 - k) else weightOf' n s k (i - 2 ^ k) * s (n - 1 - k)
theorem checked_eq (N : ℕ) : ∀ (n l : ℕ) (X Y : ℕ → F), l + n = N → checked v μ one n l ⟨X, Y, zOf v μ one h z l⟩ (digestAt v h l) =
    drawF (stream cshake "pingo/fold" [[10], digestAt v h N, putF v[2 * N]!]) 0 *
      (∑ i ∈ Finset.range (2 ^ n), weightOf' N (coinOf v h) n i * X i - v[2 * N]! * one) +
      v[2 * N]! * ∑ i ∈ Finset.range (2 ^ n), weightOf' N (coinOf v h) n i * Y i - zOf v μ one h z N
  | 0, l, X, Y, e => by obtain rfl : l = N := e; simp [checked, weightOf']
  | n + 1, l, X, Y, e => by
    have split : ∀ W : ℕ → F, ∑ i ∈ Finset.range (2 ^ n), weightOf' N (coinOf v h) n i * half (2 ^ n) (coinOf v h l) W i =
        ∑ i ∈ Finset.range (2 ^ (n + 1)), weightOf' N (coinOf v h) (n + 1) i * W i := by
      intro W
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [weightOf', weightOf', if_pos (Finset.mem_range.1 hi), if_neg (by omega), Nat.add_sub_cancel_left, show N - 1 - n = l by omega, half]
      ring
    rw [← split, ← split, ← checked_eq N n (l + 1) _ _ (by omega)]
    rfl
end

end Refine.PingoHelped.Ahead
