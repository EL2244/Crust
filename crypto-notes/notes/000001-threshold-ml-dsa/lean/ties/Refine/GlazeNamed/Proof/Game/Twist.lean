import Refine.GlazeNamed.Statement.Forms
import Refine.Glaze.Proof.Rotation.Expand
import Refine.Glaze.Proof.Rotation.Mirror
import Common.Tools.Given
import Common.Tools.LatticeSum
/-! # The matrix of the code is that of a twist -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Finset Rotation

theorem lnf_eq (x : ℕ) : Spec.lnf x = Rotation.lnf x := by
  unfold Spec.lnf Rotation.lnf
  simp only [Nat.log2_eq_log_two, Int.natCast_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rfl
theorem cossin_eq (v : ℕ) : Spec.cossin v = Rotation.cossin v := by
  unfold Spec.cossin Rotation.cossin
  simp only [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  rfl
theorem pair_eq (x : Spec.Words) : Spec.pair x = Rotation.box x.1.val x.2.val := by
  have e (a : ℤ) : (a * 2 ^ 48).sqrt = ((Nat.sqrt (a.toNat * 2 ^ 48) : ℕ) : ℤ) := by
    rw [Int.sqrt]; congr 2; omega
  unfold Spec.pair Rotation.box
  simp only [lnf_eq, cossin_eq, e]
  rfl
theorem flat_get (ps : List (ℤ × ℤ)) (n : ℕ) (h : n / 2 < ps.length) :
    (flat ps)[n]! = roundedUp (if n % 2 = 0 then ps[n / 2].1 else ps[n / 2].2) 20 := by
  induction ps generalizing n with
  | nil => simp at h
  | cons p ps ih =>
    match n with
    | 0 => simp [flat]
    | 1 => simp [flat]
    | n + 2 =>
      have e : (n + 2) / 2 = n / 2 + 1 := by omega
      have := ih n (by rw [e] at h; simpa using h)
      simp only [e, List.getElem_cons_succ, Nat.add_mod_right, ← this]
      simp [flat]
/-- The entries of a try are those of some words. -/
theorem words_of {t : Fin 257} {f i x} (h : entries (257 - t.val) f i = some x) :
    ∃ w : Fin 129 → Spec.Words, (∀ n, 2 ^ 28 ≤ (w n).1.val) ∧ ∀ n : Fin 257, Spec.vector t w n = pad t x.1 n := by
  obtain ⟨⟨ps, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have l : ps.length = (257 - t.val + 1) / 2 := draws_length e
  have : ∀ n : Fin 129, ∃ w : Spec.Words, 2 ^ 28 ≤ w.1.val ∧ ∀ h : n.val < ps.length, Spec.pair w = ps[n.val] := fun n => by
    by_cases c : n.val < ps.length
    · obtain ⟨a, b, e'⟩ := draws_mem e _ (List.getElem_mem c)
      obtain ⟨u, e', -⟩ := firstKept_mem e'
      have s (b : Bytes) (h : b.length = 8) : number b < 2 ^ 64 := by have := number_lt b; rw [h] at this; omega
      refine ⟨(⟨number ((read f u 16).take 8), s _ (by simp [Mldsa.read])⟩, ⟨number ((read f u 16).drop 8), s _ (by simp [Mldsa.read])⟩), ?_⟩
      rw [pair_eq]
      split at e'
      · exact ⟨‹_›, fun _ => Option.some.inj e'⟩
      · cases e'
    · exact ⟨(⟨2 ^ 28, by norm_num⟩, 0), le_rfl, fun h => absurd h c⟩
  choose w big hw using this
  refine ⟨w, big, fun n => ?_⟩
  unfold Spec.vector pad
  by_cases c : t ≤ n
  · have c' : t.val ≤ n.val := c
    have := n.isLt
    rw [if_pos c, if_pos c']
    show _ = ((flat ps).take (257 - t.val))[n.val - t.val]!
    rw [getElem!_pos _ _ (by rw [List.length_take, flat_length]; omega), List.getElem_take,
      ← getElem!_pos (flat ps) _ (by rw [flat_length]; omega), flat_get _ _ (by omega), hw _ (by dsimp only; omega)]
    rfl
  · rw [if_neg c, if_neg (show ¬ t.val ≤ n.val from c)]
theorem made_each {f n p} (h : Rotation.made f n = some p) : p.1.length = n ∧ ∀ t < n, ∃ i j, reflection (257 - t) f i = some (p.1[t]!, j) := by
  induction n generalizing p with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    rw [Rotation.made, List.range'_concat, List.foldlM_append] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, a⟩ := ih e
    simp only [List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, bind_pure] at h
    obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨by simp [l], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos q.1 t (by omega)]
      exact a t ht
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      exact ⟨q.2, x.2, by simpa [l] using e'⟩
theorem mem_given {β : Type} {p : PMF β} {T : β → Prop} {x} (h : x ∈ p.support) (t : T x) : x ∈ (Common.given p T).support := by
  have z : p.toOuterMeasure {x | T x} ≠ 0 := Common.event_ne_zero_iff.2 ⟨x, t, h⟩
  rw [PMF.mem_support_iff, Common.given_apply z, if_pos t]
  exact mul_ne_zero h (ENNReal.inv_ne_zero.2 (Common.event_ne_top _ _))
/-- Signs and vectors of an expanded rotation are those of some kept words. -/
theorem mirrors_of {H s i k r} (h : expand H s i k = some r) : ∃ ω ∈ Rotation.spec.law.support, ∀ t : Fin 257,
    Spec.sign ω t = r.signs[t.val]! ∧ r.vectors[t.val]!.length = 257 - t.val ∧ ∀ n, Spec.mirror ω t n = pad t r.vectors[t.val]! n := by
  rw [expand_eq] at h
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, a⟩ := made_each e
  have : ∀ t : Fin 257, ∃ w x, w ∈ (Spec.kept t).support ∧ x.length = 257 - t.val ∧ p.1[t.val]! = (lifted x, Rotation.sign x) ∧
      ∀ n : Fin 257, Spec.vector t w n = pad t x n := fun t => by
    obtain ⟨i, j, e⟩ := a t t.isLt
    rw [reflection_eq] at e
    obtain ⟨x, e, e'⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨keep, j', e⟩ := retry_mem e
    obtain ⟨w, big, hw⟩ := words_of e
    have ht := t.isLt
    refine ⟨w, x.1, mem_given ?_ ?_, (entries_le e).1, (Prod.mk.inj e').1.symm, hw⟩
    · rw [PMF.mem_support_iff, Common.each_apply, prod_ne_zero_iff]
      exact fun n _ => mem_given (PMF.mem_support_uniformOfFintype _) (big n)
    · simp only [hw]
      rw [Fin.sum_univ_eq_sum_range (fun n => pad t x.1 n ^ 2), show ∑ n ∈ range 257, pad t x.1 n ^ 2 = _ from
        sq257_pad x.1 t (by rw [(entries_le e).1]; omega)]
      rwa [Nat.cast_sub ht.le] at keep
  choose ω x kept lx ex hx using this
  refine ⟨ω, ?_, fun t => ?_⟩
  · show Common.indep Spec.kept ω ≠ 0
    rw [Common.indep_apply, prod_ne_zero_iff]
    exact fun t _ => kept t
  have ht := t.isLt
  have g := ex t
  rw [getElem!_pos p.1 _ (by omega)] at g
  have sg : Spec.sign ω t = Rotation.sign (x t) := by rw [Spec.sign, hx, Rotation.sign]; simp [pad]
  have sm : ∑ n, Spec.vector t (ω t) n ^ 2 = Glaze.sq (x t) := by
    simp only [hx]
    rw [Fin.sum_univ_eq_sum_range (fun n => pad t (x t) n ^ 2), ← sq257_pad (x t) t (by rw [lx]; omega)]; rfl
  dsimp only
  rw [getElem!_pos _ _ (by simp [l]), getElem!_pos _ _ (by simp [l]), List.getElem_map, List.getElem_map, g]
  refine ⟨sg, by simp [lifted, lx], fun n => ?_⟩
  have hn := n.isLt
  have := lx t
  rw [Spec.mirror, hx, sg, sm]
  unfold pad lifted
  by_cases c : n = t
  · subst c
    rw [if_pos le_rfl, if_pos rfl, if_pos le_rfl, Nat.sub_self, getElem!_pos (List.set _ _ _) 0 (by simp; omega), List.getElem_set_self]
    rfl
  · have : n.val ≠ t.val := fun e => c (Fin.ext e)
    rw [if_neg c, add_zero]
    split
    · rw [getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos _ _ (by omega)]
    · rfl
theorem reflect_eq {ω} {t : Fin 257} {v : List ℤ} (l : v.length = 257 - t.val) (h : ∀ n, Spec.mirror ω t n = pad t v n)
    (col : Fin 257 → ℤ) (z : ℕ → ℤ) (e : ∀ n, col n = z n) (n : Fin 257) :
    Spec.reflect ω t col n = reflect 20 (v.map (roundedUp · 3)) t z n := by
  have ht := t.isLt
  have w (n : Fin 257) : (Spec.mirror ω t n + 4) / 8 = pad t (v.map (roundedUp · 3)) n := by
    rw [h]; unfold pad; split
    · rw [map_get]; rfl
    · rfl
  have l' : t.val + (v.map (roundedUp · 3)).length = 257 := by rw [List.length_map]; omega
  unfold Spec.reflect reflect
  simp only [w, e]
  rw [Fin.sum_univ_eq_sum_range (fun n => pad t _ n * z n), sum_pad _ _ _ l', Fin.sum_univ_eq_sum_range (fun n => pad t _ n ^ 2),
    show ∑ n ∈ range 257, pad t (v.map (roundedUp · 3)) n ^ 2 = _ from sq257_pad _ _ l']
  unfold pad
  split
  · rfl
  · simp
theorem column_same {ω} {r : Rot} (hl : r.vectors.length = 257) (h : ∀ t : Fin 257, Spec.sign ω t = r.signs[t.val]! ∧
    r.vectors[t.val]!.length = 257 - t.val ∧ ∀ n, Spec.mirror ω t n = pad t r.vectors[t.val]! n) (j n : Fin 257) :
    Spec.column ω j n = column r j n := by
  have key (L : List (Fin 257)) : ∀ n : Fin 257, L.foldr (fun t col => if t ≤ j then Spec.reflect ω t col else col)
      (fun i => if i = j then -Spec.sign ω j * 2 ^ 40 else 0) n = ((L.map Fin.val).filter (· ≤ j.val)).foldr
        (fun t => reflect 20 (coarse r)[t]! t) (fun i => if i = j.val then -r.signs[j.val]! * 2 ^ 40 else 0) n := by
    induction L with
    | nil => intro n; simp [(h j).1, Fin.ext_iff]
    | cons t L ih =>
      intro n
      rw [List.foldr_cons, List.map_cons, List.filter_cons]
      by_cases c : t ≤ j
      · rw [if_pos c, if_pos (by simpa using c), List.foldr_cons, reflect_eq (h t).2.1 (h t).2.2 _ _ ih, coarse,
          getElem!_pos (List.map _ _) _ (by simp [hl]), List.getElem_map, getElem!_pos _ _ (by simp [hl])]
      · rw [if_neg c, if_neg (by simpa using c), ih]
  have hj := j.isLt
  rw [Spec.column, key, List.map_coe_finRange_eq_range, column, show List.range 257 = _ from
    (show j.val + 1 + (256 - j.val) = 257 by omega) ▸ List.range_add,
    List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp; omega), List.append_nil]
/-- Each expanded rotation has a twist with its matrix, under any shifts. -/
theorem twist_of {H s i k r} (h : expand H s i k = some r) (a b : ZMod 32) : ∃ v : Twist .spec, v.shift = a ∧ v.shift' = b ∧
    (Turns r v.word ∧ v.word ∈ Rotation.spec.law.support) ∧ (List.ofFn fun r => List.ofFn (v.rounded r)).flatten = matrix H r := by
  obtain ⟨ω, kept, hω⟩ := mirrors_of h
  have hl : r.vectors.length = 257 := by
    rw [expand_eq] at h
    obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using (made_each e).1
  refine ⟨⟨ω, fun i j => ⟨number (read (stream H "glaze/rotation-round" [r.tag]) (4 * (i.val * 257 + j.val)) 4) % 2 ^ 26,
    Nat.mod_lt _ (by norm_num)⟩, a, b⟩, rfl, rfl, ⟨hω, kept⟩, ?_⟩
  rw [matrix, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.ofFn_mul]
  refine congrArg _ (congrArg _ (funext fun i => congrArg _ (funext fun j => ?_)))
  have hj := j.isLt
  simp only [Function.comp]
  rw [show (i.val * 257 + j.val) % 257 = j by omega, show (i.val * 257 + j.val) / 257 = i by omega, ← column_same hl hω]
  rfl

end Refine.Glaze.Play
