import Refine.MoulinHelped.Core.Proof.Pack.Side
import Refine.MoulinHelped.Core.Proof.Shamir.Read
import MoulinHelped.Proof.AlgSeats
open Common Moulin MoulinMajority MoulinHelped
/-! # The test of fit, one vector at a time

The code tests one vector of one field at a time, and the model tests whole entries of pairs of values. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core Refine.Helped.Bits
variable {G : Setup} {ι F : Type} {I : field.Scalar F} {h : Bool} {n : ℕ}

/-- The value mod q (true) or mod P (false) of a pair. -/
def half : (h : Bool) → Twin →+* ZMod (modulus h)
  | false => RingHom.fst Fp Fq
  | true => RingHom.snd Fp Fq
theorem half_val (h : Bool) (z : Twin) : (half h z).val = if h then z.2.val else z.1.val := by cases h <;> rfl
theorem modulus_big (h : Bool) : 128 < modulus h := by cases h <;> decide
instance (h : Bool) : NeZero (modulus h) := ⟨by have := modulus_big h; omega⟩
theorem half_cut (h : Bool) (m : ℕ × ℕ) (v : Vals) (k : ℕ) :
    half h (cut m v k) = if k < (if h then m.2 else m.1) then half h (v k) else 0 := by
  cases h <;> simp only [cut, half] <;> rfl
theorem half_skip (h : Bool) (m : ℕ × ℕ) (v : Vals) (k : ℕ) : half h (skip m v k) = half h (v ((if h then m.2 else m.1) + k)) := by
  cases h <;> rfl
theorem half_cat (h : Bool) (m : ℕ × ℕ) (x y : Vals) (k : ℕ) : half h (cat m x y k) =
    if k < (if h then m.2 else m.1) then half h (x k) else half h (y (k - if h then m.2 else m.1)) := by
  cases h <;> simp only [cat, half] <;> rfl
theorem twin_ext {a b : Twin} (e : ∀ h, half h a = half h b) : a = b := Prod.ext (e false) (e true)
theorem holdsIn_iff {L : Laws I (modulus h)} {l : List F} {z : Vals} :
    HoldsIn L h l n z ↔ Goods L l ∧ l.map L.val = (List.range n).map fun k => half h (z k) := by
  refine and_congr Iff.rfl ⟨fun e => ?_, fun e => ?_⟩
  · have := congrArg (List.map (Nat.cast : ℕ → ZMod (modulus h))) e
    simpa [residues, wordsOf, Function.comp_def, ← half_val] using this
  · have := congrArg (List.map ZMod.val) e
    simpa [residues, wordsOf, Function.comp_def, half_val] using this
theorem HoldsIn.congr {m : ℕ} {L : Laws I m} {l : List F} {z z' : Vals} (e : HoldsIn L h l n z)
    (hz : ∀ k < n, half h (z k) = half h (z' k)) : HoldsIn L h l n z' := by
  refine ⟨e.1, e.2.trans (List.map_congr_left fun k hk => ?_)⟩
  rw [← half_val, ← half_val, hz k (List.mem_range.1 hk)]
theorem curve_at (f : ℕ) (c : ℕ → Vals) (x k : ℕ) : curve f c x k = ∑ e ∈ range (f + 1), (x : Twin) ^ e * c e k := by
  simp [curve, Finset.sum_apply]
theorem half_curve (h : Bool) (f : ℕ) (c : ℕ → Vals) (x k : ℕ) :
    half h (curve f c x k) = ∑ e ∈ range (f + 1), (x : ZMod (modulus h)) ^ e * half h (c e k) := by
  simp [curve_at]

/-- The first n values of the half h of the entries w lie on the polynomials with the coefficients c. -/
def OnCurve (h : Bool) (s : Finset (Party G)) (f n : ℕ) (w : Party G → Vals) (c : ℕ → Vals) : Prop :=
  ∀ j ∈ s, ∀ k < n, half h (w j k) = half h (curve f c (G.point j) k)
/-- They lie on some polynomials of degree at most f. -/
def FitsIn (h : Bool) (s : Finset (Party G)) (f n : ℕ) (w : Party G → Vals) : Prop := ∃ c, OnCurve h s f n w c
variable {s : Finset (Party G)} {f : ℕ} {w w' : Party G → Vals} {c : ℕ → Vals}
theorem onCurve_of_fit (e : fit G.point s f w = some c) (h n) : OnCurve h s f n w c := fun j hj k _ => by rw [fit_spec e j hj]
theorem curve_skip (m : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (x : ℕ) : curve f (fun e => skip m (c e)) x = skip m (curve f c x) :=
  funext fun k => twin_ext fun h => by simp only [half_curve, half_skip]
theorem curve_cut (m : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (x : ℕ) : curve f (fun e => cut m (c e)) x = cut m (curve f c x) :=
  funext fun k => twin_ext fun h => by
    simp only [half_curve, half_cut]
    by_cases a : k < (if h then m.2 else m.1) <;> simp [a]
/-- The vector that follows the first m values lies on the later coefficients. -/
theorem OnCurve.skip {a : ℕ × ℕ} (e : OnCurve h s f ((if h then a.2 else a.1) + n) w c) :
    OnCurve h s f n (fun j => MoulinMajority.skip a (w j)) fun k => MoulinMajority.skip a (c k) := fun j hj k hk => by
  rw [curve_skip, half_skip, half_skip, e j hj _ (by omega)]
theorem OnCurve.congr (e : OnCurve h s f n w c) (hw : ∀ j ∈ s, ∀ k < n, half h (w' j k) = half h (w j k)) : OnCurve h s f n w' c :=
  fun j hj k hk => (hw j hj k hk).trans (e j hj k hk)
theorem OnCurve.mono {n' : ℕ} (e : OnCurve h s f n w c) (hn : n' ≤ n) : OnCurve h s f n' w c := fun j hj k hk => e j hj k (by omega)
theorem fitsIn_congr (hw : ∀ j ∈ s, ∀ k < n, half h (w' j k) = half h (w j k)) : FitsIn h s f n w' ↔ FitsIn h s f n w :=
  ⟨fun ⟨c, e⟩ => ⟨c, e.congr fun j hj k hk => (hw j hj k hk).symm⟩, fun ⟨c, e⟩ => ⟨c, e.congr hw⟩⟩
theorem fitsIn_zero : FitsIn h s f 0 w := ⟨0, fun _ _ _ hk => absurd hk (by omega)⟩
/-- A test on a + n values is the test on the first a and the test on the next n. -/
theorem fitsIn_add (a : ℕ × ℕ) : FitsIn h s f ((if h then a.2 else a.1) + n) w ↔
    FitsIn h s f (if h then a.2 else a.1) w ∧ FitsIn h s f n fun j => skip a (w j) := by
  refine ⟨fun ⟨c, e⟩ => ⟨⟨c, e.mono (by omega)⟩, _, e.skip⟩, fun ⟨⟨c, e⟩, c', e'⟩ => ⟨fun k => cat a (c k) (c' k), fun j hj k hk => ?_⟩⟩
  simp only [half_curve, half_cat]
  by_cases b : k < (if h then a.2 else a.1)
  · simp only [if_pos b]; rw [e j hj k b, half_curve]
  · simp only [if_neg b]
    rw [← half_curve, ← e' j hj _ (by omega), half_skip]; congr 2; omega
/-- Entries with m values fit exactly when both halves do. -/
theorem fit_iff_halves {m : ℕ × ℕ} (hw : ∀ j ∈ s, w j = cut m (w j)) :
    (fit G.point s f w).isSome ↔ FitsIn false s f m.1 w ∧ FitsIn true s f m.2 w := by
  rw [fit_isSome]
  refine ⟨fun ⟨c, e⟩ => ⟨⟨c, fun j hj k _ => by rw [e j hj]⟩, ⟨c, fun j hj k _ => by rw [e j hj]⟩⟩, fun ⟨⟨c, e⟩, c', e'⟩ =>
    ⟨fun k => cut m fun i => ((c k i).1, (c' k i).2), fun j hj => ?_⟩⟩
  rw [curve_cut, hw j hj]
  funext k
  refine twin_ext fun h => ?_
  rw [half_cut, half_cut]
  split_ifs with a b b <;> try rfl
  · subst a; rw [e' j hj k b, half_curve, half_curve]; rfl
  · obtain rfl : h = false := by simpa using a
    rw [e j hj k b, half_curve, half_curve]; rfl
theorem fit_none_iff : fit G.point s f w = none ↔ ¬ (fit G.point s f w).isSome := by simp

/-! ## From lists of field elements -/
theorem numL_nodup (hG : G.Ok) {ls : List (Party G)} (hls : ls.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ ls, j ∈ G.members ρ) (h : Bool) [Fact (modulus h).Prime] :
    (numL (ls.map G.point) : List (ZMod (modulus h))).Nodup := by
  have hv := cast_injOn (s := ls.toFinset) (x := G.point) (modulus_big h)
    (fun a ha b hb => point_injOn hG ρ (hρ a (by simpa using ha)) (hρ b (by simpa using hb))) fun a _ => (hG.1 a).2
  simp only [numL, List.map_map]
  exact hls.map_on fun a ha b hb e => hv (by simpa using ha) (by simpa using hb) e
/-- Rows of n values, one for each party of ls. -/
def rowsL (h : Bool) (ls : List (Party G)) (n : ℕ) (w : Party G → Vals) : List (ZMod (modulus h)) :=
  ls.flatMap fun j => (List.range n).map fun k => half h (w j k)
theorem rowsL_length (ls : List (Party G)) : (rowsL h ls n w).length = n * ls.length := by
  induction ls with
  | nil => rfl
  | cons a l ih => simp only [rowsL, List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons] at ih ⊢; rw [ih]; ring
theorem rowsL_getD (ls : List (Party G)) {i k : ℕ} (hi : i < ls.length) (hk : k < n) :
    (rowsL h ls n w).getD (n * i + k) 0 = half h (w ls[i] k) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [rowsL, List.flatMap_cons]
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using hk)]; simp [List.getD_eq_getElem?_getD, hk]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      simp only [List.length_map, List.length_range, List.getElem_cons_succ]
      rw [show n * (i + 1) + k - n = n * i + k by rw [Nat.mul_succ]; omega]
      exact ih (by simpa using hi)
variable [Fact (modulus h).Prime] {ls : List (Party G)}
theorem col_getD {i k : ℕ} (hi : i < ls.length) (hk : k < n) : (colL (rowsL h ls n w) n k).getD i 0 = half h (w ls[i] k) := by
  rw [colL_getD _ _ _ _ (by rw [rowsL_length, Nat.mul_div_cancel_left _ (by omega)]; exact hi), rowsL_getD ls hi hk]
theorem col_length {k : ℕ} (hk : k < n) : (colL (rowsL h ls n w) n k).length = ls.length := by
  rw [colL_length, rowsL_length, Nat.mul_div_cancel_left _ (by omega)]
theorem numL_getD {i : ℕ} (hi : i < ls.length) : (numL (ls.map G.point) : List (ZMod (modulus h))).getD i 0 = G.point ls[i] := by
  simp [numL, List.getD_eq_getElem?_getD, hi]
omit [Fact (modulus h).Prime] in
theorem exists_half (h : Bool) (x : ZMod (modulus h)) : ∃ z : Twin, half h z = x := by
  cases h
  exacts [⟨(x, 0), rfl⟩, ⟨(0, x), rfl⟩]
theorem fitsL_all : (∀ k < n, FitsL (numL (ls.map G.point)) (colL (rowsL h ls n w) n k) f) ↔ FitsIn h ls.toFinset f n w := by
  refine ⟨fun e => ?_, fun ⟨c, e⟩ k hk => ⟨fun i => half h (c i k), fun i hi => ?_⟩⟩
  · choose! c hc using e
    choose u hu using exists_half h
    refine ⟨fun i k => u (c k i), fun j hj k hk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hj)
    have := hc k hk i (by simpa [numL] using hi)
    rw [col_getD hi hk, numL_getD hi] at this
    simp only [half_curve, hu, this]
  · have hi' : i < ls.length := by simpa [numL] using hi
    rw [col_getD hi' hk, numL_getD hi', e _ (by simp) k hk, half_curve]
theorem col_on (hf : f + 1 ≤ ls.length) (e : OnCurve h ls.toFinset f n w c) {k : ℕ} (hk : k < n) : ∀ i < f + 1,
    (colL (rowsL h ls n w) n k).getD i 0 = ∑ m ∈ range (f + 1),
      (numL (ls.map G.point) : List (ZMod (modulus h))).getD i 0 ^ m * half h (c m k) := fun i hi => by
  rw [col_getD (by omega) hk, numL_getD (by omega), e _ (by simp) k hk, half_curve]
variable (hG : G.Ok) (hls : ls.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ ls, j ∈ G.members ρ) (hf : f + 1 ≤ ls.length)
include hG hls hρ hf
/-- The code's test at 0 passes exactly when the rows fit, and then gives the values at 0. -/
theorem atZero_open : ((FitL.atZero (ls.map G.point) f).open (rowsL h ls n w) = none ↔ ¬ FitsIn h ls.toFinset f n w) ∧
    ∀ v ∈ (FitL.atZero (ls.map G.point) f).open (rowsL h ls n w), ∀ c, OnCurve h ls.toFinset f n w c →
      v = (List.range n).map fun k => half h (c 0 k) := by
  have nd := numL_nodup hG hls hρ h
  have hf' : f + 1 ≤ (ls.map G.point).length := by simpa using hf
  have hr : (rowsL h ls n w).length = n * (numL (ls.map G.point) : List (ZMod (modulus h))).length := by
    rw [rowsL_length, numL_length, List.length_map]
  rw [open_eq, FitL.atZero, ← fitsL_all, ← read_none (fitShape_new _ f [lagrL (numL ((ls.map G.point).take (f + 1))) 0] hf') nd hr]
  refine ⟨by split_ifs <;> simp_all, fun v hv c e => ?_⟩
  split_ifs at hv
  · obtain rfl := Option.some.inj hv
    refine (read_atZero_fst _ f hf' (by rw [rowsL_length, List.length_map])).trans (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.1 hk
    exact weighL_zero_of_curve nd (by rwa [numL_length]) (by rwa [col_length hk]) (col_on hf e hk)
  · cases hv
/-- The same for the test that gives all coefficients: those of column g stand at the places from (f + 1) g on. -/
theorem coefficients_open : ((FitL.coefficients (ls.map G.point) f).open (rowsL h ls n w) = none ↔ ¬ FitsIn h ls.toFinset f n w) ∧
    ∀ v ∈ (FitL.coefficients (ls.map G.point) f).open (rowsL h ls n w), ∀ c, OnCurve h ls.toFinset f n w c →
      v = (List.range (n * (f + 1))).map fun k => half h (c (k % (f + 1)) (k / (f + 1))) := by
  have nd := numL_nodup hG hls hρ h
  have hf' : f + 1 ≤ (ls.map G.point).length := by simpa using hf
  have hr : (rowsL h ls n w).length = n * (numL (ls.map G.point) : List (ZMod (modulus h))).length := by
    rw [rowsL_length, numL_length, List.length_map]
  rw [open_eq, FitL.coefficients, ← fitsL_all, ← read_none (fitShape_new _ f (coefL (numL ((ls.map G.point).take (f + 1))) f) hf') nd hr]
  refine ⟨by split_ifs <;> simp_all, fun v hv c e => ?_⟩
  split_ifs at hv
  · obtain rfl := Option.some.inj hv
    refine (read_coefficients_fst _ f hf' (by rw [rowsL_length, List.length_map])).trans ?_
    have : ∀ n', n' ≤ n → ((List.range n').flatMap fun g => (List.range (f + 1)).map fun r =>
        weighL ((coefL ((numL (ls.map G.point) : List (ZMod (modulus h))).take (f + 1)) f).getD r [])
          ((colL (rowsL h ls n w) n g).take (f + 1))) =
        (List.range (n' * (f + 1))).map fun k => half h (c (k % (f + 1)) (k / (f + 1))) := by
      intro n' hn
      induction n' with
      | zero => simp
      | succ g ih =>
        rw [List.range_succ (n := g), List.flatMap_append, ih (by omega), Nat.succ_mul, @List.range_add (g * (f + 1)), List.map_append, List.map_map]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_cancel_left_eq]
        refine List.map_congr_left fun r hr' => ?_
        have hr' := List.mem_range.1 hr'
        rw [weighL_coefL_of_curve nd (by rwa [numL_length]) (by rw [col_length (by omega)]; exact hf) (col_on hf e (by omega)) (by omega)]
        simp only [Function.comp_apply]
        rw [Nat.mul_comm g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr', Nat.add_zero]
    exact this n le_rfl
  · cases hv
end Refine.Helped
