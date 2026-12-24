import Refine.GlazeLasting.Statement.Honest
import Refine.GlazeLasting.Proof.Trees.Grown.Path
/-! # An honest pair of trees -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Rust
open Common (Bytes)
open GlazeJoined (cut zeros)

theorem flat_drop {α : Type} {f : ℕ → List α} {w n : ℕ} (h : ∀ i < n, (f i).length = w) (r : List α) {i} (hi : i ≤ n) :
    ((List.range n).flatMap f ++ r).drop (w * i) = (List.range' i (n - i)).flatMap f ++ r := by
  have len : ∀ j ≤ n, ((List.range j).flatMap f).length = w * j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_singleton, h j hj, Nat.mul_succ]
  have : List.range n = List.range i ++ List.range' i (n - i) := by
    rw [List.range_eq_range', List.range_eq_range']; simpa [Nat.add_sub_cancel' hi] using (List.range'_append_1 (s := 0) (m := i) (n := n - i)).symm
  rw [this, List.flatMap_append, List.append_assoc, List.drop_left' (len i hi)]
theorem flat_at {α : Type} {f : ℕ → List α} {w n : ℕ} (h : ∀ i < n, (f i).length = w) (r : List α) {i} (hi : i < n) :
    ∃ t, ((List.range n).flatMap f ++ r).drop (w * i) = f i ++ t :=
  ⟨_, by rw [flat_drop h r hi.le, show n - i = n - i - 1 + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]⟩
theorem xor_cancel {a p : Bytes} (h : a.length = p.length) : xor (xor a p) p = a :=
  List.ext_getElem (by simp [xor_length, h]) fun i _ _ => by
    simp only [xor, List.getElem_zipWith, byte_xor, Nat.xor_xor_cancel_right]; exact Fin.ext (Nat.mod_eq_of_lt (Fin.is_lt _))
/-- All values less those at the other places leave the value at d. -/
theorem xor_rest {n m d : ℕ} (hd : d < m) {g : ℕ → Bytes} (h : ∀ i, (g i).length = n) :
    xor (xorAll n ((List.range m).map g)) (xorAll n (((List.range m).erase d).map g)) = g d := by
  have l : (xorAll n (((List.range m).erase d).map g)).length = n := xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact h i
  rw [xorAll_perm (((List.perm_cons_erase (List.mem_range.2 hd)).trans (List.perm_append_singleton ..).symm).map g), List.map_append, List.map_singleton, xorAll,
    List.foldl_concat, ← xorAll, xor_comm' _ (g d), xor_cancel ((h d).trans l.symm)]

variable {N : Names} {b c : ℕ} {root e t : Bytes} {s : List (List Bytes)} {y : List Bytes}
theorem digit_lt : digit b c e < 2 ^ b := digit_eq b c e ▸ ix_lt (away_le b c e) b 0
theorem known_upto {P : Bytes} {n} (hn : n ≤ b) (h : ∀ l < n, (P.drop (32 * l)).take 32 = node N c root (l + 1) (digit b c e / 2 ^ (b - (l + 1)) ^^^ 1)) {l} (hl : l ≤ n) {i}
    (hi : i < 2 ^ l) (ne : i ≠ digit b c e / 2 ^ (b - l)) : known N c b (digit b c e) P l i = node N c root l i := by
  induction l generalizing i with
  | zero => rw [digit_top b c e (Nat.zero_le _)] at ne; exact absurd (show i = 0 by omega) ne
  | succ l ih =>
    rw [known, if_neg ne]
    split
    · next q => rw [h l hl, q]
    · next q =>
      rw [node, ih (by omega) (by rw [pow_succ] at hi; omega)]
      have := away_le b c e l
      rw [digit_top b c e (by omega), ix_low (by positivity)] at ne q
      rw [xor_one _ _ this] at q
      rw [digit_top b c e (by omega)]; omega
variable (hy : ∀ l < b, y[b * c + l]! = (s[b * c + l]!)[choice b c e l]!)
include hy
theorem path_honest {n} (hn : n ≤ b) : ∀ l < n, ((path N b c (message N b c root s ++ t) e y n).drop (32 * l)).take 32 =
    node N c root (l + 1) (digit b c e / 2 ^ (b - (l + 1)) ^^^ 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lp := path_length N b c (message N b c root s ++ t) e y (l := n) (by rw [List.length_append, message_length]; omega)
    have ih := ih (by omega)
    intro l hl
    rw [path]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with lt | rfl
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ih l lt]
    have ce := choice_le b c e l
    have side : ((message N b c root s ++ t).drop (64 * l + 32 * choice b c e l)).take 32 = sideSum N b c root s l (choice b c e l) := by
      obtain ⟨u, hu⟩ := flat_at (f := fun l => (List.range 2).flatMap (sideSum N b c root s l)) (w := 64) (n := b) (fun l _ => by simp [List.range_succ, sideSum_length])
        (xorAll 64 ((List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x)) ++ (treeCheck N b c ((List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x)) ++ t)) hn
      obtain ⟨v, hv⟩ := flat_at (f := sideSum N b c root s l) (n := 2) (fun _ _ => sideSum_length ..) u (Nat.lt_succ_of_le ce)
      rw [← List.drop_drop, message, List.append_assoc, List.append_assoc]
      exact (congrArg (fun x => (x.drop (32 * choice b c e l)).take 32) hu).trans ((congrArg (List.take 32) hv).trans (List.take_left' (sideSum_length ..)))
    have on : digit b c e / 2 ^ (b - l) < 2 ^ l := digit_top b c e (by omega : l ≤ b) ▸ ix_lt (away_le b c e) l 0
    have len (i) : (node N c root (l + 1) (2 * i + choice b c e l)).length = 32 := read_length ..
    rw [List.drop_left' lp, side, sideSum, hy l hn, xor_cancel (by rw [xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact len i, pad, read_length]),
      List.map_congr_left (l := List.erase _ _) (g := fun i => node N c root (l + 1) (2 * i + choice b c e l)) fun i hi => ?_, xor_rest on len, List.take_of_length_le (len _).le,
      digit_top b c e (by omega), digit_top b c e hn, ix_low (by positivity), xor_one _ _ (away_le ..), away, Nat.sub_sub_self ce]
    obtain ⟨ne, hi⟩ := List.nodup_range.mem_erase_iff.1 hi
    rw [known_upto (by omega) ih le_rfl (List.mem_range.1 hi) ne, node, show (2 * i + choice b c e l) / 2 = i by omega]
theorem fits_honest : Fits N b c (message N b c root s ++ t) e y := by
  have len (x) : (mark N b c x (node N c root b x)).length = 64 := read_length ..
  have lx : (xorAll 64 ((List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x))).length = 64 :=
    xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact len i
  have tail : (message N b c root s ++ t).drop (64 * b) = xorAll 64 ((List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x)) ++
      (treeCheck N b c ((List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x)) ++ t) := by
    rw [message, List.append_assoc, List.append_assoc]
    exact (flat_drop (f := fun l => (List.range 2).flatMap (sideSum N b c root s l)) (fun l _ => by simp [List.range_succ, sideSum_length]) _ le_rfl).trans (by simp)
  have same : ((List.range (2 ^ b)).map fun x => if x = digit b c e then zeros 64 else mark N b c x (known N c b (digit b c e) (path N b c (message N b c root s ++ t) e y b) b x)) =
      (List.range (2 ^ b)).map fun x => if x = digit b c e then zeros 64 else mark N b c x (node N c root b x) :=
    List.map_congr_left fun x hx => if_ctx_congr Iff.rfl (fun _ => rfl) fun ne => by
      rw [known_upto le_rfl (path_honest hy le_rfl) le_rfl (List.mem_range.1 hx) (by simpa using ne)]
  have rest : xorAll 64 ((List.range (2 ^ b)).map fun x => if x = digit b c e then zeros 64 else mark N b c x (node N c root b x)) =
      xorAll 64 (((List.range (2 ^ b)).erase (digit b c e)).map fun x => mark N b c x (node N c root b x)) := by
    rw [xorAll_perm ((List.perm_cons_erase (List.mem_range.2 (digit_lt (b := b) (c := c) (e := e)))).map _), List.map_cons, if_pos rfl, xorAll_zeros]
    exact congrArg _ (List.map_congr_left fun x hx => if_neg (List.nodup_range.mem_erase_iff.1 hx).1)
  unfold Fits
  dsimp only
  rw [same, rest, ← List.drop_drop, tail, List.take_left' lx, List.drop_left' lx, List.take_left' (l₁ := treeCheck ..) (read_length ..), xor_rest digit_lt len]
  refine congrArg _ (List.ext_getElem (by simp) fun i p q => ?_)
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split
  · subst i; rfl
  · rw [if_neg (Ne.symm ‹_›)]
omit hy

theorem honest : Honest := by
  intro N b k roots e s y tags keys hb le hy
  have ek : e.length / b = k := by rw [le, Nat.mul_div_cancel_left _ hb]
  have whole : grown.grow N b (cut 32 k roots) s = (List.range k).flatMap (fun c => message N b c ((roots.drop (32 * c)).take 32) s) ++ [] := by
    have : (cut 32 k roots).zipIdx = (List.range k).map fun c => ((roots.drop (32 * c)).take 32, c) := List.ext_getElem (by simp [cut]) fun _ _ _ => by simp [cut]
    simp only [grown, this, List.flatMap_map, List.append_nil]
  have at' {c} (hc : c < k) := flat_at (f := fun c => message N b c ((roots.drop (32 * c)).take 32) s) (fun _ _ => message_length ..) [] hc
  rw [← whole] at at'
  refine ⟨fun c hc => ?_, fun e31 => ⟨rfl, rfl, fun c hc => ?_⟩⟩
  · obtain ⟨t, ht⟩ := at' (ek ▸ hc)
    rw [ht]; exact fits_honest (hy c (ek ▸ hc))
  · subst e31
    have d : (grown.digits b e)[c]! = digit b c e := by simp [grown, ek, hc]
    have len (c) (hc : c < 31) : (path N b c ((grown.grow N b (cut 32 31 roots) s).drop ((64 * b + 128) * c)) e y b).length = 32 * b := by
      obtain ⟨t, ht⟩ := at' hc
      exact path_length _ _ _ _ _ _ (by rw [ht, List.length_append, message_length]; omega)
    obtain ⟨u, hu⟩ := flat_at len [] hc
    obtain ⟨t, ht⟩ := at' hc
    refine ⟨d ▸ digit_lt, fun l hl => ?_⟩
    have lp := len c hc
    dsimp only at hl ⊢
    generalize grown.grow N b (cut 32 31 roots) s = m at *
    rw [d, show grown.paths N b m e y = (List.range 31).flatMap (fun c => path N b c (m.drop ((64 * b + 128) * c)) e y b) ++ [] by simp only [grown, ek, List.append_nil], hu, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega), ht]
    exact path_honest (hy c hc) le_rfl l hl
end Refine.GlazeLasting.Trees
