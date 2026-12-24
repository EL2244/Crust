import NistP.Small.Aeneas.Kit
/-! # Places of items, bytes and tables among the words of a run -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

open Dump
variable {D : Dump} {X : Format C.p}

theorem words_length (x l) : (words x l).length = l.length := by simp [words]
theorem words_append (x a b) : words x (a ++ b) = words x a ++ words x b := by simp [words]
theorem words_mid (pre y rest : List W) {a} (h : pre.length = a) {l : List ℕ} (b : ∀ j ∈ l, j < y.length) : words (pre ++ y ++ rest) (l.map (a + ·)) = words y l := by
  subst h
  simp only [words, List.map_map]
  exact List.map_congr_left fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left (b j hj)]
theorem words_range (y : List W) : words y (List.range y.length) = y := List.ext_getElem (by simp [words]) fun j h _ => by
  simp only [words, List.length_map, List.length_range] at h; simp [words, h]

theorem placed (M : List W) : ∀ (l : List Item) (pre rest : List W) {pos}, pre.length = pos → ∀ x ∈ D.places pos l,
    x.1 ∈ l ∧ words (pre ++ words M (l.flatMap D.cells) ++ rest) x.2 = words M (D.cells x.1)
  | a :: l, pre, rest, _, rfl, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨List.mem_cons_self, ?_⟩
      have := words_mid pre (words M (D.cells a)) (words M (l.flatMap D.cells) ++ rest) rfl (l := List.range (D.cells a).length) (by simp [words])
      rw [← words_length M, words_range, words_length] at this
      simpa [words_append, List.range'_eq_map_range] using this
    · have := placed M l (pre ++ words M (D.cells a)) rest (by simp [words]) x hx
      exact ⟨List.mem_cons_of_mem _ this.1, by simpa [words_append] using this.2⟩

def little (c : List U8) : ℕ := c.foldr (fun x w => x.val + 256 * w) 0
theorem little_lt : ∀ c : List U8, little c < 256 ^ c.length
  | [] => by simp [little]
  | a :: c => by have := little_lt c; have := a.hBounds; simp only [little, List.foldr_cons, List.length_cons, pow_succ] at *; simp at *; omega
theorem little_byte : ∀ (c : List U8) (j : ℕ), little c / 2 ^ (8 * j) % 2 ^ 8 = (c.map (·.val)).getD j 0
  | [], _ => by simp [little]
  | a :: c, 0 => by have := a.hBounds; simp [little] at *
  | a :: c, j + 1 => by
    have := a.hBounds
    have e : little (a :: c) / 2 ^ 8 = little c := by simp [little] at *; omega
    rw [show 8 * (j + 1) = 8 + 8 * j by omega, pow_add, ← Nat.div_div_eq_div_mul, e, little_byte c j]; simp

theorem values_bl (b : List U8) : values (bl b) = b.map (·.val) := by simp [values, bl]

theorem packed_byte (b : List U8) {j} (h : j < b.length) : ((packed b b.length).getD (j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 = b[j].val := by
  have c : j / 8 < cellsOf b.length := by unfold cellsOf; omega
  have lt := little_lt ((b.drop (8 * (j / 8))).take 8)
  have : little ((b.drop (8 * (j / 8))).take 8) < 2 ^ 64 := lt.trans_le (by rw [show 2 ^ 64 = 256 ^ 8 by norm_num]; exact Nat.pow_le_pow_right (by decide) (by simp))
  simp only [packed, List.take_length, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
  rw [show List.foldr _ _ _ = little _ from rfl, Nat.mod_eq_of_lt this, little_byte]
  simp [Nat.mod_lt j (show 0 < 8 by decide), Nat.div_add_mod, h]

theorem fields_of {f : ℕ → List ℕ} : ∀ (n w : ℕ), (∀ j < n, f j = [w / 2 ^ (8 * j) % 2 ^ 8]) → Fields w ((List.range n).map fun j => (8, f j)) := by
  intro n
  induction n generalizing f with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro w h
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Fields]
    exact ⟨by simpa using h 0 (by omega), ih (f := fun j => f (j + 1)) _ fun j hj => by
      rw [h _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, show 8 + 8 * j = 8 * (j + 1) by omega]⟩

theorem getD_mid (pre y rest : List W) {k} (h : k < y.length) : (pre ++ y ++ rest).getD (pre.length + k) 0 = y.getD k 0 := by
  simpa [words] using words_mid pre y rest rfl (l := [k]) (by simpa)
theorem packed_length (b n) : (packed b n).length = cellsOf n := by simp [packed]

theorem bytes_given {ι : ℕ → List ℕ} {pre rest : List W} {b : List U8} {h n pos} (hp : pre.length = pos) (e : n = 0 ∨ b.length = n ∧ ι h = values (bl b)) :
    ∀ g ∈ bytesGiven pos h n, g.Holds X ι (pre ++ packed b n ++ rest) := by
  rcases e with rfl | ⟨rfl, e⟩
  · simp [bytesGiven, cellsOf]
  subst hp
  simp only [bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds]
  intro k hk
  rw [getD_mid _ _ _ (by rwa [packed_length])]
  refine fields_of _ _ fun j hj => ?_
  have lt : 8 * k + j < b.length := by omega
  have := packed_byte b lt
  rw [show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega] at this
  rw [this, e, values_bl]; simp [lt]

theorem half_shift (F : Form) (pos a z h) : F.half (pos + a) z h = (F.half a z h).map (pos + ·) := by
  unfold Form.half; split <;> simp [List.map_flatMap, List.range'_eq_map_range, Function.comp_def, Nat.add_assoc]

/-- Shows, group by group. -/
def Sh (X : Format C.p) (y : List W) (want : List Arg) (r : List (List ℕ)) : Prop := List.Forall₂ (fun a d => ∃ u, a.Holds X y (u, d)) want r
theorem Shows.sh {y want r} (h : Shows X y want r) : Sh X y want r := by
  obtain ⟨vs, h, rfl⟩ := h
  exact List.forall₂_map_right_iff.2 (h.imp fun _ v e => ⟨v.1, e⟩)
theorem Sh.split {y a b r} (h : Sh X y (a ++ b) r) : ∃ s t, r = s ++ t ∧ Sh X y a s ∧ Sh X y b t :=
  ⟨_, _, (List.take_append_drop a.length r).symm, by simpa [Sh] using List.forall₂_take a.length h, by simpa [Sh] using List.forall₂_drop a.length h⟩
theorem Sh.map {y} {α} {l : List α} {f : α → Arg} {g : α → List ℕ} {r} (h : Sh X y (l.map f) r) (e : ∀ a ∈ l, ∀ u d, (f a).Holds X y (u, d) → d = g a) : r = l.map g := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih => cases h with | cons x t => obtain ⟨u, x⟩ := x; rw [e a List.mem_cons_self _ _ x, ih t fun a ha => e a (List.mem_cons_of_mem _ ha)]; rfl

end NistP.Small.Aeneas
