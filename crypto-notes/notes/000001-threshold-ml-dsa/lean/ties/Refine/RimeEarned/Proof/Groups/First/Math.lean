import Refine.RimeEarned.Proof.Groups.Masks
/-! # The first set with a window that holds two parties, in integers -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable {ρ : Row}
theorem Before.trans {A B C : ℕ} (h : Before A B) (h' : Before B C) : Before A C := by
  obtain ⟨u, a1, a2, a3⟩ := h
  obtain ⟨v, b1, b2, b3⟩ := h'
  rcases lt_trichotomy u v with c | c | c
  · exact ⟨u, a1, fun e => a2 ((b3 u c).2 e), fun w hw => (a3 w hw).trans (b3 w (by omega))⟩
  · exact absurd (c ▸ b1) a2
  · exact ⟨v, (a3 v c).2 b1, b2, fun w hw => (a3 w (by omega)).trans (b3 w hw)⟩
/-- The first window of Z with both parties. -/
def win (h i j Z : ℕ) : Option ℕ := (windows h Z).find? fun H => H.testBit i && H.testBit j
theorem find_first {h i j Z H : ℕ} (hw : win h i j Z = some H) : ∀ L : List ℕ, L.Pairwise Before → Z ∈ L →
    (∀ Y ∈ L, (win h i j Y).isSome → Z = Y ∨ Before Z Y) → (L.findSome? fun Y => (win h i j Y).map (Y, ·)) = some (Z, H)
  | [], _, m, _ => by simp at m
  | Y :: L, p, m, b => by
    rw [List.pairwise_cons] at p
    rw [List.findSome?_cons]
    by_cases c : Z = Y
    · rw [← c, hw]; rfl
    · have m := (List.mem_cons.1 m).resolve_left c
      have : win h i j Y = none := Option.not_isSome_iff_eq_none.1 fun e => ((b Y List.mem_cons_self e).resolve_left c).asymm (p.1 Z m)
      rw [this]
      exact find_first hw L p.2 m fun X hX => b X (List.mem_cons_of_mem _ hX)
theorem sorted_gap {l : List ℕ} (h : l.Pairwise (· < ·)) {s : ℕ} : ∀ n, s + n < l.length → l[s]! + n ≤ l[s + n]!
  | 0, _ => le_rfl
  | n + 1, b => by
    have := sorted_gap h (s := s) n (by omega)
    have e := List.pairwise_iff_getElem.1 h (s + n) (s + (n + 1)) (by omega) b (by omega)
    rw [getElem!_pos l (s + n) (by omega)] at this
    rw [getElem!_pos l (s + (n + 1)) b]; omega
theorem le_before : ∀ a b : List ℕ, a.Pairwise (· < ·) → b.Pairwise (· < ·) → List.Forall₂ (· ≤ ·) a b →
    a = b ∨ ∃ u, u ∈ a ∧ u ∉ b ∧ ∀ v < u, (v ∈ a ↔ v ∈ b)
  | _, _, _, _, .nil => .inl rfl
  | x :: a, y :: b, ha, hb, .cons e t => by
    rw [List.pairwise_cons] at ha hb
    rcases e.eq_or_lt with rfl | e
    · rcases le_before a b ha.2 hb.2 t with rfl | ⟨u, a1, a2, a3⟩
      · exact .inl rfl
      · have := ha.1 u a1
        exact .inr ⟨u, by simp [a1], by simp [a2]; omega, fun v hv => by simp [a3 v hv]⟩
    · refine .inr ⟨x, by simp, fun c => ?_, fun v hv => ⟨fun c => ?_, fun c => ?_⟩⟩
      · rcases List.mem_cons.1 c with c | c
        · omega
        · have := hb.1 x c; omega
      · rcases List.mem_cons.1 c with c | c
        · omega
        · have := ha.1 v c; omega
      · rcases List.mem_cons.1 c with c | c
        · omega
        · have := hb.1 v c; omega
section
variable (N i j z a b : ℕ)
/-- Member t of the lowest set with a members below both parties and b members between them. -/
def spotAt (t : ℕ) : ℕ := if t < a then t else if t ≤ a + b then min i j + (t - a) else max i j + (t - (a + b + 1))
def canon : ℕ := mask ((List.range z).map (spotAt i j a b))
def Valid : Prop := a + b + 2 ≤ z ∧ a ≤ min i j ∧ min i j + b < max i j ∧ max i j + (z - 2 - a - b) < N
variable {N i j z a b}
theorem testBit_canon (h : Valid N i j z a b) (u : ℕ) : (canon i j z a b).testBit u = true ↔ u = i ∨ u = j ∨ u < a ∨
    (min i j < u ∧ u ≤ min i j + b) ∨ (max i j < u ∧ u ≤ max i j + (z - 2 - a - b)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [canon, testBit_mask, List.mem_map, List.mem_range, spotAt]
  constructor
  · rintro ⟨t, ht, rfl⟩; split_ifs <;> omega
  · intro c
    by_cases d : u < min i j
    · exact ⟨u, by omega, by split_ifs <;> omega⟩
    · by_cases d' : u < max i j
      · exact ⟨a + (u - min i j), by omega, by split_ifs <;> omega⟩
      · exact ⟨a + b + 1 + (u - max i j), by omega, by split_ifs <;> omega⟩
theorem members_canon (hN : N ≤ 32) (h : Valid N i j z a b) : members (canon i j z a b) = (List.range z).map (spotAt i j a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine members_mask (List.pairwise_map.2 (List.pairwise_lt_range.imp fun {s t} e => ?_)) fun u hu => ?_
  · unfold spotAt; split_ifs <;> omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_range] at ht
    unfold spotAt; split_ifs <;> omega
theorem canon_mem (hN : N ≤ 32) (h : Valid N i j z a b) : canon i j z a b ∈ ordered (all N) z := by
  refine (mem_ordered (lt_of_bits fun u c => ?_)).2 ⟨sub_iff.2 fun u c => ?_, by rw [size, members_canon hN h]; simp⟩
  · rw [testBit_all, decide_eq_true_iff] at c; omega
  · rw [testBit_canon h] at c
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [testBit_all, decide_eq_true_iff]; omega
theorem canon_inj {a' b' : ℕ} (h : Valid N i j z a b) (h' : Valid N i j z a' b') (e : canon i j z a b = canon i j z a' b') :
    a = a' ∧ b = b' := by
  have k (u : ℕ) := (testBit_canon h u).symm.trans (e ▸ testBit_canon h' u)
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := h'
  have := k (min a a')
  have := k (min i j + min b b' + 1)
  omega
end
/-- Whether a set has a window with both parties depends on their places among its members alone. -/
theorem win_places {h i j Z : ℕ} (h0 : 0 < h) (hi : i < 32) (hj : j < 32) (hw : (win h i j Z).isSome) :
    ∃ p < size Z, ∃ p' < size Z, (members Z)[p]! = i ∧ (members Z)[p']! = j ∧
      ∀ Y, size Y = size Z → (members Y)[p]! = i → (members Y)[p']! = j → (win h i j Y).isSome := by
  simp only [win, List.find?_isSome, Bool.and_eq_true] at hw ⊢
  obtain ⟨H, hH, b1, b2⟩ := hw
  unfold windows at hH ⊢
  dsimp only at hH ⊢
  split_ifs at hH with c
  · rw [List.mem_singleton.1 hH] at b1 b2
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem (mem_members.2 ⟨hi, b1⟩)
    obtain ⟨p', hp', e'⟩ := List.getElem_of_mem (mem_members.2 ⟨hj, b2⟩)
    refine ⟨p, hp, p', hp', by rw [getElem!_pos _ p hp, e], by rw [getElem!_pos _ p' hp', e'], fun Y s y y' => ⟨Y, by simp [s, c], ?_, ?_⟩⟩
    · exact (mem_members.1 (y ▸ get_mem (s ▸ hp : p < size Y))).2
    · exact (mem_members.1 (y' ▸ get_mem (s ▸ hp' : p' < size Y))).2
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hH
    obtain ⟨x, hx, e⟩ := List.mem_map.1 ((testBit_mask _ _).1 b1)
    obtain ⟨x', hx', e'⟩ := List.mem_map.1 ((testBit_mask _ _).1 b2)
    refine ⟨_, Nat.mod_lt _ (by omega), _, Nat.mod_lt _ (by omega), e, e', fun Y s y y' => ?_⟩
    rw [s, if_neg c]
    exact ⟨_, List.mem_map_of_mem hw, (testBit_mask _ _).2 (List.mem_map.2 ⟨x, hx, y⟩), (testBit_mask _ _).2 (List.mem_map.2 ⟨x', hx', y'⟩)⟩
/-- A set with such a window does not stand before the lowest set with its counts, which has one too. -/
theorem to_canon {N h i j z Z : ℕ} (hN : N ≤ 32) (h0 : 0 < h) (hi : i < N) (hj : j < N) (hij : i ≠ j) (hZ : Z ∈ ordered (all N) z)
    (hw : (win h i j Z).isSome) : ∃ a b, Valid N i j z a b ∧ (win h i j (canon i j z a b)).isSome ∧
      (canon i j z a b = Z ∨ Before (canon i j z a b) Z) := by
  have lt : all N < 2 ^ 32 := lt_of_bits fun u c => by rw [testBit_all, decide_eq_true_iff] at c; omega
  obtain ⟨sub, sz⟩ := (mem_ordered lt).1 hZ
  obtain ⟨p, hp, p', hp', e, e', move⟩ := win_places h0 (by omega) (by omega) hw
  have len : (members Z).length = z := sz
  rw [sz] at hp hp' move
  have gap (s t : ℕ) (st : s ≤ t) (tz : t < z) : (members Z)[s]! + (t - s) ≤ (members Z)[t]! := by
    have := sorted_gap (members_sorted Z) (s := s) (t - s) (by omega)
    rwa [show s + (t - s) = t by omega] at this
  have top : (members Z)[z - 1]! < N := by
    have := sub_iff.1 sub _ (mem_members.1 (get_mem (show z - 1 < (members Z).length by omega))).2
    rwa [testBit_all, decide_eq_true_iff] at this
  have ne : p ≠ p' := fun c => hij (by rw [← e, ← e', c])
  have g1 := gap 0 (min p p') (by omega) (by omega)
  have g2 := gap (min p p') (max p p') (by omega) (by omega)
  have g3 := gap (max p p') (z - 1) (by omega) (by omega)
  have lo : (members Z)[min p p']! = min i j ∧ (members Z)[max p p']! = max i j := by
    rcases lt_or_gt_of_ne ne with c | c
    · rw [min_eq_left c.le, max_eq_right c.le] at g2 ⊢; omega
    · rw [min_eq_right c.le, max_eq_left c.le] at g2 ⊢; omega
  have v : Valid N i j z (min p p') (max p p' - min p p' - 1) := by unfold Valid; omega
  have mc := members_canon hN v
  have get (t : ℕ) (ht : t < z) : (members (canon i j z (min p p') (max p p' - min p p' - 1)))[t]! =
      spotAt i j (min p p') (max p p' - min p p' - 1) t := by rw [mc, getElem!_pos _ t (by simpa using ht)]; simp
  have ord : p < p' ∧ i < j ∨ p' < p ∧ j < i := by
    rcases lt_or_gt_of_ne ne with c | c
    · rw [min_eq_left c.le, max_eq_right c.le] at g2; omega
    · rw [min_eq_right c.le, max_eq_left c.le] at g2; omega
  refine ⟨_, _, v, move _ (by rw [size, mc]; simp) (by rw [get p hp, spotAt]; split_ifs <;> omega)
    (by rw [get p' hp', spotAt]; split_ifs <;> omega), ?_⟩
  have c32 : canon i j z (min p p') (max p p' - min p p' - 1) < 2 ^ 32 := lt_of_bits fun u c => by
    have := sub_iff.1 ((mem_ordered lt).1 (canon_mem hN v)).1 u c
    rw [testBit_all, decide_eq_true_iff] at this; omega
  have z32 : Z < 2 ^ 32 := (sub ▸ Nat.and_le_right : Z ≤ all N).trans_lt lt
  have F : List.Forall₂ (· ≤ ·) (members (canon i j z (min p p') (max p p' - min p p' - 1))) (members Z) := by
    refine List.forall₂_iff_get.2 ⟨by rw [mc, len]; simp, fun t h1 h2 => ?_⟩
    have tz : t < z := len ▸ h2
    have k := get t tz
    have k1 := gap 0 t (by omega) tz
    rw [getElem!_pos _ t h1] at k
    rw [List.get_eq_getElem, List.get_eq_getElem, k, ← getElem!_pos (members Z) t h2, spotAt]
    split_ifs with c d
    · omega
    · have := gap (min p p') t (by omega) tz; omega
    · have := gap (max p p') t (by omega) tz; omega
  rcases le_before _ _ (members_sorted _) (members_sorted Z) F with c | ⟨u, a1, a2, a3⟩
  · exact .inl (by rw [← mask_members c32, c, mask_members z32])
  · have u32 := (mem_members.1 a1).1
    refine .inr ⟨u, (mem_members.1 a1).2, fun c => a2 (mem_members.2 ⟨u32, c⟩), fun w hw => ?_⟩
    have := a3 w hw
    simpa only [mem_members, show w < 32 by omega, true_and] using this
/-- o is the first among the lowest sets whose counts pass D, with its window. -/
def Best (N h i j z : ℕ) (D : ℕ → ℕ → Prop) (o : Option (ℕ × ℕ)) : Prop :=
  (∀ a b, D a b → Valid N i j z a b → (win h i j (canon i j z a b)).isSome → ∃ y ∈ o, y.1 = canon i j z a b ∨ Before y.1 (canon i j z a b)) ∧
    ∀ y ∈ o, ∃ a b, D a b ∧ Valid N i j z a b ∧ y.1 = canon i j z a b ∧ win h i j y.1 = some y.2
theorem Best.mono {N h i j z D D' o} (b : Best N h i j z D o) (e : ∀ a b, Valid N i j z a b → (D a b ↔ D' a b)) : Best N h i j z D' o :=
  ⟨fun x y d v => b.1 x y ((e x y v).2 d) v, fun y hy => let ⟨x, x', d, v, r⟩ := b.2 y hy; ⟨x, x', (e x x' v).1 d, v, r⟩⟩
theorem Best.first {N h i j z o} (hN : N ≤ 32) (h0 : 0 < h) (hi : i < N) (hj : j < N) (hij : i ≠ j) (b : Best N h i j z (fun _ _ => True) o) :
    o = (ordered (all N) z).findSome? fun Y => (win h i j Y).map (Y, ·) := by
  rcases o with _ | ⟨Z, H⟩
  · refine (List.findSome?_eq_none_iff.2 fun Y hY => ?_).symm
    rw [Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none]
    intro c
    obtain ⟨x, y, v, w, -⟩ := to_canon hN h0 hi hj hij hY c
    simpa using b.1 x y trivial v w
  · obtain ⟨x, y, -, v, e, w⟩ := b.2 _ rfl
    refine (find_first w _ (ordered_before _ _) (e ▸ canon_mem hN v) fun Y hY c => ?_).symm
    obtain ⟨x', y', v', w', r⟩ := to_canon hN h0 hi hj hij hY c
    obtain ⟨u, hu, s⟩ := b.1 x' y' trivial v' w'
    cases hu
    rcases s with s | s <;> rcases r with r | r
    exacts [.inl (s.trans r), .inr (s ▸ r), .inr (r ▸ s), .inr (s.trans r)]
/-- The step at the counts a and b keeps o, where the set has no window or stands later, or takes the set. -/
theorem Best.keep {N h i j z D o a b} (g : Best N h i j z D o) (k : Valid N i j z a b → (win h i j (canon i j z a b)).isSome →
    ∃ y ∈ o, Before y.1 (canon i j z a b)) : Best N h i j z (fun x y => D x y ∨ x = a ∧ y = b) o :=
  ⟨fun x y d v w => d.elim (fun d => g.1 x y d v w) fun ⟨e, e'⟩ => by subst e e'; exact let ⟨u, hu, r⟩ := k v w; ⟨u, hu, .inr r⟩,
    fun y hy => let ⟨x, x', d, r⟩ := g.2 y hy; ⟨x, x', .inl d, r⟩⟩
theorem Best.take {N h i j z D o a b H} (g : Best N h i j z D o) (v : Valid N i j z a b) (w : win h i j (canon i j z a b) = some H)
    (k : ∀ y ∈ o, Before (canon i j z a b) y.1) : Best N h i j z (fun x y => D x y ∨ x = a ∧ y = b) (some (canon i j z a b, H)) := by
  refine ⟨fun x y d v' w' => ⟨_, rfl, ?_⟩, fun y hy => by cases hy; exact ⟨a, b, .inr ⟨rfl, rfl⟩, v, rfl, w⟩⟩
  rcases d with d | ⟨rfl, rfl⟩
  · obtain ⟨u, hu, r⟩ := g.1 x y d v' w'
    exact .inr (r.elim (fun r => r ▸ k u hu) fun r => (k u hu).trans r)
  · exact .inl rfl
/-- The lowest place at which two sets differ tells their order. -/
theorem before_low {A B : ℕ} (hA : A < 2 ^ 32) (hB : B < 2 ^ 32) (ne : A ≠ B) : let t := (List.range 32).findIdx (A ^^^ B).testBit
    t < 32 ∧ (A.testBit t = true → Before A B) ∧ (¬ A.testBit t = true → Before B A) := by
  intro t
  obtain ⟨u, hu⟩ := Nat.exists_testBit_of_ne_zero (show A ^^^ B ≠ 0 from fun e => ne (Nat.xor_eq_zero_iff.1 e))
  have lt : t < (List.range 32).length := List.findIdx_lt_length_of_exists ⟨u, List.mem_range.2 (bit_lt (Nat.xor_lt_two_pow hA hB) hu), hu⟩
  have at' : (A ^^^ B).testBit t = true := by simpa using List.findIdx_getElem (w := lt)
  have low (v : ℕ) (hv : v < t) : A.testBit v = true ↔ B.testBit v = true := by
    have := List.not_of_lt_findIdx (p := (A ^^^ B).testBit) (xs := List.range 32) hv
    simp only [List.getElem_range, Nat.testBit_xor] at this
    revert this; cases A.testBit v <;> cases B.testBit v <;> simp
  rw [Nat.testBit_xor] at at'
  refine ⟨by simpa using lt, fun c => ⟨t, c, by simpa [c] using at', low⟩, fun c => ⟨t, by simpa [c] using at', c, fun v hv => (low v hv).symm⟩⟩
end Refine.RimeEarned.Groups
