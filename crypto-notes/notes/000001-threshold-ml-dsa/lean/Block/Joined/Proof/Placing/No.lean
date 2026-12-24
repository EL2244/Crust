import Block.Joined.Layout.Rule
import MoulinUnaided.Proof.Placing.A5No
/-! # The numbers of free slots are apart -/
noncomputable section
namespace Block.Joined.Placing
open Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Layout (joinNo)
open MoulinUnaided.Proof.Placing (range' whole ranges_apart range_le two try_le)
open MoulinTracked.Lines (p18)
variable {k : Kind}
open Classical

theorem join_facts : ∀ T : Finset (Fin 7), (joinOf T).isSome →
    joinNo T < (if Joins {3, 4, 5, 6} {0, 1, 2} T then 105 else 12) ∧ ∀ T', (joinOf T').isSome →
      (Joins {3, 4, 5, 6} {0, 1, 2} T ↔ Joins {3, 4, 5, 6} {0, 1, 2} T') → joinNo T = joinNo T' → T = T' :=
  MoulinUnaided.Proof.Placing.join_facts
def Loose (k : Kind) : Sign ⊕ Blind → Prop
  | .inl (.sg ..) => False | .inl s => s.Uses k | .inr β => β.Uses k
def no : Sign ⊕ Blind → ℕ := Sum.elim signNo blindNo
def split : Sign ⊕ Blind → ℕ × ℕ
  | .inl (.pt ..) => (0, 0) | .inl (.own ..) => (1, 0) | .inl (.bit (.U ..) ..) => (2, 0) | .inl (.nb ..) => (3, 552)
  | .inl (.bit (.cand (.try ..)) ..) => (4, 676) | .inl (.qm ..) => (6, 0)
  | .inl (.bit (.cand (.key _)) ..) => (7, 0) | .inl (.sg ..) => (8, 0)
  | .inr (.pair (.U ..) _) => (9, 764) | .inr (.pair (.cand (.try ..)) _) => (10, 1040)
  | .inr (.round (.th ..) r ..) => (11 + r, 764 + ![320, 672, 1045, 1120, 1150] r)
  | .inr (.round (.good (.try ..)) r ..) => (16 + r, 764 + ![606, 815, 1110, 1146, 1163] r)
  | .inr (.join _ _ T) => if Joins {3, 4, 5, 6} {0, 1, 2} T then (21, 1599) else (22, 1412)
  | .inr (.pair (.cand (.key _)) _) => (23, 0) | .inr (.gram _) => (24, 0)
  | .inr (.round (.good (.key _)) r ..) => (25 + r, 0) | .inr (.round (.cap ..) r ..) => (30 + r, 0)
def tryOf : Sign ⊕ Blind → ℕ
  | .inl (.bit (.U t _) ..) | .inl (.bit (.cand (.try t _)) ..) | .inl (.nb t _) | .inr (.pair (.U t _) _)
  | .inr (.pair (.cand (.try t _)) _) | .inr (.round (.th t _) ..) | .inr (.round (.good (.try t _)) ..)
  | .inr (.join t ..) => t
  | _ => 0
theorem tn_inj {t t' : Tn} (h : t.val = t'.val) : t = t' := Fin.ext h
theorem round_lt {c : Cmp} {r : Fin 5} {u : Fin 12} {s : Fin 2} (h : 2 * u.val + 1 + s.val < c.len r) :
    2 * u.val + s.val < (if c.g = 23 then ![22, 11, 5, 2, 1] r else ![21, 10, 5, 2, 1] r) := by
  have : c.g = 22 ∨ c.g = 23 := by cases c <;> simp [Cmp.g]
  unfold Cmp.len at h
  rcases this with e | e <;> rw [e] at h ⊢ <;> fin_cases r <;> simp at h ⊢ <;> omega
theorem make_facts {x : Sign ⊕ Blind} (hx : Loose .keygen x) : let n := (split x).1
    n < 35 ∧ (5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n) ∧ (range' n).1 ≤ no x ∧ no x < (range' n).2 := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨m, b, g⟩ | ⟨b, g⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp only [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, reduceCtorEq, false_and,
      exists_false, true_and] at hx
  iterate 3 (simp only [no, Sum.elim_inl, Sum.elim_inr, signNo, blindNo, split, range', List.getD_cons_succ,
    List.getD_cons_zero, NumId.g] at *; omega)
  iterate 2 (have := round_lt hx; fin_cases r <;> simp [no, blindNo, split, range', Cmp.g] at this ⊢ <;> omega)
  simp only [no, Sum.elim_inr, blindNo, split, range', List.getD_cons_succ, List.getD_cons_zero]; omega
theorem block_facts {x : Sign ⊕ Blind} (hx : Loose .block x) : let n := (split x).1
    let v := no x; n < 35 ∧ ¬ (5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n) ∧ (n < 2 ∧ tryOf x = 0 ∧ v < 4953953 ∧ (n = 0 ↔ v < 3613153) ∨
      tryOf x < 238 ∧ 4953953 + 1929 * tryOf x + (range' n).1 ≤ v ∧ v < 4953953 + 1929 * tryOf x + (range' n).2) := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨m, b, g⟩ | ⟨b, g⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp only [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, reduceCtorEq, false_and] at hx
  iterate 3 (have := t.2; simp only [no, Sum.elim_inl, signNo, tryAt, split, range', tryOf,
    List.getD_cons_succ, List.getD_cons_zero, NumId.g] at *; omega)
  · have : m.val < 97 ∧ b.val < 193 ∧ g.val < 193 := ⟨m.2, b.2, g.2⟩
    simp only [no, Sum.elim_inl, signNo, split, tryOf]
    exact ⟨by omega, by omega, .inl ⟨by omega, trivial, by omega, fun _ => by omega, fun _ => trivial⟩⟩
  · have : g.val < 670400 := g.2
    simp only [no, Sum.elim_inl, signNo, split, tryOf]
    exact ⟨by omega, by omega, .inl ⟨by omega, trivial, by omega, by omega⟩⟩
  iterate 2 (have := t.2; simp only [no, Sum.elim_inr, blindNo, tryAt, split, range', tryOf,
    List.getD_cons_succ, List.getD_cons_zero, NumId.g] at *; omega)
  iterate 2 (have := t.2; have h := round_lt hx.2
             fin_cases r <;> simp [no, blindNo, tryAt, split, range', Cmp.g, tryOf] at h ⊢ <;> omega)
  have := t.2; have h := (join_facts T hx.2).1
  by_cases hT : Joins {3, 4, 5, 6} {0, 1, 2} T <;>
    simp only [no, Sum.elim_inr, blindNo, tryAt, split, range', tryOf, hT, if_true, if_false,
      List.getD_cons_succ, List.getD_cons_zero] at h ⊢ <;> omega
theorem hand_none {x : Sign ⊕ Blind} (hx : Loose .reshare x) : False := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨m, b, g⟩ | ⟨b, g⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses] at hx
theorem no_lt {x : Sign ⊕ Blind} (hx : Loose k x) : no x < k.needs := by
  rcases k with _ | _ | _
  · have := make_facts hx; have := (range_le _ this.1).1; simp only [Kind.needs]; omega
  · have a := block_facts hx; have := try_le a.1 a.2.1; simp only [Kind.needs]; omega
  · exact (hand_none hx).elim
theorem class_eq {x y : Sign ⊕ Blind} (hx : Loose k x) (hy : Loose k y) (e : no x = no y) :
    (split x).1 = (split y).1 ∧ (k = .block → tryOf x = tryOf y) := by
  rcases k with _ | _ | _
  · have a := make_facts hx; have b := make_facts hy
    exact ⟨ranges_apart _ a.1 _ b.1 (by omega) (by omega) (iff_of_true a.2.1 b.2.1), nofun⟩
  · obtain ⟨h, c, a⟩ := block_facts hx; obtain ⟨h', c', a'⟩ := block_facts hy
    rw [e] at a
    have := try_le h c; have := try_le h' c'
    rcases a with a | a <;> rcases a' with a' | a'
    · omega
    · omega
    · omega
    · have t : tryOf x = tryOf y := by omega
      exact ⟨ranges_apart _ h _ h' (by omega) (by omega) (iff_of_false c c'), fun _ => t⟩
  · exact (hand_none hx).elim
theorem no_inj {x y : Sign ⊕ Blind} (hx : Loose k x) (hy : Loose k y) (e : no x = no y) : x = y := by
  obtain ⟨hc, ht⟩ := class_eq hx hy e
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨m, b, g⟩ | ⟨b, g⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
  rcases y with (⟨i', j'⟩ | ⟨⟨t', j'⟩ | ⟨t', c'⟩ | c', p', a'⟩ | ⟨t', j'⟩ | ⟨m', b', g'⟩ | ⟨b', g'⟩ | _) |
    (⟨⟨t', j'⟩ | ⟨t', c'⟩ | c', p'⟩ | ⟨⟨t', j'⟩ | (⟨t', c'⟩ | c') | ⟨m₁', m₂'⟩, r', u', s'⟩ | ⟨t', c', T'⟩ | i') <;>
    simp only [split] at hc <;> (try (exfalso; (try split_ifs at hc) <;> (try simp only at hc) <;> omega)) <;>
    simp only [no, Sum.elim_inl, Sum.elim_inr, signNo, blindNo, tryAt] at e
  · congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht hx)
    obtain ⟨h1, h2⟩ := two (m := 46) (j := j) (j' := j') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : j = j' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht hx)
    obtain ⟨h1, h2⟩ := two (m := 44) (j := c) (j' := c') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : c = c' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain ⟨h1, h2⟩ := two (m := 44) (j := c) (j' := c') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : c = c' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · obtain rfl := tn_inj (ht hx)
    congr 2; ext; omega
  · have : b.val < 193 ∧ g.val < 193 ∧ b'.val < 193 ∧ g'.val < 193 := ⟨b.2, g.2, b'.2, g'.2⟩
    obtain rfl : m = m' := Fin.ext (by omega)
    obtain rfl : b = b' := Fin.ext (by omega)
    obtain rfl : g = g' := Fin.ext (by omega)
    rfl
  · have : g.val < 670400 ∧ g'.val < 670400 := ⟨g.2, g'.2⟩
    obtain rfl : b = b' := Fin.ext (by omega)
    obtain rfl : g = g' := Fin.ext (by omega)
    rfl
  · exact hx.elim
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht hx)
    obtain rfl : j = j' := Fin.ext (by omega)
    congr 2; ext; omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht hx)
    obtain rfl : c = c' := Fin.ext (by omega)
    congr 2; ext; omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl : c = c' := Fin.ext (by omega)
    congr 2; ext; omega
  iterate 2
    obtain rfl : r = r' := Fin.ext (by omega)
    have h1 := round_lt hx.2; have h2 := round_lt hy.2
    obtain rfl := tn_inj (ht hx.1)
    generalize hv : 2 * u.val + s.val = v at h1; generalize hv' : 2 * u'.val + s'.val = v' at h2
    rw [add_assoc, add_assoc _ (2 * u'.val), hv, hv'] at e
    have : v = v' := by fin_cases r <;> simp [Cmp.g] at h1 h2 e <;> omega
    fin_cases r <;> simp [Cmp.g] at h1 h2 e <;> simp only [Sum.inr.injEq, Blind.round.injEq, Cmp.th.injEq, Cmp.good.injEq,
      Cand.try.injEq, Cand.key.injEq, Cmp.cap.injEq, Fin.ext_iff, true_and] <;> omega
  iterate 2
    obtain rfl : r = r' := Fin.ext (by omega)
    have h1 := round_lt hx.2; have h2 := round_lt hy.2
    generalize hv : 2 * u.val + s.val = v at h1; generalize hv' : 2 * u'.val + s'.val = v' at h2
    rw [add_assoc, add_assoc _ (2 * u'.val), hv, hv'] at e
    have : v = v' := by fin_cases r <;> simp [Cmp.g] at h1 h2 e <;> omega
    fin_cases r <;> simp [Cmp.g] at h1 h2 e <;> simp only [Sum.inr.injEq, Blind.round.injEq, Cmp.th.injEq, Cmp.good.injEq,
      Cand.try.injEq, Cand.key.injEq, Cmp.cap.injEq, Fin.ext_iff, true_and] <;> omega
  · have h1 := join_facts T hx.2; have h2 := (join_facts T' hy.2).1
    have h3 := h1.2 T' hy.2
    have h1 := h1.1
    obtain rfl := tn_inj (ht hx.1)
    by_cases u : Joins {3, 4, 5, 6} {0, 1, 2} T <;> by_cases v : Joins {3, 4, 5, 6} {0, 1, 2} T' <;>
      simp only [u, v, if_true, if_false, iff_self] at hc h1 h2 h3 e <;> try omega
    all_goals
      obtain rfl : c = c' := Fin.ext (by omega)
      rw [h3 trivial (by omega)]
  · congr 2; ext; omega
end Block.Joined.Placing
