import MoulinUnaided.Layout.Placing
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Finset MoulinUnaided.Box
variable {k : Kind}

def range' : ℕ → ℕ × ℕ := fun n => [(0, 0), (0, 0), (0, 552), (552, 676), (676, 764), (0, 0), (0, 30720), (30720, 30984),
  (0, 0), (764, 1040), (1040, 1084), (1084, 1370), (1436, 1579), (1809, 1874), (1884, 1910), (1914, 1927), (1370, 1412),
  (1579, 1599), (1874, 1884), (1910, 1914), (1927, 1929), (1599, 1809), (1412, 1436), (30984, 31116), (31302, 31429),
  (31116, 31242), (31242, 31302), (31429, 31459), (31459, 31471), (31471, 31477), (31477, 31561), (31561, 31601),
  (31601, 31621), (31621, 31629), (31629, 31633)].getD n (0, 0)
def whole (n : ℕ) : Bool := 5 ≤ n && n ≤ 7 || 23 ≤ n
theorem apart : ∀ n < 35, ∀ m < 35, n = m ∨ (range' m).2 ≤ (range' n).1 ∨ (range' n).2 ≤ (range' m).1 ∨ whole n ≠ whole m := by
  decide +kernel
theorem ranges_apart (n) (hn : n < 35) (m) (hm : m < 35) (a : (range' n).1 < (range' m).2) (b : (range' m).1 < (range' n).2)
    (c : 5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n ↔ 5 ≤ m ∧ m ≤ 7 ∨ 23 ≤ m) : n = m := by
  rcases apart n hn m hm with h | h | h | h
  · exact h
  · omega
  · omega
  · refine absurd ?_ h
    unfold whole
    rw [Bool.eq_iff_iff]
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using c
theorem range_le : ∀ n < 35, (range' n).2 ≤ 31633 ∧ (whole n ∨ (range' n).2 ≤ 1929) := by decide +kernel
theorem two {m j j' x x' : ℕ} (hx : x < m) (hx' : x' < m) (e : m * j + x = m * j' + x') : j = j' ∧ x = x' := by
  have a := congrArg (· / m) e
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx'] at a
  obtain rfl : j = j' := by omega
  exact ⟨rfl, by omega⟩
open Classical
def needs (k : Kind) : ℕ := match k with | .keygen => 31633 | .reshare => 0 | .batch nb => 244260 * nb
theorem join_facts : ∀ T : Finset (Fin 7), (joinOf T).isSome →
    joinNo T < (if Joins {3, 4, 5, 6} {0, 1, 2} T then 105 else 12) ∧ ∀ T', (joinOf T').isSome →
      (Joins {3, 4, 5, 6} {0, 1, 2} T ↔ Joins {3, 4, 5, 6} {0, 1, 2} T') → joinNo T = joinNo T' → T = T' := by
  unfold joinOf joinNo Joins
  simp only [Set.Nonempty, Finset.nonempty_iff_ne_empty]
  decide +kernel
def Loose (k : Kind) : Sign ⊕ Blind → Prop
  | .inl (.sg ..) => False | .inl s => s.Uses k | .inr β => β.Uses k
def no (k : Kind) : Sign ⊕ Blind → ℕ := Sum.elim k.signNo k.blindNo
def split (k : Kind) : Sign ⊕ Blind → ℕ × ℕ
  | .inl (.e ..) => (0, 0) | .inl (.lc ..) => (1, 0) | .inl (.bit (.U ..) ..) => (2, 0) | .inl (.nb ..) => (3, 552)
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
  | .inr (.join t ..) => Tn.no t
  | _ => 0
theorem tn_lt {nb : ℕ} {t : Tn} (h : (Kind.batch nb).Block t.1) : Tn.no t < 4 * nb := by
  obtain ⟨_, e, hb⟩ := h; cases e; have := t.2.2; unfold Tn.no; omega
theorem tn_inj {t t' : Tn} (h : Tn.no t = Tn.no t') : t = t' := by
  have := t.2.2; have := t'.2.2; unfold Tn.no at h; ext <;> omega
theorem round_lt {c : Cmp} {r : Fin 5} {u : Fin 12} {s : Fin 2} (h : 2 * u.val + 1 + s.val < c.len r) :
    2 * u.val + s.val < (if c.g = 23 then ![22, 11, 5, 2, 1] r else ![21, 10, 5, 2, 1] r) := by
  have : c.g = 22 ∨ c.g = 23 := by cases c <;> simp [Cmp.g]
  unfold Cmp.len at h
  rcases this with e | e <;> rw [e] at h ⊢ <;> fin_cases r <;> simp at h ⊢ <;> omega
theorem make_facts {x : Sign ⊕ Blind} (hx : Loose .keygen x) : let n := (split .keygen x).1
    n < 35 ∧ (5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n) ∧ (range' n).1 ≤ no .keygen x ∧ no .keygen x < (range' n).2 := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨b, g, j⟩ | ⟨b, g, j⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp only [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, Kind.Block, reduceCtorEq, false_and,
      exists_false, true_and] at hx
  iterate 3 (simp only [no, Sum.elim_inl, Sum.elim_inr, Kind.signNo, Kind.blindNo, split, range', List.getD_cons_succ,
    List.getD_cons_zero, NumId.g] at *; omega)
  iterate 2 (have := round_lt hx; fin_cases r <;> simp [no, Kind.blindNo, split, range', Cmp.g] at this ⊢ <;> omega)
  simp only [no, Sum.elim_inr, Kind.blindNo, split, range', List.getD_cons_succ, List.getD_cons_zero]; omega
theorem batch_facts {nb : ℕ} {x : Sign ⊕ Blind} (hx : Loose (.batch nb) x) : let n := (split (.batch nb) x).1
    let v := no (.batch nb) x; n < 35 ∧ ¬ (5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n) ∧ (n < 2 ∧ tryOf x = 0 ∧ v < 236544 * nb ∧ (n = 0 ↔ v / 11264 % 21 < 14) ∨
      tryOf x < 4 * nb ∧ 236544 * nb + 1929 * tryOf x + (range' n).1 ≤ v ∧ v < 236544 * nb + 1929 * tryOf x + (range' n).2) := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨b, g, j⟩ | ⟨b, g, j⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp only [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, reduceCtorEq, false_and] at hx
  iterate 3 (have := tn_lt hx; simp only [no, Sum.elim_inl, Kind.signNo, Kind.tryAt, Kind.blocks, split, range', tryOf,
    List.getD_cons_succ, List.getD_cons_zero, NumId.g] at *; omega)
  iterate 2 (obtain ⟨_, e, hb⟩ := hx; cases e; simp only [no, Sum.elim_inl, Kind.signNo, split, tryOf]
             rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt g.2]
             exact ⟨by omega, by omega, .inl ⟨by omega, trivial, by omega,
               by first | omega | exact ⟨fun _ => by omega, fun _ => trivial⟩⟩⟩)
  iterate 2 (have := tn_lt hx; simp only [no, Sum.elim_inr, Kind.blindNo, Kind.tryAt, Kind.blocks, split, range', tryOf,
    List.getD_cons_succ, List.getD_cons_zero, NumId.g] at *; omega)
  iterate 2 (have := tn_lt hx.1; have h := round_lt hx.2
             fin_cases r <;> simp [no, Kind.blindNo, Kind.tryAt, Kind.blocks, split, range', Cmp.g, tryOf] at h ⊢ <;> omega)
  have := tn_lt hx.1; have h := (join_facts T hx.2).1
  by_cases hT : Joins {3, 4, 5, 6} {0, 1, 2} T <;>
    simp only [no, Sum.elim_inr, Kind.blindNo, Kind.tryAt, Kind.blocks, split, range', tryOf, hT, if_true, if_false,
      List.getD_cons_succ, List.getD_cons_zero] at h ⊢ <;> omega
theorem hand_none {x : Sign ⊕ Blind} (hx : Loose .reshare x) : False := by
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨b, g, j⟩ | ⟨b, g, j⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
    simp [Loose, Sign.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, Kind.Block] at hx
theorem try_le {n : ℕ} (h : n < 35) (c : ¬ (5 ≤ n ∧ n ≤ 7 ∨ 23 ≤ n)) : (range' n).2 ≤ 1929 :=
  (range_le n h).2.resolve_left (by simpa [whole] using c)
theorem no_lt {x : Sign ⊕ Blind} (hx : Loose k x) : no k x < needs k := by
  rcases k with _ | nb | _
  · have := make_facts hx; have := (range_le _ this.1).1; simp only [needs]; omega
  · have a := batch_facts hx; have := try_le a.1 a.2.1; simp only [needs]; omega
  · exact (hand_none hx).elim
theorem class_eq {x y : Sign ⊕ Blind} (hx : Loose k x) (hy : Loose k y) (e : no k x = no k y) :
    (split k x).1 = (split k y).1 ∧ (k.blocks ≠ 0 → tryOf x = tryOf y) := by
  rcases k with _ | nb | _
  · have a := make_facts hx; have b := make_facts hy
    exact ⟨ranges_apart _ a.1 _ b.1 (by omega) (by omega) (iff_of_true a.2.1 b.2.1), fun h => absurd rfl h⟩
  · obtain ⟨h, c, a⟩ := batch_facts hx; obtain ⟨h', c', a'⟩ := batch_facts hy
    rw [e] at a
    have := try_le h c; have := try_le h' c'
    rcases a with a | a <;> rcases a' with a' | a'
    · omega
    · omega
    · omega
    · have t : tryOf x = tryOf y := by omega
      exact ⟨ranges_apart _ h _ h' (by omega) (by omega) (iff_of_false c c'), fun _ => t⟩
  · exact (hand_none hx).elim
theorem no_inj {x y : Sign ⊕ Blind} (hx : Loose k x) (hy : Loose k y) (e : no k x = no k y) : x = y := by
  obtain ⟨hc, ht⟩ := class_eq hx hy e
  have hb {b : Fin 8} (h : k.Block b) : k.blocks ≠ 0 := by obtain ⟨_, rfl, h⟩ := h; exact Nat.ne_zero_of_lt h
  rcases x with (⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, p, a⟩ | ⟨t, j⟩ | ⟨b, g, j⟩ | ⟨b, g, j⟩ | _) |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, p⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨m₁, m₂⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) <;>
  rcases y with (⟨i', j'⟩ | ⟨⟨t', j'⟩ | ⟨t', c'⟩ | c', p', a'⟩ | ⟨t', j'⟩ | ⟨b', g', j'⟩ | ⟨b', g', j'⟩ | _) |
    (⟨⟨t', j'⟩ | ⟨t', c'⟩ | c', p'⟩ | ⟨⟨t', j'⟩ | (⟨t', c'⟩ | c') | ⟨m₁', m₂'⟩, r', u', s'⟩ | ⟨t', c', T'⟩ | i') <;>
    simp only [split] at hc <;> (try (exfalso; (try split_ifs at hc) <;> (try simp only at hc) <;> omega)) <;>
    simp only [no, Sum.elim_inl, Sum.elim_inr, Kind.signNo, Kind.blindNo, Kind.tryAt] at e
  · congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht (hb hx))
    obtain ⟨h1, h2⟩ := two (m := 46) (j := j) (j' := j') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : j = j' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht (hb hx))
    obtain ⟨h1, h2⟩ := two (m := 44) (j := c) (j' := c') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : c = c' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain ⟨h1, h2⟩ := two (m := 44) (j := c) (j' := c') (x := 2 * p + a) (x' := 2 * p' + a') (by omega) (by omega) (by omega)
    obtain rfl : c = c' := Fin.ext h1
    congr 2 <;> ext <;> omega
  · obtain rfl := tn_inj (ht (hb hx))
    congr 2; ext; omega
  · obtain ⟨h1, h2⟩ := two (m := 11264) (x := g) (x' := g') g.2 g'.2 e
    congr 2 <;> ext <;> omega
  · obtain ⟨h1, h2⟩ := two (m := 11264) (x := g) (x' := g') g.2 g'.2 e
    congr 2 <;> ext <;> omega
  · exact hx.elim
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht (hb hx))
    obtain rfl : j = j' := Fin.ext (by omega)
    congr 2; ext; omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl := tn_inj (ht (hb hx))
    obtain rfl : c = c' := Fin.ext (by omega)
    congr 2; ext; omega
  · have := p.2; have := p'.2; simp only [NumId.g] at *
    obtain rfl : c = c' := Fin.ext (by omega)
    congr 2; ext; omega
  iterate 2
    obtain rfl : r = r' := Fin.ext (by omega)
    have h1 := round_lt hx.2; have h2 := round_lt hy.2
    obtain rfl := tn_inj (ht (hb hx.1))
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
    obtain rfl := tn_inj (ht (hb hx.1))
    by_cases u : Joins {3, 4, 5, 6} {0, 1, 2} T <;> by_cases v : Joins {3, 4, 5, 6} {0, 1, 2} T' <;>
      simp only [u, v, if_true, if_false, iff_self] at hc h1 h2 h3 e <;> try omega
    all_goals
      obtain rfl : c = c' := Fin.ext (by omega)
      rw [h3 trivial (by omega)]
  · congr 2; ext; omega
end MoulinUnaided.Proof.Placing
