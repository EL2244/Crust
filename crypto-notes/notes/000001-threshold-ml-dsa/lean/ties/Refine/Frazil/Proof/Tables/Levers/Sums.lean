import Refine.Frazil.Proof.Tables.Levers.Coins
/-! # The values of adders -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open _root_.MoulinCores.Circuits (Bit)
variable {C B S D : Type} [Inhabited B] {c : C}

/-! ## Numbers -/
theorem ones_append (a b : List Bit) : ones (a ++ b) = ones a + ones b := by simp [ones]
theorem ones_one (a : Bit) : ones [a] = a.val := by simp [ones]
theorem ones_take (l : List Bit) {k : ℕ} (h : k < l.length) : ones (l.take (k + 1)) = ones (l.take k) + (l[k]!).val := by
  rw [List.take_add_one, ones_append, List.getElem?_eq_getElem h, getElem!_pos l k h, Option.toList_some, ones_one]
theorem number_snoc (l : List Bit) (a : Bit) : number (l ++ [a]) = number l + 2 ^ l.length * a.val := by
  simp [number, Nat.ofDigits_append]
theorem number_take (l : List Bit) {k : ℕ} (h : k < l.length) : number (l.take (k + 1)) = number (l.take k) + 2 ^ k * (l[k]!).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l k h, Option.toList_some, number_snoc, List.length_take, min_eq_left h.le]
/-- The pieces with the weights of their columns. -/
def weighed (n : ℕ) (v : List Bit) : ℕ := (v.mapIdx fun i b => 2 ^ (i / n) * b.val).sum
theorem weighed_take {n k : ℕ} (v : List Bit) (h : n * k ≤ v.length) :
    weighed n (v.take (n * (k + 1))) = weighed n (v.take (n * k)) + 2 ^ k * ones ((v.drop (n * k)).take n) := by
  rw [mul_add, mul_one, List.take_add, weighed, List.mapIdx_append, List.sum_append, ones, ← List.sum_map_mul_left, weighed,
    List.length_take, min_eq_left h]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have : i < n := by simp at h1; omega
  simp only [List.getElem_mapIdx, List.getElem_map, Nat.add_mul_div_left _ _ (show 0 < n by omega), Nat.div_eq_of_lt this, zero_add]
theorem full_adder : ∀ a b d : Bit, a.val + b.val + d.val = (a + b + d).val + 2 * ((a + d) * (b + d) + d).val := by decide
theorem half_adder : ∀ a b : Bit, a.val + b.val = (a + b).val + 2 * (a * b).val := by decide
theorem open_adder : ∀ a x : Bit, a.val + x.val = (a + x).val + 2 * (x + x * (a + x)).val := by decide

/-! ## Columns -/
variable {o : Wide (StateT C Result) B S}
/-- A carry has one product, and its form has the value v. -/
def Carry (holds : C → B → Bit → Prop) (c : C) (t : Form B) (v : Bit) : Prop := Small t 1 ∧ t.products ≠ [] ∧ FH holds c t v
omit [Inhabited B] in
theorem Carry.up {holds : C → B → Bit → Prop} {c' : C} {t v} (h : Carry holds c t v) (u : Le holds c c') : Carry holds c' t v :=
  ⟨h.1, h.2.1, h.2.2.up u⟩

theorem column_tr {tot holds inv} (L : Law tot holds inv o.toOps) {bits vs} (h : All holds c bits vs) (h0 : vs ≠ []) :
    Tr tot holds inv (column o bits) c fun c' r => ∃ s cs, holds c' r.1 s ∧ List.Forall₂ (Carry holds c') r.2 cs ∧
      ones vs = s.val + 2 * ones cs ∧ cs.length = vs.length / 2 := by
  have e := h.length_eq
  have pos := List.length_pos_iff.2 h0
  unfold column
  rw [List.range_eq_range', e]
  refine (Tr.fold _ (fun k c' (r : B × List (Form B)) => ∃ s cs, holds c' r.1 s ∧ List.Forall₂ (Carry holds c') r.2 cs ∧
    ones (vs.take (2 * k + 1)) = s.val + 2 * ones cs ∧ cs.length = k) _ 0 c _ ⟨_, [], h.get pos, .nil, ?_, rfl⟩ ?_).bind ?_
  · rw [ones_take _ pos]; simp [ones]
  · rintro k c1 r - hk u1 ⟨s, cs, p1, p2, p3, p4⟩
    have hb := (h.up u1).get (i := 2 * k + 1) (by omega)
    have hd := (h.up u1).get (i := 2 * k + 2) (by omega)
    rw [mul_add, mul_one, ones_take _ (by omega), ones_take _ (by omega), p3]
    generalize vs[2 * k + 1]! = b at hb
    generalize vs[2 * k + 2]! = d at hd
    refine (L.sum c1 _ [s, d] false (by simp) (by simp) (.cons p1 (.cons hd .nil))).bind fun c2 y u2 q2 => ?_
    refine (L.sum c2 _ [b, d] false (by simp) (by simp) (.cons (u2 _ _ hb) (.cons (u2 _ _ hd) .nil))).bind fun c3 z u3 q3 => .map ?_
    have u := u2.trans u3
    refine (L.sum c3 _ [s, b, d] false (by simp) (by simp) (.cons (u _ _ p1) (.cons (u _ _ hb) (.cons (u _ _ hd) .nil)))).mono
      fun c4 y' u4 q4 => ⟨s + b + d, cs ++ [(s + d) * (b + d) + d], by simpa [add_assoc] using q4,
        List.rel_append (p2.imp fun _ _ p => p.up (u.trans u4)) (.cons ⟨⟨le_rfl, le_rfl⟩, by simp, ⟨[(s + d, b + d)], [d], false⟩,
          by simp [Form.value], rfl, .cons ⟨by simpa using u4 _ _ (u3 _ _ q2), by simpa using u4 _ _ q3⟩ .nil,
          .cons (u4 _ _ (u _ _ hd)) .nil⟩ .nil), ?_, by simp [p4]⟩
    have := full_adder s b d
    rw [ones_append, ones_one]; omega
  · rintro c1 r u1 ⟨s, cs, p1, p2, p3, p4⟩
    split
    · have l : bits.getLast! = bits[vs.length - 1]! := by rw [List.getLast!_eq_getElem!, e]
      have hb := (h.up u1).get (i := vs.length - 1) (by omega)
      have t := ones_take vs (k := vs.length - 1) (by omega)
      rw [show 2 * (0 + (vs.length - 1) / 2) + 1 = vs.length - 1 by omega] at p3
      rw [List.take_of_length_le (by omega), p3] at t
      rw [l, t]
      generalize vs[vs.length - 1]! = b at hb
      refine .map ((L.sum c1 _ [s, b] false (by simp) (by simp) (.cons p1 (.cons hb .nil))).mono fun c2 y u2 q => ⟨s + b, cs ++ [s * b],
        by simpa using q, List.rel_append (p2.imp fun _ _ p => p.up u2) (.cons ⟨⟨le_rfl, by simp⟩, by simp, ⟨[(s, b)], [], false⟩,
          by simp [Form.value], rfl, .cons ⟨u2 _ _ p1, u2 _ _ hb⟩ .nil, .nil⟩ .nil), ?_, by simp; omega⟩)
      have := half_adder s b
      rw [ones_append, ones_one]; omega
    · rw [List.take_of_length_le (by omega)] at p3
      exact .ret ⟨s, cs, p1, p2, p3, by omega⟩

variable {all : C → D → Bit → Prop} {H : ℕ → C → B → Bit → Prop} {Sh : ℕ → C → S → Bit → Prop} (W : Wired all o H Sh) (l : ℕ)
include W
theorem carries_tr {ts cs} (h : List.Forall₂ (Carry (H l) c) ts cs) : Wt all (ts.mapM (kept o.toOps)) c fun c' r => All (H l) c' r cs :=
  .run (Tr.mapM₂ _ (Carry (H l)) (H l) (fun _ _ _ _ u p => p.up u) (fun _ _ _ _ u => u _ _)
    (fun _ _ _ p => kept_tr (W.law l c) (p.1.mono (by norm_num)) (fun _ => p.2.1) (.inl p.2.1) p.2.2) _ _ _ h)

theorem addColumn_tr {bits vs x u} (h : All (H l) c bits vs) (h0 : vs ≠ []) (hx : H l c x u) : Wt all (addColumn o bits x) c fun c' r =>
    ∃ cs e, All (H l) c' r.1 cs ∧ cs ≠ [] ∧ Sh l c' r.2 e ∧ ones vs + u.val = e.val + 2 * ones cs := by
  have pos := List.length_pos_iff.2 h0
  unfold addColumn
  rw [h.length_eq]
  by_cases odd : vs.length % 2 = 1
  · simp only [if_pos odd]
    refine (Wt.run (column_tr (W.law l c) h h0)).bind ?_
    rintro c1 r u1 ⟨s, cs, p1, p2, p3, -⟩
    refine (carries_tr W l p2).bind fun c2 k u2 q2 => (W.add c2 r.1 x false).bind fun c3 y u3 q3 => (W.open c3 y).bind fun c4 e u4 q4 => ?_
    refine (W.times c4 x e).bind fun c5 z u5 q5 => .map ((W.add c5 x z false).mono fun c6 y' u6 q6 => ?_)
    have x2 := W.up l (u1.trans u2) _ _ hx
    have e4 : Sh l c4 e (s + u) := q4 l _ (by simpa using q3 l _ _ (W.up l u2 _ _ p1) x2)
    have x4 := W.up l (u3.trans u4) _ _ x2
    refine ⟨cs ++ [u + u * (s + u)], s + u, List.rel_append (q2.up (W.up l (u3.trans (u4.trans (u5.trans u6)))))
      (.cons (by simpa using q6 l _ _ (W.up l u5 _ _ x4) (q5 l _ _ x4 e4)) .nil), by simp, W.seen l (u5.trans u6) _ _ e4, ?_⟩
    have := open_adder s u
    rw [ones_append, ones_one]; omega
  · simp only [if_neg odd]
    refine (Wt.run (column_tr (W.law l c) (List.rel_append h (.cons hx .nil)) (by simp))).bind ?_
    rintro c1 r u1 ⟨s, cs, p1, p2, p3, p4⟩
    refine (carries_tr W l p2).bind fun c2 k u2 q2 => .map ((W.open c2 r.1).mono fun c3 e u3 q3 =>
      ⟨cs, s, q2.up (W.up l u3), List.ne_nil_of_length_pos (by simp at p4; omega), q3 l _ (W.up l u2 _ _ p1), ?_⟩)
    rwa [ones_append, ones_one] at p3

theorem adders_tr {x pieces up u v y} {n : ℕ} (h0 : x ≠ []) (hn : 0 < n) (hp : pieces.length = n * x.length)
    (hu : All (H l) c x u) (hv : All (H l) c pieces v) (hy : All (H l) c up y) : Wt all (adders o x pieces up) c fun c' r =>
      ∃ e sum carries, All (Sh l) c' r.1 e ∧ List.Forall₂ (FH (H l) c') r.2 (sum :: carries) ∧
        number e + 2 ^ u.length * (sum.val + 2 * ones carries) = number u + weighed n v + ones y := by
  have pos := List.length_pos_iff.2 h0
  have eu := hu.length_eq
  have ev := hv.length_eq
  unfold adders
  dsimp only
  rw [foldlM_index, List.length_zipIdx, hp, Nat.mul_div_cancel _ pos]
  refine (Tr.fold _ (fun k c' (s : List B × List S) => ∃ cs es, All (H l) c' s.1 cs ∧ (0 < k → cs ≠ []) ∧ All (Sh l) c' s.2 es ∧ es.length = k ∧
    number es + 2 ^ k * ones cs = number (u.take k) + weighed n (v.take (n * k)) + ones y) _ 0 c (up, [])
    ⟨y, [], hy, by simp, .nil, rfl, by simp [number, weighed]⟩ ?_).bind ?_
  · rintro k c1 s - hk u1 ⟨cs, es, p1, -, p3, p4, p5⟩
    have nk : n * (k + 1) ≤ v.length := by rw [← ev, hp]; exact Nat.mul_le_mul_left _ (by omega)
    rw [show x.zipIdx[k]! = (x[k]!, k) by simp [show k < x.length by omega]]
    refine .map ((addColumn_tr W l (List.rel_append (List.forall₂_take n (List.forall₂_drop (n * k) (hv.up (W.up l u1)))) p1)
      (List.ne_nil_of_length_pos (by simp only [List.length_append, List.length_take, List.length_drop]; rw [mul_add] at nk; omega))
      ((hu.up (W.up l u1)).get (by omega))).mono ?_)
    rintro c2 a u2 ⟨cs', e, q1, q2, q3, q4⟩
    refine ⟨cs', es ++ [e], q1, fun _ => q2, List.rel_append (p3.up (W.seen l u2)) (.cons q3 .nil), by simp [p4], ?_⟩
    rw [ones_append] at q4
    rw [number_snoc, p4, number_take _ (by omega), weighed_take _ (by rw [mul_add] at nk; omega), pow_succ]
    linear_combination (exp := 1) p5 + 2 ^ k * q4.symm
  · rintro c1 s u1 ⟨cs, es, p1, p2, p3, -, p5⟩
    refine (Wt.run (column_tr (W.law l c1) p1 (p2 (by omega)))).bind ?_
    rintro c2 r u2 ⟨s', cs', q1, q2, q3, -⟩
    refine .ret ⟨es, s', cs', p3.up (W.seen l u2), .cons ⟨⟨[], [s'], false⟩, by simp [Form.value], rfl, .nil, .cons q1 .nil⟩
      (q2.imp fun _ _ p => p.2.2), ?_⟩
    rwa [zero_add, List.take_of_length_le eu.ge, List.take_of_length_le (by rw [← ev, hp]), q3, eu] at p5

end Refine.Frazil.Tables.Proof
