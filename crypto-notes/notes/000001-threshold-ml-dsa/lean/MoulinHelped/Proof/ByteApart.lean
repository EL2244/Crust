import MoulinHelped.Proof.BytePack
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
open Moulin.Engine (nth)

theorem labels_apart : LabelsApart := by unfold LabelsApart; decide +kernel

theorem pack_len (f : Form) (v : Vals) : (pack f v).length = Form.size f := pack_length f v

theorem encode_length_le : ∀ l : List Bytes, (∀ p ∈ l, p.length < 2 ^ 2037) → (encode l).length ≤ (l.map fun p => 256 + p.length).sum
  | [], _ => by simp [encode_nil]
  | p :: l, h => by
    rw [encode_cons, List.length_append, List.map_cons, List.sum_cons]
    have a := lenBytes_lt (h p (List.mem_cons_self ..))
    have b := encode_length_le l fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.length_cons, List.length_append, List.length_reverse, le_length]
    omega

set_option exponentiation.threshold 3000 in
theorem small_lt {n : ℕ} (h : n < 2 ^ 11) : n < 2 ^ 2037 := lt_of_lt_of_le h (@Nat.pow_le_pow_right 2 (by decide) 11 2037 (by decide))

theorem tie_apart : TieApart := by
  intro x x' e
  have h1 : (encode [List.ofFn x.1, pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2]).length < 2 ^ 2037 := by
    refine (encode_length_le _ ?_).trans_lt ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [List.length_ofFn, pack_len, le_length] <;> norm_num [Form.size, width] <;> exact small_lt (by norm_num)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_ofFn, pack_len, le_length]
      norm_num [Form.size, width]
      exact small_lt (by norm_num)
  have p := encode_inj _ _ h1 e
  simp only [List.cons.injEq, and_true] at p
  obtain ⟨a, b, c⟩ := p
  have ha : x.1 = x'.1 := List.ofFn_injective a
  have cutω (ω : Omega) : cut (Form.span [(false, 12)]) (ofP (nth ω)) = ofP (nth ω) := by
    funext i
    simp only [cut, Form.span, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, span, ofP]
    by_cases hi : i < 12 <;> simp [hi, nth]
  have hb := pack_inj _ _ _ (cutω _) (cutω _) b
  have hω : x.2.1 = x'.2.1 := by
    funext i
    have := congrArg (fun v => (v i.val).1) hb
    simpa [ofP, nth] using this
  have hc : x.2.2 = x'.2.2 := Fin.ext (le_inj (by omega) (by omega) c)
  ext1
  · exact ha
  · exact Prod.ext hω hc
theorem le2_inj {a c : Fin (2 ^ 16)} (e : le 2 a.val = le 2 c.val) : a = c :=
  Fin.ext (le_inj (by have := a.2; omega) (by have := c.2; omega) e)

theorem le8_ne : le 8 q ≠ le 8 Moulin.P := fun e => by
  have := le_inj (by norm_num [q]) (by norm_num [Moulin.P]) e
  norm_num [q, Moulin.P] at this

def Spot.tag (a : Use × Bool) : Option (String × List Bytes) := (StreamId.input ((a.1, a.2, 0, 0) : StreamId)).map fun p => (p.1, p.2.drop 2)

theorem input_eq (x : StreamId) : x.input = (Spot.tag (x.1, x.2.1)).map fun p => (p.1, [le 2 x.2.2.1, le 2 x.2.2.2] ++ p.2) := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> rfl

theorem tag_inj : ∀ a a' : Use × Bool, Spot.tag a ≠ none → Spot.tag a = Spot.tag a' → a = a' := by decide +kernel

theorem input_inj {x x' : StreamId} {y : String × List Bytes} (h : x.input = some y) (h' : x'.input = some y) : x = x' := by
  rw [input_eq] at h h'
  obtain ⟨u, b, i, j⟩ := x
  obtain ⟨u', b', i', j'⟩ := x'
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨e1, ei, ej, e2⟩ := e
  have ht : Spot.tag (u, b) = Spot.tag (u', b') := by rw [hp, hp', Prod.ext e1.symm e2.symm]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (tag_inj _ _ (by rw [hp]; exact Option.some_ne_none _) ht)
  rw [le2_inj ei.symm, le2_inj ej.symm]

theorem tag_ok : ∀ a : Use × Bool, (Spot.tag a).all (fun p => decide (p.1 ∈ labels) && decide (p.2.length ≤ 3) &&
    p.2.all (fun q => decide (q.length ≤ 8))) = true := by decide +kernel

theorem input_ok {z : StreamId} {w : String × List Bytes} (hz : z.input = some w) :
    w.1 ∈ labels ∧ w.2.length ≤ 5 ∧ ∀ p ∈ w.2, p.length ≤ 8 := by
  rw [input_eq] at hz
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hz
  have h := tag_ok (z.1, z.2.1)
  rw [hp] at h
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, by simp; omega, fun q hq => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hq
  rcases hq with rfl | rfl | hq
  · simp [le_length]
  · simp [le_length]
  · exact h3 q hq

theorem input_short {z : StreamId} {w : String × List Bytes} (hz : z.input = some w) : (encode w.2).length < 2 ^ 2037 := by
  obtain ⟨-, h2, h3⟩ := input_ok hz
  refine (encode_length_le _ fun p hp => small_lt (by have := h3 p hp; omega)).trans_lt (small_lt ?_)
  have := List.sum_le_card_nsmul (w.2.map fun p => 256 + p.length) 264 (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := h3 p hp; omega)
  simp only [List.length_map, smul_eq_mul] at this
  omega

theorem inputs_apart : InputsApart := by
  intro x x' y y' hx hx' hl he
  have e1 : y.1 = y'.1 := List.inj_on_of_nodup_map labels_apart (input_ok hx).1 (input_ok hx').1 hl
  have e2 : y.2 = y'.2 := encode_inj _ _ (input_short hx) he
  have : y = y' := Prod.ext e1 e2
  subst this
  exact input_inj hx hx'
end MoulinHelped.Byte
