import Refine.NunatakCores.Proof.Circuit.Base
/-! # Algorithm 1 adds -/
noncomputable section
namespace Refine.NunatakCores.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open Refine.SeedEngine.Batch.Build (vec)
variable {C B P α β σ : Type}

theorem pure_ok {a b : α} {c d : C} (h : (pure a : Script C α) c = ok (b, d)) : b = a ∧ d = c := by
  have := Result.ok_injective (run_pure a c ▸ h); simp_all
/-- A map that returns, read backwards for Good and forwards for R. -/
theorem mapM_ok (Good : C → Prop) {f : α → Script C β} (R : α → β → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∀ c b c', f a c = ok (b, c') → Good c' → Good c ∧ R a b) → ∀ c out c', l.mapM f c = ok (out, c') → Good c' →
      Good c ∧ List.Forall₂ R l out
  | [], _, c, out, c', e, g => by obtain ⟨rfl, rfl⟩ := pure_ok (List.mapM_nil (m := Script C) ▸ e); exact ⟨g, .nil⟩
  | a :: l, h, c, out, c', e, g => by
    rw [List.mapM_cons] at e
    obtain ⟨b, c1, e1, e⟩ := run_bind_ok e
    obtain ⟨r, c2, e2, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨g1, h1⟩ := mapM_ok Good R l (fun a ha => h a (by simp [ha])) _ _ _ e2 g
    obtain ⟨g0, h0⟩ := h a (by simp) _ _ _ e1 g1
    exact ⟨g0, .cons h0 h1⟩
/-- The same for a fold. -/
theorem foldlM_ok (Good : C → Prop) {f : σ → α → Script C σ} (I : List α → σ → Prop) (l : List α)
    (h : ∀ pre a post s c s' c', l = pre ++ a :: post → f s a c = ok (s', c') → Good c' → Good c ∧ (I pre s → I (pre ++ [a]) s'))
    {s c s' c'} (e : l.foldlM f s c = ok (s', c')) (g : Good c') : Good c ∧ (I [] s → I l s') := by
  suffices H : ∀ post pre s c, l = pre ++ post → post.foldlM f s c = ok (s', c') → Good c ∧ (I pre s → I l s') from H l [] s c rfl e
  intro post; induction post with
  | nil => rintro pre s c rfl e; obtain ⟨rfl, rfl⟩ := pure_ok (List.foldlM_nil (m := Script C) ▸ e); exact ⟨g, by simp⟩
  | cons a post ih =>
    intro pre s c el e
    rw [List.foldlM_cons] at e
    obtain ⟨s1, c1, e1, e⟩ := run_bind_ok e
    obtain ⟨g1, h1⟩ := ih (pre ++ [a]) s1 c1 (by simp [el]) e
    obtain ⟨g0, h0⟩ := h pre a post s c s1 c1 el e1 g1
    exact ⟨g0, fun x => h1 (h0 x)⟩

/-- The count of the set bits of a column. -/
def pop (v : B → Bit) (l : List B) : ℕ := (l.map fun x => (v x).val).sum
theorem pop_append (v : B → Bit) (a b : List B) : pop v (a ++ b) = pop v a + pop v b := by simp [pop]
theorem pop_one (v : B → Bit) (a : B) : pop v [a] = (v a).val := by simp [pop]
theorem summed_cons (v : B → Bit) (a : List B) (l : List (List B)) : summed v (a :: l) = pop v a + 2 * summed v l := by
  simp [summed, pop, Nat.ofDigits_cons]
theorem numeral_cons (v : B → Bit) (a : B) (l : List B) : numeral v (a :: l) = (v a).val + 2 * numeral v l := by
  simp [numeral, Nat.ofDigits_cons]
theorem bit_lt (a : Bit) : a.val < 2 := ZMod.val_lt a
theorem half (a b : Bit) : a.val + b.val = (a + b).val + 2 * (a * b).val := by revert a b; decide
theorem full (a b c : Bit) : a.val + b.val + c.val = (a + c + b).val + 2 * ((a + c) * (b + c) + c).val := by revert a b c; decide
theorem second (a e x : Bit) : (a.val + 2 * e.val + x.val) % 4 = (a + x).val + 2 * (e + x * a).val := by revert a e x; decide

variable {G : circuit.Gates C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit} (L : Lawful G Good v u)

theorem first_ok {col col' : List B} {x c c'} (e : Gate.first G col c = ok ((x, col'), c')) (g : Good c') :
    Good c ∧ pop v col = (v x).val + pop v col' ∧ col.length = col'.length + 1 := by
  unfold Gate.first at e
  obtain ⟨rounds, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨y, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨e3, rfl⟩ := pure_ok e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  obtain ⟨e4, rfl⟩ := item_ok e2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e4
  have p := List.getElem_cons_eraseIdx_perm hi
  refine ⟨(mapM_ok Good (fun _ _ => True) col (fun a _ c b c' e g => ?_) _ _ _ e1 g).1, ?_, ?_⟩
  · obtain ⟨r, -, e⟩ := bind_ok e
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Result.ok_injective e)
    exact ⟨g, trivial⟩
  · simpa [pop] using ((p.map fun x => (v x).val).sum_eq).symm
  · simpa using p.length_eq.symm

include L
theorem keep_ok {l : List (B × B)} {e w c c'} (h : Gate.keep G l e c = ok (w, c')) (g : Good c') :
    Good c ∧ (l.length < 2 ^ 32 → v w = (l.map fun x => v x.1 * v x.2).sum + e.elim 0 v) :=
  let ⟨a, b⟩ := L.keep _ _ _ _ _ h g; ⟨a, fun hl => by rw [b, vec_val hl]⟩

theorem shrink_ok : ∀ (n : ℕ) (col next : List B) {col' next' c c'}, Gate.shrink G n col next c = ok ((col', next'), c') → Good c' →
    Good c ∧ pop v col + 2 * pop v next = pop v col' + 2 * pop v next' ∧ col'.length + next'.length ≤ col.length + next.length ∧
      (col.length ≤ n → col'.length ≤ 1)
  | 0, col, next, col', next', c, c', e, g => by
    obtain ⟨e', rfl⟩ := pure_ok e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact ⟨g, rfl, le_rfl, by omega⟩
  | n + 1, col, next, col', next', c, c', e, g => by
    rw [Gate.shrink] at e
    split at e
    · obtain ⟨e', rfl⟩ := pure_ok e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact ⟨g, rfl, le_rfl, fun _ => ‹_›⟩
    obtain ⟨⟨x, k1⟩, c1, e1, e⟩ := run_bind_ok e
    obtain ⟨⟨y, k2⟩, c2, e2, e⟩ := run_bind_ok e
    dsimp only at e
    split at e
    · rename_i h0
      obtain rfl := List.isEmpty_iff.1 h0
      obtain ⟨carry, c3, e3, e⟩ := run_bind_ok e
      obtain ⟨sum, c4, e4, e⟩ := run_bind_ok e
      obtain ⟨g4, a1, a2, a3⟩ := shrink_ok n _ _ e g
      obtain ⟨g3, b⟩ := L.xor _ _ _ _ _ e4 g4
      obtain ⟨g2, d⟩ := keep_ok L e3 g3
      obtain ⟨g1, p2, l2⟩ := first_ok (v := v) e2 g2
      obtain ⟨g0, p1, l1⟩ := first_ok (v := v) e1 g1
      have := half (v x) (v y)
      have d := d (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.elim_none] at d
      rw [pop_append, pop_one, pop_one, b, d] at a1
      simp only [pop, List.map_nil, List.sum_nil] at p2
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      exact ⟨g0, by rw [p1]; unfold pop at *; omega, by omega, fun _ => a3 (by omega)⟩
    · obtain ⟨⟨z, k3⟩, c3, e3, e⟩ := run_bind_ok e
      obtain ⟨left, c4, e4, e⟩ := run_bind_ok e
      obtain ⟨right, c5, e5, e⟩ := run_bind_ok e
      obtain ⟨carry, c6, e6, e⟩ := run_bind_ok e
      obtain ⟨sum, c7, e7, e⟩ := run_bind_ok e
      obtain ⟨g7, a1, a2, a3⟩ := shrink_ok n _ _ e g
      obtain ⟨g6, b7⟩ := L.xor _ _ _ _ _ e7 g7
      obtain ⟨g5, d⟩ := keep_ok L e6 g6
      obtain ⟨g4, b5⟩ := L.xor _ _ _ _ _ e5 g5
      obtain ⟨g3, b4⟩ := L.xor _ _ _ _ _ e4 g4
      obtain ⟨g2, p3, l3⟩ := first_ok (v := v) e3 g3
      obtain ⟨g1, p2, l2⟩ := first_ok (v := v) e2 g2
      obtain ⟨g0, p1, l1⟩ := first_ok (v := v) e1 g1
      have := full (v x) (v y) (v z)
      have d := d (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.elim_some] at d
      rw [pop_append, pop_append, pop_one, pop_one, b7, d, b4, b5] at a1
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      exact ⟨g0, by omega, by omega, fun _ => a3 (by omega)⟩

theorem total_ok {col : List B} {s products c c'} (e : Gate.total G col c = ok ((s, products), c')) (g : Good c') :
    Good c ∧ products.length + 1 = col.length ∧ pop v col % 4 = (v s).val + 2 * ((products.map fun x => v x.1 * v x.2).sum).val := by
  unfold Gate.total at e
  obtain ⟨x, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨e0, rfl⟩ := item_ok e1
  obtain ⟨y, l, rfl⟩ : ∃ y l, col = y :: l := by cases col <;> simp at e0 ⊢
  obtain rfl : y = x := by simpa using e0
  have := foldlM_ok Good (fun pre (s : B × List (B × B)) => s.2.length = pre.length ∧
    pop v (y :: pre) % 4 = (v s.1).val + 2 * ((s.2.map fun x => v x.1 * v x.2).sum).val) l ?_ e g
  · obtain ⟨a, b⟩ := this
    obtain ⟨b1, b2⟩ := b ⟨rfl, by have := bit_lt (v y); simp [pop]; omega⟩
    exact ⟨a, by simpa using b1, b2⟩
  · rintro pre a post ⟨s0, q⟩ c s' c' - e g
    obtain ⟨w, c1, e1, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨g0, b⟩ := L.xor _ _ _ _ _ e1 g
    refine ⟨g0, fun ⟨h1, h2⟩ => ⟨by simpa using h1, ?_⟩⟩
    dsimp only at *
    rw [← List.cons_append, pop_append, pop_one, List.map_append, List.sum_append, b, ← Nat.mod_add_mod, h2, second]
    simp

theorem addFrom_ok : ∀ (rest : List (List B)) (col : List B) {out c c'}, Gate.addFrom G col rest c = ok (out, c') → Good c' →
    Good c ∧ out.length = rest.length + 1 ∧
      (col.length + weight rest < 2 ^ 32 → numeral v out = (pop v col + 2 * summed v rest) % 2 ^ (rest.length + 1))
  | [], col, out, c, c', e, g => by simp [Gate.addFrom] at e
  | [last], col, out, c, c', e, g => by
    rw [Gate.addFrom] at e
    obtain ⟨⟨digit, products⟩, c1, e1, e⟩ := run_bind_ok e
    have key : ∀ last' c2, (do pure [digit, (← Gate.total G last').1] : Script C _) c2 = ok (out, c') →
        Good c2 ∧ ∃ t, out = [digit, t] ∧ (v t).val = pop v last' % 2 := by
      intro last' c2 e
      obtain ⟨⟨t, q⟩, c3, e3, e⟩ := run_bind_ok e
      obtain ⟨rfl, rfl⟩ := pure_ok e
      obtain ⟨g2, -, h⟩ := total_ok L e3 g
      exact ⟨g2, t, rfl, by have := bit_lt (v t); omega⟩
    dsimp only at e
    split at e
    · rename_i h0
      obtain rfl := List.isEmpty_iff.1 h0
      obtain ⟨last', c2, e2, e'⟩ := run_bind_ok e
      obtain ⟨rfl, rfl⟩ := pure_ok e2
      obtain ⟨g1, t, rfl, ht⟩ := key _ _ e'
      obtain ⟨g0, -, h⟩ := total_ok L e1 g1
      refine ⟨g0, rfl, fun _ => ?_⟩
      have := bit_lt (v digit)
      simp only [List.map_nil, List.sum_nil, ZMod.val_zero] at h
      simp only [numeral_cons, summed_cons, show numeral v [] = 0 from rfl, show summed v [] = 0 from rfl, List.length_singleton]
      omega
    · obtain ⟨w, c3, e3, e2⟩ := run_bind_ok e
      obtain ⟨last', c2, e4, e'⟩ := run_bind_ok e2
      obtain ⟨rfl, rfl⟩ := pure_ok e4
      obtain ⟨g2, t, rfl, ht⟩ := key _ _ e'
      obtain ⟨g1, d⟩ := keep_ok L e3 g2
      obtain ⟨g0, hl, h⟩ := total_ok L e1 g1
      refine ⟨g0, rfl, fun hw => ?_⟩
      have := bit_lt (v digit)
      have := bit_lt (v w)
      rw [pop_append, pop_one] at ht
      rw [show (products.map fun x => v x.1 * v x.2).sum = v w by rw [d (by omega)]; simp] at h
      simp only [numeral_cons, summed_cons, show numeral v [] = 0 from rfl, show summed v [] = 0 from rfl, List.length_singleton]
      omega
  | next :: more :: rest, col, out, c, c', e, g => by
    rw [Gate.addFrom] at e
    obtain ⟨⟨col', next'⟩, c1, e1, e⟩ := run_bind_ok e
    obtain ⟨x, c2, e2, e⟩ := run_bind_ok e
    obtain ⟨out', c3, e3, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨e4, rfl⟩ := item_ok e2
    obtain ⟨g1, a1, a2⟩ := addFrom_ok (more :: rest) next' e3 g
    obtain ⟨g0, b1, b2, b3⟩ := shrink_ok L _ _ _ e1 g1
    refine ⟨g0, by simp [a1], fun hw => ?_⟩
    obtain rfl : col' = [x] := by
      have := b3 le_rfl
      match col', this, e4 with
      | [y], _, e4 => simpa using e4
    have hx := bit_lt (v x)
    rw [pop_one] at b1
    rw [numeral_cons, a2 (by simp only [weight, List.map_cons, List.sum_cons, List.length_singleton] at *; omega), summed_cons v next,
      show pop v col + 2 * (pop v next + 2 * summed v (more :: rest)) = (v x).val + 2 * (pop v next' + 2 * summed v (more :: rest)) by omega,
      List.length_cons (a := next), pow_succ' 2 ((more :: rest).length + 1), Nat.mod_mul]
    congr 1
    · omega
    · congr 2; omega

theorem add_ok {columns : List (List B)} {out c c'} (e : Gate.add G columns c = ok (out, c')) (g : Good c') :
    Good c ∧ out.length = columns.length ∧ (weight columns < 2 ^ 32 → numeral v out = summed v columns % 2 ^ columns.length) := by
  match columns, e with
  | [], e => simp [Gate.add, Gate.addFrom] at e
  | col :: rest, e =>
    obtain ⟨a, b, d⟩ := addFrom_ok L rest col e g
    exact ⟨a, b, fun h => by rw [d (by simpa [weight] using h), summed_cons]; rfl⟩

end Refine.NunatakCores.Proof.Values
