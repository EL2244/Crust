import Refine.GyreHelpedBatch.Statement.Relay
import Refine.GyreHelpedBatch.Proof.KeygenLists
/-! # Loops that read, gather and write -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable {α β σ γ : Type}
/-- No encoding of a value with the property is the head of another. -/
def Apart (enc : α → Bytes) (S : α → Prop) : Prop := ∀ x y a b, S x → S y → enc x ++ a = enc y ++ b → x = y ∧ a = b
theorem readAs_none {enc : α → Bytes} {S b} (h : ∀ y, S y → b ≠ enc y) : readAs enc S b = none := by
  rw [readAs, read_none fun x e => h x.1 x.2 e.symm, Option.map_none]
theorem readAs_rest {enc : α → Bytes} {S} (h : Apart enc S) {x} (hx : S x) (rest : Bytes) :
    readAs enc S (enc x ++ rest) = if rest = [] then some x else none := by
  split_ifs with c
  · subst c
    rw [List.append_nil, readAs, read_enc (enc := fun x : {x // S x} => enc x.1) (x := ⟨x, hx⟩) fun y e =>
      Subtype.ext (h _ _ [] [] y.2 hx (by simpa using e)).1]
    rfl
  · exact readAs_none fun y hy e => c (h x y rest [] hx hy (by simpa using e)).2
theorem readAs_some {enc : α → Bytes} {S b x} (h : readAs enc S b = some x) : S x ∧ b = enc x := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y.2, (read_some e).symm⟩
theorem Apart.pre {enc : α → Bytes} {S} (h : Apart enc S) (p : Bytes) : Apart (p ++ enc ·) S := fun x y a b hx hy e =>
  h x y a b hx hy (by simpa using e)
/-- Cells whose lists are short and whose place fixes the count of their bytes. -/
def Fixed (S : ℕ → Cell → Prop) : Prop := ∀ i x y, S i x → S i y → Small x.1 ∧ x.2.length = y.2.length
theorem Fixed.one {S} (h : Fixed S) (i : ℕ) : Apart (fun x : Cell => wire x.1 ++ x.2) (S i) := fun x y a b hx hy e => by
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := wire_append_inj (h i x y hx hy).1 (h i y x hy hx).1 e
  obtain ⟨e3, e4⟩ := List.append_inj e2 (h i x y hx hy).2
  exact ⟨Prod.ext e1 e3, e4⟩
theorem cells_cons (x : Cell) (l) : cells (x :: l) = wire x.1 ++ x.2 ++ cells l := by simp [cells]
theorem cells_snoc (l) (x : Cell) : cells (l ++ [x]) = cells l ++ (wire x.1 ++ x.2) := by simp [cells]
theorem cells_head : ∀ (xs ys : List Cell) {S} (_ : Fixed S) (a b : Bytes), (∀ i (h : i < xs.length), S i xs[i]) → (∀ i (h : i < ys.length), S i ys[i]) →
    xs.length ≤ ys.length → cells xs ++ a = cells ys ++ b → xs = ys.take xs.length ∧ a = cells (ys.drop xs.length) ++ b
  | [], _, _, _, _, _, _, _, _, e => ⟨by simp, by simpa [cells] using e⟩
  | _ :: _, [], _, _, _, _, _, _, l, _ => by simp at l
  | x :: xs, y :: ys, S, h, a, b, hx, hy, l, e => by
    rw [cells_cons, cells_cons, List.append_assoc, List.append_assoc _ (cells ys)] at e
    obtain ⟨rfl, e'⟩ := h.one 0 x y (cells xs ++ a) (cells ys ++ b) (hx 0 (by simp)) (hy 0 (by simp)) e
    obtain ⟨e1, e2⟩ := cells_head xs ys (S := fun i => S (i + 1)) (fun i => h (i + 1)) a b (fun i hi => hx (i + 1) (by simpa using hi))
      (fun i hi => hy (i + 1) (by simpa using hi)) (by simpa using l) e'
    exact ⟨by simpa using e1, by simpa using e2⟩
theorem Fixed.apart {S} (h : Fixed S) (n : ℕ) : Apart cells (Laid n S) := fun x y a b hx hy e => by
  obtain ⟨e1, e2⟩ := cells_head x y h a b hx.2 hy.2 (by rw [hx.1, hy.1]) e
  rw [hx.1, ← hy.1] at e1 e2
  exact ⟨by simpa using e1, by simpa [cells] using e2⟩
theorem wire_apart {S : List Fq → Prop} (h : ∀ x, S x → Small x) : Apart wire S := fun x y _ _ hx hy e => wire_append_inj (h x hx) (h y hy) e

variable [Wide]
/-- After a read, the test that nothing follows gives the value in the whole message. -/
theorem whole {R : α → β → Prop} {S enc b} (h : Apart enc S) {a : α} {r'} (g : GyreHelped.Reads R S enc b (.Ok a) r') :
    r'.end ⦃ z => match z with
      | .Ok _ => ∃ x, readAs enc S b = some x ∧ R a x
      | .Err e => e = .Malformed ∧ readAs enc S b = none ⦄ := by
  obtain ⟨x, rest, g1, g2, rfl, g4⟩ := g
  refine spec_mono (end_spec r' g4) fun z hz => ?_
  rw [hz, readAs_rest h g2]
  split_ifs
  · exact ⟨x, rfl, g1⟩
  · exact ⟨rfl, rfl⟩
omit [Wide] in
theorem refused {R : α → β → Prop} {S enc b e r'} (g : GyreHelped.Reads R S enc b (.Err e) r') : e = .Malformed ∧ readAs enc S b = none :=
  ⟨g.1, readAs_none fun y hy e => g.2 y [] hy (by simpa using e)⟩
theorem list_inside (r : wire.Reader) (limit : Usize) (h : Inside r) : r.list limit ⦃ _ r' => Inside r' ⦄ := by
  unfold wire.Reader.list
  step with spec_pair (number_spec' r limit h.at) (number_inside r limit h) as ⟨x, r1, hb, hx, hi⟩
  cases x with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 hi
  | Ok m =>
    obtain ⟨_, _, rfl, ⟨-, e2⟩, -⟩ := hx
    simp only [branch_Ok, bind_tc_ok, hb]
    exact values_inside r m h e2

/-- A loop that reads cells, notes a failure in a flag and goes on. -/
theorem cells_loop {S : ℕ → Cell → Prop} (hS : Fixed S) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (rd : σ → wire.Reader) (fl : σ → Bool)
    (Acc : σ → List Cell → Prop) (sz : σ → ℕ) (fin : σ → γ) (m : Usize) (s : σ) {b} (h : At (rd s) b) (h1 : fl s = true) (h2 : Acc s []) (h3 : sz s = 0)
    (turn : ∀ (i : Usize) it it' s, i.val < m.val → nextOf it = ok (some i, it') → Inside (rd s) → sz s ≤ i.val → body (it, s) ⦃ c => ∃ s',
      c = .cont (it', s') ∧ Inside (rd s') ∧ sz s' ≤ i.val + 1 ∧ (fl s = false → fl s' = false) ∧ (fl s = true → ∀ rest xs, At (rd s) rest → Acc s xs →
        if fl s' = true then ∃ x rest', S i.val x ∧ rest = wire x.1 ++ x.2 ++ rest' ∧ At (rd s') rest' ∧ Acc s' (xs ++ [x])
        else ∀ x rest', S i.val x → rest ≠ wire x.1 ++ x.2 ++ rest') ⦄)
    (stop : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (fin s))) :
    loop body (⟨0#usize, m⟩, s) ⦃ g => ∃ s', g = fin s' ∧ GyreHelped.Reads Acc (Laid m.val S) cells b
      (if fl s' = true then .Ok s' else .Err .Malformed) (rd s') ⦄ := by
  refine index_loop _ (fun k s => Inside (rd s) ∧ sz s ≤ k ∧ if fl s = true then ∃ xs rest, Acc s xs ∧ Laid k S xs ∧ b = cells xs ++ rest ∧ At (rd s) rest
    else ∀ ys rest, Laid m.val S ys → b ≠ cells ys ++ rest) _ _ _ _ (by simp)
    ⟨inside_of h, by simp [h3], by rw [if_pos h1]; exact ⟨[], b, h2, ⟨rfl, by simp⟩, rfl, h⟩⟩ ?_ ?_
  · rintro i it it' s hi e ⟨g1, g2, g3⟩
    refine spec_mono (turn i it it' s hi e g1 g2) ?_
    rintro c ⟨s', rfl, k1, k2, k3, k4⟩
    refine ⟨s', rfl, k1, k2, ?_⟩
    cases f : fl s
    · rw [if_neg (by simp [k3 f])]; rwa [if_neg (by simp [f])] at g3
    rw [if_pos f] at g3
    obtain ⟨xs, rest, a1, a2, rfl, a4⟩ := g3
    have := k4 f rest xs a4 a1
    split_ifs at this ⊢
    · obtain ⟨x, rest', c1, rfl, c3, c4⟩ := this
      refine ⟨_, rest', c4, ⟨by simp [a2.1], fun j hj => ?_⟩, by simp [cells_snoc], c3⟩
      by_cases c : j < xs.length
      · rw [List.getElem_append_left c]; exact a2.2 j c
      · have : j = xs.length := by simp at hj; omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simpa [a2.1] using c1
    · intro ys rest' l e
      have c := (cells_head xs ys hS _ _ a2.2 l.2 (by rw [a2.1, l.1]; omega) e).2
      have lt : xs.length < ys.length := by rw [a2.1, l.1]; omega
      rw [List.drop_eq_getElem_cons lt, cells_cons, List.append_assoc] at c
      exact this _ _ (a2.1 ▸ l.2 _ lt) c
  · rintro it it' s e ⟨-, -, g3⟩
    rw [stop it it' s e]
    refine (spec_ok _).2 ⟨_, rfl, s, rfl, ?_⟩
    split_ifs at g3 ⊢
    · obtain ⟨xs, rest, a1, a2, a3, a4⟩ := g3; exact ⟨xs, rest, a1, a2, a3, a4⟩
    · exact ⟨rfl, g3⟩
omit [Wide] in
/-- A loop with a flag that stays set while each index passes a test. -/
theorem flag_loop (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (fl : σ → Bool) (P : ℕ → Prop) (Acc Sz : ℕ → σ → Prop) (fin : σ → γ)
    (m : Usize) (s : σ) (h1 : fl s = true) (h2 : Acc 0 s) (h3 : Sz 0 s)
    (turn : ∀ (i : Usize) it it' s, i.val < m.val → nextOf it = ok (some i, it') → Sz i.val s → (fl s = true → Acc i.val s) → body (it, s) ⦃ c => ∃ s',
      c = .cont (it', s') ∧ Sz (i.val + 1) s' ∧ (fl s' = true ↔ fl s = true ∧ P i.val) ∧ (fl s' = true → Acc (i.val + 1) s') ⦄)
    (stop : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (fin s))) :
    loop body (⟨0#usize, m⟩, s) ⦃ g => ∃ s', g = fin s' ∧ (fl s' = true ↔ ∀ i < m.val, P i) ∧ (fl s' = true → Acc m.val s') ⦄ := by
  refine index_loop _ (fun k s => Sz k s ∧ (fl s = true ↔ ∀ i < k, P i) ∧ (fl s = true → Acc k s)) _ _ _ _ (by simp)
    ⟨h3, by simp [h1], fun _ => h2⟩ ?_ ?_
  · rintro i it it' s hi e ⟨g1, g2, g3⟩
    refine spec_mono (turn i it it' s hi e g1 g3) ?_
    rintro c ⟨s', rfl, k1, k2, k3⟩
    exact ⟨s', rfl, k1, by rw [k2, g2, Nat.forall_lt_succ_right], k3⟩
  · rintro it it' s e ⟨-, g2, g3⟩
    rw [stop it it' s e]
    exact (spec_ok _).2 ⟨_, rfl, s, rfl, g2, g3⟩
omit [Wide] in
/-- A loop that only tests. -/
theorem test_loop (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (P : ℕ → Prop) (m : Usize)
    (turn : ∀ (i : Usize) it it' k, i.val < m.val → nextOf it = ok (some i, it') → body (it, k) ⦃ c => ∃ k',
      c = .cont (it', k') ∧ (k' = true ↔ k = true ∧ P i.val) ⦄)
    (stop : ∀ it it' k, nextOf it = ok (none, it') → body (it, k) = ok (.done k)) :
    loop body (⟨0#usize, m⟩, true) ⦃ k => k = true ↔ ∀ i < m.val, P i ⦄ :=
  spec_mono (flag_loop body id P (fun _ _ => True) (fun _ _ => True) id m true rfl trivial trivial (fun i it it' k hi e _ _ =>
    spec_mono (turn i it it' k hi e) fun _ ⟨k', a, b⟩ => ⟨k', a, trivial, b, fun _ => trivial⟩) stop) fun _ ⟨_, a, b, _⟩ => a ▸ b
omit [Wide] in
/-- A loop that appends one piece of bytes at each index. -/
theorem write_loop (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (out : σ → List U8) (piece : ℕ → Bytes) (m : Usize) (s : σ)
    (hm : m.val ≤ 4096) (h : (out s).length ≤ 2 ^ 40) (hp : ∀ i < m.val, (piece i).length ≤ 2 ^ 36)
    (turn : ∀ (i : Usize) it it' s, i.val < m.val → nextOf it = ok (some i, it') → (out s).length < 2 ^ 49 → body (it, s) ⦃ c => ∃ s',
      c = .cont (it', s') ∧ bytes (out s') = bytes (out s) ++ piece i.val ⦄)
    (stop : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, m⟩, s) ⦃ s' => bytes (out s') = bytes (out s) ++ (List.range m.val).flatMap piece ⦄ := by
  refine index_loop _ (fun k s' => bytes (out s') = bytes (out s) ++ (List.range k).flatMap piece ∧ (out s').length ≤ 2 ^ 40 + k * 2 ^ 36) _ _ _ _
    (by simp) ⟨by simp, by simpa using h⟩ ?_ ?_
  · rintro i it it' s' hi e ⟨g1, g2⟩
    refine spec_mono (turn i it it' s' hi e (by omega)) ?_
    rintro c ⟨s'', rfl, k⟩
    refine ⟨s'', rfl, by rw [k, g1, List.range_succ]; simp, ?_⟩
    have := congrArg List.length k
    have := hp i hi
    simp only [bytes_length, List.length_append] at *
    omega
  · rintro it it' s' e ⟨g1, -⟩
    rw [stop it it' s' e]
    exact (spec_ok _).2 ⟨_, rfl, g1⟩
omit [Wide] in
/-- A loop that pushes one item at each index. -/
theorem map_loop {T : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (f : T → β)
    (item : ℕ → β) (a m : Usize) (s : alloc.vec.Vec T) (ham : a.val ≤ m.val) (hm : m.val ≤ 4096) (h : s.val.length ≤ 4096)
    (turn : ∀ (i : Usize) it it' (s : alloc.vec.Vec T), i.val < m.val → nextOf it = ok (some i, it') → s.val.length ≤ 8192 → body (it, s) ⦃ c => ∃ v s',
      c = .cont (it', s') ∧ s'.val = s.val ++ [v] ∧ f v = item i.val ⦄)
    (stop : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨a, m⟩, s) ⦃ s' => s'.val.map f = s.val.map f ++ (List.range' a.val (m.val - a.val)).map item ⦄ := by
  refine index_loop _ (fun k (s' : alloc.vec.Vec T) => a.val ≤ k ∧ s'.val.map f = s.val.map f ++ (List.range' a.val (k - a.val)).map item ∧
    s'.val.length ≤ 4096 + k) _ _ _ _ ham ⟨le_rfl, by simp, by omega⟩ ?_ ?_
  · rintro i it it' s' hi e ⟨g0, g1, g2⟩
    refine spec_mono (turn i it it' s' hi e (by omega)) ?_
    rintro c ⟨v, s'', rfl, k1, k2⟩
    refine ⟨s'', rfl, by omega, ?_, by simp [k1]; omega⟩
    rw [k1, List.map_append, g1, show i.val + 1 - a.val = (i.val - a.val) + 1 by omega, List.range'_concat]
    simp [k2, show a.val + (i.val - a.val) = i.val by omega]
  · rintro it it' s' e ⟨-, g1, -⟩
    rw [stop it it' s' e]
    exact (spec_ok _).2 ⟨_, rfl, g1⟩

/-! ## Replies -/
omit [Wide] in
theorem reply_at (replies : Slice (alloc.vec.Vec U8)) (i : Usize) (h : i.val < replies.val.length) :
    replies.index_usize i ⦃ v => v ∈ replies.val ∧ bytes v.val = replyOf replies.val i.val ⦄ := by
  step as ⟨v, hv⟩
  exact ⟨hv ▸ List.getElem_mem _, by simp [hv, replyOf, owned, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩
omit [Wide] in
theorem after_tag (v : alloc.vec.Vec U8) (h : bytes v.val ≠ []) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v ⟨1#usize⟩ ⦃ s => bytes s.val = (bytes v.val).tail ∧
      s.val.length ≤ v.val.length ⦄ := by
  have : 1 ≤ v.val.length := by rw [← bytes_length]; exact List.length_pos_iff.2 h
  step as ⟨s, hs⟩
  rw [hs]
  exact ⟨by simp [bytes], by simp⟩
omit [Wide] in
theorem cut_spec (v : alloc.vec.Vec U8) (a e : Usize) (n : ℕ) (he : e.val = a.val + n) (h : e.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, e⟩ ⦃ s => bytes s.val = cut (bytes v.val) a.val n ∧ s.val.length = n ⦄ := by
  step as ⟨s, hs, hl⟩
  refine ⟨?_, by rw [hs]; simp [List.slice]; omega⟩
  rw [hs, cut, bytes, bytes, List.slice, ← List.map_drop, ← List.map_take, he, Nat.add_sub_cancel_left]
omit [Wide] in
theorem wire_le {v : List Fq} (h : Small v) : (wire v).length ≤ 2 ^ 35 := by
  unfold GyreHelped.Small at h; rw [wire_length]; omega
omit [Wide] in
theorem every_some [Inhabited α] {n} {f : ℕ → Option α} (h : ∀ i < n, (f i).isSome) : every n f = some fun i => (f i).getD default := if_pos h
omit [Wide] in
theorem every_none [Inhabited α] {n} {f : ℕ → Option α} (h : ¬ ∀ i < n, (f i).isSome) : every n f = none := if_neg h
/-- The first items of a vector hold the values that were read. -/
def Got {T : Type} [Inhabited T] (R : T → α → Prop) (x : ℕ → α) (k : ℕ) (l : List T) : Prop := l.length = k ∧ ∀ i < k, R l[i]! (x i)
omit [Wide] in
theorem Got.snoc {T : Type} [Inhabited T] {R : T → α → Prop} {x k l v} (h : Got R x k l) (hv : R v (x k)) : Got R x (k + 1) (l ++ [v]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases c : i < k
  · rw [getElem!_pos _ i (by simp [h.1]; omega), List.getElem_append_left (h.1 ▸ c), ← getElem!_pos _ i (h.1 ▸ c)]; exact h.2 i c
  · obtain rfl : i = k := by omega
    rw [getElem!_pos _ i (by simp [h.1]), List.getElem_append_right (by rw [h.1])]
    simpa [h.1] using hv
end Refine.GyreHelpedBatch.Relay
