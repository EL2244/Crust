import Refine.Yedoma.Proof.Keygen.Folds
/-! # Step 4 of key generation returns, with its values -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Builder
open _root_.seed_engine.program (Wire Public Ring)
open _root_.ExactSeeds.Lines (Bit bit num fold foldQ)

theorem card_others {k s : ℕ} (hk : k ≤ 13) (hs : s < k) : card (word32 (2 ^ k - 1) ^^^ word32 (2 ^ s)) = k - 1 := by
  have a : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hk
  have b : 2 ^ s ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (word32 (2 ^ k - 1) ^^^ word32 (2 ^ s)).val.testBit = fun j => decide (j < k) ^^ decide (s = j) := by
    funext j
    rw [UScalar.val_xor, word32_val (by omega), word32_val (by omega), Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  have : ∀ k ≤ 13, ∀ s < k, ((List.range 32).filter fun j => decide (j < k) ^^ decide (s = j)).length = k - 1 := by decide
  rw [card, listed, e, this k hk s hs]
theorem kept_one {n : Net} {a : Wire} {x : Node} (h : n.node a = some x) :
    n.kept [] (some a) = ⟨x.ring, x.count, x.ready + 1, .kept, .form [] (some a), 0#u32, false⟩ := by
  simp [Net.kept, Net.wires, Net.ring, Net.count, Net.ready, h]

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {D : Dealing} {p : Profile}
theorem again_gives (B : Builds E) (C : Clear gates (reading E V)) {ring c r U} (hr : ring = .Residue ∨ ring = .Short) (hc : c < lanes)
    (h : r ≤ u.net.last + 1) : (reading E V).Gives (36 * c + 258) u (again ring c r U) fun a u' => IsNode u'.net a.1 ring c r .given .free ∧
      a.2.length = 1 + card U ∧ ∀ w ∈ a.2, IsNode u'.net w ring c (r + 1) .kept (.form [] (some a.1)) := by
  unfold again
  refine gives_sound fun S _ => seq C (36 * c + 194) (gives_given B hc (by have := late_big; have := S.small; omega) (.inr hr)) (by omega) ?_
  rintro w u1 l1 ⟨a1, -⟩
  refine reads C gives_get ?_
  rintro _ rfl
  refine seq C 0 (gives_keepIn B ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using Net.has_of a1.node⟩
    (by rw [kept_one a1.node]; have := S.small; have := calls_of l1; dsimp only; omega))
    (by rw [kept_one a1.node]; rcases hr with rfl | rfl <;> simp [Node.price, span] <;> omega) ?_
  rintro ws u2 l2 ⟨⟨h1, h2, -⟩, -⟩
  rw [kept_one a1.node] at h2
  exact C.pure ⟨IsNode.within ⟨hc, _, a1.node, rfl, rfl, rfl, rfl, rfl⟩ (within_of l2), h1, fun w m => ⟨hc, _, h2 w m, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The values of a slot on true replies. -/
def Slot.Valued (x : Slot) (D : Dealing) (n : Net) (V : Values) : Prop := V.Agree n → ∀ l < x.short.count,
  line D x.long V (l % x.long.count) / 2 ^ 23 ≤ 126 ∧ total D x.toFirst V l / 2 ^ 10 ≤ 19 ∧
    (∀ j < 4, V.shownBit x.digits[6 + j]! l = bit (fold 10 3 (total D x.toFirst V l)) (6 + j)) ∧
    ∀ c < x.count, V.list x.picks c = l → ∀ j < 6, V.shownBit x.digits[j]! c = bit (fold 10 3 (total D x.toFirst V l)) j
/-- What step 4 gives in a slot. Its layout holds once all digits are known to stand by the round after the tops. -/
def Fourths (E : Sight) (V : Values) (D : Dealing) (p : Profile) (tops : ℕ) (x : First) (y : Slot) (u : Built) : Prop := y.toFirst = x ∧
  (∀ d ∈ y.digits, ∃ z ∈ u.net.shown d, z.ready ≤ u.net.last) ∧
  (∀ n, u.net.Within n → (∀ d ∈ y.digits, ∀ z ∈ n.shown d, z.ready ≤ tops + 1) → y.Laid p.slots tops n) ∧
  ∀ u' k t, (reading E V).Later k t u u' → y.Valued D u'.net V

theorem fourth_gives (B : Builds E) (C : Clear gates (reading E V)) {tops s : ℕ} {x : First} {y : List Wire × List Public}
    (hs : s < p.slots) (hp : p.slots ≤ 13) (ht : u.net.terms.slots.val = p.slots) (few : x.count ≤ 2816) (hy : Folds E V D x y u)
    (h0 : tops ≤ u.net.last) (h1 : ∀ d ∈ y.2, ∀ z ∈ u.net.shown d, z.ready ≤ tops) :
    (reading E V).Gives 240000 u (fourth p tops s x y.1 y.2) (Fourths E V D p tops x) := by
  have hc : x.count < lanes := few.trans_lt (by decide)
  unfold fourth
  refine gives_sound fun S _ => seq C 239900 (gives_turnTo B (by omega)) (by omega) ?_
  rintro _ u1 l1 -
  refine seq C 239800 (gives_picks B hc (by have := late_big; have := S.small; omega)) (by omega) ?_
  rintro pk u2 l2 ⟨a2, -⟩
  have l02 := C.next l1 l2
  refine seq C 204000 (C.mapM (k := 5806) (fun j d u' => IsReply u'.net x.count u'.net.last d ∧ ((reading E V).Agrees u' → ∀ c < x.count,
    V.list pk c < x.short.count → V.shownBit d c = (reading E V).row y.1 (V.list pk c) j)) ?_ ?_) (by simp) ?_
  · rintro j d v v' k l ⟨⟨h, z, h1, h2, h3, h4, h5⟩, g⟩
    exact ⟨⟨h, z, (within_of l).shown h1, h2, h3, h4.trans (within_of l).last, h5⟩, fun a => g (l.agrees a)⟩
  · intro j hj u3 l3
    simp only [List.length_range] at hj
    have hj' : j < y.1.length := by rw [hy.1.1]; exact hj
    have w3 := (within_of l02).trans (within_of l3)
    have b3 : u3.net.Bits y.1[j] x.short.count := (C.next l02 l3).has (hy.1.2 _ (List.getElem_mem hj'))
    rw [List.getElem_range, entry_eq hj', pure_bind, getElem!_pos y.1 j hj']
    refine gives_sound fun S3 _ => seq C 5742 (gives_pick B (by simp) (by simpa using b3.has) ((within_of l3).shown a2.shown) rfl rfl)
      (by omega) ?_
    rintro d u4 l4 ⟨a4, -⟩
    have r4 : max (u3.net.ready [y.1[j]]) tops ≤ u3.net.last :=
      max_le (Net.ready_last (by simpa using ⟨_, b3⟩)) (h0.trans w3.last)
    refine ((gives_opens B a4.node (by have := S3.small; have := calls_of l4; have := w3.last; dsimp only; omega) hc).more
      (by simp [span]; omega)).imp fun o u5 l5 a5 => ?_
    refine ⟨⟨hc, _, a5.shown, rfl, rfl, by rw [a5.2]; exact le_max_right _ _, rfl⟩, fun g c hc' hl => ?_⟩
    rw [Values.Agree.shownBit g a5.shown rfl hc']
    simp only [Rule.at, formAt, List.map_nil, List.sum_nil, zero_add, Option.elim]
    rw [Values.Agree.bit (l5.agrees g) a4.node rfl hc']
    simp [Rule.at, joined, ((within_of l4).bits b3).count, hl, Reading.row, hj', reading]
  rintro ds u3 l3 ⟨d1, d2⟩
  simp only [List.length_range] at d1
  have l03 := C.next l02 l3
  have fin : ∀ {k} u4 a b, (reading E V).Later k [] u3 u4 → (∀ n, u4.net.Within n → if 1 < p.slots then ∃ a' ∈ a, ∃ b' ∈ b,
      IsNode n a'.1 .Residue x.count tops .given .free ∧ IsNode n a'.2 .Residue x.count (tops + 1) .kept (.form [] (some a'.1)) ∧
      IsNode n b'.1 .Short x.count (tops + 1) .given .free ∧ b'.2.length = p.slots ∧
        ∀ w ∈ b'.2, IsNode n w .Short x.count (tops + 2) .kept (.form [] (some b'.1)) else a = none ∧ b = none) →
      Fourths E V D p tops x ⟨x, pk, ds ++ y.2, a, b⟩ u4 := by
    intro k u4 a b l4 hab
    have w4 := within_of l4
    have top : ∀ d ∈ y.2, IsReply u4.net x.short.count tops d ∧ ∃ z ∈ u4.net.shown d, z.ready ≤ u4.net.last := fun d m => by
      obtain ⟨z, z0, z1, z2, z3, z4, z5⟩ := hy.2.1.2 d m
      have w := within_of (C.next l03 l4)
      exact ⟨⟨z3, z, w.shown z0, z1, z2, h1 d m z z0, z4⟩, z, w.shown z0, z5.1.trans w.last⟩
    have low : ∀ d ∈ ds, IsReply u4.net x.count u4.net.last d := fun d m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      obtain ⟨h, z, h1, h2, h3, h4, h5⟩ := (d2 i hi).1
      exact ⟨h, z, w4.shown h1, h2, h3, h4.trans w4.last, h5⟩
    refine ⟨rfl, fun d m => ?_, fun n w hn => ⟨⟨hc, ((within_of l3).trans (w4.trans w)).shown a2.shown⟩,
      ⟨by simp [d1, hy.2.1.1], fun d m => ?_, fun d m => ?_⟩, hab n w⟩, fun u' k' t l g c hc' => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨-, z, h1, -, -, h4, -⟩ := low d m
        exact ⟨z, h1, h4⟩
      · exact (top d m).2
    · rw [List.take_left' d1] at m
      obtain ⟨h, z, h1, h2, h3, -, h5⟩ := low d m
      exact ⟨h, z, w.shown h1, h2, h3, hn d (List.mem_append_left _ m) z (w.shown h1), h5⟩
    · rw [List.drop_left' d1] at m
      exact (top d m).1.within w
    · have g3 := l4.agrees (l.agrees g)
      obtain ⟨v1, v2, v3, v4⟩ := hy.2.2 (l03.agrees g3) c hc'
      refine ⟨v1, v2, fun j hj => ?_, fun i hi e j hj => ?_⟩
      · rw [← v4 j hj]
        have : j < y.2.length := by rw [hy.2.1.1]; exact hj
        simp [Reading.shownRow, reading, d1, this]
      · rw [← v3 j hj, ← e, ← (d2 j (by omega)).2 g3 i hi (e ▸ hc')]
        simp [List.getElem?_append_left (show j < ds.length by omega), show j < ds.length by omega]
  split
  · have hl := h0.trans (within_of l03).last
    refine seq C 102000 (again_gives B C (.inl rfl) hc (by omega)) (by omega) ?_
    rintro ⟨a, ks⟩ u4 l4 ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    have lt : ks.length - 1 < ks.length := by omega
    rw [entry_eq lt, pure_bind, getElem!_pos ks _ lt]
    refine seq C 0 (again_gives B C (.inr rfl) hc (by have := (within_of l4).last; omega)) (by omega) ?_
    rintro ⟨b, ks'⟩ u5 l5 ⟨b1, b2, b3⟩
    dsimp only at b1 b2 b3 ⊢
    rw [card_others hp hs] at b2
    refine needs C (by omega) (C.pure (fin u5 _ _ (C.next l4 l5) fun n w => ?_))
    rw [if_pos ‹_›]
    refine ⟨_, rfl, _, rfl, a1.within ((within_of l5).trans w), (a3 _ (List.getElem_mem lt)).within ((within_of l5).trans w), b1.within w,
      by simp; omega, fun v m => (b3 v ?_).within w⟩
    simp only [List.mem_append] at m
    rcases m with (m | m) | m
    exacts [List.mem_of_mem_drop (List.mem_of_mem_take m), List.mem_of_mem_take m, List.mem_of_mem_drop m]
  · exact C.pure (fin u3 _ _ (C.same _ 0) fun n w => by rw [if_neg ‹_›]; exact ⟨rfl, rfl⟩)

end Refine.Yedoma.Keygen
