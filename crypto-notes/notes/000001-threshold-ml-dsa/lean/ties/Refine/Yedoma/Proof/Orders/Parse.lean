import Refine.Yedoma.Proof.Orders.Encode
/-! # An order is read back from its bytes -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)
open Common (Bytes)

def byteAt (b : Bytes) (i : ℕ) : ℕ := (b.getD i 0).val
def tagAt (b : Bytes) (i : ℕ) : Tag := arr 64#usize (fix 64 (b.drop i))
def readNew (b : Bytes) (i : ℕ) : New := ⟨byteAt b i, byteAt b (i + 1)⟩
def readNews (b : Bytes) (a n : ℕ) : List New := (List.range n).map fun i => readNew b (a + 2 * i)
def indexAt (b : Bytes) (i : ℕ) : ℕ := byteAt b (i + 1) + 256 * byteAt b (i + 2)
def readNamed (b : Bytes) (i : ℕ) : Named :=
  if byteAt b i = 0 ∨ byteAt b 8 < byteAt b i then .new (indexAt b i) else .carried ⟨tagAt b (9 + 64 * (byteAt b i - 1)), indexAt b i⟩
def GoodNamed (b : Bytes) (i new : ℕ) : Prop :=
  if byteAt b i = 0 ∨ byteAt b 8 < byteAt b i then byteAt b i = 0 ∧ indexAt b i < new else indexAt b i < 256
def namedFrom (b : Bytes) : ℕ := 9 + 64 * byteAt b 8 + 2 * (byteAt b 4 + byteAt b 5)
/-- The order that the bytes hold. -/
def parse (b : Bytes) : Order := ⟨word32 (number (b.take 4)), readNews b (9 + 64 * byteAt b 8) (byteAt b 4),
  readNews b (9 + 64 * byteAt b 8 + 2 * byteAt b 4) (byteAt b 5),
  (List.range (byteAt b 6)).map fun k => (readNamed b (namedFrom b + 6 * k), readNamed b (namedFrom b + 6 * k + 3)), byteAt b 7⟩
def BodySized (b : Bytes) : Prop := byteAt b 4 ≤ 64 ∧ byteAt b 5 ≤ 64 ∧ byteAt b 6 ≤ 64 ∧ byteAt b 7 ≤ 64 ∧
  0 < byteAt b 4 + byteAt b 5 + byteAt b 6 + byteAt b 7 ∧ b.length = namedFrom b + 6 * byteAt b 6
def AllGood (b : Bytes) : Prop :=
  ∀ k < byteAt b 6, GoodNamed b (namedFrom b + 6 * k) (byteAt b 4) ∧ GoodNamed b (namedFrom b + 6 * k + 3) (byteAt b 5)

theorem byteAt_lt (b : Bytes) (i : ℕ) : byteAt b i < 256 := (b.getD i 0).isLt
theorem byteAt_drop (b : Bytes) (a i : ℕ) : byteAt b (a + i) = byteAt (b.drop a) i := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem drop_flat {α : Type} {c : ℕ} {f : α → Bytes} (hc : ∀ x, (f x).length = c) {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x)
    (p s : Bytes) {a : ℕ} (ha : a = p.length + c * i) : ∃ r, (p ++ l.flatMap f ++ s).drop a = f x ++ r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨(l.drop (i + 1)).flatMap f ++ s, ?_⟩
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons]
  rw [← List.append_assoc p, List.append_assoc _ _ s, List.drop_left' (by rw [List.length_append, flatMap_len _ hc, List.length_take, ha,
    min_eq_left hi.le]), List.append_assoc]
theorem range_map_get {α : Type} (l : List α) (f : ℕ → α) (h : ∀ i x, l[i]? = some x → f i = x) : (List.range l.length).map f = l :=
  List.ext_getElem (by simp) fun i _ h2 => by simpa using h i _ (List.getElem?_eq_getElem h2)
theorem readNew_of {b : Bytes} {a : ℕ} {x : New} {r} (h : b.drop a = x.bytes ++ r) (hx : x.turn < 256 ∧ x.slot < 256) : readNew b a = x := by
  have h0 := byteAt_drop b a 0
  have h1 := byteAt_drop b a 1
  rw [h] at h0 h1
  cases x
  simp [New.bytes, le, byteAt, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx.2] at h0 h1
  simp [readNew, byteAt, h0, h1]

section
variable {o : Order} (h : o.Formed)
include h
theorem formed_head : byteAt o.bytes 4 = o.kept.length ∧ byteAt o.bytes 5 = o.fresh.length ∧ byteAt o.bytes 6 = o.attempts.length ∧
    byteAt o.bytes 7 = o.gates ∧ byteAt o.bytes 8 = o.batches.length ∧ o.bytes.take 4 = le 4 o.online.val := by
  have := h.counts
  have := batches_length_le o
  have e (i : ℕ) : byteAt o.bytes (4 + i) = _ := byteAt_drop o.bytes 4 i
  rw [Order.bytes_eq] at e ⊢
  simp only [List.append_assoc, List.drop_left' (le_length 4 _), List.take_left' (le_length 4 _)] at e ⊢
  refine ⟨(e 0).trans ?_, (e 1).trans ?_, (e 2).trans ?_, (e 3).trans ?_, (e 4).trans ?_, trivial⟩ <;> simp [byteAt] <;> omega
theorem formed_named {i : ℕ} {x} (hx : o.named[i]? = some x) :
    readNamed o.bytes (namedFrom o.bytes + 3 * i) = x.1 ∧ GoodNamed o.bytes (namedFrom o.bytes + 3 * i) (o.news x.2).length := by
  obtain ⟨h4, h5, -, -, h8, -⟩ := formed_head h
  have := h.counts
  have := batches_length_le o
  have hr := h.range x (List.mem_of_getElem? hx)
  obtain ⟨r, e⟩ := drop_flat (f := (o.entry ·.1)) (fun _ => entry_length o _) hx (le 4 o.online.val ++
    [o.kept.length, o.fresh.length, o.attempts.length, o.gates, o.batches.length].map (.ofNat 256) ++ o.batches.flatMap (Rust.bytes ·.val) ++
      o.kept.flatMap New.bytes ++ o.fresh.flatMap New.bytes) [] (a := namedFrom o.bytes + 3 * i) (by
    simp only [namedFrom, h4, h5, h8, List.length_append, flatMap_len _ tag_length, flatMap_len (c := 2) (f := New.bytes) _ (by simp [New.bytes])]
    simp; omega)
  rw [List.append_nil, ← Order.bytes_eq] at e
  have h0 := byteAt_drop o.bytes (namedFrom o.bytes + 3 * i) 0
  have h1 := byteAt_drop o.bytes (namedFrom o.bytes + 3 * i) 1
  have h2 := byteAt_drop o.bytes (namedFrom o.bytes + 3 * i) 2
  rw [e] at h0 h1 h2
  obtain ⟨y, k⟩ := x
  cases y with
  | new j =>
    have hj : j < 65 := by
      have : (o.news k).length ≤ 64 := by unfold Order.news; split <;> omega
      dsimp only at hr; omega
    have b0 : byteAt o.bytes (namedFrom o.bytes + 3 * i) = 0 := h0.trans (by simp [Order.entry, le, byteAt])
    have ix : indexAt o.bytes (namedFrom o.bytes + 3 * i) = j := by
      rw [indexAt, h1, h2]; simp [Order.entry, le, byteAt, List.range_succ]; omega
    simpa [readNamed, GoodNamed, b0, ix] using hr
  | carried y =>
    have m : y.batch ∈ o.batches := (firsts_facts o.carried).2 (y, k) (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hx, rfl⟩)
    have lt := List.idxOf_lt_length_of_mem m
    have b0 : byteAt o.bytes (namedFrom o.bytes + 3 * i) = o.batches.idxOf y.batch + 1 :=
      h0.trans (by simp [Order.entry, le, byteAt]; omega)
    have ix : indexAt o.bytes (namedFrom o.bytes + 3 * i) = y.index := by
      dsimp only at hr
      rw [indexAt, h1, h2]; simp [Order.entry, le, byteAt, List.range_succ]; omega
    obtain ⟨r, e⟩ := drop_flat (f := fun t : Tag => Rust.bytes t.val) tag_length (List.getElem?_idxOf m) (le 4 o.online.val ++
      [o.kept.length, o.fresh.length, o.attempts.length, o.gates, o.batches.length].map (.ofNat 256))
      (o.kept.flatMap New.bytes ++ o.fresh.flatMap New.bytes ++ o.named.flatMap (o.entry ·.1)) (a := 9 + 64 * o.batches.idxOf y.batch) (by simp)
    have t : tagAt o.bytes (9 + 64 * o.batches.idxOf y.batch) = y.batch := by
      rw [tagAt, Order.bytes_eq]
      simp only [List.append_assoc] at e ⊢
      rw [e]
      refine Aeneas.Std.Array.ext _ _ (bytes_injective ((bytes_arr 64#usize _).trans
        (Eq.trans (congrArg List.ofFn (funext fun j : Fin 64 => ?_)) (ofFn_fix 64 _ (tag_length y.batch)))))
      simp [fix, List.getD_eq_getElem?_getD, List.getElem?_append_left (show j.val < (bytes y.batch.val).length by rw [tag_length]; exact j.isLt)]
    have c : ¬ (o.batches.idxOf y.batch + 1 = 0 ∨ o.batches.length < o.batches.idxOf y.batch + 1) := by omega
    simp only [readNamed, GoodNamed, b0, ix, h8, if_neg c, Nat.add_sub_cancel, t]
    exact ⟨trivial, hr⟩
theorem parse_bytes : parse o.bytes = o ∧ BodySized o.bytes ∧ AllGood o.bytes := by
  obtain ⟨h4, h5, h6, h7, h8, h0⟩ := formed_head h
  have nm (k : ℕ) (a) (ha : o.attempts[k]? = some a) : o.named[2 * k]? = some (a.1, .Kept) ∧ o.named[2 * k + 1]? = some (a.2, .Fresh) := by
    simp [Order.named, named_get, ha, sideKind, show (2 * k + 1) / 2 = k by omega]
  have two : ∀ x : New, x.bytes.length = 2 := by simp [New.bytes]
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · obtain ⟨U, kept, fresh, attempts, gates⟩ := o
    simp only [parse, h0, h4, h5, h6, h7, Order.mk.injEq, and_true]
    refine ⟨by rw [number_le, Nat.mod_eq_of_lt (lt_of_lt_of_eq U.hBounds (by decide)), word32_of_val], range_map_get _ _ fun i x hx => ?_,
      range_map_get _ _ fun i x hx => ?_, range_map_get _ _ fun k a ha => ?_⟩
    · obtain ⟨r, e⟩ := drop_flat two hx _ _ rfl
      refine readNew_of (r := r) (Eq.trans ?_ e) (h.small x (List.mem_append_left _ (List.mem_of_getElem? hx)))
      rw [h8, Order.bytes_eq, List.append_assoc _ (List.flatMap New.bytes fresh)]
      congr 1
      simp only [List.length_append, flatMap_len _ tag_length, le_length, List.length_map, List.length_cons, List.length_nil]
    · obtain ⟨r, e⟩ := drop_flat two hx _ _ rfl
      refine readNew_of (r := r) (Eq.trans ?_ e) (h.small x (List.mem_append_right _ (List.mem_of_getElem? hx)))
      rw [h8, Order.bytes_eq]
      congr 1
      simp only [List.length_append, flatMap_len _ tag_length, flatMap_len _ two, le_length, List.length_map, List.length_cons,
        List.length_nil]
    · have a1 := (formed_named h (nm k a ha).1).1
      have a2 := (formed_named h (nm k a ha).2).1
      rw [show 3 * (2 * k) = 6 * k by omega] at a1
      rw [show 3 * (2 * k + 1) = 6 * k + 3 by omega, ← Nat.add_assoc] at a2
      rw [a1, a2]
  · have := h.counts
    simp only [BodySized, namedFrom, h4, h5, h6, h7, h8]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [Order.bytes_eq]
    simp only [List.length_append, flatMap_len _ tag_length, flatMap_len _ two, flatMap_len (f := fun x : Named × profile.Kind => o.entry x.1) _ fun _ => entry_length o _,
      Order.named_length]
    simp; omega
  · rw [h6] at hk
    have a1 := (formed_named h (nm k _ (List.getElem?_eq_getElem hk)).1).2
    have a2 := (formed_named h (nm k _ (List.getElem?_eq_getElem hk)).2).2
    rw [show 3 * (2 * k) = 6 * k by omega] at a1
    rw [show 3 * (2 * k + 1) = 6 * k + 3 by omega, ← Nat.add_assoc] at a2
    rw [h4, h5]
    exact ⟨by simpa [Order.news] using a1, by simpa [Order.news] using a2⟩
end

/-- No part is named twice. -/
def Order.Once (o : Order) : Prop := o.named.Nodup ∧ (o.carried.map (·.1)).Nodup
theorem parse_formed {b : Bytes} (hs : BodySized b) (hg : AllGood b) (ho : (parse b).Once) : (parse b).Formed := by
  obtain ⟨a4, a5, a6, a7, a0, -⟩ := hs
  refine ⟨by simpa [parse, readNews] using ⟨a4, a5, a6, a7, by omega⟩, fun x hx => ?_, fun x hx => ?_, ho⟩
  · simp only [parse, readNews, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨byteAt_lt _ _, byteAt_lt _ _⟩
  · have r (i n : ℕ) (g : GoodNamed b i n) : match readNamed b i with | .new j => j < n | .carried y => y.index < 256 := by
      unfold GoodNamed at g
      unfold readNamed
      split at g <;> rename_i c
      · rw [if_pos c]; exact g.2
      · rw [if_neg c]; exact g
    simp only [Order.named, parse, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl | rfl⟩ := hx
    · have := r _ _ (hg k hk).1
      revert this
      cases readNamed b (namedFrom b + 6 * k) <;> simp [Order.news, parse, readNews]
    · have := r _ _ (hg k hk).2
      revert this
      cases readNamed b (namedFrom b + 6 * k + 3) <;> simp [Order.news, parse, readNews]
theorem formed_iff (b : Bytes) : (∃ o : Order, o.Formed ∧ o.bytes = b) ↔ BodySized b ∧ AllGood b ∧ (parse b).Once ∧ (parse b).bytes = b :=
  ⟨fun ⟨o, h, e⟩ => by
    obtain ⟨p, s, g⟩ := parse_bytes h
    subst e
    exact ⟨s, g, by rw [p]; exact h.once, by rw [p]⟩, fun ⟨s, g, t, e⟩ => ⟨_, parse_formed s g t, e⟩⟩
theorem decode_eq (p U b) : Order.decode p U b = if BodySized b ∧ AllGood b ∧ (parse b).Once ∧ (parse b).bytes = b then
    (if Order.Sets p U (parse b).online then .ok (parse b) else .error .Order) else .error .Malformed := by
  unfold Order.decode
  split <;> rename_i h
  · have e : h.choose = parse b := by rw [← (parse_bytes h.choose_spec.1).1, h.choose_spec.2]
    rw [if_pos ((formed_iff b).1 h), e]
  · rw [if_neg (mt (formed_iff b).2 h)]
theorem Order.decode_bytes {o : Order} (h : o.Formed) {p U} (hs : Order.Sets p U o.online) : Order.decode p U o.bytes = .ok o := by
  rw [decode_eq, if_pos ((formed_iff _).1 ⟨o, h, rfl⟩), (parse_bytes h).1, if_pos hs]
theorem Order.decode_ok {p U b o} (h : Order.decode p U b = .ok o) : o.Formed ∧ o.bytes = b ∧ Order.Sets p U o.online := by
  unfold Order.decode at h
  split at h <;> rename_i c
  · split at h <;> rename_i d
    · cases h; exact ⟨c.choose_spec.1, c.choose_spec.2, d⟩
    · cases h
  · cases h
theorem Order.Formed.isSmall {o : Order} (h : o.Formed) : o.Small := by
  have := h.counts
  simp only [Order.Small, lanes]; omega
/-- Two named parts are the same one. -/
def Clash (x y : Named × profile.Kind) : Prop := x.1 = y.1 ∧ (x.2 = y.2 ∨ ∃ n, x.1 = .carried n)
theorem once_iff (o : Order) : o.Once ↔ o.named.Pairwise fun y x => ¬ Clash x y := by
  rw [Order.Once, Order.carried, List.map_filterMap, List.Nodup, List.Nodup, List.pairwise_filterMap, ← List.pairwise_and_iff]
  refine List.Pairwise.iff fun ⟨y, k⟩ ⟨x, l⟩ => ?_
  cases x <;> cases y <;> simp [Clash] <;> tauto

end Refine.Yedoma
