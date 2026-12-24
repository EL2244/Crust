import Refine.LargeEngine.Proof.Side.Lists
import Refine.LargeEngine.Proof.Laws.Turns
/-! # Small steps, streams of weights and the number of ways to read -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

/-! ## Words and lists -/
section
variable [Fact Words64]
theorem mul64 (x y : Usize) (h : x.val * y.val < 2 ^ 64) : x * y ⦃ z => z.val = x.val * y.val ⦄ :=
  Usize.mul_spec (by rw [Calls.wide]; omega)
theorem add64 (x y : Usize) (h : x.val + y.val < 2 ^ 64) : x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  Usize.add_spec (by rw [Calls.wide]; omega)
theorem push64 {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 63) : alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ :=
  alloc.vec.Vec.push_spec v x (by rw [Calls.wide]; omega)
theorem word64 {n : ℕ} (h : n < 2 ^ 64) : (word n).val = n := by
  have := @Calls.wide _
  have e : 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 := by
    have p : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
    simp only [Usize.max, Usize.numBits] at this
    omega
  simp only [word, UScalar.val, BitVec.toNat_ofNat]
  rw [e, Nat.mod_eq_of_lt h]
theorem word_is {a : Usize} {n : ℕ} (h : a.val = n) : word n = a :=
  UScalar.eq_of_val_eq (by rw [word64 (by have := @Calls.wide _; scalar_tac), h])
end
theorem min64 (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]
theorem ceil64 (x y : Usize) (h : 0 < y.val) : core.num.Usize.div_ceil x y ⦃ r => r.val = upTo x.val y.val ⦄ := by
  step as ⟨r, hr⟩
  simp [hr, upTo]
theorem bang_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem?_set_ne ‹_›]
theorem lt_upTo {count chunk g : ℕ} (h : 0 < chunk) : g < upTo count chunk ↔ chunk * g < count := by
  rw [upTo, Nat.lt_div_iff_mul_lt h, mul_comm]
  omega
section
variable {α β : Type} {r : α → β → Prop} {n : ℕ} {f : ℕ → β} {v : alloc.vec.Vec α}
theorem Are.vec (h : Are r v.val n f) {i : Usize} (hi : i.val < n) : v.index_usize i ⦃ x => r x (f i.val) ⦄ := by
  simpa only [alloc.vec.Vec.index_slice_index] using h.at hi
theorem Are.lend_vec (h : Are r v.val n f) {i : Usize} (hi : i.val < n) :
    v.index_mut_usize i ⦃ x back => r x (f i.val) ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  simpa only [alloc.vec.Vec.index_mut_slice_index] using h.lend_at hi
theorem forall_snoc {l : List α} {m : List β} {a : α} {b : β} (h : List.Forall₂ r l m) (p : r a b) : List.Forall₂ r (l ++ [a]) (m ++ [b]) :=
  List.rel_append h (.cons p .nil)
end
theorem node_at {P : Plan} {i : ℕ} (h : i < P.nodes.val.length) : nodeAt P i = P.nodes.val[i] := List.getD_eq_getElem _ _ h
theorem node_spec (P : Plan) (i : Usize) (h : i.val < P.nodes.val.length) : P.nodes.index_usize i ⦃ n => n = nodeAt P i.val ⦄ := by
  rw [node_at h]
  exact alloc.vec.Vec.index_usize_spec _ i h

/-! ## Steps that read a stream -/
section
variable {α γ : Type} {f : α → Coins γ}
theorem bind_some {x : Coins α} {s s' : Source} {r : γ} (h : (x >>= f) s = some (r, s')) : ∃ a s₁, x s = some (a, s₁) ∧ f a s₁ = some (r, s') := by
  change (x s).bind _ = _ at h
  obtain ⟨⟨a, s₁⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, s₁, e, h⟩
theorem pure_some {a r : α} {s s' : Source} (h : (pure a : Coins α) s = some (r, s')) : r = a ∧ s' = s := by
  obtain ⟨rfl, rfl⟩ : a = r ∧ s = s' := Prod.mk.inj (Option.some.inj h)
  exact ⟨rfl, rfl⟩
theorem map_some {x : Coins α} {g : α → γ} {s s' : Source} {r : γ} (h : (g <$> x) s = some (r, s')) : ∃ a, x s = some (a, s') ∧ r = g a := by
  rw [← bind_pure_comp] at h
  obtain ⟨a, s₁, e, h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ := pure_some h
  exact ⟨a, e, rfl⟩
theorem cons_some {a : α} {l : List α} {s s' : Source} {r : List γ} (h : (a :: l).mapM f s = some (r, s')) :
    ∃ b s₁ r', f a s = some (b, s₁) ∧ l.mapM f s₁ = some (r', s') ∧ r = b :: r' := by
  rw [List.mapM_cons] at h
  obtain ⟨b, s₁, e, h⟩ := bind_some h
  obtain ⟨r', s₂, e', h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ := pure_some h
  exact ⟨b, s₁, r', e, e', rfl⟩
/-- Each result comes from its item. -/
theorem each_some {l : List α} {s s' : Source} {r : List γ} (h : l.mapM f s = some (r, s')) :
    List.Forall₂ (fun a b => ∃ c c', f a c = some (b, c')) l r := by
  induction l generalizing s r with
  | nil => obtain ⟨rfl, -⟩ := pure_some h; exact .nil
  | cons a l ih =>
    obtain ⟨b, s₁, r', e, e', rfl⟩ := cons_some h
    exact .cons ⟨_, _, e⟩ (ih e')
/-- A loop whose turn i takes the step on item i. -/
theorem coins_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (l : List α) (f : α → Coins γ)
    (J : List γ → Source → σ → Prop) (post : β → Prop) (n : Usize) (hn : n.val = l.length) (x : σ) {c c' : Source} {r : List γ}
    (h : l.mapM f c = some (r, c')) (h0 : J [] c x)
    (hs : ∀ (i : Usize) it it' x old b c₁ c₂ (hi : i.val < l.length), nextOf it = ok (some i, it') → old ++ [b] <+: r → old.length = i.val →
      f l[i.val] c₁ = some (b, c₂) → J old c₁ x → body (it, x) ⦃ o => ∃ x', o = cont (it', x') ∧ J (old ++ [b]) c₂ x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J r c' x → body (it, x) ⦃ o => ∃ y, o = done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, x) ⦃ post ⦄ := by
  refine index_loop _ (fun k x => ∃ old rest c₁, r = old ++ rest ∧ old.length = k ∧ (l.drop k).mapM f c₁ = some (rest, c') ∧ J old c₁ x)
    _ _ _ _ (by simp) ⟨[], r, c, rfl, rfl, h, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨old, rest, c₁, rfl, hl, hm, hJ⟩
    rw [List.drop_eq_getElem_cons (hn ▸ hi)] at hm
    obtain ⟨b, c₂, r', e₁, e₂, rfl⟩ := cons_some hm
    refine spec_mono (hs i it it' x old b c₁ c₂ (hn ▸ hi) e ⟨r', by simp⟩ hl e₁ hJ) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact ⟨_, rfl, old ++ [b], r', c₂, by simp, by simp [hl], e₂, h'⟩
  · rintro it it' x e ⟨old, rest, c₁, rfl, -, hm, hJ⟩
    rw [hn, List.drop_length] at hm
    obtain ⟨rfl, rfl⟩ := pure_some hm
    exact hd it it' x e (by simpa using hJ)
end
theorem draws_length {ρ : Ring} {n : ℕ} {s s' : Source} {l : List (Chk ρ)} (h : draws ρ n s = some (l, s')) : l.length = n := by
  simpa using (each_some h).length_eq.symm
theorem family_length {ρ : Ring} {count chunk : ℕ} {s s' : Source} {l : List (Chk ρ)} (h : family ρ count chunk s = some (l, s')) :
    l.length = upTo count chunk := draws_length h

/-! ## Ways to read are few -/
/-- All ways to read that rows name. -/
def allReads : List Read := [.Out, .Unit] ++ (List.range 4).map (.Lane <| word ·) ++ (List.range 8).map (.First <| word ·) ++
  (List.range 4).map (fun k => .Seat (word k) none) ++ (List.range 32).map (fun k => .Seat (word (k / 8)) (some (word (k % 8)))) ++
  (List.range 257).map (.Off <| .Low <| word ·) ++
  [Shape.Lanes, .Whole, .Equal, .Plain, .Level, .OneLanes, .OneWhole, .OnePlain, .OneTrace].map .Off
theorem reads_small [Fact Words64] {ρ : Ring} {l : List Read} (nd : l.Nodup) (ok : ∀ r ∈ l, ReadOk ρ r) : l.length ≤ 512 := by
  have four : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  have sub : l ⊆ allReads := fun r hr => by
    have h := ok r hr
    simp only [allReads, List.mem_append, List.mem_map, List.mem_range]
    rcases r with _ | a | ⟨a, _ | i⟩ | a | s | _
    · simp
    · exact .inl <| .inl <| .inl <| .inl <| .inl <| .inr ⟨a.val, lt_of_lt_of_le h four, by rw [word_is rfl]⟩
    · exact .inl <| .inl <| .inl <| .inr ⟨a.val, h.2.1, by rw [word_is rfl]⟩
    · have := h.2.1
      have := h.2.2 i rfl
      exact .inl <| .inl <| .inr ⟨8 * a.val + i.val, by omega, by rw [word_is (a := a) (by omega), word_is (a := i) (by omega)]⟩
    · exact .inl <| .inl <| .inl <| .inl <| .inr ⟨a.val, h.2, by rw [word_is rfl]⟩
    · cases s
      case Low k => exact .inl <| .inr ⟨k.val, Nat.lt_succ_of_le (h.1 k rfl).2, by rw [word_is rfl]⟩
      all_goals exact .inr ⟨_, by simp, rfl⟩
    · simp
  exact (List.subperm_of_subset nd sub).length_le.trans (by simp [allReads])

end Refine.LargeEngine.Sides
