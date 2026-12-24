import Cost.Proof.Bytes
import Rime.Counted.Kept.Proof.Controls.Fit
open Cost Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept.Control
open Classical Common Cost.Val Cost.Circuit Cost.Circuit.Shape Rime.Counted.Kept.Library.Sound Rime.Counted
open Common (Bytes)
open Cost.Kept (Table value tip)
open Cost.Data (code)
variable {x : Caps} {i j a g q m r u : ℕ} {C : Chain} {E : Library} {T : Table → Prop} {w w' : Table} {ans : Code} {φ t : Shape} {s v : Val}
  {n : ℕ → ℕ} {n' : ℕ → ℕ → ℕ → ℕ} {z z' : Bytes}

abbrev mute : Lent := ⟨fun _ _ => none, 0, 0⟩
abbrev stepShape (j m : ℕ) (κ : Shape) : Shape := node (node (known (num m)) (Shape.bits (8 * block j))) κ
abbrev stepValue (j m u : ℕ) (k : Val) : Val := pair (pair (num m) (num (u / 2 ^ (8 * block j * m) % 2 ^ (8 * block j)))) k
abbrev endShape (m r : ℕ) (κ φ : Shape) : Shape := node (node (known (code (m, r))) (Shape.bits (8 * r + 1))) (node κ φ)
abbrev endValue (j m r : ℕ) (z : Bytes) (k s : Val) : Val := pair (pair (code (m, r)) (num ((code z).nat / 2 ^ (8 * block j * m)))) (pair k s)
abbrev lanes (j m : ℕ) (z : Bytes) : Table → Table := through j (code z).nat (8 * block j * m)
abbrev whole (j : ℕ) (z : Bytes) (s : Val) : Val := pair (pair (num 0) (pair (num j) (code z))) s

theorem last_size (h : z.length = block j * m + r) : ((code z).nat / 2 ^ (8 * block j * m)).size = 8 * r + 1 := by
  have l : (z.take (block j * m)).length = block j * m := List.length_take_of_le (by omega)
  have := pack_div (z.take (block j * m)) (z.drop (block j * m))
  rw [List.take_append_drop, l, ← Nat.mul_assoc] at this
  refine (congrArg Nat.size this).trans ((size_pack _).trans ?_)
  rw [List.length_drop]; omega
theorem lane_calls (b k : ℕ) : let k' := if k = 0 then 0 else u % 2 ^ b + 2 ^ b * k
    through j u b w (.inr (16, num k)) = w (.inl (num k')) ∧ through j u b w (.inr (17, num k)) = w (.inr (2 + j, num k')) ∧
    ∀ p p', through j u b w (.inr (16, pair p (pair p' (num k)))) = w (.inl (pair p (pair p' (num k')))) := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem lane_whole (h : z.length = block j * m + r) : let k := num ((code z).nat / 2 ^ (8 * block j * m))
    lanes j m z w (.inr (16, k)) = w (.inl (code z)) ∧ lanes j m z w (.inr (17, k)) = w (.inr (2 + j, code z)) ∧
    lanes j m z w (.inr (16, pair (num 0) (pair (num j) k))) = w (.inl (whole j z s).fst) := by
  have nz : (code z).nat / 2 ^ (8 * block j * m) ≠ 0 := fun e => by have := last_size h; rw [e] at this; cases this
  have := lane_calls (j := j) (u := (code z).nat) (w := w) (8 * block j * m) ((code z).nat / 2 ^ (8 * block j * m))
  rw [if_neg nz, Nat.mod_add_div] at this
  exact ⟨this.1, this.2.1, this.2.2 _ _⟩

theorem carry_of {κ : ℕ → Shape} (zero : κ 0 = known (num 0))
    (h : ∀ m, ∃ o ∈ lay mute a g C.step (stepShape j m (κ m)), o.out = κ (m + 1)) (u : ℕ) : ∀ m, ∃ k ∈ C.kept j E u m, (κ m).Holds k
  | 0 => ⟨_, rfl, zero ▸ rfl⟩
  | m + 1 => by
    obtain ⟨k, e, p⟩ := carry_of zero h u m
    obtain ⟨o, l, c⟩ := h m
    have i : (stepShape j m (κ m)).Holds (stepValue j m u k) := ⟨⟨rfl, bits_iff.2 (Nat.size_le.2 (Nat.mod_lt _ (by positivity)))⟩, p⟩
    have F : Fit mute fun _ => none := fun _ _ _ _ e => nomatch e
    have U : mute.Full := fun _ _ _ e => nomatch e
    obtain ⟨v, r⟩ := (value_seen (E := E) F U l i).2 fun _ _ _ _ e => nomatch e
    exact ⟨v, by rw [Chain.kept, Option.mem_def.1 e, Option.bind_some]; exact r, c ▸ value_holds F U l i r⟩
theorem carry_holds (h : Chained x i j C E T ans φ a g q n n' s) (S : (φ.fill s).Holds s) : ∃ κ : ℕ → Shape, κ 0 = known (num 0) ∧ ∀ m,
    (κ m).whole ≤ q ∧
    (∃ o ∈ lay mute a g C.step (stepShape j m (κ m)), o.out = κ (m + 1) ∧
      o.pre + (o.back .all).1 + (C.below.toNat + C.own.toNat) * (g + 1600) ≤ n m) ∧
    (∀ u, ∃ k ∈ C.kept j E u m, (κ m).Holds k ∧ (stepShape j m (κ m)).Holds (stepValue j m u k)) ∧ ∀ r < block j,
    (∃ o ∈ lay (laned x i j C) a g C.fin (endShape m r (κ m) (φ.fill s)), ∀ d, o.pre + (o.back d).1 ≤ n' m r (perms x j d)) ∧
    ∀ z : Bytes, z.length = block j * m + r → ∃ k ∈ C.kept j E (code z).nat m, (κ m).Holds k ∧
      (endShape m r (κ m) (φ.fill s)).Holds (endValue j m r z k s) ∧
      ∀ w, T w → Kept.value E (lanes j m z w) C.fin (endValue j m r z k s) = Kept.value E w ans (whole j z s) := by
  obtain ⟨κ, zero, h⟩ := h
  have K := carry_of (E := E) zero fun m => let ⟨o, l, c, _⟩ := (h m).2.1; ⟨o, l, c⟩
  refine ⟨κ, zero, fun m => ⟨(h m).1, (h m).2.1, fun u => ?_,
    fun r hr => ⟨((h m).2.2 r hr).1, fun z l => ?_⟩⟩⟩
  · obtain ⟨k, e, p⟩ := K u m
    exact ⟨k, e, p, ⟨rfl, bits_iff.2 (Nat.size_le.2 (Nat.mod_lt _ (by positivity)))⟩, p⟩
  · obtain ⟨k, e, p⟩ := K (code z).nat m
    refine ⟨k, e, p, ⟨⟨rfl, bits_iff.2 (last_size l).le⟩, p, S⟩, fun w t => ?_⟩
    obtain ⟨k', e', c⟩ := ((h m).2.2 r hr).2 w t z l
    obtain rfl : k = k' := Option.some.inj (e.symm.trans e')
    exact c
theorem few : ∀ t : Shape, ∃ S : Finset Val, S.card ≤ 2 ^ t.reads .all ∧ ∀ v, t.Holds v → v ∈ S
  | known v => ⟨{v}, le_rfl, fun _ h => Finset.mem_singleton.2 h⟩
  | Shape.table v _ => ⟨{v}, le_rfl, fun _ h => Finset.mem_singleton.2 h.1⟩
  | node p p' => by
    obtain ⟨A, a, h⟩ := few p; obtain ⟨B, b, h'⟩ := few p'
    refine ⟨Finset.image₂ pair A B, (Finset.card_image₂_le ..).trans ((Nat.mul_le_mul a b).trans ?_), ?_⟩
    · rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)
    · rintro (_ | _) s; exacts [s.elim, Finset.mem_image₂_of_mem (h _ s.1) (h' _ s.2)]
  | cell k p p' => by
    obtain ⟨A, a, h⟩ := few p; obtain ⟨B, b, h'⟩ := few p'
    refine ⟨(Finset.range (2 ^ k)).image num ∪ Finset.image₂ pair A B, (Finset.card_union_le ..).trans ((add_le_add
      (Finset.card_image_le.trans_eq (Finset.card_range _)) ((Finset.card_image₂_le ..).trans (Nat.mul_le_mul a b))).trans ?_), ?_⟩
    · change _ ≤ 2 ^ (k + 1 + p.reads .all + p'.reads .all + 1)
      have := Nat.pow_le_pow_right two_pos (show k ≤ k + 1 + p.reads .all + p'.reads .all by omega)
      have := Nat.pow_le_pow_right two_pos (show p.reads .all + p'.reads .all ≤ k + 1 + p.reads .all + p'.reads .all by omega)
      rw [← pow_add, pow_succ]; omega
    · rintro (c | _) s
      exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.size_le.1 s))),
        Finset.mem_union_right _ (Finset.mem_image₂_of_mem (h _ s.1) (h' _ s.2))]
theorem carry_few (h : Chained x i j C E T ans φ a g q n n' s) (S : (φ.fill s).Holds s) (m : ℕ) :
    ∃ K : Finset Val, K.card ≤ 2 ^ q ∧ ∀ u, ∃ k ∈ C.kept j E u m, k ∈ K := by
  obtain ⟨κ, -, h⟩ := carry_holds h S
  obtain ⟨K, c, p⟩ := few (κ m)
  exact ⟨K, c.trans (Nat.pow_le_pow_right two_pos (le_of_add_le_left (h m).1)), fun u => let ⟨k, e, s, _⟩ := (h m).2.2.1 u; ⟨k, e, p k s⟩⟩
theorem size_whole : ∀ {t : Shape} {v : Val}, t.Holds v → v.size ≤ t.whole
  | known _, _, h => h ▸ Nat.le_add_left ..
  | Shape.table .., _, h => h.1 ▸ (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  | node .., num _, h => h.elim
  | cell k p p', num c, h => by
    change c.size + 1 ≤ k + 1 + p.reads .all + p'.reads .all + 1 + _
    have : c.size ≤ k := h
    omega
  | node p p', pair y y', h => by
    have := size_whole h.1; have := size_whole h.2
    change y.size + y'.size + 1 ≤ p.reads .all + p'.reads .all + 1 + (p.text + p'.text + 1)
    unfold Shape.whole at *; omega
  | cell k p p', pair y y', h => by
    have := size_whole h.1; have := size_whole h.2
    change y.size + y'.size + 1 ≤ k + 1 + p.reads .all + p'.reads .all + 1 + (p.text + p'.text + 1 + _)
    unfold Shape.whole at *; omega
theorem carry_bits (h : Chained x i j C E T ans φ a g q n n' s) (S : (φ.fill s).Holds s) (u m : ℕ) : ∃ k ∈ C.kept j E u m, k.size ≤ q := by
  obtain ⟨κ, -, h⟩ := carry_holds h S
  exact let ⟨k, e, s, _⟩ := (h m).2.2.1 u; ⟨k, e, (size_whole s).trans (h m).1⟩

theorem end_traced (h : Chained x i j C E T ans φ a g q n n' s) (S : (φ.fill s).Holds s) (hr : r < block j) :
    ∃ κ t, t = endShape m r κ (φ.fill s) ∧ ∃ o ∈ lay (laned x i j C) a g C.fin t, ∀ d,
      o.pre + ((trace (laned x i j C) a g C.fin t d).map (Spot.price (laned x i j C) a g)).sum ≤ n' m r (perms x j d) ∧
      ∀ w w', T w → T w' → Fit (lends x i) w → Fit (lends x i) w' → ∀ z z' : Bytes, z.length = block j * m + r → z'.length = block j * m + r →
      ∃ k ∈ C.kept j E (code z).nat m, ∃ k' ∈ C.kept j E (code z').nat m, (o.back d).2.Same (endValue j m r z k s) (endValue j m r z' k' s) →
        (∀ l t' c f, Spot.call l t' c f ∈ trace (laned x i j C) a g C.fin t d → ∀ p, t'.Holds p →
          Option.Rel f.Same (lanes j m z w (point l p)) (lanes j m z' w' (point l p))) →
        ∀ e ∈ Kept.value E w ans (whole j z s), ∀ e' ∈ Kept.value E w' ans (whole j z' s), d.Same e e' := by
  obtain ⟨κ, -, h⟩ := carry_holds h S
  obtain ⟨⟨o, l, p⟩, link⟩ := (h m).2.2.2 r hr
  refine ⟨_, _, rfl, o, l, fun d => ⟨(Nat.add_le_add_left (trace_paid l d) _).trans (p d), fun w w' t t' F F' z z' c c' => ?_⟩⟩
  obtain ⟨k, e, -, s, y⟩ := link z c
  obtain ⟨k', e', -, s', y'⟩ := link z' c'
  exact ⟨k, e, k', e', fun same N _ hx _ hx' =>
    value_traced (fit_through F _ _) (fit_through F' _ _) laned_full l s s' same N ((y w t).trans hx) ((y' w' t').trans hx')⟩
end Rime.Counted.Kept.Control
