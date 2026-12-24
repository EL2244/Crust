import Refine.ChainLocked.Proof.Sound.Parts
/-! # Epochs, cards and one step of a board -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Committee Header Digest quorum epochOf IsLast digest)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress
open Refine.RangeKeys.Spec (cut)
variable {S : Suite} {O : Oracles} {L : ℕ}

theorem epoch_succ (hL : 2 ≤ L) (x : ℕ) : epochOf L (x + 1) = epochOf L x + if IsLast L x then 1 else 0 := by
  have a := Nat.div_add_mod x L
  have b := Nat.mod_lt x (by omega : 0 < L)
  unfold epochOf IsLast
  split_ifs with c
  · exact Nat.div_eq_of_lt_le (by rw [Nat.add_mul, Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm]; omega)
  · show (x + 1) / L = x / L
    exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega)
theorem epoch_mono {x y : ℕ} (h : x ≤ y) : epochOf L x ≤ epochOf L y := Nat.div_le_div_right h
theorem last_once {x y : ℕ} (e : epochOf L x = epochOf L y) (hx : IsLast L x) (hy : IsLast L y) : x = y := by
  have a := Nat.div_add_mod x L
  have b := Nat.div_add_mod y L
  unfold epochOf IsLast at *
  rw [e] at a; omega

theorem toOption_ok {ε α} {x : Except ε α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
theorem vouched_iff {K : Committee} {d : Digest} {e count : ℕ} {card : Bytes} {r} : vouched S O K d e count card = some r ↔
    ∃ τ m, readTerms ⟨K.length⟩ card 64 = .ok (τ, r.1) ∧ members O ⟨K.length⟩ K d = some m ∧ (⟨K.length⟩ : Setting).Ok ∧
      τ.note = Spec.note d e ∧ τ.first = 1 ∧ Setting.f ⟨K.length⟩ < count ∧ r.2 = r.1 + Setting.listLen ⟨K.length⟩ count ∧ r.2 ≤ card.length ∧
      Signs S K d (vouchBody m (card.take 64) τ) count (cut card r.1 (Setting.listLen ⟨K.length⟩ count)) := by
  simp only [vouched, Option.bind_eq_bind, Option.bind_eq_some_iff, toOption_ok]
  constructor
  · rintro ⟨⟨τ, a⟩, h1, m, h2, h3⟩
    split_ifs at h3 with c
    cases h3
    exact ⟨τ, m, h1, h2, c.1, c.2.1, c.2.2.1, c.2.2.2.1, rfl, c.2.2.2.2.1, c.2.2.2.2.2⟩
  · rintro ⟨τ, m, h1, h2, a, b, c, f, g, h, i⟩
    exact ⟨(τ, r.1), h1, m, h2, by rw [if_pos ⟨a, b, c, f, g ▸ h, i⟩, ← g]⟩
theorem vouched_append {K : Committee} {d : Digest} {e count : ℕ} {card : Bytes} {r} (h : vouched S O K d e count card = some r)
    (y : Bytes) : vouched S O K d e count (card ++ y) = some r ∧ 64 < r.1 ∧ r.1 ≤ card.length := by
  obtain ⟨τ, m, h1, h2, a, b, c, f, g, h, i⟩ := vouched_iff.1 h
  obtain ⟨k1, k2, k3⟩ := readTerms_take h1 (card.drop r.1 ++ y)
  rw [← List.append_assoc, List.take_append_drop] at k3
  refine ⟨vouched_iff.2 ⟨τ, m, k3, h2, a, b, c, f, g, by rw [List.length_append]; omega, ?_⟩, k1, k2⟩
  have := cut_take card y (e := card.length) (a := r.1) (n := Setting.listLen ⟨K.length⟩ count) (by omega) le_rfl
  rw [List.take_length] at this
  rwa [this, List.take_append_of_le_length (by omega)]

/-- The three records that a board takes. -/
theorem apply_cases {b c : Board} {K d e} {p : Bytes} (h : b.apply S O K d e p = some c) :
    (p.head? = some 0 ∧ c = b) ∨
    (p.head? = some 1 ∧ b.next = [] ∧ ∃ r ∈ vouched S O K d (e + 1) (quorum K.length) p.tail,
      c = { b with next := p.tail.take r.1 } ∧ c.next ≠ []) ∨
    (p.head? = some 2 ∧ b.retired = false ∧ c = { b with retired := true }) := by
  cases p with
  | nil => cases h
  | cons k x =>
    simp only [Board.apply] at h
    split_ifs at h with h0 h1 h2
    · exact .inl ⟨by rw [h0]; rfl, (Option.some.inj h).symm⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨-, a, f⟩ := vouched_append hr []
      exact .inr (.inl ⟨by rw [h1.1]; rfl, h1.2, r, hr, rfl, List.ne_nil_of_length_pos (by
        simp only [List.length_take]; omega)⟩)
    · exact .inr (.inr ⟨by rw [h2.1]; rfl, h2.2.2.1, (Option.some.inj h).symm⟩)
theorem apply_append {b : Board} {K d e} {p : Bytes} (h : (b.apply S O K d e p).isSome) (y : Bytes) :
    (b.apply S O K d e (p ++ y)).isSome := by
  cases p with
  | nil => cases h
  | cons k x =>
    simp only [Board.apply, List.cons_append] at h ⊢
    split_ifs at h with h0 h1 h2
    · rw [if_pos h0]; rfl
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ h)
      rw [if_neg h0, if_pos h1, (vouched_append hr y).1]; rfl
    · obtain ⟨a, b, c, f, g, i⟩ := h2
      rw [if_neg h0, if_neg h1, if_pos ⟨a, b, c, f, by rw [List.length_append]; exact g.trans (Nat.le_add_right ..),
        by rw [List.take_append_of_le_length g]; exact i⟩]; rfl
    · cases h

theorem built' (S O) : Built S O := by
  intro L r parent h retirements cards K filler hL hK ne hh hd a ha
  have pass (k : Fin 256) (x : Option Bytes) (hx : x ≠ some []) : ∀ record ∈ (x.map (k :: ·)).filter fun record => record.length = 1 ∨
      ¬ IsLast L (parent.height.val + 1) ∧ ∃ K ∈ r.committee, (a.board.apply S O K
        (if parent.IsTurn then digest S parent else parent.domain) (epochOf L (parent.height.val + 1)) record).isSome,
      (a.board.after S O L K h (record ++ filler)).isSome := fun record hr => by
    obtain ⟨m, c⟩ := Option.filter_eq_some_iff.1 hr
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
    rcases of_decide_eq_true c with c | ⟨c, K', e, f⟩
    · exact absurd (congrArg some (List.eq_nil_of_length_eq_zero (by simpa using c))) hx
    · rw [hK] at e; cases e
      rw [Board.after, hh, if_pos c, hd, Option.isSome_map]
      exact apply_append f filler
  simp only [Records.build, Option.mem_def.1 ha, Option.bind_eq_bind, Option.bind_some]
  generalize h2 : Option.filter _ (Option.map _ (retirements _)) = o2
  generalize h1 : Option.filter _ (Option.map _ (cards _)) = o1
  cases o2 with
  | some x => exact ⟨x, rfl, pass 2 _ (ne _).1 x h2⟩
  | none =>
    cases o1 with
    | some x => exact ⟨x, rfl, pass 1 _ (ne _).2 x h1⟩
    | none =>
      refine ⟨[0], rfl, ?_⟩
      by_cases c : IsLast L h.height <;> simp [Board.after, Board.apply, c]

theorem found_after {k a : ℕ} {b c : Board} (h : a ≤ k) : found k (some (a, b, c)) = (a, c) := by simp [found, h]
theorem found_before {k a : ℕ} {b c : Board} (h : k < a) : found k (some (a, b, c)) = (a, b) := by simp [found, h]
theorem durable' : Durable := by
  intro L B h r D hd x K hL hh ⟨s1, ⟨s2, s3⟩, s4, s5⟩ y E
  have next := epoch_succ hL (h + 1)
  have top (k : ℕ) : epochOf L k * L ≤ k := Nat.div_mul_le_self k L
  have key : y.2.stored = (E.1, B (h + 1)) ∧ ∀ k ∈ [h, h + 1],
      Fits L k E.1 ∧ found k (some E) = (E.1, B k) ∧ (E.1 = k + 1 → E.2.2 = B (k + 1)) := by
    obtain ⟨a, before, after⟩ := D
    dsimp only at s1 s2 s3 s4 s5
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    by_cases c : h + 1 ≤ a ∨ B h = B (h + 1) ∧ ¬ IsLast L (h + 1)
    · have e1 : E = (a, before, after) := by simp only [E, y, Records.finalized, hh, s1, if_pos c, Option.elim]
      have e2 : y.2.stored = (a, B (h + 1)) := by simp only [y, Records.finalized, hh, s1, if_pos c]
      rw [e1]
      refine ⟨e2, ⟨⟨s2, s3⟩, s4, s5⟩, ?_⟩
      by_cases e : a = h + 1
      · exact ⟨⟨e ▸ top _, by omega⟩, by rw [found_after e.le, s5 e], fun f => by dsimp only at f; omega⟩
      · obtain ⟨c1, c2⟩ := c.resolve_left (by omega)
        rw [if_neg c2, Nat.add_zero] at next
        rw [found_after (by omega)] at s4 ⊢
        exact ⟨⟨by rw [next]; exact s2, by dsimp only; omega⟩, c1 ▸ s4, fun f => by dsimp only at f; omega⟩
    · have e1 : E = (h + 1, B h, B (h + 1)) := by simp only [E, y, Records.finalized, hh, s1, if_neg c, Option.elim]
      have e2 : y.2.stored = (h + 1, B (h + 1)) := by simp only [y, Records.finalized, hh, s1, if_neg c]
      rw [e1]
      exact ⟨e2, ⟨⟨(top _).trans (by dsimp only; omega), le_rfl⟩, found_before (by omega), fun _ => rfl⟩,
        ⟨top _, by dsimp only; omega⟩, found_after le_rfl, fun f => by dsimp only at f; omega⟩
  exact ⟨⟨key.1, key.2 _ (by simp)⟩, fun k hk q z e K' => ⟨(key.2 k hk).2.1, key.2 k hk⟩⟩

end Refine.ChainLocked
