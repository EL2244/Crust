import Aggregate.Inner.Proof.BoolHalf.Defs

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap pub crOf idxOf)
open Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

def Has (c : CCirc) (cr idx : ℕ) : Prop :=
  if cr = 1 then idx / 32 < c.units.length ∧ idx % 32 < 25 else idx / 8 < c.genRows.length ∧ idx % 8 < 6
def posOf (n cr idx : ℕ) : ℕ × ℕ := if cr = 1 then (idx / 32, idx % 32) else (n + idx / 8, idx % 8)

theorem exprAt_remap (c : CCirc) (f : ℕ × ℕ → W → W) (g : W → W) (cr idx : ℕ) :
    (Has c cr idx → exprAt (remap c f g) cr idx =
      ⟨(exprAt c cr idx).terms, f (posOf c.units.length cr idx) (exprAt c cr idx).konst⟩) ∧
    (¬ Has c cr idx → exprAt (remap c f g) cr idx = kc 0 ∧ exprAt c cr idx = kc 0) := by
  unfold Has posOf exprAt remap
  simp only [List.getElem?_mapIdx]
  split_ifs with h1 h2
  · by_cases hu : idx / 32 < c.units.length
    · simp [hu, h2]
    · simp [hu]
  · cases c.units[idx / 32]? <;> simp [h2]
  · by_cases hg : idx / 8 < c.genRows.length
    · have : idx % 8 < 8 := Nat.mod_lt _ (by norm_num)
      simp only [List.getElem?_eq_getElem hg, Option.map_some, hg, true_and]
      generalize idx % 8 = e at this
      interval_cases e <;> simp
    · simp [hg]

theorem places : ∀ i < 27,
    posOf 10 (crOf i) (idxOf i) ∈ pub ∧ pub.idxOf (posOf 10 (crOf i) (idxOf i)) = i := by decide

theorem has_place {c : CCirc} (hF : Form c) (i : ℕ) (hi : i < 27) : Has c (crOf i) (idxOf i) := by
  unfold Has crOf idxOf
  rw [hF.2.1, hF.2.2.1]
  split_ifs <;> omega

theorem place_of {c : CCirc} (hF : Form c) (cr idx : ℕ) (hcr : cr < 2) (h : Has c cr idx)
    (hp : posOf 10 cr idx ∈ pub) : ∃ i < 27, cr = crOf i ∧ idx = idxOf i := by
  unfold Has at h
  rw [hF.2.1] at h
  simp only [pub, posOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
  split_ifs at h hp with h1
  · rcases hp with ⟨i, hi, e⟩ | e <;> simp only [Prod.mk.injEq] at e
    · exact ⟨i, by omega, by unfold crOf idxOf; split_ifs <;> omega⟩
    · omega
  · rcases hp with ⟨i, hi, e⟩ | e <;> simp only [Prod.mk.injEq] at e
    · omega
    · exact ⟨26, by omega, by unfold crOf idxOf; simp; omega⟩

variable {E : Type} [Field E]

theorem term_bit (z : ℕ → W) (hz : ∀ j, 2 ^ 13 ≤ j → z j = 0) (t : Term) {b' : ℕ} (hb : b' < 64) :
    (Chi.bit ((t.eval z).getLsbD b') : E) = ∑ j ∈ range (2 ^ 13), ∑ b ∈ range 64,
      (if puts t j b b' then (1 : E) else 0) * wb z j b := by
  have key : ∀ (w b₀ : ℕ) (on : Bool), (∀ j, ∀ b < 64, puts t j b b' ↔ j = w ∧ b = b₀ ∧ on = true) →
      ∑ j ∈ range (2 ^ 13), ∑ b ∈ range 64, (if puts t j b b' then (1 : E) else 0) * wb z j b =
        Chi.bit ((z w).getLsbD b₀ && on) := by
    intro w b₀ on h
    have e : ∀ j, ∑ b ∈ range 64, (if puts t j b b' then (1 : E) else 0) * wb z j b =
        if j = w then Chi.bit ((z w).getLsbD b₀ && on) else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        by_cases h0 : b₀ < 64
        · rw [sum_eq_single b₀ (fun b hb hne => by
            rw [if_neg fun hp => hne ((h _ _ (mem_range.1 hb)).1 hp).2.1, zero_mul])
            fun hn => absurd (mem_range.2 h0) hn]
          cases on
          · rw [if_neg fun hp => by simpa using ((h _ _ h0).1 hp).2.2]; simp
          · rw [if_pos ((h _ _ h0).2 ⟨rfl, rfl, rfl⟩)]; simp [wb]
        · rw [BitVec.getLsbD_of_ge _ _ (not_lt.1 h0)]
          refine (sum_eq_zero fun b hb => ?_).trans (by simp)
          have hb := mem_range.1 hb
          rw [if_neg fun hp => h0 (((h _ _ hb).1 hp).2.1 ▸ hb), zero_mul]
      · exact sum_eq_zero fun b hb => by
          rw [if_neg fun hp => hj ((h _ _ (mem_range.1 hb)).1 hp).1, zero_mul]
    simp only [e]
    rw [sum_ite_eq']
    split_ifs with hw
    · rfl
    · rw [hz w (not_lt.1 fun h => hw (mem_range.2 h))]; simp
  cases t with
  | rot w m r =>
    rw [key w ((b' + (64 - r % 64)) % 64) (m.getLsbD ((b' + (64 - r % 64)) % 64)) fun j b hb' => ?_,
      Term.eval, getLsbD_rotl _ _ _ hb, BitVec.getLsbD_and]
    have hr := Nat.mod_lt r (show 64 > 0 by norm_num)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : b = (b' + (64 - r % 64)) % 64 := by omega
      exact ⟨h1, this, this ▸ h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2 ▸ h3, by omega⟩
  | spread w s m =>
    rw [key w s (m.getLsbD b') fun j b _ => Iff.rfl, Term.eval]
    cases (z w).getLsbD s <;> simp

variable [CharP E 2]

theorem terms_bit (z : ℕ → W) (hz : ∀ j, 2 ^ 13 ≤ j → z j = 0) {b' : ℕ} (hb : b' < 64) :
    ∀ l : List Term, (Chi.bit ((evalTerms z l).getLsbD b') : E) =
      ∑ j ∈ range (2 ^ 13), ∑ b ∈ range 64,
        (l.map fun t => if puts t j b b' then (1 : E) else 0).sum * wb z j b
  | [] => by simp only [evalTerms, List.map_nil, List.sum_nil, zero_mul, sum_const_zero]; simp
  | t :: l => by
    rw [evalTerms, BitVec.getLsbD_xor, Chi.bit_xor, term_bit z hz t hb, terms_bit z hz hb l]
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]

theorem eqv_drop_bits (a m ρ : ℕ) {x : ℕ} (hx : x < 2 ^ m) :
    eqv m (drop a (bitsOf ρ : ℕ → E)) x = if ρ / 2 ^ a % 2 ^ m = x then 1 else 0 := by
  rw [← eqv_bits (Nat.mod_lt _ (by positivity)) hx]
  refine eqv_congr (fun b hb => ?_) x
  simp only [drop, bitsOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hb, decide_true,
    Bool.true_and, add_comm a b]

theorem msg_bits (w : ℕ → W) {ρ : ℕ} (hρ : ρ < 2 ^ 20) : msgAt w (bitsOf ρ : ℕ → E) =
    ∑ i ∈ range 27, if ρ / 64 % 2 = crOf i ∧ ρ / 128 = idxOf i then
      Chi.bit ((w i).getLsbD (ρ % 64)) else 0 := by
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have e6 : ∀ b < 64, eqv 6 (bitsOf ρ : ℕ → E) b = if ρ % 64 = b then 1 else 0 := fun b hb => by
    have := eqv_drop_bits (E := E) 0 6 ρ (x := b) (by omega)
    simp only [pow_zero, Nat.div_one] at this
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← this]
    exact eqv_congr (fun k _ => by simp [drop]) b
  have s1 : (∑ b ∈ range 64, if (w i).getLsbD b then eqv 6 (bitsOf ρ : ℕ → E) b else 0) =
      Chi.bit ((w i).getLsbD (ρ % 64)) := by
    rw [sum_eq_single (ρ % 64) (fun b hb hne => by
      rw [e6 b (mem_range.1 hb), if_neg (Ne.symm hne), ite_self])
      fun hn => absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) hn,
      e6 _ (Nat.mod_lt _ (by norm_num)), if_pos rfl]
    rfl
  have hp : (if i < 9 then 8 + i else if i < 26 then 32 + (i - 9) else 2) = idxOf i := by
    unfold idxOf; split_ifs <;> omega
  have hl : idxOf i < 2 ^ 13 := by unfold idxOf; split_ifs <;> omega
  have h6 : (bitsOf ρ 6 : E) = if ρ / 64 % 2 = 1 then 1 else 0 := by
    simp only [bitsOf, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [s1, hp, eqv_drop_bits 7 13 ρ hl, show ρ / 2 ^ 7 % 2 ^ 13 = ρ / 128 by omega, h6]
  have h2 : ρ / 64 % 2 = 0 ∨ ρ / 64 % 2 = 1 := by omega
  unfold crOf
  by_cases a1 : ρ / 128 = idxOf i <;> by_cases a2 : i < 26 <;> rcases h2 with h2 | h2 <;>
    simp [a1, a2, h2, CharTwo.add_self_eq_zero]

theorem bool_row : RowStmt := by
  intro K E _ _ _ _ B i z ρ hF hz hρ
  have hb : ρ % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have lin : ∑ j ∈ range (2 ^ 13), ∑ b ∈ range 64, slotTable E B.c ρ (64 * j + b) * wb z j b =
      Chi.bit ((evalTerms z (exprAt B.c (ρ / 64 % 2) (ρ / 128)).terms).getLsbD (ρ % 64)) := by
    rw [terms_bit z hz hb]
    refine sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
    have hj := mem_range.1 hj
    have hb := mem_range.1 hb
    rw [slotTable, if_pos (by omega), show (64 * j + b) / 64 = j by omega,
      show (64 * j + b) % 64 = b by omega]
  have kon : slotTable E B.c ρ (2 ^ 19) = Chi.bit ((exprAt (remap B.c
      (fun p k => if p ∈ pub then 0 else k) id) (ρ / 64 % 2) (ρ / 128)).konst.getLsbD (ρ % 64)) := by
    rw [slotTable, if_neg (lt_irrefl _)]
    simp only [true_and, Chi.bit]
  have r0 := exprAt_remap B.c (fun p k => if p ∈ pub then 0 else k) id (ρ / 64 % 2) (ρ / 128)
  have r1 := exprAt_remap B.c (fun p k => if p ∈ pub then B.msg i (pub.idxOf p) else
    if i < B.s then k else 0) (fun r => if i < B.s then r else 0) (ρ / 64 % 2) (ρ / 128)
  rw [hF.2.1] at r0 r1
  rw [lin, kon, msg_bits _ hρ, rowv, rowB, Bool8.inSlot]
  by_cases h : ∃ k < 27, ρ / 64 % 2 = crOf k ∧ ρ / 128 = idxOf k
  · obtain ⟨k, hk, h1, h2⟩ := h
    have hs : Has B.c (ρ / 64 % 2) (ρ / 128) := by rw [h1, h2]; exact has_place hF k hk
    have hp := places k hk
    rw [← h1, ← h2] at hp
    rw [r0.1 hs, r1.1 hs, sum_eq_single k (fun d hd hne => if_neg fun e => hne ?_)
      fun hn => absurd (mem_range.2 hk) hn, if_pos (And.intro h1 h2)]
    · simp only [if_pos hp.1, hp.2, WordExpr.eval, BitVec.getLsbD_xor, Chi.bit_xor]
      simp [add_comm]
    · have hd := (places d (mem_range.1 hd)).2
      rw [← e.1, ← e.2, hp.2] at hd
      exact hd.symm
  · rw [sum_eq_zero fun d hd => if_neg fun e => h ⟨d, mem_range.1 hd, e⟩, add_zero]
    by_cases hs : Has B.c (ρ / 64 % 2) (ρ / 128)
    · have hp := fun hp => h (place_of hF _ _ (Nat.mod_lt _ (by norm_num)) hs hp)
      rw [r0.1 hs, r1.1 hs]
      simp only [if_neg hp, WordExpr.eval, BitVec.getLsbD_xor, Chi.bit_xor]
      split_ifs <;> simp [add_comm]
    · rw [(r0.2 hs).1, (r1.2 hs).1, (r0.2 hs).2]
      simp [kc, WordExpr.eval, evalTerms]

end Aggregate.Iop.Inner.BoolProof
