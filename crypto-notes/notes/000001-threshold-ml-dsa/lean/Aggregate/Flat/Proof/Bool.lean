import Aggregate.Built.Proof.Zero
import Aggregate.Flat.Proof.BoolParts
import Aggregate.Flat.Proof.Grind
import Aggregate.Inner.Proof.BoolHalf.Lin
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Front Compressed

/-! # The zerocheck of the circuit, round by round -/

noncomputable section
namespace Aggregate.Flat.Boolean
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E2 E4)
open Aggregate.Reader (e2)

variable (P : Pub) (Z : ℕ → ℕ → W)

theorem small (d : ℕ) (hd : d ≤ 4 := by norm_num) : (d : ℚ) / Fintype.card E2 ≤ 4 / 2 ^ 128 := by
  rw [fintypeCard_E2]
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)

/-- The value of the bits at the point that the rounds leave is true. -/
abbrev True' (o : (ℕ → E2) × (ℕ → E2) × E2) : Prop := zh P.n Z o.1 o.2.1 = o.2.2

theorem closing_doomed (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : P.s ≤ 2 ^ P.n) (l₀ l₁ : Link E2) (z : E2)
    (rt zo zt zy : ℕ → E2) (f : Fin 4 → E2) (cb : E2) (moved : Fin 2 → E2)
    (h : ¬ ((∀ k : Fin 4, f k = fT P.bool8 P.n Z (P.bool8.lag z) zo zt zy k.castSucc) ∧
      cb = cbT P.bool8 P.n Z (P.bool8.lag z) rt zo ∧ moved 0 = mT P.n Z (Bool8.linkWeight 10 l₀) zo ∧
      moved 1 = mT P.n Z (Bool8.linkWeight 10 l₁) zo)) :
    Doomed (ENNReal.ofReal (4 / 2 ^ 128 : ℚ)) (True' P Z) (P.closing l₀ l₁ z rt zo zt zy f cb moved) := by
  have hB := bool8_ok P
  set B := P.bool8
  set n := P.n
  let g : Fin 8 → E2 := ![f 0 + fT B n Z (B.lag z) zo zt zy 0, f 1 + fT B n Z (B.lag z) zo zt zy 1,
    f 2 + fT B n Z (B.lag z) zo zt zy 2, f 3 + fT B n Z (B.lag z) zo zt zy 3, cb + cbT B n Z (B.lag z) rt zo, 0,
    moved 0 + mT n Z (Bool8.linkWeight 10 l₀) zo, moved 1 + mT n Z (Bool8.linkWeight 10 l₁) zo]
  have hg : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h ⟨fun k => ?_, CharTwo.add_eq_zero.1 (hc 4), CharTwo.add_eq_zero.1 (hc 6), CharTwo.add_eq_zero.1 (hc 7)⟩
    fin_cases k
    exacts [CharTwo.add_eq_zero.1 (hc 0), CharTwo.add_eq_zero.1 (hc 1), CharTwo.add_eq_zero.1 (hc 2),
      CharTwo.add_eq_zero.1 (hc 3)]
  refine doomed_draw_of _ ((chance_affine 0 g (Or.inr hg)).trans (by exact_mod_cast small 1)) fun a ha => ?_
  let D : Drawn E2 := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E2) → E2 := fun p => a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 10 l₁ p
  have hk : AffOn (Set.Iio 19) kn :=
    ((aff_link (by norm_num) l₀).const_mul _).add ((aff_link (by norm_num) l₁).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) (a 7) 0
    (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 10 l₁) 0
  simp only [zero_mul, add_zero] at tot
  refine Zero.ending_doomed hk (Zero.no_msg rfl _) (by exact_mod_cast small 2) (fun _ => rfl) (fun _ _ e => e) fun e => ha ?_
  · have e' := e.trans tot.symm
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_eight, g, zero_add]
    change a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + (a 6 * moved 0 + a 7 * moved 1) =
      a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + (a 6 * _ + a 7 * _) at e'
    show a 0 * (f 0 + _) + a 1 * (f 1 + _) + a 2 * (f 2 + _) + a 3 * (f 3 + _) + a 4 * (cb + _) +
      a 5 * 0 + a 6 * (moved 0 + _) + a 7 * (moved 1 + _) = 0
    linear_combination CharTwo.add_eq_zero.2 e'

theorem line {d g : ℕ} (h : (d : ℚ) / 2 ^ 128 * Iop.pass g ≤ 1 / 2 ^ 142) :
    (d : ℚ) / Fintype.card E2 * Iop.pass g ≤ 1 / 2 ^ 142 := by
  rw [fintypeCard_E2]; exact_mod_cast h

theorem boolean_doomed (hP : P.Ok) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (l₀ : Link E2)
    (hbad : ¬ (OnBlock P.n l₀ Z ∧ ∀ j < P.s, circuit.check (Z j) ∧ P.Mu j (Z j))) :
    Doomed κ (True' P Z) (P.boolean l₀) := by
  have hn : P.n ≤ 10 := by
    have := hP.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have hs := hP.2.2
  have close := closing_doomed P Z hZ hs
  have all {C : Type} [Fintype C] [Nonempty C] {g : ℕ} (hg : g % 64 ≤ 56) {k : C → Prot _}
      (h : ∀ c, Doomed κ (True' P Z) (k c)) : Doomed κ (True' P Z) (ground g C k) :=
    doomed_ground_of hg ∅ (x := 0) (by simp [chance]) (by norm_num) fun c _ => h c
  unfold Pub.boolean
  dsimp only
  set B := P.bool8
  set n := P.n
  by_cases hc : ∀ j < P.s, circuit.check (Z j)
  · have first : chance {c : (Fin n → E2) × (Fin 4 → E2) | OnBlock n l₀ Z ∧
        OnBlock n (P.onMu (point c.1) (point c.2)) Z} ≤ (14 : ℕ) / Fintype.card E2 := by
      by_cases h0 : OnBlock n l₀ Z
      · obtain ⟨j, hj, hm⟩ : ∃ j < P.s, ¬ P.Mu j (Z j) := by
          by_contra hm
          push Not at hm
          exact hbad ⟨h0, fun j hj => ⟨hc j hj, hm j hj⟩⟩
        refine (chance_mono fun _ h => h.2).trans ((chance_mu P hs Z hj hm).trans ?_)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n + 4 ≤ 14)) Front.card_pos.le
      · simp only [h0, false_and, Set.ofPred_false, chance, Set.ncard_empty, Nat.cast_zero, zero_div]
        positivity
    refine doomed_ground_of (by norm_num) _ first (line (by norm_num [Iop.pass, eighths])) fun c hcar => ?_
    set l₁ := P.onMu (point c.1) (point c.2)
    rw [Set.mem_ofPred_eq, onBlock_iff, onBlock_iff] at hcar
    refine all (by norm_num) fun r gs => ?_
    let g : Fin 2 → E2 := ![l₀.val + mT n Z (Bool8.linkWeight 10 l₀) l₀.pl, l₁.val + mT n Z (Bool8.linkWeight 10 l₁) l₁.pl]
    have hg : ∃ i, g i ≠ 0 := by
      by_contra h
      push Not at h
      exact hcar ⟨(CharTwo.add_eq_zero.1 (h 0)).symm, (CharTwo.add_eq_zero.1 (h 1)).symm⟩
    have h1 := chance_affine 0 g (Or.inr hg)
    refine doomed_ground_of (by norm_num) _ (chance_snd_le (fun _ : E2 => {η : Fin 2 → E2 | 0 + ∑ i, η i * g i = 0})
      ((chance_nonneg _).trans h1) fun _ => h1) (by exact_mod_cast line (d := 1) (by norm_num [Iop.pass, eighths]))
      fun zu hz => doomed_grind16 ?_
    refine Zero.middle_claims (by exact_mod_cast small 2)
      (qh_ok n Z ![zu.2 0, zu.2 1, 0] l₀.pl l₁.pl 0 (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 10 l₁) 0) (by
        rw [qh_total]
        intro e
        apply hz
        have := CharTwo.add_eq_zero.2 e
        show 0 + ∑ i, zu.2 i * g i = 0
        rw [Fin.sum_univ_two]
        change zu.2 0 * _ + zu.2 1 * _ + (zu.2 0 * _ + zu.2 1 * _ + 0 * _) = 0 at this
        show 0 + (zu.2 0 * (l₀.val + _) + zu.2 1 * (l₁.val + _)) = 0
        linear_combination this) fun zo zt zy f cb m h1 => close _ _ _ _ _ _ _ _ _ _ fun h => h1 ?_
    show zu.2 0 * _ * m 0 + zu.2 1 * _ * m 1 = _
    rw [h.2.2.1, h.2.2.2]
    show _ = zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _
    rw [zero_mul, zero_mul, add_zero]
  · obtain ⟨U, hU, hG⟩ := Zero.skip_chances (n := n) (Z := Z) (bool8_ok P) hs fun h => hc fun j hj => inSlot_eq P hj ▸ h j hj
    refine all (by norm_num) fun c => doomed_ground_of (by norm_num) U (hU.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : n + 7 ≤ 17)) Front.card_pos.le : _ ≤ ((17 : ℕ) : ℚ) / _))
      (line (by norm_num [Iop.pass, eighths])) fun r hr gs => ?_
    exact doomed_ground_of (by norm_num) {zu : E2 × (Fin 2 → E2) | zu.1 ∈ _} ((chance_fst _).trans_le (hG r hr gs))
      (line (by norm_num [Iop.pass, eighths])) fun zu hz => doomed_grind16 (Zero.middle_circuit (by exact_mod_cast small 3) hz
        fun _ _ _ _ _ _ h => close _ _ _ _ _ _ _ _ _ _ fun c => h ⟨c.1, c.2.1⟩)

theorem follows_many {M σ : Type} {d : Decode M} (hd : Function.Surjective d.run) (step : ℕ → σ → M → E2 → σ) :
    ∀ (ks : List ℕ) (st : σ × (ℕ → E2)) {c : ℕ}, ks.length = c → Follows (boolRounds step ks st)
      ((List.range c).flatMap fun _ => [Step.msg d, .draw (Decode.elem e2)]) :=
  Zero.follows_many' (elem_uniform e2) hd step

end Aggregate.Flat.Boolean

namespace Aggregate.Flat
open Classical Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Prot Aggregate.Flat.Boolean
open Aggregate.Iop.Fields (E2)
open Aggregate.Reader (e2)

theorem booleanSound : BooleanSound := fun P l T hP h => by
  have hn : 6 ≤ P.n := by
    have := hP.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  exact Doomed.bind (fun c hc => switch_doomed P hn T c hc)
    (boolean_doomed P _ hP (fun _ _ hj => if_neg (not_lt.2 hj)) l h)

theorem follows_switch (P : Pub) (c) : Follows (P.switch c) (tested [.msg (list e2 64), .draw (reads e2 6)]) :=
  follows_send (list_onto e2 64) fun _ => follows_check (follows_ground' (reads_uniform e2 6) fun _ => follows_ret _)

theorem follows_boolean (P : Pub) (l : Link E2) : Follows (P.boolean l) P.booleanSteps := by
  have el := elem_uniform e2
  have two := two_onto e2
  simp only [Pub.booleanSteps, List.range_one, List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append]
  unfold Pub.boolean
  refine follows_ground' (pair_uniform (reads_uniform e2 _) (reads_uniform e2 4)) fun c =>
    follows_ground' (reads_uniform e2 _) fun r => ?_
  rw [tested_msg]
  refine follows_send (list_onto e2 63) fun gs =>
    follows_ground' (pair_uniform el (reads_uniform e2 2)) fun zu => follows_grind 16 ?_
  refine follows_bind (fun s₁ => ?_) (follows_many (pair_onto two two) _ _ _ (by simp))
  refine follows_send (pair_onto (pair_onto (elem_onto e2) (reads_onto e2 2)) two) fun m => follows_check <|
    follows_draw el fun x => follows_bind (fun s₂ => follows_bind (fun s₃ => ?_)
      (follows_many (three_onto e2) _ _ _ (by simp))) (follows_many two _ _ _ (by simp))
  refine follows_send (reads_onto e2 4) fun f => follows_check <| follows_draw (reads_uniform e2 8) fun a =>
    follows_bind (fun s => ?_) (follows_many two _ _ _ (by simp))
  refine follows_send (three_onto e2) fun v => follows_draw el fun y => follows_bind (fun t => ?_)
    (follows_many two _ _ _ (by simp))
  exact follows_send two fun m => follows_check <| follows_draw el fun c => follows_check (follows_ret _)

end Aggregate.Flat
