import Aggregate.Unregistered.Proof.Key.BlockSys
import Aggregate.Unregistered.Proof.Key.Shake

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Un

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Unregistered.Sh

attribute [local irreducible] keccakF rnd

theorem units_iff (z : ℕ → W) : (∀ u ∈ blockCirc.units, u.Ok 7 z) ↔ ∀ u < 5, (blockUnit u).Ok 7 z := by
  show (∀ u ∈ (List.range 5).map blockUnit, u.Ok 7 z) ↔ _
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem state_apply (z : ℕ → W) (t : ℕ) (x y : Fin 5) (s : Fin 64) :
    state 7 z t x y s = (z (word (x.val + 5 * y.val) t)).getLsbD s.val := rfl

theorem input_zero (z : ℕ → W) (l : Fin 25) : ((blockUnit 0).input l).eval z =
    if l.val < 4 then z (word 30 (120 + l.val))
    else if l.val = 4 then z (word 30 124) ^^^ (0x1f#64 <<< 16)
    else if l.val = 20 then 0x80#64 <<< 56 else 0 := by
  simp only [blockUnit, if_true]
  split_ifs <;> simp only [eval_wd, eval_xor, eval_kc]

theorem inp_succ (z : ℕ → W) (u : ℕ) : (blockUnit (u + 1)).inp z = state 7 z (24 * u + 23) := by
  funext x y s
  simp only [Call.inp, blockUnit, Nat.succ_ne_zero, if_false, eval_wd, state_apply, Circ.lane]
  rfl

theorem seed_length (z : ℕ → W) (r s : ℕ) : (seedOf (rhoB z) r s).length = 34 := by
  simp only [seedOf, rhoB, List.length_append, wbytes_length, integerToBytes_length]

theorem const_bits : ∀ i < 64, (0x1f#64 <<< 16).getLsbD i = decide (16 ≤ i ∧ i < 21) ∧
    (0x80#64 <<< 56).getLsbD i = decide (i = 63) := by decide +kernel

theorem inp_zero (z : ℕ → W) (r s : ℕ) (h : Names z r s) : (blockUnit 0).inp z = first (seedOf (rhoB z) r s) := by
  obtain ⟨hr, hs, hD⟩ := h
  funext x y b
  have hx := x.isLt; have hy := y.isLt; have hb := b.isLt
  have hrho : (rhoB z).length = 32 := by rw [rhoB, wbytes_length]
  rw [Call.inp, input_zero, first, padBit]
  simp only [Circ.lane]
  obtain ⟨l, hl⟩ : ∃ l, x.val + 5 * y.val = l := ⟨_, rfl⟩
  simp only [hl, show 5 * y.val + x.val = l by omega]
  obtain ⟨c1, c2⟩ := const_bits b.val hb
  by_cases h4 : l < 4
  · rw [if_pos h4, if_pos (by omega), seedOf, List.append_assoc, List.getD_append _ _ _ _ (by omega), rhoB, wbytes,
      lanesBytes_getD _ _ _ (by omega), Shake.wordBytes_testBit _ _ _ (by omega) (by omega),
      show (64 * l + b.val) / 8 / 8 = l by omega,
      show 8 * ((64 * l + b.val) / 8 % 8) + (64 * l + b.val) % 8 = b.val by omega]
  · rw [if_neg h4]
    by_cases h5 : l = 4
    · subst h5
      rw [if_pos rfl, BitVec.getLsbD_xor, c1, BitVec.getLsbD, hD]
      by_cases h16 : b.val < 16
      · rw [if_pos (by omega), decide_eq_false (by omega), Bool.xor_false, seedOf, List.append_assoc,
          List.getD_append_right _ _ _ _ (by omega), hrho,
          show s + 256 * r = 2 ^ 8 * r + s by omega, Nat.testBit_two_pow_mul_add _ (by omega)]
        by_cases h8 : b.val < 8
        · rw [if_pos h8, show (64 * 4 + b.val) / 8 - 32 = 0 by omega, show (64 * 4 + b.val) % 8 = b.val by omega]
          simp [integerToBytes, Fin.ofNat, Nat.mod_eq_of_lt hs]
        · rw [if_neg h8, show (64 * 4 + b.val) / 8 - 32 = 1 by omega, show (64 * 4 + b.val) % 8 = b.val - 8 by omega]
          simp [integerToBytes, Fin.ofNat, Nat.mod_eq_of_lt hr]
      · rw [if_neg (by omega), Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (show s + 256 * r < 2 ^ 16 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Bool.false_xor]
        exact decide_eq_decide.2 (by omega)
    · rw [if_neg h5, if_neg (show ¬ 64 * l + b.val < 272 by omega)]
      by_cases h20 : l = 20
      · rw [if_pos h20, c2]; exact decide_eq_decide.2 (by omega)
      · rw [if_neg h20, decide_eq_false (by omega)]; simp

theorem state_at (z : ℕ → W) (r s : ℕ) (h : Names z r s) (hu : ∀ u < 5, (blockUnit u).Ok 7 z) :
    ∀ u < 5, state 7 z (24 * u + 23) = stAt (seedOf (rhoB z) r s) u
  | 0, _ => by
      have := unit_out (blockUnit 0) 7 z rfl (hu 0 (by omega))
      rw [inp_zero z r s h] at this
      exact this
  | u + 1, g => by
      have := unit_out (blockUnit (u + 1)) 7 z rfl (hu _ g)
      rw [inp_succ, state_at z r s h hu u (by omega)] at this
      rw [stAt, Function.iterate_succ_apply']
      exact this

theorem draw_bit (z : ℕ → W) (r s : ℕ) (h : Names z r s) (hu : ∀ u < 5, (blockUnit u).Ok 7 z) (a e : ℕ)
    (hp : 24 * a + e < 6720) : bitOf z (.val 0 a e) = sbit (seedOf (rhoB z) r s) (24 * a + e) := by
  generalize hP : 24 * a + e = p at hp
  rw [sbit, ← state_at z r s h hu _ (by omega), Shake.ofState_getD, if_pos (by omega), state_apply]
  simp only [bitOf, loc, hP, streamWord, Fin.val_ofNat]
  congr 1
  · congr 2 <;> omega
  · omega

def run (A : St) : ℕ → St
  | 0 => rnd A (RC.getD 0 0)
  | t + 1 => rnd (run A t) (RC.getD ((t + 1) % 24) 0)

theorem inp_congr (z z' : ℕ → W) (h : ∀ j, 3960 ≤ j → j ≤ 3964 → z j = z' j) :
    (blockUnit 0).inp z = (blockUnit 0).inp z' := by
  funext x y b
  rw [Call.inp, Call.inp, input_zero, input_zero, h (word 30 124) (by decide) (by decide)]
  split_ifs with g
  · rw [h _ (by unfold word; omega) (by unfold word; omega)]
  all_goals rfl

theorem ok_of_run (z : ℕ → W) (h : ∀ t < 120, state 7 z t = run ((blockUnit 0).inp z) t) :
    ∀ u < 5, (blockUnit u).Ok 7 z := by
  intro u hu r hr
  have hr' : r < 24 := hr
  have ht : (blockUnit u).t0 = 24 * u := rfl
  refine Eq.trans ?_ (congrArg (rnd _) (List.getD_eq_getElem RC 0 hr))
  rw [Call.prev, ht, h _ (by omega)]
  rcases Nat.eq_zero_or_pos r with rfl | g
  · rw [if_pos rfl]
    cases u with
    | zero => rfl
    | succ u =>
      rw [inp_succ, h _ (by omega), show 24 * (u + 1) + 0 = 24 * u + 23 + 1 by omega, run,
        show (24 * u + 23 + 1) % 24 = 0 by omega]
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [if_neg (by omega), show 24 * u + (r + 1) - 1 = 24 * u + r by omega, h _ (by omega), ← Nat.add_assoc, run,
      show (24 * u + r + 1) % 24 = r + 1 by omega]

theorem run_of_ok (z : ℕ → W) (h : ∀ u < 5, (blockUnit u).Ok 7 z) :
    ∀ t < 120, state 7 z t = run ((blockUnit 0).inp z) t
  | 0, _ => h 0 (by omega) 0 (by decide)
  | t + 1, g => by
      have hr : (t + 1) % 24 < (blockUnit ((t + 1) / 24)).rc.length := Nat.mod_lt _ (by norm_num)
      have := (h ((t + 1) / 24) (by omega) ((t + 1) % 24) hr).trans
        (congrArg (rnd _) (List.getD_eq_getElem RC 0 hr).symm)
      have ht : (blockUnit ((t + 1) / 24)).t0 = 24 * ((t + 1) / 24) := rfl
      rw [Call.prev, ht, show 24 * ((t + 1) / 24) + (t + 1) % 24 = t + 1 by omega] at this
      rw [this, run, ← run_of_ok z h t (by omega)]
      split_ifs with g0
      · obtain ⟨u, hu⟩ : ∃ u, (t + 1) / 24 = u + 1 := ⟨(t + 1) / 24 - 1, by omega⟩
        rw [hu, inp_succ, show 24 * u + 23 = t by omega]
      · rfl

theorem work_apart {j : ℕ} (h : Work j) : ¬ StateWord j ∧ ¬ (3960 ≤ j ∧ j ≤ 3964) ∧ Written j := by
  unfold StateWord Written word
  rcases h with ⟨i, hi, rfl⟩ | h
  · unfold fw word; split_ifs <;> omega
  · unfold word at h; omega

end Aggregate.Circuit.Unregistered.Un

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Unregistered.Un

theorem units_sound : UnitsSound := by
  intro z r s h hu a ha
  have e : Sh.dnum (Sh.sbit (seedOf (rhoB z) r s)) a = num (bitOf z) 0 a :=
    Finset.sum_congr rfl fun e he => by
      rw [draw_bit z r s h ((units_iff z).1 hu) a e (by have := Finset.mem_range.1 he; omega)]
  rw [Sh.draw_eq _ (seed_length z r s), e]
  simp only [ref, decide_eq_true_eq]

open Classical in
theorem units_complete : UnitsComplete := by
  refine ⟨fun z₀ => ?_, fun z z₁ h hu => ?_⟩
  · let z₁ : ℕ → W := fun j =>
      if StateWord j then Shake.stLanes (run ((blockUnit 0).inp z₀) (j % 128)) (j / 128) else z₀ j
    have hk : ∀ j, ¬ StateWord j → z₁ j = z₀ j := fun j hj => if_neg hj
    refine ⟨z₁, hk, (units_iff z₁).2 (ok_of_run z₁ fun t ht => ?_)⟩
    rw [inp_congr z₁ z₀ fun j h1 h2 => hk j (by unfold StateWord word; omega)]
    funext x y b
    have hx := x.isLt; have hy := y.isLt
    have hw : StateWord (word (x.val + 5 * y.val) t) := by unfold StateWord word; omega
    rw [state_apply, show z₁ _ = _ from if_pos hw, show word (x.val + 5 * y.val) t % 128 = t by unfold word; omega,
      show word (x.val + 5 * y.val) t / 128 = x.val + 5 * y.val by unfold word; omega,
      Shake.stLanes_getLsbD _ _ _ (by omega) b.isLt]
    congr 1 <;> exact Fin.ext (by simp only; omega)
  · refine (units_iff z).2 (ok_of_run z fun t ht => ?_)
    rw [inp_congr z z₁ fun j h1 h2 => h j fun g => (work_apart g).2.1 ⟨h1, h2⟩,
      ← run_of_ok z₁ ((units_iff z₁).1 hu) t ht]
    funext x y b
    have hx := x.isLt; have hy := y.isLt
    rw [state_apply, state_apply, h _ fun g => (work_apart g).1 (by unfold StateWord word; omega)]

end Aggregate.Circuit.Unregistered
