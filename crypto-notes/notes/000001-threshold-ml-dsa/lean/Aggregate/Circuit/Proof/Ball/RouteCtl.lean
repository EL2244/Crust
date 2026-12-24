import Aggregate.Circuit.Proof.Ball.RouteNet
import Aggregate.Circuit.Proof.Ball.RouteTab
import Aggregate.Circuit.Proof.BallBase.RouteCtl

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

def slotB8 (l s : ℕ) : Bool :=
  decide ((swSlot l (lowerPos l s)).1 < 16 ∧ (swSlot l (lowerPos l s)).2 < 8 ∧
    swAt l (swSlot l (lowerPos l s)).1 (swSlot l (lowerPos l s)).2 = s)

def slotInvB8 (l v B : ℕ) : Bool := decide (swAt l v B < 128 ∧ swSlot l (lowerPos l (swAt l v B)) = (v, B))

theorem slot_checkB8 : (List.range 8).all (fun l => (List.range 128).all (slotB8 l)) = true := by decide +kernel

theorem slotInv_checkB8 : (List.range 8).all (fun l => (List.range 16).all fun v => (List.range 8).all (slotInvB8 l v)) = true := by
  decide +kernel

theorem slot_swAt8 {l s : ℕ} (hl : l < 8) (hs : s < 128) :
    (swSlot l (lowerPos l s)).1 < 16 ∧ (swSlot l (lowerPos l s)).2 < 8 ∧
      swAt l (swSlot l (lowerPos l s)).1 (swSlot l (lowerPos l s)).2 = s := by
  have := List.all_eq_true.1 (List.all_eq_true.1 slot_checkB8 l (List.mem_range.2 hl)) s (List.mem_range.2 hs)
  simpa [slotB8] using this

theorem swAt_slot8 {l v B : ℕ} (hl : l < 8) (hv : v < 16) (hB : B < 8) :
    swAt l v B < 128 ∧ swSlot l (lowerPos l (swAt l v B)) = (v, B) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 slotInv_checkB8 l (List.mem_range.2 hl)) v
    (List.mem_range.2 hv)) B (List.mem_range.2 hB)
  simpa [slotInvB8] using this

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def skipped8 (l s : ℕ) : Prop := l = 7 ∧ lowerPos l s + 2 ^ l < 207

instance (l s : ℕ) : Decidable (skipped8 l s) := by unfold skipped8; infer_instance

theorem ctlRows_eq8 (l : ℕ) : ctlRows L l =
    ((List.range 128).filter fun s => ¬ skipped8 l s).foldl
      (fun rows s => rows.modify (ctlTerm L l s).2.1 fun r => (r.1 ^^^ (ctlTerm L l s).1, r.2 ||| (ctlTerm L l s).2.2))
      (List.replicate 16 (kc 0, 0)) := by
  unfold ctlRows
  exact foldl_if_skip (skipped8 l) _ _ _

def cval8 (l s : ℕ) : Bool :=
  dbv8 L z (s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l) l ^^ true ^^
    (if l = 0 then true else if l = 1 then (if s % 2 ^ l = 0 then dbv8 L z (s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l) 0 else true)
     else thbit8 L z (thAddr8 l (s / 2 ^ l) l + s % 2 ^ l))

theorem ctlTerm8_bit (l s p : ℕ) :
    ((ctlTerm L l s).1.eval z).getLsbD p =
      ((0xff#64 <<< (8 * (swSlot l (lowerPos l s)).2)).getLsbD p && cval8 L z l s) := by
  unfold ctlTerm cval8
  simp only [dbit, gb_xor, gb_sp, gb_kc]
  have hmin : min l 6 = l ∨ 6 < l := by omega
  split_ifs with h0 h1 h2
  · subst h0; rw [← bool3]; simp [dbv8]
  · subst h1; simp only [gb_sp]; rw [← bool3]; simp [dbv8]
  · subst h1; rw [← bool3]; simp [dbv8]
  · simp only [gb_sp]; rw [← bool3]; simp [dbv8, thbit8]

theorem ctlTerm8_fst (l s : ℕ) : (ctlTerm L l s).2.1 = (swSlot l (lowerPos l s)).1 := rfl
theorem ctlTerm8_mask (l s : ℕ) : (ctlTerm L l s).2.2 = 0xff#64 <<< (8 * (swSlot l (lowerPos l s)).2) := rfl

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

theorem ctl8_bit (l v B i : ℕ) (hl : l < 8) (hv : v < 16) (hB : B < 8) (hi : i < 8) :
    (((ctlRows L l).getD v (kc 0, 0)).1.eval z).getLsbD (8 * B + i) =
        (decide (¬ skipped8 l (swAt l v B)) && cval8 L z l (swAt l v B)) ∧
      ((ctlRows L l).getD v (kc 0, 0)).2.getLsbD (8 * B + i) = decide (¬ skipped8 l (swAt l v B)) := by
  have H := fold_modify_pair (fun s => (ctlTerm L l s).2.1) (fun s => ((ctlTerm L l s).1, (ctlTerm L l s).2.2)) z
    ((List.range 128).filter fun s => ¬ skipped8 l s) (List.replicate 16 (kc 0, 0)) v (by simp; omega)
  have hrep : (List.replicate 16 ((kc 0, 0) : WordExpr × W)).getD v (kc 0, 0) = (kc 0, 0) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  have zx : ∀ x : W, (0 : W) ^^^ x = x := fun x => by
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_; simp
  have zo : ∀ x : W, (0 : W) ||| x = x := fun x => by
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_; simp
  simp only [hrep, eval_kc, zx, zo] at H
  rw [ctlRows_eq8]
  obtain ⟨H1, H2⟩ := H
  set us := ((List.range 128).filter fun s => ¬ skipped8 l s).filter fun s => (ctlTerm L l s).2.1 = v with hus
  have hnd : us.Nodup := ((List.nodup_range).filter _).filter _
  obtain ⟨hs64, hslot⟩ := swAt_slot8 hl hv hB
  set s0 := swAt l v B with hs0
  have hother : ∀ s ∈ us, s ≠ s0 → (swSlot l (lowerPos l s)).2 ≠ B := by
    intro s hs hne hBs
    simp only [hus, List.mem_filter, List.mem_range, ctlTerm8_fst, decide_eq_true_eq] at hs
    obtain ⟨⟨hs64', -⟩, hv'⟩ := hs
    have hv'' : (swSlot l (lowerPos l s)).1 = v := of_decide_eq_true hv'
    obtain ⟨-, -, hsw⟩ := slot_swAt8 (s := s) hl hs64'
    rw [hv'', hBs] at hsw
    exact hne hsw.symm
  have hoff : ∀ s ∈ us, s ≠ s0 → ((ctlTerm L l s).1.eval z).getLsbD (8 * B + i) = false ∧
      (ctlTerm L l s).2.2.getLsbD (8 * B + i) = false := by
    intro s hs hne
    have hB' := hother s hs hne
    have hs' := hs
    simp only [hus, List.mem_filter, List.mem_range] at hs'
    obtain ⟨-, hB8, -⟩ := slot_swAt8 (s := s) hl hs'.1.1
    rw [ctlTerm8_bit, ctlTerm8_mask, mask8_bit _ _ _ hB8 hB hi]
    simp [hB']
  by_cases hsk : skipped8 l s0
  · have hnot : ∀ s ∈ us, s ≠ s0 := by
      intro s hs e
      simp only [hus, List.mem_filter] at hs
      exact (of_decide_eq_true hs.1.2) (e ▸ hsk)
    constructor
    · rw [H1, getLsbD_xorL_map_none _ _ us fun s hs => (hoff s hs (hnot s hs)).1]
      simp [hsk]
    · rw [H2, getLsbD_foldr_or_none]
      · simp [hsk]
      · intro s hs; exact (hoff s hs (hnot s hs)).2
  · have hin : s0 ∈ us := by
      simp only [hus, List.mem_filter, List.mem_range, ctlTerm8_fst, hslot]
      simp [hs64, hsk]
    have hmk : (ctlTerm L l s0).2.2.getLsbD (8 * B + i) = true := by
      rw [ctlTerm8_mask, hslot, mask8_bit _ _ _ hB hB hi]; simp
    constructor
    · rw [H1, getLsbD_xorL_map_single _ _ s0 us hnd hin fun s hs hne => (hoff s hs hne).1, ctlTerm8_bit, hslot,
        mask8_bit _ _ _ hB hB hi]
      simp [hsk]
    · rw [H2, getLsbD_foldr_or (fun s => (ctlTerm L l s).2.2) _ s0 us hin hmk]
      simp [hsk]

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

theorem compl8 : ∀ D : Fin 128, bval (fun b => !(D : ℕ).testBit (min b 6)) 8 =
    if (D : ℕ) < 64 then 255 - (D : ℕ) else 127 - (D : ℕ) := by decide +kernel

theorem dbv8_eq (m b : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 255) (hb : b < 8) :
    dbv8 L z m b = (dAfter8 L z (m - 1)).testBit (min b 6) := by
  rw [dAfter8, testBit_bval]
  have hk : ¬ ((m - 1) / 8 = 31 ∧ (m - 1) % 8 = 7) := by omega
  simp only [db8, hk, if_false, dbv8, show min b 6 < 7 from by omega, decide_true, Bool.true_and]

theorem nval8_eq (hC : CounterOk8 L z) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 255) :
    nval8 L z m = nOf8 (sbyte8 L z) m := by
  have hD : dAfter8 L z (m - 1) < 128 := by unfold dAfter8; exact bval_lt _ 7
  have e1 : nval8 L z m = bval (fun b => !(dAfter8 L z (m - 1)).testBit (min b 6)) 8 :=
    bval_congr fun b hb => by rw [dbv8_eq L z m b hm1 hm hb]
  have h8 := compl8 ⟨dAfter8 L z (m - 1), hD⟩
  rw [e1, h8]
  have hc := hC (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hc
  simp only at hc ⊢
  rw [hc, nOf8]
  have := nacc_le49 (sbyte8 L z) m
  split_ifs <;> omega

theorem cval8_eq (h2 : ∀ x ∈ step2 L, x.Ok z) (hC : CounterOk8 L z) (l s : ℕ) (hl : l < 8) (hs : s < 128) :
    cval8 L z l s = ctl8 (sbyte8 L z) l s := by
  have hm1 : 1 ≤ s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l := Nat.le_add_left _ _ |>.trans' (Nat.one_le_two_pow)
  have hm : s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l ≤ 255 := by
    interval_cases l <;> simp only [Nat.reducePow, Nat.reduceAdd, zero_add] <;> omega
  have hn := nval8_eq L z hC _ hm1 hm
  have hbit : ∀ b < 8, dbv8 L z (s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l) b =
      !(nval8 L z (s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l)).testBit b := by
    intro b hb
    rw [nval8, testBit_bval]; simp [hb]
  unfold cval8 ctl8
  rw [hbit l hl, ← hn]
  have key : ∀ x t : Bool, (!x ^^ true ^^ t) = (x ^^ t) := by decide
  rw [key]
  congr 1
  set N := nval8 L z (s / 2 ^ l * 2 ^ (l + 1) + 2 ^ l) with hN
  split_ifs with h0 h1 h1o
  · subst h0; simp [Nat.mod_one]
  · subst h1
    rw [hbit 0 (by norm_num), Nat.testBit_eq_decide_div_mod_eq, h1o]
    cases Nat.mod_two_eq_zero_or_one N with
    | inl h => simp [h]
    | inr h => simp [h]
  · subst h1
    have h1' : s % 2 ^ 1 = 1 := by have := Nat.mod_lt s (show 0 < 2 ^ 1 by norm_num); omega
    rw [h1']
    have : N % 2 ≤ 1 := by have := Nat.mod_lt N (show 0 < 2 by norm_num); omega
    simp [this]
  · have hl2 : 2 ≤ l := by omega
    have hblk : s / 2 ^ l < 2 ^ (7 - l) := by
      interval_cases l <;> simp only [Nat.reducePow] <;> omega
    exact th_sem8 L z h2 l (s / 2 ^ l) hl2 (by omega) hblk l hl2 le_rfl (s % 2 ^ l) (Nat.mod_lt _ (by positivity))

end Aggregate.Circuit.Rounds.Circ.Ball8
