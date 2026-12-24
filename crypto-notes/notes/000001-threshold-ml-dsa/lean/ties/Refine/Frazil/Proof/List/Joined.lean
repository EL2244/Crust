import Refine.Frazil.Proof.List.Base
import Common.Tools.RingConj
/-! # The formulas of the model -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
open Finset _root_.MoulinTables Common.Negacyclic

/-- A sum against c c* reads 128 places of a vector whose entries at X^i and X^(256 - i) have opposite signs. -/
theorem sum_half {R : Type} [CommRing R] (c : Chal) (G : Fin 256 → R) (h : ∀ i : Fin 256, 0 < i.val → i.val < 128 → G (-i) = -G i) :
    ∑ i, (mul c (conj c) i : ℤ) * G i = ∑ i : Fin 128, (Two.weight c i : ℤ) * G (i.castLE (by norm_num)) := by
  generalize ha : mul c (conj c) = a
  have hc : conj a = a := ha ▸ conj_mul_conj c
  have neg {k : Fin 256} (hk : k ≠ 0) : a (-k) = -a k := by
    have := congrFun hc k; rw [conj, if_neg hk] at this; omega
  have mid : a 128 = 0 := by have := neg (k := 128) (by decide); rw [show (-128 : Fin 256) = 128 by decide] at this; omega
  have hi : ∑ k : Fin 256 with 129 ≤ k.val, (a k : R) * G k = ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (a k : R) * G k := by
    symm
    refine sum_equiv (Equiv.neg _) (fun k => ?_) fun k hk => ?_
    · simp only [mem_filter, mem_univ, true_and, Equiv.neg_apply, Fin.val_neg]
      have := k.2
      split_ifs with h
      · subst h; simp
      · have : k.val ≠ 0 := fun e => h (Fin.ext e)
        omega
    · simp only [mem_filter, mem_univ, true_and] at hk
      have : k ≠ 0 := by rintro rfl; simp at hk
      rw [Equiv.neg_apply, neg this, h k (by omega) (by omega)]; push_cast; ring
  have split (k : Fin 256) : (a k : R) * G k = (if k.val = 0 then (a k : R) * G k else 0) +
      (if 1 ≤ k.val ∧ k.val ≤ 127 then (a k : R) * G k else 0) + if 129 ≤ k.val then (a k : R) * G k else 0 := by
    by_cases h1 : k = 128
    · subst h1; simp [mid]
    have : k.val ≠ 128 := fun e => h1 (Fin.ext e)
    split_ifs <;> first | omega | simp
  have right : ∑ i : Fin 128, (Two.weight c i : ℤ) * G (i.castLE (by norm_num)) =
      ∑ k : Fin 256, if k.val < 128 then (if k.val = 0 then 1 else 2) * ((a k : R) * G k) else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun i _ => i.castLE (by norm_num)) (fun i _ => by simp) (fun i _ j _ e => Fin.castLE_injective _ e)
      (fun k hk => ⟨⟨k.val, by simpa using hk⟩, mem_univ _, rfl⟩) fun i _ => ?_
    rw [Two.weight, ha]
    by_cases h0 : i = 0
    · subst h0; simp
    · have : i.val ≠ 0 := fun e => h0 (Fin.ext e)
      simp [h0, this, mul_assoc]
  rw [right, sum_congr rfl fun k _ => split k, sum_add_distrib, sum_add_distrib, ← sum_filter (fun k : Fin 256 => 129 ≤ k.val), hi,
    sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ring

theorem weight_lanes {π : MoulinTables.Profile} (R : Wire.Rings π) (p : profile.Profile) (j : π.Party) (hp : lanes p = π.T - π.f)
    (hj : R.ptsQ.x j = pointQ j) (hl : ∀ l, R.lanes.x l = -(l.val + 1 : ℕ)) (s : Fin (π.T - π.f)) :
    R.lanes.weight (R.ptsQ.x j) univ s = laneWeight p s.val j := by
  rw [SeedEngine.Points.weight, laneWeight, hp, hj]
  refine prod_bij (fun o _ => o.val) (fun o ho => ?_) (fun a _ b _ e => Fin.ext e) (fun o ho => ?_) fun o _ => ?_
  · simp only [mem_erase, mem_univ, and_true, mem_range] at ho ⊢
    exact ⟨fun e => ho (Fin.ext e), o.isLt⟩
  · simp only [mem_erase, mem_range] at ho
    exact ⟨⟨o, ho.2⟩, by simp only [mem_erase, mem_univ, and_true]; exact fun e => ho.1 (congrArg Fin.val e), rfl⟩
  · rw [hl, hl]; push_cast
    congr 2 <;> ring

/-- In a rising list, an entry lies among the first n exactly if fewer than n entries lie below it. -/
theorem mem_take_sorted {l : List ℕ} (h : l.Pairwise (· < ·)) (j n : ℕ) :
    j ∈ l.take n ↔ j ∈ l ∧ (l.filter (· < j)).length < n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.mem_cons, List.mem_cons, ih hl]
      by_cases e : j = a
      · subst e
        have : l.filter (· < j) = [] := List.filter_eq_nil_iff.2 fun x hx => by simpa using (ha x hx).le
        simp [this]
      · by_cases m : j ∈ l
        · simp [e, m, List.filter_cons, ha j m]
        · simp [e, m]

theorem card_below {N S : ℕ} (hN : N ≤ 32) (j : Fin N) :
    #{l ∈ among N S | l < j} = ((rising S).filter (· < j.val)).length := by
  rw [← List.toFinset_card_of_nodup ((rising_nodup S).filter _)]
  refine card_bij (fun l _ => l.val) (fun l hl => ?_) (fun a _ b _ e => Fin.ext e) fun l hl => ?_
  · simp only [among, mem_filter, mem_univ, true_and] at hl
    have := l.isLt
    simp only [List.mem_toFinset, List.mem_filter, mem_rising, decide_eq_true_eq]
    exact ⟨⟨by omega, hl.1⟩, hl.2⟩
  · simp only [List.mem_toFinset, List.mem_filter, mem_rising, decide_eq_true_eq] at hl
    have := j.isLt
    refine ⟨⟨l, by omega⟩, ?_, rfl⟩
    simp only [among, mem_filter, mem_univ, true_and]
    exact ⟨hl.1.2, hl.2⟩

theorem listJoined_holds : ListJoined := by
  intro π R C k a n c j
  refine ⟨fun g u r => ?_, fun p s₁ μ x t hp h0 hj hl => ?_, fun S _ hN => ?_⟩
  · intro G h u' g' r' hu hg hr
    have up (x : ZMod P) : ((x.val : ℕ) : R.L) = R.up x := by rw [← map_natCast R.up]; exact congrArg R.up (ZMod.natCast_zmod_val x)
    rw [Wire.masked, sum_half c G h, maskedPoint, up, Two.weigh, hr]
    simp only [hu, map_add, map_sum, map_mul, map_intCast, map_natCast]
    congr 2
    exact sum_congr rfl fun i _ => by rw [hg _ i.2]; rfl
  · have lt (i : ℕ) : i % (π.T - π.f) < π.T - π.f := Nat.mod_lt _ (hp ▸ h0)
    rw [Wire.response, respond, ← sum_add_distrib, hp,
      ← sum_fiberwise (g := fun i : Fin (5 * 256) => (⟨i.val % (π.T - π.f), lt _⟩ : Fin (π.T - π.f)))]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, filter_filter]
    refine sum_congr (by ext i; simp [Fin.ext_iff]) fun i hi => ?_
    have e : i.val % (π.T - π.f) = s.val := by simpa [Fin.ext_iff] using (mem_filter.1 hi).2.2
    rw [weight_lanes R p j hp hj (fun l => (hl l).1), e, (hl s).2, (hl s).1, mul_add]
  · rw [mem_take_sorted (rising_sorted S), ← card_below hN, Wire.keepers, mem_filter, Nat.lt_succ_iff, mem_rising]
    have := j.isLt
    simp only [among, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨by omega, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

end Refine.Frazil.Proof.Lists
