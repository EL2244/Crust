import Fips204.Proof.SamplersShuffle
import Ml87.Fips204.Proof.Sample
import Common.Tools.ChallengeMomentBase
-- A copy of `Fips204.Proof.SamplersBall` at the constants of ML-DSA-87.
/-! # SampleInBall on uniform bytes -/
noncomputable section
namespace Fips204.Count
open Finset Function Common Classical
open scoped ENNReal
variable {τ : ℕ} {σ σ' : ℕ → Bool}

/-- SampleInBall with the signs σ on the bytes y that follow the first 8. -/
def run (τ : ℕ) (σ : ℕ → Bool) (y : Bytes) : Option (Fin 256 → ℤ) :=
  let r := y.foldl (step (256 - τ) σ) (fun _ => 0, 256 - τ)
  if r.2 = 256 then some fun k => r.1 k else none
def extend (v : Fin 256 → ℤ) (k : ℕ) : ℤ := if h : k < 256 then v ⟨k, h⟩ else 0

theorem run_facts (hτ : τ ≤ 256) (y : Bytes) : let u := collect accept (256 - τ) y
    let r := u.foldl (step (256 - τ) σ) (fun _ => 0, 256 - τ)
    u.length ≤ τ ∧ Good (256 - τ + u.length) u.length r.1 ∧ run τ σ y = if τ ≤ u.length then some fun k : Fin 256 => r.1 k else none := by
  obtain ⟨e, v⟩ := fold_collect (i₀ := 256 - τ) (σ := σ) y (fun _ => 0, 256 - τ)
  obtain ⟨a, b, g⟩ := fold_valid (i₀ := 256 - τ) (σ := σ) _ (fun _ => 0, 256 - τ) v good_zero (by dsimp only; omega)
  dsimp only at a b g ⊢
  rw [zero_add] at g
  refine ⟨by omega, g, ?_⟩
  rw [run, e, a]
  exact if_congr (by omega) rfl rfl
theorem mem_challenges {v : Fin 256 → ℤ} : v ∈ challenges τ ↔ Good 256 τ (extend v) := by
  have s (h : ∀ k, (v k).natAbs ≤ 1) : #{i | v i ≠ 0} = ∑ k ∈ range 256, (extend v k).natAbs := by
    rw [card_filter, sum_range]
    refine sum_congr rfl fun k _ => ?_
    have := h k
    simp only [extend, k.isLt, dif_pos, Fin.eta]; split_ifs <;> omega
  simp only [challenges, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton, Good]
  constructor
  · rintro ⟨h, e⟩
    have h' (k) : (v k).natAbs ≤ 1 := by rcases h k with a | a | a <;> simp [a]
    refine ⟨fun k => ?_, fun k hk => dif_neg (by omega), (s h').symm.trans e⟩
    unfold extend; split; exacts [h' _, by simp]
  · rintro ⟨h, -, e⟩
    have h' (k : Fin 256) : (v k).natAbs ≤ 1 := by simpa [extend] using h k
    exact ⟨fun k => by have := h' k; omega, (s h').trans e⟩
theorem card_challenges (τ : ℕ) : #(challenges τ) = Nat.choose 256 τ * 2 ^ τ := Challenge.card_ball τ
attribute [local irreducible] challenges
theorem restrict_eq {c : ℕ → ℤ} (h : ∀ k, 256 ≤ k → c k = 0) (v : Fin 256 → ℤ) : (fun k : Fin 256 => c k) = v ↔ c = extend v := by
  refine ⟨fun e => funext fun k => ?_, fun e => funext fun k => by simp [e, extend]⟩
  unfold extend; split
  · exact congrFun e ⟨k, _⟩
  · exact h k (by omega)
theorem run_mem (hτ : τ ≤ 256) {y : Bytes} {v} (h : run τ σ y = some v) : v ∈ challenges τ := by
  obtain ⟨a, g, e⟩ := run_facts (σ := σ) hτ y
  rw [e] at h
  split_ifs at h with l
  rw [le_antisymm a l, Nat.sub_add_cancel hτ] at g
  exact mem_challenges.2 ((restrict_eq g.2.1 v).1 (Option.some.inj h) ▸ g)
theorem accept_none (k : ℕ) (hk : k < 256) : #{s | accept k s = none} = 255 - k := by
  have : ({s | accept k s = none} : Finset (Fin 256)) = Ioi ⟨k, hk⟩ := by ext s; simp [accept, hk, Fin.lt_def]
  rw [this, Fin.card_Ioi]
theorem accept_some (k : ℕ) (c : Fin 256) : #{s | accept k s = some c} = if fits k c then 1 else 0 := by
  split_ifs with h
  · refine card_eq_one.2 ⟨c, ext fun s => ?_⟩
    simp only [accept, mem_filter, mem_univ, true_and, mem_singleton, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun a => a.2, fun a => ⟨a ▸ h, a⟩⟩
  · refine card_eq_zero.2 (filter_false_of_mem fun s _ a => h ?_)
    obtain ⟨a, e⟩ := Option.ite_none_right_eq_some.1 a
    exact Option.some.inj e ▸ a
theorem num_none (hτ : τ ≤ 256) (m : ℕ) : num m (run τ σ · = none) = misses 256 (255 - ·) m (256 - τ) τ := by
  have := tot_misses (acc := accept) (r := (255 - ·)) 256 (fun k hk => by convert accept_none k hk) m (256 - τ) τ (by omega)
  rw [Fintype.card_fin] at this
  rw [← this, ← num_eq]
  exact num_congr fun y _ => by rw [(run_facts hτ y).2.2]; simp
theorem num_some (hτ : τ ≤ 256) (m : ℕ) (v) : num m (run τ σ · = some v) = ways 256 (fun _ => 1) (255 - ·) m (256 - τ) τ *
    tot τ fun u => if Valid fits (256 - τ) u then
      if (u.foldl (step (256 - τ) σ) (fun _ => 0, 256 - τ)).1 = extend v then 1 else 0 else 0 := by
  have := tot_collect (acc := accept) (ok := fits) (w := fun _ => 1) (r := (255 - ·)) 256 (fun k hk => by convert accept_none k hk)
    (fun k _ c => by convert accept_some k c) m (256 - τ) τ (by omega)
    fun u => if (u.foldl (step (256 - τ) σ) (fun _ => 0, 256 - τ)).1 = extend v then 1 else 0
  rw [Fintype.card_fin] at this
  rw [← this, num]
  refine tot_congr fun y _ => ?_
  obtain ⟨a, g, e⟩ := run_facts (σ := σ) hτ y
  rw [e]
  by_cases l : τ ≤ (collect accept (256 - τ) y).length
  · rw [if_pos l, if_pos l, List.take_of_length_le a]
    rw [le_antisymm a l, Nat.sub_add_cancel hτ] at g
    rw [propext (Option.some_inj.trans (restrict_eq g.2.1 v))]
  · rw [if_neg l, if_neg l, if_neg nofun]
theorem sum_bits (f : List Bool → ℕ) : ∑ z : Fin 256, f (integerToBits z 8) = tot 8 f := by
  let g (z : Fin 256) (i : Fin 8) : Bool := (integerToBits z 8).getD i false
  have back : ∀ z : Fin 256, List.ofFn (g z) = integerToBits z 8 := by decide +kernel
  have bij : Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨fun a b e => Fin.ext (by
    have := congrArg (fun x => bitsToInteger (List.ofFn x)) e
    have := a.isLt; have := b.isLt
    simp only [back, bitsToInteger_integerToBits] at *
    omega), by simp⟩
  rw [tot, ← bij.sum_comp]
  simp only [back]
theorem run_congr (h : ∀ x < τ, σ x = σ' x) (hτ : τ ≤ 256) (y : Bytes) : run τ σ y = run τ σ' y := by
  obtain ⟨a, -, e⟩ := run_facts (σ := σ) hτ y
  rw [e, (run_facts hτ y).2.2, fold_congr (i₀ := 256 - τ) (σ := σ) (σ' := σ') _ (fun _ => 0, 256 - τ) le_rfl fun x hx => h x (by dsimp only at hx; omega)]
theorem ball_run {p : Params} (h : p.tau ≤ 64) (X : Xof) (b : Bound) (rho : Bytes) :
    (sampleInBall p X b rho).map Vector.get = run p.tau ((bytesToBits (X.h rho 8)).getD · false) ((X.h rho b.ball).drop 8) := by
  have e : run p.tau ((bytesToBits (X.h rho 8)).getD · false) ((X.h rho b.ball).drop 8) =
      if (ballAfter p.tau (X.H rho) b.ball).2 = 256 then some fun k : Fin 256 => (ballAfter p.tau (X.H rho) b.ball).1 k else none := by
    rw [run_congr (σ' := fun t => (X.H rho (t / 8)).val.testBit (t % 8))
      (fun x hx => by rw [bytesToBits_getD, h_getD _ (by omega)]) (by omega), h_drop]
    rfl
  rw [e]
  cases s : sampleInBall p X b rho with
  | none =>
    rw [if_neg, Option.map_none]
    intro d
    have := (sampleInBall_eq_some (X := X) (b := b) h rho (.ofFn fun k => (ballAfter p.tau (X.H rho) b.ball).1 k)).2
      ⟨d, fun k => Vector.getElem_ofFn ..⟩
    rw [s] at this; cases this
  | some a =>
    obtain ⟨d, g⟩ := (sampleInBall_eq_some h rho a).1 s
    rw [if_pos d]; exact congrArg some (funext g)
theorem ballExact : BallExact := by
  intro p hp b n rho h8 hn
  have ht : p.tau ≤ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h8
  have e (a) : ballOn p b n rho a = tot 64 (fun β => num m (run p.tau (β.getD · false) · = a)) / (256 : ℝ≥0∞) ^ (8 + m) := by
    rw [ballOn, onBytes_take (m := 8 + m) (by omega) _ (fun l => run p.tau ((bytesToBits (l.take 8)).getD · false) (l.drop 8))
      fun l hl => by rw [ball_run ht, ofList_h _ _ (by omega), ofList_h _ _ (by omega), hm, List.take_take, min_eq_left (by omega)],
      num, tot_add, ← tot_flatMap 8 (fun z : Fin 256 => integerToBits z 8) sum_bits 8]
    rw [tot_congr fun x hx => tot_congr fun y _ => by rw [List.take_left' hx, List.drop_left' hx], bytesToBits_fun]
    rfl
  refine ⟨?_, fair_of ((2 ^ (64 - p.tau) * (ways 256 (fun _ => 1) (255 - ·) m (256 - p.tau) p.tau * p.tau.factorial) : ℕ) /
    (256 : ℝ≥0∞) ^ (8 + m)) (fun v hv => ?_) fun v hv => ?_, card_challenges _⟩
  · rw [e]
    simp only [num_none (show p.tau ≤ 256 by omega), tot_const, Fintype.card_bool]
    have := rate_take (n := 8 + m) (m := m) (by omega) (misses 256 (255 - ·) m (256 - p.tau) p.tau)
    rw [Nat.add_sub_cancel] at this
    rw [show 2 ^ 64 = 256 ^ 8 by norm_num, this, missRate, hm, Nat.add_sub_cancel_left]; rfl
  · rw [e, tot_congr (g := fun β => num m (run p.tau ((β.take p.tau).getD · false) · = some v)) fun β _ => num_congr fun y _ => by
      rw [run_congr (σ' := ((β.take p.tau).getD · false)) (fun x hx => by simp [List.getD_eq_getElem?_getD, hx]) (by omega)],
      tot_take ht fun β => num m (run p.tau (β.getD · false) · = some v)]
    simp only [num_some (show p.tau ≤ 256 by omega), tot_mul, Fintype.card_bool]
    have := histories_eq (i₀ := 256 - p.tau) (t := p.tau) (c := extend v) (by omega)
      (by rw [Nat.sub_add_cancel (by omega)]; exact mem_challenges.1 hv)
    rw [histories] at this
    rw [this]
  · rw [e]
    rw [tot_congr (g := fun _ => 0) fun β _ => num_zero fun y _ x => hv (run_mem (show p.tau ≤ 256 by omega) x)]
    simp [tot_const]
end Fips204.Count
