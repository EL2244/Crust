import Refine.MoulinHelpedSealed.Witness
import Refine.MoulinHelpedSealed.Proof.Transfer
import Refine.MoulinHelped.Witness.Party
import MoulinHelped.Sealed.Witness.Drive
import MoulinHelped.Witness.Fast.ReadyDuoC
/-! # A set-up that ends with the key 0 at 2 of 3, beside one corrupt signer -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Common.Hop MoulinHelped.Witness
open MoulinHelped.Fast.Witness (duoC_ok duoC_on0 duoC_onne duoC_tb_ok sizeD)
open MoulinHelped.Sessions (mine drive drive_calls opensRun startsBatch share)
set_option exponentiation.threshold 2100

/-- Three parties at T = 2 and f = 1, one of them corrupt, with wide caps. -/
def big : Setup := ⟨3, 2 ^ 62, 1, 2 ^ 59, 1, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem big_ok : big.Ok := duoC_ok
theorem big_on0 : big.members 0 = univ := duoC_on0
theorem big_duo : Fast.Witness.Duo big := ⟨big_ok, rfl, big_on0, rfl, rfl, fun _ => rfl⟩
theorem big_tb_ok (key : KeyInfo) (h : key.committee = 0) : (Task.batch (big.members 0) key sizeD : MoulinHelped.Task big).Ok := duoC_tb_ok key h
theorem big_laid : Laid big := ⟨big_ok, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, big_on0]; decide
  · rw [show big.members ρ = ∅ from duoC_onne h]; simp⟩
/-- The bytes of a committee of three at T = 2 and f = 1. -/
def cohort : Bytes := [2, 3, 72, 1] ++ (Refine.Helped.Witness.committeeBytes 3 0).drop 4
theorem cohort_formed : Formed 2 3 1 cohort := by
  obtain ⟨-, b, c⟩ := Refine.Helped.Witness.committee_formed (n := 3) 0 (by norm_num)
  refine ⟨rfl, by rw [cohort, List.length_append, List.length_drop, b]; rfl, ?_⟩
  have e (p : ℕ) : cohort.drop (4 + 1568 * p) = (Refine.Helped.Witness.committeeBytes 3 0).drop (4 + 1568 * p) := by
    rw [cohort, ← List.drop_drop, List.drop_left' (i := 4) rfl, List.drop_drop]
  simpa only [e] using c
theorem zero (wide : System.Platform.numBits = 64) : ∃ (N : Setting big Unit) (key : KeyInfo) (kept : Shares big),
    Suits N ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.home = 0 ∧ (∀ k, N.name k = List.ofFn (0 : Dig)) ∧ key.t = 0 ∧ key.committee = 0 ∧
    (∀ o : (z : Octet big) → Octet.Ans big z, (∀ z, o (.inl z) = Chain.table z) →
      ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()) ∈ (fixed o (onBytes N).setup).support) ∧
    (∀ k ∈ kept.map (·.2.1), k = key) ∧ (∀ j ∉ big.corrupt, ∃ v, (j, key, v) ∈ kept) ∧
    let w : Log (layered N.form) := ⟨(kept.map (·.2.1), ()), big.corrupt.toList.map .corrupt⟩; let h := holding big Unit N.level (kept.map (·.2.1)) key
    (∀ strict, (model N.form).Protects w strict h) ∧ (∀ strict new, ¬ (model N.form).Agreed w strict h new) ∧ ∀ P, (∀ c, ¬ P c) → ¬ (model N.form).Enough w h P := by
  obtain ⟨key, xs, z, -, home, t0, len, no, st, m, all, -⟩ := Sessions.keys big_duo (by norm_num [big]) ⟨⟨1, by decide⟩, by decide⟩
  let N : Setting big Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 2, 0, cohort, fun _ => List.ofFn (0 : Dig)⟩
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  have held (j) (hj : j ∉ big.corrupt) : ∃ v, (j, key, v) ∈ kept := let ⟨v, u⟩ := all j hj; ⟨v, List.mem_filter.2 ⟨u, by simp [home]⟩⟩
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := held ⟨1, by decide⟩ (by decide); List.mem_map.2 ⟨_, u, rfl⟩
  have sole (k) (u : k ∈ kept.map (·.2.1)) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have e : N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive xs := Functor.map_map (f := Prog _ _) ..
  have lift {c : Move big → Bool} {n} (h : Law.Calls c (drive xs) n) : Law.Calls c N.form.driver n := e ▸ Law.calls_map.2 h
  have calls (c : Move big → Bool) : Law.Calls c N.form.driver 1024 := lift (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  refine ⟨N, key, kept, ⟨big_laid, by rw [show N.home = 0 from rfl, big_on0, card_univ, Fintype.card_fin]; exact cohort_formed, fun _ => List.length_ofFn, wide⟩,
    ⟨big_ok, ⟨lift (no ▸ drive_calls startsBatch xs), calls _, calls _,
      lift (Law.calls_mono (n := xs.countP opensRun) (by convert drive_calls opensRun xs using 2; rename_i x; cases x <;> rfl) st),
      by norm_num [big], by norm_num [big], by norm_num [big]⟩, ⟨by norm_num [big], by norm_num [big], by norm_num [big], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, big]⟩,
    rfl, fun _ => rfl, t0, home, fun o ho => ?_, sole, held, ?_⟩
  · rw [fixed_setup, show (fun z => o (.inl z)) = Chain.table from funext ho, setupOn, fixed_bind, e, Sessions.serve_mapped, fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  intro w h
  have T2 : h.com.T = 2 := rfl
  have bad (c) (u : ¬ (model N.form).Honest w h c) : c ∈ big.corrupt := by
    by_contra n
    exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [w, Threshold.Log.Corrupt] using v)⟩
  have idle {i run x} (u : w.Started i run x) : False := by obtain ⟨_, _, m⟩ := u; simp [w] at m
  have few (P) (no : ∀ c, ¬ P c) (a : (model N.form).Enough w h P) : False :=
    absurd (T2.symm.trans_le (le_trans a (card_le_card (t := big.corrupt) fun c m => (mem_filter.1 m).2.elim (fun u => (no c u).elim) (bad c)))) (by decide)
  have stays (strict new) (a : (model N.form).Agreed w strict h new) : False := by
    obtain ⟨aux, a⟩ := a
    cases strict
    · obtain ⟨c, -, i, -, run, u⟩ := a; exact idle u
    · exact few _ (fun c ⟨i, _, run, u⟩ => idle u) a
  refine ⟨fun strict => ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h' v => ?_⟩, stays, few⟩
  · rw [sole k u]; exact ⟨rfl, by rw [home]; exact Nat.le_add_right ..⟩
  · obtain rfl : h' = h := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays _ _ a).elim
    exact ⟨(card_le_card (t := big.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T2]; decide),
      (card_le_card (t := big.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T2]; decide)⟩
end Refine.MoulinHelpedSealed
