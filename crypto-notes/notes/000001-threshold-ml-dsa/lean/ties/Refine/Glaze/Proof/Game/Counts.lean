import Refine.Glaze.Proof.Game.Laws.Finish
import Refine.Glaze.Statement.GameStreams
/-! # The counts of tries -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory
open scoped ENNReal
open Common (q)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {α : Type}

/-- The try after n tries that were not kept. -/
def late (S : Sampler α) (keep : α → Prop) : ℕ → Sampler α
  | 0 => S
  | n + 1 => fun f i => (S f i).bind fun y => (if keep y.1 then fun _ _ => none else late S keep n : Sampler α) f y.2
theorem skip_local {T : Sampler α} (h : Local T) (c : Prop) : Local (if c then fun _ _ => none else T : Sampler α) := by
  split
  · exact fun _ _ _ _ e => nomatch e
  · exact h
theorem late_local {S : Sampler α} (h : Local S) (keep) : ∀ n, Local (late S keep n)
  | 0 => h
  | n + 1 => h.bind fun _ => skip_local (late_local h keep n) _
theorem late_iff (S : Sampler α) (keep) (f : Flow) (z) : ∀ n i, late S keep n f i = some z ↔
    (∀ m < n, ∃ y ∈ tried (S f) m i >>= S f, ¬ keep y.1) ∧ tried (S f) n i >>= S f = some z
  | 0, i => by simp [late, tried]
  | n + 1, i => by
    rw [Nat.forall_lt_succ_left]
    simp only [tried_shift, late]
    cases e : S f i with
    | none => simp
    | some y =>
      have h0 : tried (S f) 0 i >>= S f = some y := e
      simp only [Option.bind_some, h0, Option.mem_def, Option.some.injEq, exists_eq_left']
      by_cases c : keep y.1
      · simp [c]
      · rw [if_neg c, late_iff S keep f z n y.2]
        simp only [c, not_false_eq_true, true_and, Option.mem_def]
theorem Law.counted [Countable α] {S : Sampler α} {p} (h : Law S p) (keep : α → Prop) : Counted S keep := by
  refine ⟨p, h.hasLaw id (PMF.map_id p).symm, fun i n v _ => ?_⟩
  rw [show {f | _} = gives (late S keep n) i v from Set.ext fun f => by
    simp only [gives, Set.mem_ofPred_eq, late_iff, exists_and_left]]
  have N : 1 - p.toOuterMeasure {y | keep y} = p.toOuterMeasure {y | keep y}ᶜ :=
    (ENNReal.eq_sub_of_add_eq (Common.event_ne_top _ _) ((add_comm _ _).trans (Common.event_compl p _))).symm
  rw [N]
  induction n generalizing i with
  | zero => rw [pow_zero, one_mul]; exact h.mass i v
  | succ n ih =>
    rw [late, gives_bind h.near fun _ => skip_local (late_local h.near keep n) _, ENNReal.tsum_prod', pow_succ', mul_assoc,
      PMF.toOuterMeasure_apply p, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    by_cases c : keep a
    · simp [c, gives]
    · simp only [if_neg c, ih, ENNReal.tsum_mul_right, ← gives_mass h.near, h.mass]
      rw [Set.indicator_of_mem (by simpa using c), PMF.toOuterMeasure_apply p]
theorem tries [Countable α] (w : ℕ) (k : Common.Bytes → Option α) : Tries w (firstKept w k) :=
  ⟨k, rfl, ((Law.bytes w).map k).counted _⟩

theorem counts : Counts := by
  refine ⟨tries _ _, fun _ => tries _ _, fun _ _ _ => tries _ _, fun _ => tries _ _, fun ρ t x A k g hρ h _ => ?_⟩
  let c (n : V) : V := fun i => ((Nonce.centres 5 6 t g (lift n))[i.val / 256]!)[i.val % 256]!
  have ce (n : V) : Nonce.centres 5 6 t g (lift n) = lift (c n) :=
    lift_get (by rw [Nonce.centres, List.length_map, List.length_range]) fun i => rfl
  have all (n : V) := (law_all (law_round fun _ _ => default) (c n)).map fun z => (⟨z, (Nonce.image A z).map (· / 8184)⟩ : Glaze.Nonce)
  refine Law.counted (((law_drawn h (draw_ends hρ h)).bind (fun n => (all n).near) fun n _ => all n).congr (fun f i => ?_) rfl) _
  rw [Nonce.attempt, draw_eq h.2.2.2.2]
  cases drawn t f i with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ce]
    cases Nonce.roundAll f (lift (c y.1)) y.2 <;> rfl

end Refine.Glaze.Play
