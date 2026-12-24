import RobustTables.Proof.Rate.PlanSigns
import RobustTables.Proof.Sound.Paths

/-! # A pass on a clean attempt with narrow noise verifies, but for the count of hints -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Rate (Brief Close Verifies fixed_verify q_mul)
namespace Verify
variable {p : Profile} {X : Firm p} {H : Bytes → Out} {key : Key} {V : Vault p}

theorem close {x Y : Pair} {c : Chal} (a : NearLow key x c) (b : Tight x Y) : Close key.pub.2 c Y := fun i => by
  obtain ⟨M, hM⟩ := b i
  refine ⟨scale c (Common.low key.pub.2) i - (Y.2 i - q * M), ?_, by rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, q_mul, sub_zero]⟩
  have := abs_sub _ _ |>.trans_lt (add_lt_add (a i) hM)
  rw [sub_sub_sub_cancel_right, ← Int.cast_sub, ← Int.cast_abs] at this
  exact_mod_cast this.trans_eq (by norm_num : (170000 + 55600 : ℝ) = (225600 : ℤ))
/-- The test on a release that missed reads the signature of the true values. -/
theorem mem_missed {l : Listing p} {e : Name → Vec 5 Fq} {i k x z j t} (h : Picked H key V l i x z j)
    (ht : t ∈ (fixed (V := fun _ => Out) H (Ending.Verified key V l e (.missed i k))).support) :
    t = Verifies H key.pub.pk l.msg (sigAt H key V l x z j (e x.attempt, 0)) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [Ending.Verified, h₁, h₂] at ht
  obtain ⟨mu, hm, ht⟩ := mem_fixed_bind.1 ht
  obtain ⟨v, hv, ht⟩ := mem_fixed_bind.1 ht
  have em : mu = take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) := by
    simpa only [digest, mem_fixed_bind, mem_fixed_call, mem_fixed_pure, exists_eq_left] using hm
  have ev : v = fun j => (hashAt H key l x z j, chalAt H key l x z j) := funext fun j => by
    have := mem_fixed_each.1 hv j
    simp only [challengeOf, mem_fixed_bind, mem_fixed_call, mem_fixed_pure, exists_eq_left] at this
    rw [this, em]
    simp only [chalAt, hashAt, MoulinCores.commitment]
  subst ev
  rw [fixed_verify, PMF.mem_support_pure_iff] at ht
  simp only [h₃, Option.getD_some] at ht
  exact ht
/-- Lists that count are accepted, or have taken an attempt that meets `bad`. -/
theorem count_le {β : Type} {near : β → Prop} {took : β → List Name} {bad : Name → Prop} {L : List β} {ts : List Prop} {R : β → Prop → Prop}
    (h : List.Forall₂ R L ts) (one : ∀ y ∈ L, ∀ t, R y t → near y → t ∨ ∃ a ∈ took y, bad a) :
    (L.countP fun y => decide (near y)) ≤ (ts.countP fun t => decide t) + (L.flatMap took).countP fun a => decide (bad a) := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons y t L ts r _ ih =>
    have := ih fun z hz => one z (List.mem_cons_of_mem _ hz)
    rw [List.countP_cons, List.countP_cons, List.flatMap_cons, List.countP_append]
    by_cases n : near y
    · rcases one y List.mem_cons_self t r n with a | ⟨a, ha, b⟩
      · simp only [n, a, decide_true, if_true]; omega
      · have : 0 < (took y).countP fun a => decide (bad a) := List.countP_pos_iff.2 ⟨a, ha, decide_eq_true b⟩
        simp only [n, decide_true, if_true]; omega
    · simp only [n, decide_false, Bool.false_eq_true, if_false]; omega
theorem countP_or {β : Type} {f g h : β → Bool} (e : ∀ y, f y → g y ∨ h y) (l : List β) : l.countP f ≤ l.countP g + l.countP h := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    have := e y
    simp only [List.countP_cons]
    split_ifs <;> first | omega | tauto
/-- The signature reads the first sum alone. -/
theorem sigAt_first (l : Listing p) (x z j) (a : Vec 5 Fq) (b c : Vec 6 Fq) : sigAt H key V l x z j (a, b) = sigAt H key V l x z j (a, c) := by simp only [sigAt]
end Verify
open Verify

theorem verifying : Verifying := by
  intro p X C σ Q β n₁ next H key B N s m use pr tidy so k hk
  obtain ⟨ts, hts, rfl⟩ := mem_fixed_map.1 hk
  let bad (a : Name) : Prop := ¬ Clean C N a (m a) ∨ ¬ Shapely X key.1.2 (X.stocked key.1.2 a (m a)) (s.2.2.nonces a)
  refine (count_le (took := taken) (bad := bad) (mem_fixed_mapM.1 hts) fun y hy t ht nr => ?_).trans ?_
  · obtain ⟨i, en, x, z, j, pk, near⟩ := nr
    rcases en with ⟨k, σ, e⟩ | ⟨k, e⟩
    · rw [e] at ht
      exact .inl (by rw [mem_fixed_pure.1 ht]; trivial)
    rw [e] at ht
    by_cases b : bad x.attempt
    · refine .inr ⟨_, List.mem_map.2 ⟨x, List.mem_iff_getElem?.2 ⟨i, ?_⟩, rfl⟩, b⟩
      have lt := (List.getElem?_eq_some_iff.1 pk.1).1
      rw [List.getElem?_take, e, if_pos (by simp only [Ending.spent]; omega)]
      exact pk.1
    obtain ⟨c, Y, d, e₁, len, sum, com, brief, tight⟩ : Clean C N x.attempt (m x.attempt) ∧
        Shapely X key.1.2 (X.stocked key.1.2 x.attempt (m x.attempt)) (s.2.2.nonces x.attempt) := by simpa only [bad, not_or, not_not] using b
    have st := so.clean _ (so.listed y hy x (List.mem_of_getElem? pk.1)) c
    rw [← st] at e₁ com
    dsimp only at e₁ com
    have := MoulinTables.Rate.verifies (H := H) (V := s.2.2) (l := y.1) (x := x) (y := z) (j := j) use.2.1 use.2.2 (len ▸ pr) sum (e₁ ▸ com) brief (close near tight)
    refine .inl ((mem_missed pk ht).symm ▸ ?_)
    rwa [e₁, sigAt_first]
  · have a := tidy.split.countP_eq fun a => @decide (bad a) (propDecidable _)
    rw [List.countP_append, List.countP_map] at a
    rw [add_assoc, foul, rough]
    refine Nat.add_le_add_left ((Nat.le_add_right ..).trans (a.ge.trans (countP_or (fun y e => ?_) _))) _
    simpa only [comp_apply, decide_eq_true_eq] using e

end RobustTables.Rate
