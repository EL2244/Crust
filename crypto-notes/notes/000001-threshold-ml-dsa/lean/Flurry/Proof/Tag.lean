import Flurry.Proof.TagHook
import Common.MLDSA
import Common.Prog
import Common.Tools.Mean
import Common.Basic
import Common.Oracle
import Common.Dist
/-! # The step Tags: a forged tag passes with probability 2^-256 a test -/
noncomputable section
open Common
namespace Flurry.Tag
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {A : Mat} {rho : Rho} {b : Prop}

theorem Calm.stays {α σ : Type} {I : σ → List (Pt G) → Prop} {p : Act σ (Plain G) α} (h : Calm I p) (n : ℕ) :
    Stays n I p p := ASim.conseq (n := 0) (fun s l i => h s l i) (Nat.zero_le n) (fun _ _ h => h) fun _ _ _ h => h
theorem Calm.mem {α : Type} {f : Mem G → Act (Mem G × Mid G) (Plain G) α} (h : ∀ m, Calm (Within m.given) (f m)) :
    Calm Inv (mem >>= f) := Stays.mem (n := 0) h
theorem Calm.last {α : Type} {giv : Given G} {m : Mem G} (a : α) (h : giv ⊆ m.given) :
    Calm (Within giv) (Flurry.put m >>= fun _ => Pure.pure a) := (Calm.put h).bind fun _ => .pure a
/-- The requests at which no tag is tested. -/
theorem calm_step (x : Call G) (h : ¬ (x matches .enter .. | .take .. | .check ..)) : Calm Inv (step (based A b) rho A x) := by
  cases x <;> unfold step
  case g x =>
    exact fun s l i => (Sim.call (z := Sum.inr (Own.g x)) (P := fun _ l => Inv s l)
      fun _ => Holds.cons i trivial).map (fun v => (some v, s)) fun _ _ h => h
  case h y =>
    exact fun s l i => (Sim.call (z := Sum.inl y) (P := fun _ l => Inv s l)
      fun _ => Holds.cons i trivial).map (fun v => (some v, s)) fun _ _ h => h
  case name => exact .mem fun _ => .put (by exact fun _ h => h)
  case peek => exact fun _ _ i => .ret i
  case offer =>
    refine .mem fun m => .bind (.test _) fun _ => .bind (calm_offer _ _ _).sec fun _ => .last _ ?_
    exact fun _ h => h
  case «open» =>
    refine .mem fun m => .bind (.need _) fun _ => .bind (.test _) fun _ => .bind (calm_H _).sec fun _ => ?_
    refine .bind (calm_open _ _ _).sec fun _ => .last _ ?_
    exact fun _ h => h
  case finish =>
    refine .mem fun m => .bind (.need _) fun k => ?_
    cases k.done with
    | some d => exact .pure _
    | none =>
      refine .bind (calm_pads _ _ _ _).sec fun _ => .bind (calm_turns _).sec fun _ => ?_
      refine .bind (calm_keep _ _ _ _ _ _).sec fun _ => .last _ ?_
      exact fun _ h => h
  case agree κ j =>
    refine ASim.mem (n := 0 + 0 + 0 + 0) fun m => ?_
    refine ASim.bind ((Calm.need _).stays 0) (fun k => ASim.bind ((Calm.test _).stays 0) (fun _ => ?_)
      fun _ _ h => Within.inv h) fun _ _ h => Within.inv h
    refine ASim.bind (Mid := fun a x l => a ≠ none ∧ Holds ((k.kid, k.i, j, .agree k.sum) :: m.given) x.2 l)
      (fun x l h => (sim_give m k j (.agree k.sum) x.2 l h.2).map _ fun _ _ h => h) (fun _ x l h => ?_)
      fun _ _ h => (h.1 rfl).elim
    rw [act_run_bind]
    exact .ret h.2
  case vouch =>
    exact .mem fun m => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.test _) fun _ => .put (by exact fun _ h => h)
  case commit =>
    refine .mem fun m => .bind (.need _) fun _ => .bind (calm_commit _ _).sec fun _ => .last _ ?_
    exact fun _ h => h
  case reveal =>
    refine .mem fun m => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.test _) fun _ => ?_
    refine .bind (calm_mu _ _).sec fun _ => .bind (calm_reveal _ _ _ _ _).sec fun _ => .last _ ?_
    exact fun _ h => h
  case answer =>
    refine .mem fun m => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.need _) fun _ => ?_
    refine .bind (.put (by exact fun _ h => h)) fun _ => .bind (calm_pads _ _ _ _).sec fun _ => .bind (calm_spins _).sec fun _ => ?_
    refine .bind (calm_fips _).sec fun _ => .bind (calm_fips _).sec fun _ => .bind (calm_H _).sec fun _ => ?_
    refine .bind (calm_answer _ _ _ _ _ _ _ _).sec fun _ => .last _ ?_
    exact fun _ h => h
  case give κ j nu γ =>
    refine ASim.mem (n := 0 + 0 + 0 + 0) fun m => ?_
    refine ASim.bind ((Calm.need _).stays 0) (fun k => ASim.bind ((Calm.test _).stays 0) (fun _ => ?_)
      fun _ _ h => Within.inv h) fun _ _ h => Within.inv h
    refine ASim.bind (Mid := fun a x l => a ≠ none ∧ Holds ((k.kid, k.i, j, .gift nu γ) :: m.given) x.2 l)
      (fun x l h => (sim_give m k j (.gift nu γ) x.2 l h.2).map _ fun _ _ h => h) (fun _ x l h => ?_)
      fun _ _ h => (h.1 rfl).elim
    rw [act_run_bind]
    exact .ret h.2
  all_goals exact (h rfl).elim
theorem sim_enter_step (grp i r ds sum v) :
    Stays 1 Inv (step (based (G := G) A False) rho A (.enter grp i r ds sum v)) (step (based A True) rho A (.enter grp i r ds sum v)) := by
  unfold step
  refine Stays.mem (n := 0 + 1 + 0 + 0) fun m => ?_
  refine ASim.bind (Mid := fun a x l => (a ≠ none → i ∉ G.C) ∧ Within m.given x l) (fun x l h => .ret ⟨fun e c => ?_, h⟩)
    (fun _ x l h => ?_) fun _ _ h => h.2
  · exact e (if_neg fun t => t.1 c)
  · refine Stays.bind (calm_turns (b := True) _).sec (fun _ => ?_) x l h.2
    refine Stays.bind (ASim.sec (sim_enter m _ _ _ _ _ _ (h.1 (by simp)))) fun _ => Calm.last _ ?_
    exact fun _ h => h
theorem sim_take_step (κ J γ tag) :
    Stays G.N Inv (step (based (G := G) A False) rho A (.take κ J γ tag)) (step (based A True) rho A (.take κ J γ tag)) := by
  unfold step
  refine Stays.mem fun m => ASim.conseq (n := 0 + G.N * 1 + 0 + 0) ?_ (by simp) (fun _ _ h => h) fun _ _ _ h => h
  refine Stays.bind (Calm.need _) fun k => Stays.bind (Calm.need _) fun nu => ?_
  refine Stays.bind (ASim.sec (Stays.each fun j => ?_)) fun _ => Calm.last _ (by exact fun _ h => h)
  split_ifs
  exacts [sim_take m k j _ _, (Calm.pure _).stays _]
theorem sim_check_step (κ tag) :
    Stays G.N Inv (step (based (G := G) A False) rho A (.check κ tag)) (step (based A True) rho A (.check κ tag)) := by
  unfold step
  refine Stays.mem fun m => ASim.conseq (n := 0 + G.N * 1 + 0 + 0 + 0) ?_ (by simp) (fun _ _ h => h) fun _ _ _ h => h
  refine Stays.bind (Calm.need _) fun k => Stays.bind (Calm.need _) fun _ => Stays.bind (Calm.test _) fun _ => ?_
  refine Stays.bind (ASim.sec (Stays.each fun j => ?_)) fun _ =>
    Calm.bind (Calm.test _) fun _ => Calm.put (by exact fun _ h => h)
  split_ifs
  exacts [sim_take m k j _ _, (Calm.pure _).stays _]
theorem sim_step (x : Call G) :
    Stays (G.N * (!x.isHash).toNat) Inv (step (based A False) rho A x) (step (based A True) rho A x) := by
  by_cases h : x matches .enter .. | .take .. | .check ..
  · cases x
    case enter grp i r ds sum v =>
      exact ASim.conseq (sim_enter_step grp i r ds sum v) (Nat.succ_le_of_lt (by simpa [Call.isHash] using i.pos))
        (fun _ _ h => h) fun _ _ _ h => h
    case take κ J γ tag => simpa [Call.isHash] using sim_take_step κ J γ tag
    case check κ tag => simpa [Call.isHash] using sim_check_step κ tag
    all_goals cases h
  · have e : step (based A False) rho A x = step (based A True) rho A x := by
      cases x
      case enter => exact (h rfl).elim
      case take => exact (h rfl).elim
      case check => exact (h rfl).elim
      all_goals rfl
    rw [e]; exact (calm_step x h).stays _
theorem sim_game (W : Forgery G → Prop → Read → Mem G → Mid G → Prop) (𝒜 : Attacker G) (qS : ℕ)
    (h : ∀ rho A, (𝒜 rho A).Calls (!·.isHash) qS) : S (fun _ _ => True) (G.N * qS) []
      (game (based · False) (pure (.empty 0)) W 𝒜) (game (based · True) (pure (.empty 0)) W 𝒜) := by
  unfold game play
  refine .draw _ _ _ fun A => ?_
  have start (s : Mid G) (rho : Rho) := Sim.serve (ν := plainLaw) (ε := 1 / 2 ^ 256) Inv (!·.isHash) G.N
    (fun x s l i => sim_step (A := A) (rho := rho) x s l i) (𝒜 rho A) qS (.empty, s) [] (h rho A) fun _ h => by cases h
  refine .draw _ _ _ fun s => .draw _ _ _ fun rho => ?_
  exact ((start s rho).bind (m := 0) fun r l _ => Sim.refl _ l).upTo (by simp)
end Flurry.Tag
namespace Flurry
theorem tags : Tags := fun G E 𝒜 qS qD v h => by
  have := (Tag.sim_game (fun f ok _ m K => K.Good ∧ E f ok m) 𝒜 qS fun rho A => (h rho A).1).le ind ind_le_one
    (fun _ => none) fun _ _ => rfl
  rw [mean_ind_true, mean_ind_true] at this
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨chance_ne_top _, by finiteness⟩) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (chance_ne_top _) (by finiteness)]
  simp [mid, chance, div_eq_mul_inv]
end Flurry
