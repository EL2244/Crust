import MoulinUnaided.Proof.Active.InUseTop
import MoulinUnaided.Witness.Crossed
import MoulinUnaided.Witness.ActivePlay
/-! # The game under many keys can be played, and its premises can be met -/
noncomputable section
namespace MoulinUnaided.InUse.Witness
open Classical Common Common.Channels Function
open Crossed.Witness (fourSlots plan crossed pr_sure)

/-- A KEM whose ciphertext is its secret. -/
def bare (K₀ : Type) [Fintype K₀] [Inhabited K₀] : Capsule K₀ :=
  ⟨Unit, Unit, K₀, .pure ((), ()), fun _ => (unif K₀).map fun k => (k, k), fun _ c => c⟩
/-- **Control.** If ciphertexts show their secrets, a solver that reads one slot of any layout wins but for a guess. -/
def Shows : Prop := ∀ (K₀ : Type) [Fintype K₀] [Inhabited K₀] (σ : Slots) (a : Fin σ.n),
  ccaMany (κ := bare K₀) (σ := σ) .closed (fun _ => .ask (.inr (.inl a)) fun r => .ret (r.2 = r.1)) = 1 - 1 / Fintype.card K₀
/-- **Control.** The challenger decapsulates a ciphertext until it has shown it, and refuses it afterwards at its host alone. -/
def Refuses : Prop := ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) dk ct (sec : Fin σ.n → K₀) (a : Fin σ.n) j,
  let ask (j) (S) := challenger (RO := fun _ : Empty => Unit) dk ct sec (.inr (.inr (j, ct a))) S
  ask (σ.host a) ∅ = pure (some (κ.decaps (dk (σ.host a)) (ct a)), ∅) ∧ ask (σ.host a) {a} = pure (none, {a}) ∧
    (j ≠ σ.host a → ask j {a} = pure (some (κ.decaps (dk j) (ct a)), {a}))
/-- A KEM with one ciphertext and one secret, and a program that hands this ciphertext to a host before any slot is shown. -/
def fixed {K : Type} (k : K) : Capsule K := ⟨Unit, Unit, Unit, .pure ((), ()), fun _ => .pure ((), k), fun _ _ => k⟩
def copier {K Y : Type} (k : K) : Crossed.Witness.Game (fixed k) K Y := .ask (.inl (.inr (.inl (.half (0 : Fin 2) () ())))) fun r => .ret (r = k)
/-- **Control.** The term for copies is needed. This KEM never fails, the solver under many keys gains nothing, and the sum of the terms is near 1. -/
def Copies : Prop := ∀ (K X Y : Type) [AddCommGroup K] [Fintype K] [Inhabited K] [Inhabited Y] (k : K) (F : K → X ⊕ Unit → Y × K) hashed,
  let N := Crossed.network id F hashed (copier k); (fixed k).failure = 0 ∧ Uses (copier k : Crossed.Witness.Game _ K Y) 1 ∧
    ccaMany .closed (toCcaMany (fun y _ => y) N) = 0 ∧ ∑ a, (fixed k).kem.cca .closed (toCca (fun y _ => y) N a) = 1 - 1 / Fintype.card K
/-- **The premises can be met.** The echoes of the witnesses on crossed keys make three calls of each kind on two slots for each host, and a
layout at the caps of the figure exists. The forger of the witness on the whole game makes two calls of each kind. -/
def Meets : Prop := Laid fourSlots 2 ∧ (∀ (K₀ K Y : Type) (κ : Capsule K₀) f x,
    Uses (Crossed.Witness.honest x : Crossed.Witness.Game κ K Y) 3 ∧ Uses (crossed f x : Crossed.Witness.Game κ K Y) 3) ∧
  (∃ σ : Slots, σ.U = 2 ^ 29 ∧ ∀ j, Finset.card {a | σ.host a = j} = 2 ^ 62 + 2 ^ 55) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n) x,
    let A := Active.Played.handing (κ := κ) (X := X) a b (OneKey.Played.forger T num msg) x
    A.Calls (Sum.elim (fun _ => false) InUse.shows) 2 ∧ A.Calls (Sum.elim (fun _ => false) opens) 2

theorem shows : Shows := fun K₀ _ _ σ a => by
  refine (atOne _ K₀ _ (bare K₀) σ .closed a fun w => .ret (w.2.2 = w.2.1)).trans ?_
  simp only [Kem.cca, Capsule.kem, Env.Pr, law_sample, bare, mean_pure, mean_map, if_true, if_false, Bool.false_eq_true, Prog.via]
  have e (P : Prop) : (Env.closed.law (.ret P : Prog Empty (fun _ => Unit) Prop)) True = ind P := by
    rw [← Env.ofReal_pr, pr_sure P (by exact rfl)]; by_cases h : P <;> simp [h, ind]
  simp only [e, mean_ind_eq, unif_apply, mean_const]
  simp [ind]
theorem refuses : Refuses := fun K₀ κ σ dk ct sec a j => by
  refine ⟨?_, ?_, fun ne => ?_⟩ <;> simp only [challenger]
  · rw [if_neg (by simp)]
  · rw [if_pos ⟨a, rfl, rfl, rfl⟩]
  · rw [if_neg (by simp [ne.symm])]
theorem copies : Copies := fun K X Y _ _ _ _ k F hashed => by
  have e (P : Prop) : (Env.closed.law (.ret P : Prog Empty (fun _ => Unit) Prop)) True = ind P := by
    rw [← Env.ofReal_pr, pr_sure P (by exact rfl)]; by_cases h : P <;> simp [h, ind]
  have right : (fixed k).failure = 0 := by
    rw [Capsule.failure, ← mean_ind_true]; simp [fixed, ind]
  refine ⟨right, ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, sub_eq_zero.2 ?_, ?_⟩
  · have none (j c) : shownAt (κ := fixed k) (σ := fourSlots) (fun _ => none) j c = none := dif_neg (by simp)
    refine ((pr_sure True fun _ _ => ?_).trans (pr_sure True fun _ _ => ?_).symm)
    all_goals
      simp only [toCcaMany, Crossed.network, Crossed.gated, copier, Prog.serve, Crossed.gate, Prog.bind, Prog.map_eq, Prog.via, showing, none,
        Option.or, Option.elim, challenger, Prog.pure_eq, Set.mem_empty_iff_false, false_and, exists_false, if_false, Option.getD]
      exact eq_true ⟨by simp [fixed], id⟩
  · obtain ⟨s, hs⟩ : ∃ s, Channels.slotOf (κ := fixed k) (σ := fourSlots) (fun _ => ()) (0 : Fin 2) () none = some s :=
      ⟨_, (if_neg (by simp)).trans (dif_pos ⟨(0 : Fin 4), rfl, rfl⟩)⟩
    have run (keys ct sec) : sparedGame (κ := fixed k) (fun y _ => y) (Crossed.network id F hashed (copier (Y := Y) k)) keys ct sec =
        .ret (sec s = k ∧ ¬ False) := by
      simp only [sparedGame, Crossed.network, Crossed.gated, copier, Prog.serve, Crossed.gate, Prog.bind, Prog.map_eq, Prog.via, exchange, spared]
      erw [hs]; rfl
    have all (w) (m : w ∈ (drawAll (κ := fixed k) (σ := fourSlots)).support) : (w.2 s).2 = k := by
      have := (mean_ind_eq_zero ..).1 ((Channels.fails (κ := fixed k) (σ := fourSlots) s).trans (by rw [right, ENNReal.ofReal_zero])) w m
      exact (not_not.1 this).symm
    rw [Finset.sum_congr rfl fun m _ => cca_eq _ _ _ m, Fin.sum_univ_eq_sum_range (fun m => (stage _ _ _ m).toReal - (stage _ _ _ (m + 1)).toReal),
      Finset.sum_range_sub', stage, stage]
    simp only [run, e, Nat.not_lt_zero, Fin.is_lt, if_true, if_false, not_false_eq_true, and_true]
    rw [mean_congr _ fun w m => (mean_const ..).trans (ind_pos (all w m)), mean_const, mean_const, mean_unif_update s]
    simp only [update_self, mean_const, mean_ind_eq, unif_apply]
    simp
theorem meets : Meets := by
  refine ⟨by unfold Laid; decide, fun K₀ K Y κ f x => ?_, ?_, fun T num msg K₀ X κ σ a b x => ?_⟩
  rotate_right
  · have rest {o : Crossed.Asks (Active.plan T) κ σ X → Bool} (m) : ((OneKey.Played.forger T num msg).via fun y => (.ask (.inl y) .ret : Prog _
        (Two Threshold.Move.Reply (Crossed.Asks.Ans (Active.plan T) κ σ X (Octets 32))) _)).Calls (Sum.elim (fun _ => false) o) m :=
      (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)).mono (Nat.zero_le m)
    exact ⟨⟨one_le_two, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => rest _⟩⟩⟩⟩,
      Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => rest _⟩⟩⟩⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Crossed.Witness.honest, crossed, Crossed.Witness.handed, Crossed.Witness.shown, Crossed.Witness.agree, Prog.Calls, InUse.shows, opens]
  · generalize hc : 2 ^ 62 + 2 ^ 55 = c
    let e : Fin (2 ^ 29) × Fin c ≃ Fin (2 ^ 29 * c) := finProdFinEquiv
    refine ⟨⟨2 ^ 29, 2 ^ 29 * c, fun a => (e.symm a).1, fun a => e ((e.symm a).1.rev, (e.symm a).2), fun a => by simp, fun a h => ?_⟩, rfl, fun j => ?_⟩
    · have := congrArg (fun a => (e.symm a).1.val) h
      simp only [Equiv.symm_apply_apply, Fin.val_rev] at this
      omega
    · refine (Finset.card_eq_of_equiv_fintype (β := Fin c) ⟨fun a => (e.symm a.1).2, fun i => ⟨e (j, i), by simp⟩, fun a => ?_, fun i => by simp⟩).trans
        (Fintype.card_fin c)
      have : (e.symm a.1).1 = j := (Finset.mem_filter.1 a.2).2
      exact Subtype.ext (e.apply_eq_iff_eq_symm_apply.2 (Prod.ext this.symm rfl))
end MoulinUnaided.InUse.Witness
