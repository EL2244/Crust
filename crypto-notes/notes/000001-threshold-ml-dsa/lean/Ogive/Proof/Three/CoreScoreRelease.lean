import Ogive.Proof.Three.CoreScoreCalled
/-! # Release in the last game and in the vault -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}
variable {g : Table Γ} {A : Mat} {x : Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T : Lazy Γ} {σ : CoreState Γ} {P : Pool Γ}

theorem lsem_nonces {S : Seats Γ} {pid toss j} (h : ∀ c, Hidden S c → (T (.coins A (pid, S.group c, toss, j))).isSome) :
    lsem g A (each 3 fun c => if Hidden S c then nonceOf (direct 3) A S pid toss j c else pure 0) w T = .pure ((nonces A T S pid toss j, w), T) := by
  refine lsem_each_pure g A w T fun c => ?_
  by_cases k : Hidden S c
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h c k)
    rw [if_pos k, nonceOf, if_pos ⟨rfl, k⟩, lsem_map, lsem_cell, lz_old g T (z := .coins A _) trivial hy, PMF.pure_map, PMF.pure_map, nonces, if_pos k, hy]; rfl
  · rw [if_neg k, nonces, if_neg k]; rfl
theorem quiet_blind {pid lb} : Only Quiet (do H (.blind (← F (.common (univ.image P.S) pid)) lb) : Three.Code Γ Resp) :=
  only_bind (only_F trivial) fun _ => only_H (x := .blind _ _) trivial
theorem le_trueHalves (pid r z c lb s) : Le (lsem g A (trueHalves A P pid r run z c lb s) w T) (rsem g A x (trueHalves A P pid r (Front.run w) z c lb s) σ)
    fun y y' => y = ((y'.1, w), T) ∧ y'.2 = σ := by
  let v (c' : Fin 3) : Vec 5 (ZMod p') := if Hidden P.S c' then (if c' = last P.S then response s c (spare r P.S) else 0)
    else eval (view g w) ((fun y => response (y.getD 0).1 c (triple (update r Γ.u 0) P.S c')) <$> nonce A z.pid P.S z.toss z.j c')
  have q {c'} (k : ¬ Hidden P.S c') : Only Quiet ((fun y => response (y.getD 0).1 c (triple (update r Γ.u 0) P.S c')) <$> nonce A z.pid P.S z.toss z.j c') :=
    only_map _ (only_nonce ⟨trivial, fun _ => not_not.1 k⟩)
  rw [trueHalves, trueHalves, lsem_bind, rsem_bind, lsem_each_pure g A w T (a := v) fun c' => ?_, rsem_each_pure g A x σ (a := v) fun c' => ?_, PMF.pure_bind, PMF.pure_bind]
  · by_cases u : Γ.u ∈ univ.image P.S
    · simp only [if_pos u, lsem_bind, rsem_bind, lsem_run g _ _ _ quiet_blind, rsem_run g _ _ _ _ quiet_blind.noDraw, PMF.pure_bind, lsem_pure, rsem_pure]
      exact Le.pure ⟨rfl, rfl⟩
    · simp only [if_neg u, lsem_bind, rsem_bind, lsem_sample, rsem_sample, PMF.bind_map]
      exact Le.both _ fun R _ => Le.pure ⟨rfl, rfl⟩
  · by_cases k : Hidden P.S c'
    · simp only [v, if_pos k]; rfl
    · simp only [v, if_neg k]; exact rsem_run g A w x σ (q k).noDraw
  · by_cases k : Hidden P.S c'
    · simp only [v, if_pos k]; rfl
    · simp only [v, if_neg k]; exact lsem_run g A w T (q k)
theorem quiet_lastKeys {d lb keys} : Only Quiet (lastKeys β P d lb keys) := only_lastKeys fun _ => trivial
theorem quiet_seals {pid d lb} : Only Quiet (seals β P pid d lb) := only_seals (fun _ => trivial) fun _ _ _ => ⟨trivial, fun _ => trivial⟩
theorem quiet_label {c : Closed Γ} {cl n} : Only Quiet (do H (.call (← H (claimAt P c cl n)) n) : Three.Code Γ Hash) :=
  only_bind (only_H trivial) fun _ => only_H (x := .call _ _) trivial
theorem unmasked_open {d sealed m} : ∀ y ∈ unmasked β P d sealed m, ¬ Settled β (pt y.1) := by
  intro y hy
  obtain ⟨q, -, hy⟩ := List.mem_flatMap.1 hy
  cases k : β.gave (P.S q, d) <;> rw [k] at hy
  · cases hy
  · cases List.mem_singleton.1 hy; exact id
theorem tie_release (i d₁ n) (told : Counts Γ) : Tie (.release i d₁ n told) := by
  intro g a x β e w T σ td rel _
  simp only [step, Front.answer]
  rcases hk : β.key with _ | key
  · exact Le.pure (.inr ⟨rfl, rel⟩)
  rcases ha : β.at i d₁ with _ | ⟨l, P⟩
  · exact Le.pure (.inr ⟨rfl, rel⟩)
  simp only [release, Front.release, releaseByName, lsem_bind, rsem_bind, lsem_run g _ _ _ (only_H (x := .asked _ _) trivial), rsem_run g _ _ _ _ (noDraw_H _),
    PMF.pure_bind, show (direct 3).named = true from rfl, if_true, lsem_sample, rsem_sample, PMF.bind_map]
  refine Le.both _ fun y _ => ?_
  simp only [Function.comp]
  generalize eval (view g w) (H (.asked _ _)) = pb
  generalize hc : Option.filter _ _ = o
  rcases o with _ | ⟨c, z, pk⟩
  · exact Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  obtain ⟨hc, hr⟩ := Option.filter_eq_some_iff.1 hc
  obtain ⟨c', hl, hz⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨⟨k, z', pk'⟩, hz, ez⟩ := Option.map_eq_some_iff.1 hz
  cases ez
  obtain ⟨read, kd, kn, hσ⟩ := called_passed td rel ha hk hl (of_decide_eq_true hr).2.1 hz
  simp only [Option.elim, lastRelease, lsem_bind, rsem_bind, lsem_map, lsem_run g _ _ _ quiet_label, rsem_run g _ _ _ _ quiet_label.noDraw, lsem_run g _ _ _ quiet_lastKeys,
    rsem_run g _ _ _ _ quiet_lastKeys.noDraw, lsem_run g _ _ _ quiet_seals, rsem_run g _ _ _ _ quiet_seals.noDraw, PMF.pure_bind, lsem_nonces read, Option.getD_some]
  have rel' : rsem g a.2 x (core (.release (β.base z.pid + z.j))) σ = .pure (some ((∑ c, nonces a.2 T P.S z.pid z.toss z.j c).1 + scale pk.c x.1), σ) := by
    rw [rsem_core]; simp only [Core.answer, hσ]; rfl
  erw [rel']
  rw [PMF.pure_bind, PMF.map_bind]
  refine Le.bind (le_trueHalves _ _ _ _ _ _) fun y y' ⟨e₁, e₂⟩ => ?_
  obtain ⟨m, σ'⟩ := y'
  cases e₁; cases e₂
  simp only [lsem_run g _ _ _ (only_H (x := .mask _ _ _) trivial), rsem_run g _ _ _ _ (noDraw_H _), PMF.pure_bind, lsem_pure, rsem_pure]
  erw [lsem_write]
  rw [PMF.pure_bind, PMF.pure_map]
  exact Le.pure (.inr ⟨rfl, (rel.rewrite td (put_settled unmasked_open)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
end Ogive.Three.Proof.CoreTie
