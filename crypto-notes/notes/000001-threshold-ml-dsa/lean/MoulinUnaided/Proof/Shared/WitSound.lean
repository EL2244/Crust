import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.EngineWitness.Calm
import MoulinUnaided.Proof.EngineWitness.Own
import MoulinUnaided.Proof.EngineWitness.SmallReach
import MoulinUnaided.Proof.EngineWitness.Sum
import MoulinUnaided.Proof.Shared.WitTrace
import MoulinUnaided.Witness.EngineGame
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Wit
open Classical Finset MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small MoulinUnaided.Engine.Witness.Calm
variable {G : Setup}
attribute [local irreducible] poly co In elt family size cen pos uncell onCo cell strand rounded

theorem goes (D : Scene G) (h j : Party G) : let X : Crew G := ⟨fun j => plainTape (if j = h then 1 else 0) 0, fun _ _ => dull, 0⟩
    (X.τ j).Goes (X.late D) j (challenge (X.coins D).2.2) := by
  unfold dull
  exact goes_plain _ j (by rw [late_c1, coins_plain _ _ rfl]) (late_lane _ _ (coins_plain _ _ rfl)) (by split_ifs <;> simp) _ _
def Truthful (L : Layout G) (t : Moulin.Engine.Task G) (z : Spot → Fq) (κ : Kept G) : Prop := (∀ v, κ.σ (.inl v) = z v) ∧
  (∀ p c, L.Shown t p c → κ.cells p c = L.exact z (.inr (p, c))) ∧ ∀ y ∈ κ.seen, y.2 = y.1.on (L.exact z) + y.1.2
theorem plain_calm {t : Moulin.Engine.Task G} {L n h} (hG : G.Ok) (ht : t.Ok) (hF : L.Fits t) (hP : Plain t L n) (hL : Lives t L)
    (ho : h ∈ t.old) : ∃ y, ∃ a : Party G → Kept G, let D : Scene G := ⟨lone y, t, L, 0, 0, 0, 0⟩
      honestRun D 0 (fun j => (plainTape (if j = h then 1 else 0) 0).replay D j ∅ fun _ => dull) =
        .pure (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) ∧ (a h).out.isSome ∧ ∃ z, Truthful L t z (a h) := by
  obtain ⟨z, hz⟩ := hL
  let y (k : Fin 176) : O := uncell fun c => z (k, c)
  let D : Scene G := ⟨lone y, t, L, 0, 0, 0, 0⟩
  let X : Crew G := ⟨fun j => plainTape (if j = h then 1 else 0) 0, fun _ _ => dull, 0⟩
  have hD : Start D := ⟨hG, ht, ⟨hF, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have ph (j) (v : Spot) : cell (D.phase (X.τ j).x v.1) v.2 = if j = h then z v else 0 := by
    refine (congrArg (cell · v.2) (phase_plain D (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [q])) (j = h) 0 v.1)).trans ?_
    split_ifs
    exacts [cell_uncell _ _, cell_zero _]
  have hf : X.fresh D = z := funext fun v => (sum_congr rfl fun j _ => ph j v).trans (by rw [sum_ite_eq', if_pos ho])
  have fair : Calm.Fair X D := ⟨ownR, sums_hold, hD, fun j _ => rangedOf G j _ (nulls G j 0 rfl _ (by split_ifs <;> simp)).1⟩
  obtain ⟨out, hout⟩ := Option.ne_none_iff_exists'.1 (hz D 0 (fun j => (X.τ j).x) hD rfl rfl hf)
  refine ⟨y, keptOf X D out, ?_, ?_⟩
  · have := fair.calm_eq (skip := ∅) (by simp) (by simp)
    rw [outcome, show (X.ran D).1 = some out from hout] at this
    exact this.trans (congrArg _ (if_pos fun j _ => pass_of_goes (goes D h j)))
  · rw [kept_old (D := D) out ho]
    refine ⟨rfl, z, fun v => (shares_inl _ _).trans ((ph h v).trans (if_pos rfl)), fun p c hs => ?_, ?_⟩
    · rw [← hf]; exact if_pos hs
    · rw [← hf]; exact truly_true _ _ _ _ _

end MoulinUnaided.Engine.Shared.Wit
