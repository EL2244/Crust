import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Calm
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Own
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Sum
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SmallReach
import Ml87.Glaze.Groups.Proof.Engine.HonestTrace
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.HonestPaths` for keys on small groups.
/-! # The paths of a relayed session with tosses that weigh nothing -/
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open _root_.Common Moulin.Engine Classical Finset
attribute [local irreducible] poly co Moulin.Engine.In elt family Moulin.Engine.size cen pos uncell onCo cell
theorem reaches_calm (G : Setup) (t : Moulin.Engine.Task G) (L n) (fresh : Spot → Moulin.Engine.Fq) (hG : G.Ok) (ht : t.Ok) (hL : L.Fits t)
    (hP : Plain t L n) : ∃ s ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support, s.W = 0 ∧ ∃ τ,
    let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨τ, fun _ _ => (0, 0, 1, 0), 0⟩
    Start D ∧ (∀ j, τ j ∈ (lawD false (taped j)).support) ∧ X.fresh D = fresh ∧
      ∀ j ∈ t.old, (τ j).Goes (X.late D) j (challenge (X.coins D).2.2) := by
  obtain ⟨i, hi⟩ := old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => fresh (k, c)
  have mem (j : Moulin.Engine.Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  refine ⟨lone y, lone_mem y, rfl, fun j => plainTape (if j = i then 1 else 0) 0,
    ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => Moulin.Engine.In_zero (by norm_num), fun _ _ _ => Moulin.Engine.In_zero (by norm_num)⟩,
    fun j => (nulls G j 0 rfl _ (mem j)).1, funext fun x => ?_, fun j _ => ?_⟩
  · refine (sum_congr rfl (g := fun j => if j = i then fresh x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos hi])
    refine (congrArg (cell · x.2) (phase_plain ⟨lone y, t, L, 0, 0, 0, 0⟩ (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    · exact cell_uncell _ _
    · exact cell_zero _
  · exact goes_plain _ j (by rw [late_c1, coins_plain _ _ rfl]) (late_lane _ _ (coins_plain _ _ rfl)) (mem j) _ _
end MoulinUnaided.Engine.Witness.Small

namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Setup Sent Task lawD)
open MoulinUnaided.Engine.Witness (calm_holds ownR sums_hold rangedOf Halts ran InRun)
theorem relayed_paths {G : Setup} {t : Task G} {L : Moulin.Engine.Layout G} (hG : G.Ok) (ok : t.Ok) (ht : t.to = none) (hF : L.Fits t) {n} (hP : MoulinUnaided.Engine.Witness.Plain t L n) {z}
    (hz : ∀ (D : Moulin.Engine.Scene G) y, D.t = t → D.L = L → MoulinUnaided.Engine.Witness.fresh D y = z → ¬ Halts D 0 y) :
    ∃ s ∈ (Moulin.Engine.distM 0 Moulin.Engine.crs).support, s.W = 0 ∧ let D : Moulin.Engine.Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
      ∃ (ms : List (Moulin.Engine.Party G → Sent G)) (κ : Moulin.Engine.Party G → Ended G) (out y : _), ms.length = n + 7 ∧
      (∀ m ∈ ms, ∃ e, ∀ j ∈ t.old, Calm (m j) ∧ (m j).echo = e) ∧ MoulinUnaided.Engine.Witness.fresh D y = z ∧ (ran D 0 y).1 = some out ∧
      (∀ v, InRun L v → (∀ p c, v = .inr (p, c) → ¬ L.Shown t p c) → ∑ j ∈ t.old, (κ j).σ v = L.exact z v) ∧
      ∀ j ∈ t.old, (κ j).out = some out ∧ ∃ x ∈ (lawD false (Moulin.Engine.drawn j)).support,
        Trace (D.party j x).run (ms.map fun m => (m j, MoulinUnaided.Engine.Witness.relay t L 0 m j)) (.inl (some (κ j))) := by
  obtain ⟨i, hi⟩ := MoulinUnaided.Engine.Witness.Small.old_nonempty hG ok
  obtain ⟨s, hs, hW, τ, hD, hτ, hf, hg⟩ := MoulinUnaided.Engine.Witness.Small.reaches_calm G t L n z hG ok hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz ⟨s, t, L, 0, 0, 0, 0⟩ (fun j => (τ j).x) rfl rfl hf)
  obtain ⟨κ, hk, -, sums, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ, fun _ _ => (0, 0, 1, 0), 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  have up {j} (hj : j ∈ t.old) : j ∈ t.old ∪ t.new := mem_union_left _ hj
  obtain ⟨ms, tr⟩ := traces (P := t.old ∪ t.new) ⟨i, up hi⟩ (k := fun j => if j ∈ t.old ∪ t.new then some (κ j) else none) (fun j hj => by rw [if_pos hj]; rfl) 32 _
    ((congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff ..).2 rfl))
  have one (j) (hj : j ∈ t.old) : Trace ((τ j).replay ⟨s, t, L, 0, 0, 0, 0⟩ j ∅ fun _ => (0, 0, 1, 0)).run
      (ms.map fun m => (m j, MoulinUnaided.Engine.Witness.relay t L 0 m j)) (.inl (some (κ j))) := by
    have := tr j (up hj); rwa [if_pos (up hj), if_pos hj] at this
  have calm (m) (hm : m ∈ ms) (j) (hj : j ∈ t.old) : Calm (m j) := (one j hj).obeys (calm_replay _ ⟨s, t, L, 0, 0, 0, 0⟩ hF ht j) _ (List.mem_map.2 ⟨m, hm, rfl⟩)
  have echo (j) (hj : j ∈ t.old) : ms.map (fun m => (m j).echo) = MoulinUnaided.Engine.Witness.Enter.early t n ++ [none, some .three, none] := by
    obtain ⟨x, -, q⟩ := (one j hj).party (hτ j)
    have := q.echoes (MoulinUnaided.Engine.Witness.Enter.obeys_member (old := True) trivial ⟨s, t, L, 0, 0, 0, 0⟩ hF hP j x)
    rwa [List.map_map] at this
  refine ⟨s, Moulin.Engine.lawM_string (G := G) 0 ▸ hs, hW, ms, κ, out, fun j => (τ j).x, ?_, fun m hm => ?_, hf, ho, fun v a b => hf ▸ sums v a b, fun j hj => ⟨(ha j hj).1, (one j hj).party (hτ j)⟩⟩
  · simpa [MoulinUnaided.Engine.Witness.Enter.early] using congrArg List.length (echo i hi)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    refine ⟨(ms[k] i).echo, fun j hj => ⟨calm _ hm j hj, ?_⟩⟩
    have := congrArg (·[k]?) ((echo j hj).trans (echo i hi).symm)
    simpa [List.getElem?_eq_getElem hk] using this

end Glaze.Game.Joined.OnEngine
