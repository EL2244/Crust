import Moulin.Proof.Engine.TossEarlyDrawn
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w : World G} {e : Echo} {d : Digest G}
  {cs : List (ℕ × Points G × Coin)} {o : Lot ρ → Option (Val G)} {H : Bytes → Out} {U : Upper F} {μ : Mode F}

theorem Early.of_aim_reply {c r held off} (h : w.aim (F := F) (.reply c r held off) = some (e, d)) :
    ∃ a k, w.runs[c]? = some a ∧ a.wait = some (some e, k) ∧ d = a.dg := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨e₀, k⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 he
  split at h
  · cases h; exact ⟨a, k, ha, hw, rfl⟩
  · cases h
theorem Early.aim_four {c r held off a k} (ha : w.runs[c]? = some a) (hw : a.wait = some (some .four, k)) :
    w.aim (F := F) (.reply c r held off) = some (.four, a.dg) := by
  simp only [World.aim, ha, hw, Option.bind_some, true_or, if_true]
theorem Early.four_withFour (g : Coin) : (w.withFour d g).four μ d = pure (g, w.withFour d g) := by
  rw [World.four, Early.lookup_withFour, if_pos rfl]
theorem Early.four_of_none (hn : w.fours.lookup d.near = none) : w.four μ d = (fun g : Option Coin => (g.getD 0, w.withFour d (g.getD 0))) <$>
    inTop F (F.box none (.toss (d.1.to.getD 0) (μ.points w d))) := by
  rw [World.four, hn]; rfl
theorem Early.answer_toss {x : Move F} (hT : w.Tidy ρ) (ha : w.aim x = some (.four, d)) (hh : w.Held .four d)
    (hn : w.fours.lookup d.near = none) : answer ρ s μ x w = inTop F (F.box none (.toss (d.1.to.getD 0) (μ.points w d))) >>=
      fun g => answer ρ s μ x (w.withFour d (g.getD 0)) := by
  cases x with
  | reply c r held off =>
    obtain ⟨a, k, hc, hw, rfl⟩ := Early.of_aim_reply ha
    obtain ⟨left, -, hW, -⟩ := hT.waits a (List.mem_of_getElem? hc) _ k hw
    have hr : w.Admits c a (some .four) r := ⟨fun h0 => absurd ((hW.late _ rfl).2 nofun) (by rw [h0]; nofun),
      fun n hn => by cases hn; exact hh.tagged_four.tests _⟩
    rw [answer_reply ρ s μ r held off hc hw, if_pos hr, World.fourFor, if_pos rfl, Early.four_of_none hn, bind_map_left]
    refine congrArg _ (funext fun g => ?_)
    rw [answer_reply (w := w.withFour a.dg (g.getD 0)) ρ s μ r held off hc hw, if_pos (by exact hr), World.fourFor,
      if_pos rfl, Early.four_withFour, pure_bind]
  | coin e' d' =>
    cases ha
    have hs := hT.shows hh
    rw [answer, if_pos (by exact hs), if_pos rfl, Early.four_of_none hn, Functor.map_map, Shared.Circuit.map_def]
    refine congrArg _ (funext fun g => ?_)
    rw [answer, if_pos (by exact hs), if_pos rfl, Early.four_withFour]; rfl
  | _ => cases ha
theorem Early.lawU_toss {base coins takes lay} (hU : IdealRules H U base coins takes lay) (hc : cs.length < G.R) (r : ℕ) (v : Points G) (u : U.σ) :
    lawU H U (inTop F (F.box none (.toss r v))) (coins u cs) =
      (unif Coin).map fun g => (some g, coins u ((r, v, g) :: cs)) := by
  rw [lawU_inTop, hU.toss, (hU.set u cs).1, if_pos hc]
  exact congrArg (PMF.map · _) (funext fun g => congrArg (Prod.mk _) ((hU.set u cs).2.1 _))
theorem Drawn.below_cap (hG : G.Ok) (h : Drawn F ρ s w cs o) (hh : w.Held .four d) (hn : w.fours.lookup d.near = none) :
    cs.length < G.R :=
  h.count ▸ h.reach.fours_lt_coin hG (fun _ _ j x => opens_member _ j x) (fun _ _ j x ht => fours_member _ j x ht)
    hh.2.1 hh.nearTagged_four ((h.reach.tidy.shows hh).2.2 rfl) hn
theorem Drawn.mean_toss {base coins takes lay} (hG : G.Ok) (hU : IdealRules H U base coins takes lay) (h : Drawn F ρ s w cs o) {x : Move F}
    (ha : w.aim x = some (.four, d)) (hh : w.Held .four d) (hn : w.fours.lookup d.near = none) (u : U.σ)
    (g : (x.Reply × World G) × U.σ → ℝ≥0∞) : mean (lawU H U (answer ρ s (real ρ s) x w) (coins u cs)) g =
      mean (unif Coin) fun z =>
        mean (lawU H U (answer ρ s (real ρ s) x (w.withFour d z)) (coins u ((d.1.to.getD 0, 0, z) :: cs))) g := by
  rw [Early.answer_toss h.reach.tidy ha hh hn, lawU_bind, Early.lawU_toss hU (h.below_cap hG hh hn), mean_bind, mean_map]; rfl
end Moulin.Engine
