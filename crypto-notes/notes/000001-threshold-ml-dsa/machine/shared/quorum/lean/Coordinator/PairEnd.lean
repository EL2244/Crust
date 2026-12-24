import Coordinator.PairStmt
import Coordinator.FEnd
import Coordinator.End
/-! The end theorem on pairs. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open E2E.RO Fields Moulin.Spec Classical Lang F
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop}

/-- Two honest holders share their key, so a value is not both true and false under it. -/
theorem no_pair {o U s hon D P b i u k} (ba : Base o U s hon P b) (so : Sound' o U s hon D P) (sd : Said s D i u k) (hk : k ∉ [1, 2]) (hi : hon i) : ¬ hon u :=
  fun hu => by
  obtain ⟨-, a, z⟩ := so i u k sd default _ (fp_octs (o := o) (nm := default) [] 0 0)
  obtain ⟨Q, q1, q2, q3⟩ := a hu
  obtain ⟨Q', p1, p2, -, -, p3⟩ := z hi
  have m := mem_peers.1 sd.2.1
  exact p3 hk ((ba.pair i sd.1 u m.1 Q' Q hi hu p1 q1 p2 q2 m.2).1 ▸ q3)
theorem pairs_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : Firsts Rep') (H : Found) :
    Pairs code R ask (reduceF code room) := by
  refine bounded_by hR (core := fun W c w B => (c.play code R W w B).bind fun r => (r.2.run ask [pi r, pj r, pk r] []).map (r, ·))
    (bad := fun W c w x => decide (x.2.2.flag = true ∨ ¬ w.NoGood W ∧ c.Agreed W w ∧ x.2.1 ≠ [] ∧ pk x.1 ∉ [1, 2] ∧
      Honest W (c.who (pi x.1)) ∧ Honest W (c.who (pj x.1)))) (ghost := fun _ c w x => ghostD Rep' c w x.1.2.phaseCoord) (m := 0)
    ⟨fun W c w B => ?_, fun W c w B q n _ h1 h2 => ?_, fun _ c _ _ _ => ghostD_budget (c := (c, [])), fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩,
      ⟨by decide, fun _ => mild_ret _⟩, fun W U cap np nk cm sm A _ _ a b => pinned_ref codec U cap np nk cm sm _ a b,
      fun W hW E pad Ω L hE hp c w σ t b gs fs u h => ?_⟩
  · rw [Orc.bind_map']
    exact congrArg _ (funext fun r => by rw [Orc.map_map']; exact congrArg (Prog.map · _) (funext fun _ => decide_eq_decide.2 Iff.rfl))
  · exact ((docket_budget hR hS h1 h2).bind fun _ => Orc.budget_map (run_budget (hS.cost _ (by simp)) ..) _).mono (by omega)
  obtain ⟨G, g1, -, g3⟩ := played hR hL hS hE hp h c (Tie E)
  have hO := tied Ω hE hp
  refine ⟨(), t, b, _, b, rfl, .refl b, rfl, id, fun B => Always.bind ((g3 B).mono fun r q => ?_)⟩
  have lt : pi r < 256 ∧ pj r < 256 ∧ pk r < 256 := by unfold pi pj pk; omega
  rcases q with q | ⟨k, l, hs, nd, gd, lk, pr⟩
  · obtain ⟨z, e, v⟩ := run_gives (hS.claim _ _ hO none _ _ _ _ q.2.2.1 lt.1 lt.2.1 lt.2.2)
    refine Always.map (Always.of_gives v fun y => ?_)
    rcases of_decide_eq_true y with y | y
    · rw [q.1] at y; cases y
    · exact absurd rfl y.2.2.1
  obtain ⟨z, e, v⟩ := run_gives (hS.claim _ _ hO _ _ _ _ _ lk.phaseCoord lt.1 lt.2.1 lt.2.2)
  refine Always.map (Always.of_gives v fun y => ?_)
  rcases of_decide_eq_true y with y | ⟨nb, ag, y1, y2, y3, y4⟩
  · rw [show _ = r.2.flag from rfl, lk.same.2.2.2.2] at y; cases y
  refine Classical.byContradiction fun n => ?_
  have nc : ¬ Clash Ω (asks Ω (ghostD Rep' c w r.2.phaseCoord)) := fun e => n (.inl e)
  obtain ⟨ca, x, ba, -⟩ := pr ag ⟨fun e => n (.inr (.inl ⟨e, e⟩)),
    with_pinned (Classical.byContradiction fun e => n (.inr (.inr ⟨nb, .inl (decide_eq_true e)⟩))), ghostD_sub (c := (c, [])) nc⟩
  have so := (H _ _ _ _ (r.2.good.map (sheetOf c k).at) _ x l ba (extras_from (c := (c, [])) hL hs ag hO g1 _) ca
    (hashes_from (c := (c, [])) hL hs ag hF g1 nc lk.phaseCoord _)).1
  have sd := claim_nil.1 y1
  obtain ⟨-, -, -, -, -, -, -, f3, f4, -⟩ := has_facts hs
  have hon : ∀ n, (sheetOf c k).at n ∈ (sheetOf c k).S → Honest W (c.who n) → c.hon W ((sheetOf c k).at n) := fun n a v => by
    unfold Docket.hon; rw [← (f3 n (Classical.byContradiction fun v => (f4 n (by omega)).1 a)).1]; exact v
  exact no_pair ba so sd y2 (hon _ sd.1 y3) (hon _ (mem_peers.1 sd.2.1).1 y4)
/-- **A claim on a view tag or a term does not stand between two honest holders**, in one phase, up to the bound of finishes. -/
theorem pairs : Pairs JCode.entry JCode.coordinator JCode.claims reductionF :=
  pairs_of (room_eq ▸ JPf.refines) laid RPf.serves_keep F.firsts F.found
end Threshold.Moulin.Out
