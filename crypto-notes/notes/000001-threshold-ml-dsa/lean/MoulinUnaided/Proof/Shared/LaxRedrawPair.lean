import Moulin.Proof.Engine.RedrawPairGate
import MoulinUnaided.Proof.Shared.LaxRedrawGate
import MoulinUnaided.Proof.Shared.RedrawKeepAgree
import MoulinUnaided.Proof.Shared.RedrawPairRun
import MoulinUnaided.Proof.Shared.RedrawPast
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Lax
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}
theorem calm_same (C : Ctx ρ H U clean takes) : Calm ρ i u u' H U (Same clean) := by
  refine ⟨C.rules, fun x hx z z' hz => ?_, fun w w' z z' μ μ' d hl hz => ?_⟩
  · have := (tame_base C hx).joint hz
    rwa [lawU_base, lawU_base] at this
  · unfold World.four
    rw [hl.fours]
    split
    · exact .pure ⟨rfl, hl, hz⟩
    · rw [lawU_map, lawU_map]
      refine Joint.map ((joint_of_wash (coin_wash C _ (μ.points w d) (μ'.points w' d) hz)).mono fun r _ r' _ e => ?_)
      simp only [e.1]
      exact ⟨trivial, { hl with fours := rfl }, e.2⟩
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U clean takes)
  (h : Reach ρ S (mode (F := F) ρ S π i u false) y.1) (h' : Reach ρ S (mode (F := F) ρ S π i u' false) y'.1)
  (hs : Sim ρ i u u' U clean y y')
include C h h' hs
omit h h' in
theorem stop_iff : Stop i U takes x y ↔ Stop i U takes x y' := by
  obtain ⟨hl, hz⟩ := hs
  have hb := same_passes C hz
  constructor
  · rintro ⟨v, a, rfl, ⟨ha, hL, hk, hT⟩, hp, hP⟩
    obtain ⟨a', ha', -⟩ := hl.runs i a ha
    have t := hl.rel ha ha'
    refine ⟨v, a', rfl, ⟨ha', t.leads.2 hL, t.kept ▸ hk, by rw [t.dg]; exact (hl.tagged _ _).2 hT⟩, hl.passed ▸ hp, ?_⟩
    rw [t.dg, t.out, hb]; exact hP
  · rintro ⟨v, a', rfl, ⟨ha', hL, hk, hT⟩, hp, hP⟩
    cases ha : y.1.runs[i]? with
    | none => rw [hl.none ha] at ha'; cases ha'
    | some a =>
      have t := hl.rel ha ha'
      refine ⟨v, a, rfl, ⟨ha, t.leads.1 hL, t.kept ▸ hk, by rw [← t.dg]; exact (hl.tagged _ _).1 hT⟩, hl.passed ▸ hp, ?_⟩
      rw [t.dg, t.out, hb] at hP; exact hP
theorem pair_gate {c : ℕ} {v : F.W} (hx : ¬ Stop i U takes (.pass c v) y) :
    Joint (step ρ S π i u H U b (.pass c v) y) (step ρ S π i u' H U b' (.pass c v) y')
      (Along ρ i u u' (Same clean)) := by
  obtain ⟨hl, hz⟩ := id hs
  have hb := same_passes C hz
  unfold step lawMove
  rw [answer_late ρ S _ id, answer_late ρ S _ id]
  simp only [Moulin.Engine.answer]
  cases ha : y.1.runs[c]? with
  | none => rw [hl.none ha]; simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl ⟨hl, hz⟩)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    simp only [ha']
    have cond : (a'.Leads ∧ a'.kept.isSome ∧ c ∉ y'.1.passed ∧ y'.1.Tagged .final a'.dg) ↔
        (a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg) := by
      rw [t.leads, t.kept, hl.passed, t.dg, hl.tagged]
    by_cases hc : a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg
    swap
    · rw [if_neg hc, if_neg (mt cond.1 hc)]; simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl ⟨hl, hz⟩)
    rw [if_pos hc, if_pos (cond.2 hc), lawU_map, lawU_map, PMF.map_comp, PMF.map_comp]
    have hg : AtGate y.1 c a := ⟨ha, hc.1, hc.2.1, hc.2.2.2⟩
    obtain ⟨hg', hdg, hout, hpast, hhid⟩ := past_eq C.ok h h' hl hg ha'
    have key : (lawU H U ((mode ρ S π i u b).pass y.1 c a v) y.2).map (wash clean) =
        (lawU H U ((mode ρ S π i u' b').pass y'.1 c a' v) y'.2).map (wash clean) := by
      by_cases hci : c = i
      · subst hci
        have hP : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) y.2 := fun hP => hx ⟨v, a, rfl, hg, hc.2.2.1, hP⟩
        have hP' : ¬ Redraw.Passes takes a'.dg.1 (a'.kept.bind (·.out)) y'.2 := by rwa [hdg, hout, hb]
        rw [gate_refused C h b hg hP, gate_refused C h' b' hg' hP', show clean y'.2 = clean y.2 from hz]
      · rw [gate_law C h b hg hci, gate_law C h' b' hg' hci, hpast, hhid hci, hout, show clean y'.2 = clean y.2 from hz]
    refine Joint.map ((joint_of_wash key).mono fun r _ r' _ e => ?_)
    simp only [Function.comp, e.1]
    refine along_of rfl ⟨?_, e.2⟩
    split_ifs
    · exact hl.pass c
    · exact hl
theorem gate_step (hx : Stop i U takes x y) : prior u * anew ρ S i U y u u' = prior u' * anew ρ S i U y' u' u ∧ (anew ρ S i U y u u' ≠ 0 →
    Joint (land ρ S π i H U x y u) (land ρ S π i H U x y' u) fun r r' =>
      r.1 = r'.1 ∧ Sim ρ i u u' U clean r.2 r'.2 ∧ Won ρ i u u' U r.2) := by
  obtain ⟨v, a, rfl, hg, hp, hP⟩ := hx
  obtain ⟨hl, hz⟩ := id hs
  obtain ⟨a', ha', -⟩ := hl.runs i a hg.1
  obtain ⟨hg', hdg, hout, hpast, -⟩ := past_eq C.ok h h' hl hg ha'
  have k : (past ρ (S a.dg.1) y.1 a).Agrees u u := by have := keeps_self C.ok h hg; rwa [hid_eq h hg] at this
  have k' : (past ρ (S a'.dg.1) y'.1 a').Agrees u' u' := by have := keeps_self C.ok h' hg'; rwa [hid_eq h' hg'] at this
  rw [hpast] at k'
  refine ⟨?_, fun hn => ?_⟩
  · simp only [anew, hg.1, ha', Option.elim_some, hpast]; exact given_symm _ k k'
  · rw [anew, hg.1, Option.elim_some] at hn
    have ag := Keep.agreed_of_keeps h hg k
      ((Moulin.Base.mem_support_given ⟨u, mem_support_prior u, k⟩).1 ((PMF.mem_support_iff _ _).2 hn)).1
    simp only [land, hg.1, ha', Option.bind_some, hpast, hout]
    refine Joint.map ((enters_joint C v _ hz).mono fun r hr r' _ e => ?_)
    have hs1 : r.1.isSome := enters_taken C v _ _ _ hP r hr
    have hs1' : r'.1.isSome := e.1 ▸ hs1
    simp only [hs1, hs1', if_true]
    exact ⟨e.1, ⟨hl.pass i, e.2⟩, List.mem_cons_self, ag⟩
theorem pair_step (hx : ¬ Stop i U takes x y) :
    Joint (step ρ S π i u H U b x y) (step ρ S π i u' H U b' x y') (Onward ρ i u u' U clean) := by
  by_cases g : ∃ c v, x = .pass c v
  · obtain ⟨c, v, rfl⟩ := g; exact pair_gate C h h' hs hx
  · exact pair_other (calm_same C) h hs fun c v e => g ⟨c, v, e⟩
end MoulinUnaided.Engine.Shared.Redraw.Lax
