import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairGate
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawGate
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawKeepAgree
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawPast
-- A copy of `MoulinUnaided.Proof.Shared.RedrawPairGate`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
theorem gate_law (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {c : ℕ} {a : Run G}
    (hw : Inv ρ S π i u U base (w, z)) (hg : AtGate w c a) (hc : c ≠ i) (v : F.W) :
    lawU H U ((mode ρ S π i u b).pass w c a v) z = (if c < i then given prior ((past ρ (S a.dg.1) w a).Agrees
      (hid ρ (S a.dg.1) i u c a)) else .pure (hid ρ (S a.dg.1) i u c a)).bind fun z' => enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) z') z := by
  show lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w c a) v) z = _
  by_cases hl : c < i
  · rw [if_pos (.inl hl), if_pos hl, boxed_law C hw hg]
  · rw [if_neg (by omega), if_neg hl, real_law C hw.1 hg, PMF.pure_bind]
theorem gate_refused (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {a : Run G}
    (hw : Inv ρ S π i u U base (w, z)) (hg : AtGate w i a) (hP : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) z) (v : F.W) :
    lawU H U ((mode ρ S π i u b).pass w i a v) z = .pure (none, z) := by
  show lawU H U ((if i < i ∨ i = i ∧ b = true then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w i a) v) z = _
  split_ifs
  · rw [boxed_law C hw hg]
    simp only [enters_refused C v (past ρ (S a.dg.1) w a) _ _ hP, PMF.bind_const]
  · rw [real_law C hw.1 hg]; exact enters_refused C v (past ρ (S a.dg.1) w a) _ _ hP
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : Inv ρ S π i u U base y)
  (h' : Inv ρ S π i u' U base y') (hs : Redraw.Sim ρ i u u' U base coins y y')
include C h h' hs
theorem pair_gate {c : ℕ} {v : F.W} (hx : ¬ Stop i U takes (.pass c v) y) :
    Joint (step ρ S π i u H U b (.pass c v) y) (step ρ S π i u' H U b' (.pass c v) y')
      (Onward ρ i u u' U base coins) := by
  obtain ⟨hl, hz⟩ := id hs
  have hb := blurred_passes C hz
  unfold step lawMove
  rw [answer_late ρ S _ id, answer_late ρ S _ id]
  simp only [Moulin.Engine.answer]
  cases ha : y.1.runs[c]? with
  | none => rw [hl.none ha]; simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl ⟨hl, hz⟩)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    simp only [ha']
    have cond : (a'.Leads ∧ a'.kept.isSome ∧ c ∉ y'.1.passed ∧ y'.1.Tagged .final a'.dg) ↔
        (a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg) := by
      rw [t.leads, t.kept, hl.passed, t.dg, hl.tagged]
    by_cases hc : a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg
    swap
    · rw [if_neg hc, if_neg (mt cond.1 hc)]; simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl ⟨hl, hz⟩)
    rw [if_pos hc, if_pos (cond.2 hc), lawU_map, lawU_map, PMF.map_comp, PMF.map_comp]
    have hg : AtGate y.1 c a := ⟨ha, hc.1, hc.2.1, hc.2.2.2⟩
    obtain ⟨hg', hdg, hout, hpast, hhid⟩ := past_eq C.ok h.1 h'.1 hl hg ha'
    by_cases hci : c = i
    · subst hci
      have hP : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) y.2 := fun hP => hx ⟨v, a, rfl, hg, hc.2.2.1, hP⟩
      have hP' : ¬ Redraw.Passes takes a'.dg.1 (a'.kept.bind (·.out)) y'.2 := by rwa [hdg, hout, hb]
      rw [gate_refused C b h hg hP, gate_refused C b' h' hg' hP', PMF.pure_map, PMF.pure_map]
      exact .pure (onward_of rfl ⟨hl, hz⟩)
    · rw [gate_law C b h hg hci, gate_law C b' h' hg' hci, hpast, hhid hci, hout]
      refine Joint.map (Joint.draw _ fun z _ => (enters_joint C v _ hz).mono fun r _ r' _ e => ?_)
      simp only [Function.comp, e.1]
      refine onward_of rfl ⟨?_, e.2⟩
      split_ifs
      · exact hl.pass c
      · exact hl
theorem gate_step (hx : Stop i U takes x y) : prior u * anew ρ S i U y u u' = prior u' * anew ρ S i U y' u' u ∧ (anew ρ S i U y u u' ≠ 0 →
    Joint (land ρ S π i H U x y u) (land ρ S π i H U x y' u) fun r r' =>
      r.1 = r'.1 ∧ Redraw.Sim ρ i u u' U base coins r.2 r'.2 ∧ Won ρ i u u' U r.2) := by
  obtain ⟨v, a, rfl, hg, hp, hP⟩ := hx
  obtain ⟨hl, hz⟩ := id hs
  obtain ⟨a', ha', -⟩ := hl.runs i a hg.1
  obtain ⟨hg', hdg, hout, hpast, -⟩ := past_eq C.ok h.1 h'.1 hl hg ha'
  have k : (past ρ (S a.dg.1) y.1 a).Agrees u u := by have := keeps_self C.ok h.1 hg; rwa [hid_eq h.1 hg] at this
  have k' : (past ρ (S a'.dg.1) y'.1 a').Agrees u' u' := by have := keeps_self C.ok h'.1 hg'; rwa [hid_eq h'.1 hg'] at this
  rw [hpast] at k'
  refine ⟨?_, fun hn => ?_⟩
  · simp only [anew, hg.1, ha', Option.elim_some, hpast]; exact given_symm _ k k'
  · rw [anew, hg.1, Option.elim_some] at hn
    have ag := Keep.agreed_of_keeps h.1 hg k
      ((Moulin.Base.mem_support_given ⟨u, mem_support_prior u, k⟩).1 ((PMF.mem_support_iff _ _).2 hn)).1
    simp only [land, hg.1, ha', Option.bind_some, hpast, hout]
    refine Joint.map ((enters_joint C v _ hz).mono fun r hr r' _ e => ?_)
    have hs1 : r.1.isSome := enters_taken C v _ _ _ hP r hr
    have hs1' : r'.1.isSome := e.1 ▸ hs1
    simp only [hs1, hs1', if_true]
    exact ⟨e.1, ⟨hl.pass i, e.2⟩, List.mem_cons_self, ag⟩
end MoulinUnaided.Engine.Shared.Redraw
