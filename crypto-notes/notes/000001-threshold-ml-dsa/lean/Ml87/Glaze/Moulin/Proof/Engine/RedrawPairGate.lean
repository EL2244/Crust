import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeep
import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairRest
import Ml87.Glaze.Moulin.Proof.Engine.RedrawPast
-- A copy of `Moulin.Proof.Engine.RedrawPairGate`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem Rel.out {c : ℕ} {a a' : Run G} (t : Rel ρ i u u' c a a') : a'.kept.bind (·.out) = a.kept.bind (·.out) := by
  by_cases m : Moved i c a
  · rw [(t.2 (.inl m)).kept.1]; cases a.kept <;> rfl
  · rw [t.1 m]
theorem blurred_passes (C : Ctx ρ H U base coins takes) {z z' : U.σ} (hz : Blurred U base coins z z') (t out) :
    Passes takes t out z' ↔ Passes takes t out z := by
  obtain ⟨c, rfl, -⟩ := hz; exact and_congr_right fun _ => (C.law.set z c).2.2.2 t
theorem Linked.pass {w w' : World G} (hl : Linked ρ i u u' w w') (c : ℕ) :
    Linked ρ i u u' { w with passed := c :: w.passed } { w' with passed := c :: w'.passed } :=
  { hl with passed := by simp only [hl.passed] }
theorem gate_law (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {c : ℕ} {a : Run G}
    (hw : Inv ρ s π i u U base (w, z)) (hg : AtGate w c a) (hc : c ≠ i) (v : F.W) :
    lawU H U ((mode ρ s π i u b).pass w c a v) z = (if c < i then given prior ((past ρ s w a).Agrees
      (hid ρ s i u c a)) else .pure (hid ρ s i u c a)).bind fun z' => enters H U v (entry (past ρ s w a) (a.kept.bind (·.out)) z') z := by
  show lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ s a else (real ρ s).pass w c a) v) z = _
  by_cases hl : c < i
  · rw [if_pos (.inl hl), if_pos hl, boxed_law C hw hg]
  · rw [if_neg (by omega), if_neg hl, real_law C hw.1 hg, PMF.pure_bind]
theorem gate_refused (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {a : Run G}
    (hw : Inv ρ s π i u U base (w, z)) (hg : AtGate w i a) (hP : ¬ Passes takes a.dg.1 (a.kept.bind (·.out)) z) (v : F.W) :
    lawU H U ((mode ρ s π i u b).pass w i a v) z = .pure (none, z) := by
  show lawU H U ((if i < i ∨ i = i ∧ b = true then w.finalCall ρ s a else (real ρ s).pass w i a) v) z = _
  split_ifs
  · rw [boxed_law C hw hg]
    simp only [enters_refused C v (past ρ s w a) _ _ hP, PMF.bind_const]
  · rw [real_law C hw.1 hg]; exact enters_refused C v (past ρ s w a) _ _ hP
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : Inv ρ s π i u U base y)
  (h' : Inv ρ s π i u' U base y') (hs : Sim ρ i u u' U base coins y y')
include C h h' hs
omit h h' in
theorem stop_iff : Stop i U takes x y ↔ Stop i U takes x y' := by
  obtain ⟨hl, hz⟩ := hs
  have hb := blurred_passes C hz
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
    Joint (step ρ s π i u H U b (.pass c v) y) (step ρ s π i u' H U b' (.pass c v) y')
      (Onward ρ i u u' U base coins) := by
  obtain ⟨hl, hz⟩ := id hs
  have hb := blurred_passes C hz
  simp only [step, lawMove, answer]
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
      have hP : ¬ Passes takes a.dg.1 (a.kept.bind (·.out)) y.2 := fun hP => hx ⟨v, a, rfl, hg, hc.2.2.1, hP⟩
      have hP' : ¬ Passes takes a'.dg.1 (a'.kept.bind (·.out)) y'.2 := by rwa [hdg, hout, hb]
      rw [gate_refused C b h hg hP, gate_refused C b' h' hg' hP', PMF.pure_map, PMF.pure_map]
      exact .pure (onward_of rfl ⟨hl, hz⟩)
    · rw [gate_law C b h hg hci, gate_law C b' h' hg' hci, hpast, hhid hci, hout]
      refine Joint.map (Joint.draw _ fun z _ => (enters_joint C v _ hz).mono fun r _ r' _ e => ?_)
      simp only [Function.comp, e.1]
      refine onward_of rfl ⟨?_, e.2⟩
      split_ifs
      · exact hl.pass c
      · exact hl
theorem gate_step (hx : Stop i U takes x y) : prior u * anew ρ s i U y u u' = prior u' * anew ρ s i U y' u' u ∧ (anew ρ s i U y u u' ≠ 0 →
    Joint (land ρ s π i H U x y u) (land ρ s π i H U x y' u) fun r r' =>
      r.1 = r'.1 ∧ Sim ρ i u u' U base coins r.2 r'.2 ∧ Won ρ i u u' U r.2) := by
  have hst := hx
  obtain ⟨v, a, rfl, hg, hp, hP⟩ := hx
  obtain ⟨hl, hz⟩ := id hs
  obtain ⟨a', ha', -⟩ := hl.runs i a hg.1
  obtain ⟨hg', hdg, hout, hpast, -⟩ := past_eq C.ok h.1 h'.1 hl hg ha'
  have k : (past ρ s y.1 a).Agrees u u := by have := keeps_self C.ok h.1 hg; rwa [hid_eq h.1 hg] at this
  have k' : (past ρ s y'.1 a').Agrees u' u' := by have := keeps_self C.ok h'.1 hg'; rwa [hid_eq h'.1 hg'] at this
  rw [hpast] at k'
  refine ⟨?_, fun hn => ?_⟩
  · simp only [anew, hg.1, ha', Option.elim_some, hpast]; exact given_symm _ k k'
  · have ag := agreed_of_anew C h hst hn
    simp only [land, hg.1, ha', Option.bind_some, hpast, hout]
    refine Joint.map ((enters_joint C v _ hz).mono fun r hr r' _ e => ?_)
    have hs1 : r.1.isSome := enters_taken C v _ _ _ hP r hr
    have hs1' : r'.1.isSome := e.1 ▸ hs1
    simp only [hs1, hs1', if_true]
    exact ⟨e.1, ⟨hl.pass i, e.2⟩, List.mem_cons_self, ag⟩
end Moulin.Engine.Redraw
