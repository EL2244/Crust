import MoulinHelped.LateNames.Proof.Base
/-! # The events of the check do not see the late names -/
open MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {x : Move G} {I : SessionId G} {v : ℕ} {a b : PrepRun G}

theorem ridAt_late (k : ℕ) : (w.late ρ x).ridAt k = w.ridAt k := by simp only [World.ridAt, late_tables]
theorem heard_renames (r : Renames a b) : Stop.heard ρ b = Stop.heard ρ a := by simp only [Stop.heard, r.transcript]
theorem locked_renames (r : Renames a b) (h : b.Locked) : a.Locked := by
  obtain ⟨y, m, e⟩ := h
  have : y.1 ∈ a.log.map (·.1) := r.steps ▸ List.mem_map.2 ⟨y, m, rfl⟩
  obtain ⟨y', m', e'⟩ := List.mem_map.1 this
  exact ⟨y', m', by rw [e']; exact e⟩
theorem lister_back (h : (w.late ρ x).Lister ρ I v b) : ∃ a, w.Lister ρ I v a := by
  obtain ⟨hn, hb, hr, hd, hc, hy⟩ := h
  obtain ⟨a, ha, r⟩ := late_mem_back hb
  rw [r.transcript] at hr; rw [r.party] at hd hc; rw [heard_renames r] at hy
  exact ⟨a, hn, ha, hr, hd, hc, hy⟩
theorem dead_late (h : w.DeadAt I) : (w.late ρ x).DeadAt I := by
  obtain ⟨a, ha, hr, hd⟩ := h
  obtain ⟨b, hb, r⟩ := late_member (ρ := ρ) (x := x) ha
  refine ⟨b, hb, by rw [r.transcript]; exact hr, hd.imp (fun h => ⟨by rw [r.wait]; exact h.1, fun l => h.2 (locked_renames r l)⟩) fun ⟨h, j, hj, ne, nm⟩ => ?_⟩
  rw [r.transcript, r.party]
  exact ⟨h, j, hj, ne, by rw [r.honest j (mem_sdiff.1 hj).2]; exact nm⟩
theorem holds_late {d : Transcript G} {j : Party G}
    (h : ∀ m ∈ w.peerRun d j, m.transcript.past.length ≠ 1 ∨ m.wait = none ∨ m.transcript.task matches .batch ..) :
    (w.late ρ x).holds d j = w.holds d j := by
  have := late_peer (ρ := ρ) (x := x) (w := w) d j
  unfold World.holds
  generalize w.peerRun d j = u at this h
  generalize (w.late ρ x).peerRun d j = u' at this
  cases this with
  | none => rfl
  | some r => rw [r.eq_of (h _ rfl)]; exact own_late
theorem safe_late (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) (h : w.Safe ρ I v) : (w.late ρ x).Safe ρ I v := by
  refine h.imp dead_late fun ⟨a, hL, hb⟩ => ?_
  have hmates := Stop.mates_of_lister hG hρ hw hL
  obtain ⟨hn, ha, hr, hd, hc, y, hy, hpl⟩ := hL
  have ht : I.1 = a.transcript.task := Stop.task_of_rid hr
  have h3 := Stop.three_of_heard hy
  obtain ⟨b, mb, r⟩ := late_member (ρ := ρ) (x := x) ha
  obtain rfl : b = a := r.eq_of (.inl (by omega))
  refine ⟨b, ⟨hn, mb, hr, hd, hc, y, hy, hpl⟩, fun ⟨y', hy', e⟩ => hb ⟨y', hy', ?_⟩⟩
  by_cases hk : b.transcript.task.slots = 0
  · have hn' : b.transcript.task.receivers = ∅ := ht ▸ hn
    have hsp : Stop.SamePoints ρ w (w.late ρ x) b.transcript b.transcript := ⟨rfl, fun bb j hj => by
      obtain ⟨m, hm, h2, -⟩ := hmates j (ht ▸ hj)
      simp only [World.points]
      rw [holds_late fun m' hm' => by cases hm.symm.trans hm'; exact .inl (by omega)]⟩
    rw [if_neg (not_not.2 hk)] at e ⊢
    rwa [Stop.coinP_same hn' hsp, Stop.badP_same hn' hsp, Stop.coinQ_same hn' hsp, Stop.badQ_same hn' hsp] at e
  · have : (w.late ρ x).holds b.transcript = w.holds b.transcript := funext fun j => holds_late fun m hm => .inr (.inr (by
      rw [mate_task hm]; revert hk; cases b.transcript.task <;> simp [Task.slots]))
    rw [if_pos hk] at e ⊢
    rwa [show (w.late ρ x).pointsK b.transcript = w.pointsK b.transcript from funext₂ fun _ _ => by rw [World.pointsK, World.pointsK, this]] at e
theorem hit_back (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) (h : (w.late ρ x).Hit ρ I v) : w.Hit ρ I v :=
  ⟨let ⟨_, l⟩ := h.1; lister_back l, fun s => h.2 (safe_late hG hρ hw s)⟩
theorem inFamily_late {X : Type} {D : X → Table G} (h : Stop.InFamily ρ I v D w) : Stop.InFamily ρ I v D (w.late ρ x) :=
  ⟨late_sane h.1, fun δ => late_bump (ρ := ρ) (x := x) I (D δ) ▸ late_sane (h.2.1 δ), by rw [late_tables]; exact h.2.2.1,
    fun _ l => let ⟨a, l'⟩ := lister_back l; h.2.2.2 a l'⟩
variable (ρ) in
abbrev hostAt (U : Above G) (aim : Aim G) := stepLate ρ (mode' ρ U true aim 0)
/-- A late move keeps the invariants, the safe sessions and their numbers. -/
theorem stays_late (hG : G.Ok) (hρ : Fitting ρ) {U : Above G} {aim : Aim G} (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ) :
    ∀ r ∈ (hostAt ρ U aim x z).support, r.2.1.Sane ρ ∧ (∀ I v, z.1.Safe ρ I v → r.2.1.Safe ρ I v) ∧
      (∀ I k, z.1.ridAt k = some I → r.2.1.ridAt k = some I) ∧ z.1.tables <:+ r.2.1.tables := fun r hr => by
  obtain ⟨s, m⟩ := keepsLate hG hρ _ x z hz r hr
  have st := fun I v => Stop.stays keeps Halt.badReads G ρ x _ (r.1, r.2.1) I v hG hρ (late_sane hz) m
  exact ⟨s, fun I v h => (st I v).1 (safe_late hG hρ hz h), fun I k h => (st I 0).2 k ((ridAt_late k).trans h),
    late_tables (ρ := ρ) (x := x) ▸ (grows_move hG hρ (late_sane hz) m).tables⟩
end MoulinHelped.LateNames
