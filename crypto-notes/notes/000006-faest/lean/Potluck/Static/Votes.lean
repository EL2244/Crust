import Potluck.Spec.StaticStatement
import Potluck.Threshold.SingleUse
/-! What holds of the Round 1 answers on every run of the static game. -/
namespace Faest.Static
open Prog hiding pure bind
open Thr.Once (all_then mem_complete quorum_iff meet)
namespace Votes
variable {G : Group} (E : Setup G) {S : Sig} {α β : Type} {D : Bits → G.C.Mu → Prop}

theorem inv_run (g : (q : (PrfSig G).Q) → Prog S ((PrfSig G).R q)) {k pk lbl share}
    (hD : ∀ msg, All (D msg) ((hashing (G.C.digest pk msg)).lift g)) (A : Prog (Api G) α) :
    All (fun r => Thr.Once.Inv D [] r.2.votes) ((A.simulate (oracles E k pk lbl share) {}).lift g) := by
  rw [lift_simulate]
  refine all_simulate (I := fun s : State G => Thr.Once.Inv D [] s.votes) (fun q s h => ?_) _ ⟨Nat.zero_le _, nofun, fun _ => nofun⟩
  cases q with
  | ro q => exact Thr.Once.all_lift g fun _ => h
  | round1 sid i Q msg known =>
    simp only [oracles, bind_eq, pure_eq]
    split; · exact h
    split; · exact h
    next hq =>
    rw [lift_bind]
    refine (hD msg).bind fun mu hd => Thr.Once.all_lift g ?_
    split; · exact h
    next hr => exact all_then fun _ => all_pure.2 (h.vote (Classical.byContradiction fun e => hq (.inr (.inr e))) hd hr)
  | _ =>
    refine Thr.Once.all_lift g ?_
    simp only [oracles, bind_eq, pure_eq]
    repeat' first
      | with_reducible exact all_pure.2 h
      | (with_reducible refine all_then fun _ => ?_)
      | split

theorem singleUse {s : G.State} (hf : s.corrupt.length < G.t) (h : Thr.Once.Inv D [] s.votes) {what : G.Vote → β}
    (hw : ∀ v ∈ s.votes, ∀ w ∈ s.votes, what v = what w → v.req.mu = w.req.mu) (hc : ∀ sid, G.Coordinated what s sid) :
    G.singleUse s = true := by
  refine decide_eq_true fun r hr r' hr' e => ?_
  obtain ⟨⟨v, hv, rfl⟩, cv⟩ := mem_complete.1 hr
  obtain ⟨⟨w, hw', rfl⟩, cw⟩ := mem_complete.1 hr'
  have fv : v ∈ s.votes.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨hv, decide_eq_true e⟩
  have fw : w ∈ s.votes.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨hw', decide_eq_true rfl⟩
  rcases hc w.req.sid with ha | ⟨rec, hq⟩
  · exact hw v hv w hw' (ha v fv w fw)
  have qv := quorum_iff.1 (h.valid v hv).1
  have qw := quorum_iff.1 (h.valid w hw').1
  have nd (Q) : (G.members Q).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨i, iv, iw, hi⟩ : ∃ i ∈ G.members v.req.Q, i ∈ G.members w.req.Q ∧ i ∉ s.corrupt := by
    rcases hq with hb | hb
    · rw [hb v fv w fw]
      exact meet (nd _) (nd _) (fun _ => id) (fun _ => id) (by omega)
    · have := hb v fv
      have := hb w fw
      exact meet (nd _) (nd _) (e ▸ qv.2) qw.2 (by omega)
  obtain ⟨a, ha, ra, pa⟩ := (cv i iv).resolve_left hi
  obtain ⟨b, hb, rb, pb⟩ := (cw i iw).resolve_left hi
  have := h.record rec a ha b hb
  rw [ra, rb] at this
  exact this e (pa.trans pb.symm)

end Votes

theorem rulesGiveSingleUse : RulesGiveSingleUse := fun G E A hc => by
  refine Thr.Once.always_of_all ?_
  simp only [play, bind_eq, pure_eq]
  refine all_then fun kp => all_then fun lbl => all_then fun share => ?_
  have := Votes.inv_run E (D := fun _ _ => True) (k := kp.1) (pk := kp.2) (lbl := lbl) (share := share) ask
    (fun _ => all_of_forall (fun _ => trivial) _) (A kp.2 (E.leak share))
  rw [lift_id] at this
  exact this.bind fun r h => all_pure.2 (Votes.singleUse hc h fun _ _ _ _ => id)

end Faest.Static
