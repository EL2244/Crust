import SpongeProg.Done
import MoulinProg.Refine
/-! The entries that do not reach ML-KEM, on the stores of the program in which it asks oracles. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.JCode Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.Moulin.Ora
variable (O : Oracle) {W : Num → Com} {U : Setup} {o : Ops} {Q : SP} {e : Moulin.Entry}

def later : List Moulin.Entry := [.step, .begin, .phase, .close, .handed, .free, .assist]
/-- In state 1 they change nothing. -/
theorem idle_one (he : e ∈ later) (pub sec inp msg priv coins : Vec) (h : rd pub 0 = 1) {R : Events → Prop}
    (r : R [.commit (pub.toList, sec.toList), .reply [] []]) : (JCode.entry e).Gives O [pub, sec, inp, msg, priv, coins] R := by
  have z : pub.size ≠ 0 := fun c => by rw [rd_of_le (by omega)] at h; cases h
  simp only [later, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold JCode.entry <;> dsimp only
  · exact Step.refuses O _ _ _ _ _ _ (by omega) r
  · vc_start
    vc_call takes_other O (pub := pub) (by omega)
    vc_split
    · vc
      exact r
    · exact absurd h_j_takes hc
  · exact phase_idle O (find_other O (by omega)) r
  · vc_start
    vc_step 1
    · omega
    vc_step 2
    · vc; exact r
    · omega
  · vc_start
    vc_step 1
    · omega
    vc_step 2
    · vc; exact r
    · omega
  · exact free_idle O (find_other O (by omega)) (.inl rfl) r
  · vc_start
    vc_call takes_other O (pub := pub) (by omega)
    vc_split
    · vc
      exact r
    · exact absurd h_j_takes hc
theorem still_one (he : e ∈ later) (h1 : Q.rid = none) (h2 : Q.round = 1) (h3 : Q.phases = []) (inp msg : Bytes) :
    Spec.call o U Q e inp msg = still Q := by
  simp only [later, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Step.waits (by unfold stepPlan; rw [h1])
  · simp only [Spec.call, h1, ite_self]
  · exact (no_phase h3 ..).1
  · simp only [Spec.call, h1, ite_self]
  · have : ∀ t, handed o U Q t = still Q := fun t => if_pos fun c => by have := c.2.1; omega
    simp only [Spec.call, this, ite_self]
  · exact (no_phase h3 ..).2
  · simp only [Spec.call, h1, ite_self]

variable [Kit] {pub sec : Vec}
theorem state_old (h : State eng W U o Q pub sec) (n : rd pub 0 ≠ 1) : JPf.State eng W U o Q pub sec ∧ Done Q := by
  have k : ∀ {rid}, Keyed U Q rid pub sec → Done Q := fun k => .inl (by rw [k.rid_eq.1]; rfl)
  rcases h.1 with a | ⟨p, a | a | a | a⟩
  · exact ⟨⟨.inl a, h.2⟩, over_done o a.2.2⟩
  · exact absurd a.1 n
  · exact ⟨⟨.inr ⟨p, .inr (.inl a)⟩, h.2⟩, a.2.2.2.elim fun _ b => b.elim fun _ b => k b.1⟩
  · exact ⟨⟨.inr ⟨p, .inr (.inr (.inl a))⟩, h.2⟩, a.2.2.2.elim fun _ b => b.elim fun _ b => k b.1⟩
  · exact ⟨⟨.inr ⟨p, .inr (.inr (.inr a))⟩, h.2⟩, a.2.2.2.elim (fun b => b.2.elim fun _ b => k b.1) fun b => .inr b.1⟩
theorem state_new (h : JPf.State eng W U o Q pub sec) (d : Done Q) : State eng W U o Q pub sec :=
  ⟨h.1.imp_right fun a => ⟨a.1, .inr (a.2.resolve_left fun b => d.elim (by rw [b.2.2.2.fresh.1]; nofun) (by rw [b.2.1.alive.1]; nofun))⟩, h.2⟩
theorem later_call (hW : ∀ d, (W d).Fit) (T : Tied O o) (he : e ∈ later) (inp msg : Bytes) (s : Store) (bi : IsBytes inp) (bm : IsBytes msg) :
    let U := setup W hW; let l := marks O (JCode.entry e) [s.1, s.2, inp, msg, [], []]
    (Rep eng W U o none s → Idle (Rep eng W U o) s l) ∧ ∀ Q, Rep eng W U o (some Q) s → Acts W (Rep eng W U o) e s (call o U Q e inp msg) l := by
  have c := JPf.refines.call W hW O o T e (List.mem_cons_of_mem _ he) inp msg s bi bm
  have n : e ≠ .first := fun x => by rw [x] at he; exact absurd he (by decide)
  refine ⟨fun r => have a := c.1 r; ⟨a.1, a.2, a.3, a.4, a.5, a.6⟩, fun Q r => ?_⟩
  rw [call_old n]
  by_cases h : rd s.1.toArray 0 = 1
  · obtain ⟨-, -, -, g⟩ := ((r.1.resolve_left fun a => by omega).2).resolve_right fun a => by
      rcases a with a | a | a <;> have := a.1 <;> omega
    rw [still_one he g.fresh.1 g.fresh.2.2.2.2.1 g.fresh.2.2.2.2.2.1]
    exact Proc.Gives.marks (ins := [s.1, s.2, inp, msg, [], []]) (entry_fits ..) (idle_one O he _ _ _ _ _ _ h (acts_still r))
  · obtain ⟨x, d⟩ := state_old r h
    have a := c.2 Q x
    exact ⟨a.1, a.2, a.3, a.4, a.5, a.6, state_new a.7 (done_call d n inp msg), a.8⟩
end Threshold.JPf.Ora
