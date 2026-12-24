import Shamir.Spec.DeploymentPins
import Rep3.EndToEnd.Callers
/-! The theorems of Spec/DeploymentPins.lean. -/
namespace Faest.Shamir.E2E.Pins
open Rep3 (Output withHash)
open Rep3.E2E (fewerQ)
open Prog hiding pure bind
open List (finRange)
open Thr.Once
open Faest.Quantum
variable {D : Scenario} {G : Group}

theorem menusRun : MenusRun := fun D L job pk => by
  refine ⟨by cases job <;> rfl, fun h => ?_, fun h E σ x out => by simp only [Scenario.simulation, h]; rfl⟩
  have a : L.allows job = true := by
    cases job with
    | keyGen => rfl
    | presign b nonce => exact decide_eq_true (h b nonce rfl)
  exact ⟨a, ite_eq_left a, ite_eq_left a⟩

theorem ourMenuAllows : OurMenuAllows := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ _ h => decide_eq_true h⟩

theorem batchesExist : BatchesExist := fun D b nonce hs hf sub one le => by
  have len : D.G.t ≤ b.signers.length := by simpa using Rep3.E2E.Fixed.length_le hf sub
  have p : b.proper = true := by simp only [Batch.proper, decide_eq_true_eq, List.all_eq_true]; exact ⟨one, hf, hs, len, sub⟩
  refine ⟨p, fun i => ?_, fun q e c k h => ?_⟩
  · unfold Scenario.starting
    dsimp only
    rw [ite_eq_left ⟨p, by split <;> simp [le]⟩]; rfl
  · subst e
    have hQ := h _ List.mem_cons_self
    exact ⟨p, k, le, c, quorum_iff.2 hQ.2, h _ (by simp)⟩

theorem movesPassOn : MovesPassOn := fun D owner s job => by
  refine ⟨fun v => ⟨rfl, fun i => ?_⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun i ident h => ?_, fun b nonce i ident pk share started h k => ?_⟩
  · simp only [outputs, shown]; cases v.status i <;> exact ⟨rfl, rfl⟩
  · simp only [Scenario.parties]; rw [ite_eq_right (by simp [h])]; rfl
  · simp only [Scenario.parties, h, k]; rfl

theorem instancesAreReal : InstancesAreReal := fun D ⟨job, a, pk⟩ nets => always_of_all <| by
  cases a <;> first | exact ⟨_, rfl⟩ | exact all_then fun _ => ⟨_, rfl⟩

theorem signersAnswer : SignersAnswer := fun D owner s ses i pk share r pub msg hi hx hh ho hp => by
  have ready : D.ready owner s ses i = some (pk, pub.ch2) := by simp [Scenario.ready, hi, hx, hh, ho, hp]
  refine ⟨fun Q key hQ hq => always_of_all ?_, fun a m => ?_⟩
  · simp only [Scenario.parties, ready, bind_eq, pure_eq]
    rw [ite_eq_right (by simpa [hq, Group.members] using hQ)]
    exact all_then fun _ => all_then fun _ => ⟨rfl, rfl⟩
  · simp only [Scenario.parties, ready, bind_eq, pure_eq]
    refine congrArg _ (funext fun _ => ?_)
    split <;> rfl

theorem budgetsCount : BudgetsCount := fun _ _ =>
  ⟨fun _ h s => ⟨fun _ => fewerQ (h s), fewerQ (h s), fewerQ (h s)⟩, fun _ h s => ⟨fun _ => fewerQ (h s), fewerQ (h s), fewerQ (h s)⟩⟩

theorem requestsArePriced : RequestsArePriced := fun D M strong A qr η => by
  simp only [Scenario.bound, Rat.natCast_add, Nat.add_zero]; grind

theorem guessesAddUp : GuessesAddUp := fun G f x h => by
  unfold Adaptive.overGuesses
  generalize Adaptive.guesses G.n G.t = l at h
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih fun c m => h c (List.mem_cons_of_mem _ m), h a List.mem_cons_self, List.length_cons, Rat.natCast_add]; grind

theorem adaptivePlayIsTheGame : AdaptivePlayIsTheGame := fun _ _ _ => rfl

/-! ## The three rules -/

def Quorate (votes : List G.Vote) : Prop := ∀ v ∈ votes, G.isQuorum v.req.sid v.req.Q = true

theorem Quorate.rules {votes : List G.Vote} (h : Quorate votes) (c : List G.Party) : RulesHold c votes := fun few hc => by
  have h : Quorate (votes.filter (·.party ∉ c)) := fun v m => h v (List.mem_filter.1 m).1
  show G.singleUse { corrupt := c, votes := votes.filter (·.party ∉ c) } = true
  replace hc : ∀ sid, Coordinated (votes.filter (·.party ∉ c)) sid := hc
  generalize votes.filter (·.party ∉ c) = l at h hc ⊢
  refine decide_eq_true fun r hr r' hr' e => ?_
  obtain ⟨⟨v, hv, rfl⟩, cv⟩ := mem_complete.1 hr
  obtain ⟨⟨w, hw, rfl⟩, cw⟩ := mem_complete.1 hr'
  have mem {a} (ha : a ∈ l) (k : a.req.sid = w.req.sid) : a ∈ l.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨ha, decide_eq_true k⟩
  rcases hc w.req.sid with ha | ⟨once, hq⟩
  · exact ha v (mem hv e) w (mem hw rfl)
  have qv := quorum_iff.1 (h v hv)
  have qw := quorum_iff.1 (h w hw)
  have nd (Q) : (G.members Q).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨i, iv, iw, hi⟩ : ∃ i ∈ G.members v.req.Q, i ∈ G.members w.req.Q ∧ i ∉ c := by
    rcases hq with hb | hb
    · rw [hb v (mem hv e) w (mem hw rfl)]
      exact meet (nd _) (nd _) (fun _ => id) (fun _ => id) (by have := qw.1; omega)
    · have := hb v (mem hv e)
      have := hb w (mem hw rfl)
      exact meet (nd _) (nd _) (e ▸ qv.2) qw.2 (by omega)
  obtain ⟨a, ha, ra, pa⟩ := (cv i iv).resolve_left hi
  obtain ⟨b, hb, rb, pb⟩ := (cw i iw).resolve_left hi
  have := once a (mem ha (ra ▸ e)) b (mem hb (rb ▸ rfl)) (pa.trans pb.symm)
  rwa [ra, rb] at this

theorem quorate_step (owner q) (s : Memory D.G) (h : Quorate s.votes) : All (fun r => Quorate r.2.votes) (D.parties owner q s) := by
  cases q with
  | round1 ses i Q msg key =>
    simp only [Scenario.parties, bind_eq, pure_eq]
    split
    · exact h
    split
    · exact h
    next hq => exact all_then fun _ => all_then fun _ => List.forall_mem_cons.2 ⟨Classical.byContradiction fun e => hq (.inr e), h⟩
  | send | deliver => exact fun _ => h
  | join job =>
    cases job <;> simp only [Scenario.parties, bind_eq, pure_eq] <;> split
    · exact h
    · exact fun _ => h
    · exact all_then fun _ => fun _ => h
    · exact h
  | round2 =>
    simp only [Scenario.parties, bind_eq, pure_eq]
    split
    · exact h
    refine all_then fun _ => ?_
    split <;> exact h
  | sign => cases owner <;> exact h

theorem quorate_adaptive (owner q) (s : Adaptive.Game D.G) (h : Quorate s.memory.votes) :
    All (fun r => Quorate r.2.memory.votes) (Adaptive.oracles D (Adaptive.realBox D) owner q s) := by
  cases q with
  | call q => exact ((quorate_step (D := D.corrupting s.corrupt) owner q _ h).simulate _ _).bind fun _ h => h
  | corrupt | key => simp only [Adaptive.oracles]; split <;> first | exact h | exact fun _ => h

theorem rulesGiveSingleUse : RulesGiveSingleUse := fun D owner => by
  have nil : Quorate (G := D.G) [] := fun _ h => nomatch h
  have a {α} (A : Prog (Api D.G) α) : All (fun r => RulesHold D.corrupt r.2.votes) (A.simulate (D.parties owner) {}) :=
    (Prog.all_simulate (I := fun s : Memory D.G => Quorate s.votes) (quorate_step owner) A nil).mono fun _ h => h.rules _
  have b {α} (A : Prog (Adaptive.Requests D.G) α) :
      All (fun r => RulesHold r.2.corrupt r.2.memory.votes) (A.simulate (Adaptive.oracles D (Adaptive.realBox D) owner) {}) :=
    (Prog.all_simulate (I := fun s : Adaptive.Game D.G => Quorate s.memory.votes) (quorate_adaptive owner) A nil).mono fun _ h => h.rules _
  exact ⟨fun A => always_of_all (a A), fun _ A => Lift.always_sim A a, fun A => always_of_all (b A), fun _ A => Lift.always_sim A b⟩

end Faest.Shamir.E2E.Pins
