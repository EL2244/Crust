import MoulinUnaided.Statement.Consistent
import MoulinUnaided.Proof.Many.Looks
import MoulinUnaided.Proof.Core.AlgebraGroup
/-! # A control for agreement: a resource that names any session -/
noncomputable section
namespace MoulinUnaided.Witness.Unfit
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Many
open IdealSigner (Oracle)

def caps : Caps := ⟨1, 0, 0, 1⟩
/-- The scheme over a resource that also names a resharing whose old parties are all corrupt. -/
abbrev loose : Scheme τ Oracle Oracle.Answer := Protocol.onBoard { protocol caps with ideal := fun bad c x z => match x with
  | .name sid t N => pure ((), { z.1 with named := update z.1.named sid (t, N) }, z.2)
  | .fetch sid t new => (protocol caps).ideal bad c (.fetch sid t new) z }
def old (k : Key) : Holding τ := ⟨k, 1, {1}, 0⟩
def new : Committee τ := ⟨2, {1, 2}, 0⟩
def task (k : Key) : Task := .reshare 0 (old k) {1} new
def first : List In := [.seed 0, .sums 0 0 0]
def last : List In := .opened 0 0 0 :: .go :: .go :: first
def move (x : Move loose) : Prog (Move loose) Move.Reply Unit := (fun _ => ()) <$> call x
/-- Party 1 is corrupt. It hands the honest party 2 a share under any key `k`, which no key generation made. -/
def handout (k : Key) : Adversary loose Unit := fun _ => do
  move (.ideal none (.inl (.name 0 (task k) ⟨0, 0, 0, 0, 0, 0, 0⟩)))
  move (.step 2 0 (.inl (.reshare (old k) new (.reshare 0 0 {1} true))))
  move (.ideal none (.inr (.inr (.offer 2 none (Place.at ⟨0, task k, none, first⟩))))); move (.step 2 0 (.inr (.view first)))
  move (.ideal none (.inr (.inr (.offer 2 none (Place.at ⟨0, task k, none, last⟩))))); move (.step 2 0 (.inr (.view (.listed 0 :: last))))
/-- **Without the refusal of unfit committees, agreement fails** for certain. -/
def Fails : Prop := ∀ k, (capped loose caps).adv (.random Oracle.law) {1}
  (fun _ g => pure (Disagree (capped loose caps) g.log g.state fun _ _ => True)) (handout k) = 1

abbrev bad (i : ℕ) : Prop := i = 1
def kind : Kind Pair := ⟨fun _ _ s => s, fun _ _ s => s, fun sid t N z => ({ z.1 with named := update z.1.named sid (t, N) }, z.2)⟩
/-- The log holds no key generation and no request. -/
def Plain (w : Log loose) : Prop := w.Corrupt = bad ∧ ∀ i n c, w.Started i n c → ∃ h d a, c = .reshare h d a
theorem steps {c : Config loose} (h : Plain c.log) {x} (hx : (∃ h d a, x = .inl (.reshare h d a) ∧ ∀ t, ¬ c.log.Started 2 0 t) ∨ x.isRight)
    {P : Machine → World Pair → Prop} (l : Leaves (fun r => P r.1.2 r.2) (((c.state 2).step 2 0 x).serve (host kind caps bad 2) c.shared)) :
    Leaves (fun r => Plain r.2.log ∧ P (r.2.state 2) r.2.shared) ((move (.step 2 0 x)).serve (capped loose caps).answer c) := by
  have link : (loose.step 2 0 x () (c.state 2)).serve (loose.link bad 2) c.shared = ((c.state 2).step 2 0 x).serve (host kind caps bad 2) c.shared := by
    refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun y s => ?_))
    rcases y with (y | y) | y
    · exact (serve_call ..).trans rfl
    · cases y; exacts [rfl, (serve_call ..).trans rfl]
    · exact congrArg Prog.ret (if_neg (show ¬ bad 2 by decide))
  have none : attempts (fun y => x = .inl y ∨ ∃ i n, c.log.Started i n y) = ∅ := Set.eq_empty_of_forall_notMem <| by
    rintro _ ⟨_, _, _, rfl | ⟨i, n, e⟩⟩
    · rcases hx with ⟨_, _, _, ⟨⟩, _⟩ | ⟨⟨⟩⟩
    · obtain ⟨_, _, _, ⟨⟩⟩ := h.2 i n _ e
  rw [move, serve_map, serve_call, Model.answer, h.1, if_pos ⟨by decide, by simp [capped, none], fun e => by
    rcases hx with ⟨_, _, _, _, a⟩ | a; exacts [a, by cases x <;> contradiction]⟩]
  refine Leaves.map _ fun () => ?_
  show Leaves _ (Prog.bind (Prog.serve (loose.link bad 2) (loose.step 2 0 x () (c.state 2)) c.shared) _)
  rw [link]
  refine l.bind fun r p => ⟨⟨corrupt_add.trans h.1, fun i n y e => (started_add.1 e).elim (h.2 i n y) ?_⟩, by simpa only [update_self] using p⟩
  rintro ⟨-, -, rfl⟩
  rcases hx with ⟨_, _, _, ⟨⟩, _⟩ | ⟨⟨⟩⟩; exact ⟨_, _, _, rfl⟩
theorem ideal {c : Config loose} (h : Plain c.log) {y v} (a : loose.ideal bad none y c.shared = pure v) :
    (move (.ideal none y)).serve (capped loose caps).answer c = pure ((), ⟨c.log, c.state, v.2⟩) := by
  rw [move, serve_map, serve_call, ideal_yes h.1 (by simp) a]; rfl
theorem passes {B : Board rounds} {k L} (h : B.leave 2 = some (Place.at ⟨0, task k, none, L⟩)) :
    (B.act bad 2 (.passes (Place.at ⟨0, task k, none, L⟩))).1 := by
  have e : honest bad {1} = ∅ := by ext; simp [honest]
  have : B.Passes bad (Place.at ⟨0, task k, none, L⟩) := ⟨0, by simp [Board.check, Channels.total, Place.at, task, Task.S, e], by simp only [Place.at, task, Task.S, e]; nofun⟩
  simp only [Board.act, h, this, and_self, if_true]
theorem set_runs (m : Machine) (r) : (m.set 0 r).runs 0 = r := by simp only [Machine.set, update_self]
theorem store_stored (m : Machine) (x) : (m.store 0 0 x).stored 0 = some x := by simp only [Machine.store, update_self]
theorem fails : Fails := fun k => by
  have all : Leaves (fun p => p) ((capped loose caps).game {1}
      (fun _ g => pure (Disagree (capped loose caps) g.log g.state fun _ _ => True)) (handout k)) := by
    refine fun s => Leaves.bind (P := fun r => Plain r.2.log ∧ ∃ x, (r.2.state 2).stored 0 = some x) ?_ ?_
    swap
    · rintro ⟨_, c⟩ ⟨p, x, st⟩
      refine .inr ⟨0, _, ⟨2, x, p.1 ▸ by decide, st, rfl⟩, .inr fun ⟨_, ⟨i, n, _, e, _⟩, _⟩ => ?_⟩
      obtain ⟨_, _, _, ⟨⟩⟩ := p.2 i n _ e
    have p₀ : Plain ⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩ := ⟨funext fun _ => by simp [Log.Corrupt], by simp [Log.Started]⟩
    show Leaves _ (Prog.serve _ (handout k ((), fun _ => none)) _)
    rw [handout, serve_seq, ideal p₀ rfl, pure_bind, serve_seq]
    refine Leaves.bind (steps (P := fun m z => m.runs 0 = some (.joining 0 (task k) ⟨k, new⟩ false) ∧ z.1.1.may bad 2 0 (task k) true = some ⟨0, 0, 0, 0, 0, 0, 0⟩)
      (by exact p₀) (.inl ⟨_, _, _, rfl, by simp [Log.Started]⟩) ?_) ?_
    · exact ⟨set_runs .., by simp [Prep.may, Prep.empty, task, Task.receivers, new]⟩
    rintro ⟨_, c⟩ ⟨p, run, may⟩
    rw [serve_seq, ideal p rfl, pure_bind, serve_seq]
    refine Leaves.bind (steps (P := fun m _ => m.runs 0 = some (.joining 0 (task k) ⟨k, new⟩ true)) (by exact p) (.inr (by rfl)) ?_) ?_
    · simp only [Machine.step]; erw [show (c.state 2).runs 0 = _ from run]
      show Leaves _ (Prog.serve _ (if (Board.act bad 2 (.passes _) _).1 then _ else _) _)
      rw [if_pos (passes (by simp [Board.look, first]))]
      show Leaves _ (Prog.bind (_ <$> (Prep.may _ bad 2 0 (task k) true).elim _ _) _)
      rw [may]
      cases c.shared.1.1.drawn 0
      exacts [fun _ _ _ => set_runs .., fun _ => set_runs ..]
    rintro ⟨_, c⟩ ⟨p, run⟩
    rw [serve_seq, ideal p rfl, pure_bind]
    refine steps (P := fun m _ => ∃ x, m.stored 0 = some x) (by exact p) (.inr (by rfl)) ?_
    simp only [Machine.step]; erw [show (c.state 2).runs 0 = _ from run]
    show Leaves _ (Prog.serve _ (if (Board.act bad 2 (.passes _) _).1 then _ else _) _)
    rw [if_pos (passes (by simp [Board.look, first, last]))]
    intro g
    show Leaves _ (Prog.serve _ (if Conforms _ _ _ _ _ then _ else _) _)
    have ok (w) : Conforms new w 0 (dqOf 0 0) 0 := fun j => ⟨0, WithBot.bot_lt_coe _, by simp [dqOf, weigh, KeyVec.s1_zero], by simp⟩
    rw [if_pos (ok _)]
    exact ⟨_, store_stored ..⟩
  rw [Model.adv, Env.Pr, (PMF.apply_eq_one_iff ..).2, ENNReal.toReal_one]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun p hp => eq_true ?_⟩
  obtain ⟨s, -, hp⟩ := (PMF.mem_support_bind_iff ..).1 hp
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hp
  exact lawWith_leaves all _ r hr
end MoulinUnaided.Witness.Unfit
