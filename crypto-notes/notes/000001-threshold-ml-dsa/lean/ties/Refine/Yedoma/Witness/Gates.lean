import Refine.Yedoma.Witness.Laws
import Refine.Yedoma.Proof.Batch
/-! # A batch of one gate runs on the engine of nets -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust yedoma Classical
open Refine.SeedEngine (Fit)
attribute [local instance] engine

theorem laws : Laws sight := ⟨builds, serves, passes⟩
/-- The order of one gate. -/
def gate : Order := ⟨0#u32, [], [], [], 1⟩
theorem gate_formed : gate.Formed := ⟨by decide, by simp [gate], by simp [gate, Order.named], by simp [gate, Order.named, Order.carried]⟩
theorem gate_fits (p : Profile) : gate.Fits p [] := ⟨by simp [gate], [], by simp [gate, Order.named, Order.known], by simp [gate]⟩

/-- With no part and no attempt, no slot holds a lot, so all slots keep one time. -/
theorem gate_steady {p b r b'} (e : Program.whole p gate [] b = some (r, b')) : r ≠ none := by
  unfold Program.whole at e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨⟨all, d⟩, _, ea, e⟩ := run_bind.1 e
  obtain rfl : all = [] := by
    refine foldlM_keeps (fun _ a _ => a.1 = []) ea rfl fun i _ a s b t ha e => ?_
    obtain ⟨⟨l, d⟩, _, el, e⟩ := run_bind.1 e
    have : l.lots = [] := by
      unfold Program.sources at el
      have : lotsIn p gate (List.range p.slots)[i] = ([], 0) := by simp [lotsIn, gate, share]
      simp only [this] at el
      obtain ⟨_, _, -, el⟩ := run_bind.1 el
      obtain ⟨_, _, -, el⟩ := run_bind.1 el
      obtain ⟨_, _, -, el⟩ := run_bind.1 el
      obtain ⟨_, _, -, el⟩ := run_bind.1 el
      obtain ⟨_, _, -, el⟩ := run_bind.1 el
      cases el; rfl
    cases e; simpa [this] using ha
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, ed, e⟩ := run_bind.1 e
  cases ed
  simp only [if_true] at e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  obtain ⟨_, _, -, e⟩ := run_bind.1 e
  cases e; nofun

/-- The engine accepts its program. -/
theorem gate_plan {p : Profile} {t U} (hp : p.Valid) (ht : p.Fits t) (hm : card U = p.m) : ∃ L n R, Layout.new p t U gate [] = some (.ok (L, n, R)) ∧
    n.terms = t ∧ n.parties.preparers = U ∧ n.parties.outsiders = 0#u32 ∧ n.run = false ∧
      n.guards = p.guarding (guardsOf gate.online U) := by
  unfold Layout.new
  rw [if_pos ⟨hp, ht, hm, gate_fits p⟩]
  have V : Values := ⟨0, 0, 0, 0, 0, 0, 0⟩
  obtain ⟨b, e, u, h, rfl, u2, u3, u4, u5⟩ := holds_begin (V := V) (U := U) (G := guardsOf gate.online U) builds hp ht
    (by have := hp.sizes; omega)
  obtain ⟨r, b', u', e', h', a, -⟩ := whole_gives (V := V) (u := u) ⟨builds, serves, Proof.dealBuilt, Proof.piecesReturn⟩ hp gate_formed (gate_fits p)
    nofun ht (by rw [u2]; rfl) hm (by rw [u2]; rfl) u3 b ⟨h, u4⟩ (show 1000000000 ≤ room - u.size by simp only [room]; omega)
  obtain ⟨L, rfl⟩ := Option.ne_none_iff_exists'.1 (gate_steady e')
  have w := a.grows.within
  obtain ⟨-, ⟨en, -, -, -, z⟩, S, -⟩ := h'.1
  have run : u'.net.run = false := w.run.trans (Prod.mk.inj u3).1
  have few : b'.program.rounds < 4294967296 := by
    have := S.small; simp only [Prog.rounds, z.1 run, en, room] at *; omega
  refine ⟨L, u'.net, b'.program.rounds, ?_, w.terms, congrArg (·.preparers) (w.2.1.trans u2),
    congrArg (·.outsiders) (w.2.1.trans u2), run, w.guards.trans (Prod.mk.inj u3).2⟩
  simp [Option.mem_def.1 e, e', Build.finish, Engine.program_finish, Prog.plan, en, run, few, outcome, Except.map]

/-- A reply is taken and the next message sent, whatever the reply is. -/
theorem step_goes {p o G k reply} {b : Batch} (g : b.Good sight p o) (run : b.run.net.run = false) (s : b.run.stage = .joined ∨ b.run.stage = .sent) :
    ∃ m b', Batch.step G k reply b = some (.ok m, b') ∧ b'.run.net = b.run.net ∧ b'.run.rounds = b.run.rounds ∧
      b'.run.done = (if b.run.stage = .sent then b.run.done + 1 else b.run.done) ∧ (b'.run.stage = .sent ∨ b'.run.stage = .verdict) := by
  obtain ⟨x, U, carried, hr, st, -, -, hme, -, -, h0, H⟩ := g
  obtain rfl : b.run = x := hr.1
  obtain ⟨x', et, hr', e1, e2, e3, e4, e5, H'⟩ : ∃ x' : Seen, Play.take k reply b.run = some (.ok (), x') ∧ sight.Runs x' x' ∧ x'.net = b.run.net ∧
      x'.me = b.run.me ∧ x'.stage = .ready ∧ x'.rounds = b.run.rounds ∧
      x'.done = (if b.run.stage = .sent then b.run.done + 1 else b.run.done) ∧ b.mind.Holds (· < x'.done) := by
    obtain ⟨-, h1, h2, h3, h4, -⟩ := hr
    rcases s with s | s
    · exact ⟨{ b.run with stage := .ready }, by simp [Play.take, Engine.run_take, answers, s, outcome], ⟨rfl, h1, h2, h3, nofun, by simp⟩, rfl, rfl, rfl,
        rfl, by simp [s], H.lists, H.carried, by simp [h0 s], fun h => H.gates (.inr (by simpa [h0 s] using h))⟩
    · exact ⟨{ b.run with stage := .ready, done := b.run.done + 1 }, by simp [Play.take, Engine.run_take, answers, s, outcome],
        ⟨rfl, h1, h2, h4 s, nofun, by simp⟩, rfl, rfl, rfl, rfl, by simp [s], H.lists, H.carried,
        fun h => H.new ⟨by simp [s], by simpa using Nat.le_of_lt_succ h⟩,
        fun h => H.gates (h.imp_left fun h => ⟨by simp [s], by simpa using Nat.le_of_lt_succ h⟩)⟩
  obtain ⟨m, r1, ew, hr1, -⟩ := Proof.Batch.work_stays ⟨⟨builds, serves⟩, ⟨Proof.dealPlayed, Proof.piecesReturn, Proof.layoutReturns, Proof.repliesReturn⟩,
    e1 ▸ st, e2 ▸ hme⟩ G.A e3 H' x' hr'
  obtain rfl : r1 = x' := hr1.1
  refine ⟨[], ⟨{ r1 with stage := if r1.done = r1.rounds then .verdict else .sent }, m⟩, ?_, e1, e4, e5, by dsimp only; split <;> simp⟩
  have es : Play.send k r1 = some (.ok [], { r1 with stage := if r1.done = r1.rounds then .verdict else .sent }) := by
    have : r1.net.run = false := e1 ▸ run
    exact run_map.2 ⟨.Ok (.new U8), _, by simp [answers, Engine.run_send, e3, this]; rfl, by simp [outcome, Play.bytesOf]⟩
  simp [Batch.step, et, ew, es]

end Refine.Yedoma.Witness
