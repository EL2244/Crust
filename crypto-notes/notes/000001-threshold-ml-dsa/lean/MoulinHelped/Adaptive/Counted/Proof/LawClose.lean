import MoulinHelped.Adaptive.Counted.Proof.LawBase
import MoulinHelped.Adaptive.Counted.Proof.LawLined
/-! # Notes against the book: a round of four closes -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G} {y : Side G}

theorem par_close [Bad] (h : Fits y T C n b) (a : OnlineRun G) (l) (f : Outgoing G OutputShares) (s : State G) :
    Par (fun r r' => r.1 = r'.1.1 ∧ Fits r'.1.2 T C r.2 r'.2 ∧ r'.1.2.spoke = y.spoke)
      (Sim.close { a with log := l } f s n) ((close a f s y).serve Book.answer b) := by
  have mask : n.mask = y.notes.mask := by
    funext d v x; unfold Notes.mask; rw [h.masks, h.sums]; rfl
  have fits (e v) : Fits { y with extra := e, sums := v } T C { n with extra := e, sums := v } b :=
    ⟨h.nodup, h.count, h.coins, h.marks, h.passed, h.moved, h.once, h.clean, h.masks, rfl, h.sent, rfl⟩
  unfold Sim.close close
  dsimp only
  rcases a.transcript.task with _ | ⟨_, key, _⟩ | _ <;> try exact .ret ⟨rfl, h, rfl⟩
  simp only [serve_seq, serve_call, Book.answer, pure_bind, h.marks, mask, h.extra, h.sums]
  cases n.moved[a.own.1]? with
  | none => exact .ret ⟨rfl, h, rfl⟩
  | some v =>
    cases f.step <;> simp only [Option.map_some, Bool.false_eq_true, if_false, if_true, serve_seq, serve_up, serve_pure, pure_bind, bind_map_left] <;>
      try exact .then _ fun v => .ret ⟨rfl, fits _ _, rfl⟩
    exact .then _ fun _ => .then _ fun v => .ret ⟨rfl, fits _ _, rfl⟩
end MoulinHelped.Adaptive.Stored
