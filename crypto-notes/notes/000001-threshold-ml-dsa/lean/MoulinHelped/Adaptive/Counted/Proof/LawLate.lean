import MoulinHelped.Adaptive.Counted.Proof.LawBase
/-! # Notes against the book: the steps after the commit point -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G} {u : Side G}

theorem Fits.bump (h : Fits u T C n b) {no : ℕ} {y : Moved G} (e : n.moved[no]? = some y) (v : OutputShares) :
    Fits u T C { n with moved := n.moved.set no { y with total := y.total + v, secret := y.secret + v } } { b with
      marks := update b.marks no ((b.marks no).map fun y => { y with total := y.total + v, secret := y.secret + v }) } := by
  have l := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨h.nodup, h.count, h.coins, fun i => ?_, (List.length_set ..).trans h.passed, fun i I x p w => ?_, h.once, h.clean, h.masks, h.sums,
    h.sent, h.extra⟩ <;> by_cases q : no = i
  · subst q; simp only [update_self, h.marks, e, List.getElem?_set_self l, Option.map_some]
  · simp only [update_of_ne (Ne.symm q), h.marks, List.getElem?_set_ne q]
  · subst q
    obtain rfl := Option.some.inj ((List.getElem?_set_self l).symm.trans w)
    exact h.moved _ I y p e
  · exact h.moved i I x p ((List.getElem?_set_ne q).symm.trans w)
theorem mirrors_ahead [Bad] (a : OnlineRun G) (x : Step) (s : State G) : Mirrors (Fits u T C) (Sim.ahead a x s) (ahead a x s) fun _ => Fits u T C := fun n b h => by
  unfold Sim.ahead ahead
  rcases a.transcript.task with _ | ⟨_, key, _⟩ | _ <;> try exact .ret ⟨rfl, h⟩
  simp only [serve_seq, serve_call, Book.answer, pure_bind, h.marks]
  cases e : n.moved[a.own.1]? with
  | none => exact .ret ⟨rfl, h⟩
  | some y =>
    cases x <;> simp only [Option.map_some, Bool.false_eq_true, if_false, if_true, serve_seq, serve_up, serve_call, serve_pure, Book.answer,
      pure_bind, bind_map_left] <;> try exact .then _ fun v => .ret ⟨rfl, h.bump e v⟩
    exact .then _ fun _ => .then _ fun v => .ret ⟨rfl, h.bump e v⟩
variable (D : Finset (Party G))
theorem mirrors_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Mirrors (Fits u T C) (State.settle (Sim.hooksAt D) c p s) (State.settle (@hooks G (Bad.of D)) c p s) fun _ => Fits u T C := by
  induction p generalizing s with
  | done x => exact .pure fun _ _ => id
  | fail => exact .pure fun _ _ => id
  | send f k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact .pure fun _ _ => id
    | some r => exact (@mirrors_ahead G T C u (Bad.of D) r f.step s).bind fun _ => .pure fun _ _ => id
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact .pure fun _ _ => id
    | some r => exact (Mirrors.up _).bind fun y => ih y.1 y.2
theorem mirrors_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) :
    Mirrors (Fits u T C) (State.open (Sim.hooksAt D) c ts msg s) (State.open (@hooks G (Bad.of D)) c ts msg s) fun _ => Fits u T C := by
  simp only [State.open]
  split
  · split
    · split_ifs
      exacts [.map _ (mirrors_settle D _ _ _), .pure fun _ _ => id]
    · exact .pure fun _ _ => id
  · exact .pure fun _ _ => id
theorem mirrors_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) :
    Mirrors (Fits u T C) (State.peek (Sim.hooksAt D) a s p) (State.peek (@hooks G (Bad.of D)) a s p) fun _ => Fits u T C := by
  induction p with
  | ask x k ih => exact (Mirrors.up _).bind fun y => ih y.1
  | _ => exact .pure fun _ _ => id
/-- The moves that play a round of four. -/
def Rounded : Move G → Prop | .online (.fastSign ..) | .online (.fastNext ..) => True | _ => False
variable [Bad]
theorem mirrors_enter (e : Entry G) (s : State G) :
    Mirrors (Fits u T C) (State.enter (Sim.hooksAt D) e s) (State.enter (@hooks G (Bad.of D)) e s) fun _ => Fits u T C := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> exact mirrors_settle D _ _ _
theorem mirrors_online (x : OnlineMove G) (long : ¬ Rounded (.online x)) (s : State G) :
    Mirrors (Fits u T C) (State.answer (Sim.hooksAt D) x s) (State.answer (@hooks G (Bad.of D)) x s) fun _ => Fits u T C := by
  cases x with
  | ora z => exact .map _ (.up _)
  | look => exact .pure fun _ _ => id
  | next i r p =>
    simp only [State.answer]
    split
    · split
      · next y _ => cases y; exacts [.pure fun _ _ => id, mirrors_settle D _ _ _]
      · exact .pure fun _ _ => id
    · exact .pure fun _ _ => id
  | sign i ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs <;> first | exact mirrors_settle D _ _ _ | exact .pure fun _ _ => id
      · exact .pure fun _ _ => id
    · exact .pure fun _ _ => id
  | peek i r =>
    simp only [State.answer]
    split
    exacts [.map _ (mirrors_peek D _ _ _), .pure fun _ _ => id]
  | _ => exact (long trivial).elim
end MoulinHelped.Adaptive.Stored
