import Lang.EraseDef
import Lang.Trace
/-! Trees that rebuild a seen trace from its marks, and bounds on their queries. -/
namespace MlDsa.Lang

/-- feed under an oracle function -/
def Sim.feedO (O : Oracle) (T : Sim) (l : Seen) : Seen × Sim := Id.run (T.feed (fun q => pure (O q)) l)
def Seen.marks (t : Seen) : Seen := t.filter fun e => !e.isLeak
/-- The tree rebuilds t from the events of t that are no leakage. -/
def Sim.Follows (O : Oracle) (T : Sim) (t : Seen) : Prop := (T.feedO O t.marks).1 = t

variable {O : Oracle}
@[simp] theorem feedO_done (l : Seen) : Sim.done.feedO O l = ([], .done) := by cases l <;> rfl
@[simp] theorem feedO_ask (q : XQ) (k : Chunk → Sim) (l : Seen) : (Sim.ask q k).feedO O l = (k (O q)).feedO O l := by
  cases l <;> rfl
@[simp] theorem feedO_leak (e : Leak) (k : Sim) (l : Seen) :
    (Sim.leak e k).feedO O l = (e.ev :: (k.feedO O l).1, (k.feedO O l).2) := by cases l <;> rfl
@[simp] theorem feedO_mark_nil (k : Ev → Sim) : (Sim.mark k).feedO O [] = ([], .mark k) := rfl
@[simp] theorem feedO_mark_cons (k : Ev → Sim) (x : Ev) (l : Seen) :
    (Sim.mark k).feedO O (x :: l) = (x :: ((k x).feedO O l).1, ((k x).feedO O l).2) := rfl
@[simp] theorem Leak.isLeak_ev (e : Leak) : e.ev.isLeak = true := by cases e <;> rfl

theorem Seen.marks_cons (x : Ev) (t : Seen) :
    Seen.marks (x :: t) = if x.isLeak then Seen.marks t else x :: Seen.marks t := by
  simp only [Seen.marks, List.filter_cons]; cases x.isLeak <;> rfl

/-- At most n queries along every path. -/
def Sim.Asks : Sim → Nat → Prop
  | .done, _ => True
  | .ask _ k, n => 1 ≤ n ∧ ∀ y, (k y).Asks (n - 1)
  | .leak _ k, n => k.Asks n
  | .mark k, n => ∀ x, (k x).Asks n
theorem Sim.Asks.mono {T : Sim} {n n' : Nat} (h : T.Asks n) (hn : n ≤ n') : T.Asks n' := by
  induction T generalizing n n' with
  | done => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 hn, fun y => ih y (h.2 y) (by omega)⟩
  | leak e k ih => exact ih h hn
  | mark k ih => exact fun x => ih x (h x) hn
end MlDsa.Lang
