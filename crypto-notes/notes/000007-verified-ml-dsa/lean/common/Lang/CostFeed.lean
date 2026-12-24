import Lang.CostErase
import Lang.CostBudget
/-! Feeding the erased tree, as a program over the oracles: value and budget. -/
namespace MlDsa.Lang
open Skel
universe u v

theorem MRel.feed {m : Type → Type u} {n : Type → Type v} [Monad m] [Monad n] (M : MRel m n) {ask : XQ → m Chunk}
    {ask' : XQ → n Chunk} (ha : ∀ q, M.R (ask q) (ask' q)) (T : Sim) (l : Seen) : M.R (T.feed ask l) (T.feed ask' l) := by
  induction T generalizing l with
  | done => cases l <;> exact M.pure _
  | ask q k ih => cases l <;> exact M.bind (ha q) fun y => ih y _
  | leak e k ih => cases l <;> exact M.bind (ih _) fun _ => M.pure _
  | mark k ih =>
    cases l with
    | nil => exact M.pure _
    | cons x l => exact M.bind (ih x l) fun _ => M.pure _

theorem Graded.feed {m : Type → Type u} [Monad m] (M : Graded m) {ask : XQ → m Chunk}
    (ha : ∀ q, M.G 1 (ask q) fun _ => True) {T : Sim} {n : Nat} (h : T.Asks n) (l : Seen) :
    M.G n (T.feed ask l) fun r => r.2.Asks n := by
  induction T generalizing n l with
  | done => cases l <;> exact M.mono (M.pure (P := fun r : Seen × Sim => r.2.Asks n) trivial) (Nat.zero_le _) fun _ h => h
  | ask q k ih =>
    have := fun l => M.mono (M.bind (ha q) fun y _ => ih y (h.2 y) l) (show 1 + (n - 1) ≤ n by have := h.1; omega)
      fun r (hr : r.2.Asks (n - 1)) => hr.mono (Nat.sub_le n 1)
    cases l <;> exact this _
  | leak e k ih => cases l <;> exact M.bind (b := 0) (ih h _) fun _ hr => M.pure hr
  | mark k ih =>
    cases l with
    | nil => exact M.mono (M.pure (P := fun r : Seen × Sim => r.2.Asks n) h) (Nat.zero_le _) fun _ h => h
    | cons x l => exact M.bind (b := 0) (ih x (h x) l) fun _ hr => M.pure hr

variable {Q A : Type} {ask : XQ → Prog Q A Chunk}

/-- If the oracle of the tree is answered as by O', the feed gives its value under O'. -/
theorem feed_gives {O : Q → A} {O' : Oracle} (ha : ∀ q, Gives O (ask q) (O' q)) (T : Sim) (l : Seen) :
    Gives O (T.feed ask l) (T.feedO O' l) :=
  MRel.feed (m := Prog Q A) (n := Id)
    { R := fun {α} x (y : α) => Gives O x y, pure := fun _ => rfl, bind := fun hx hf => Gives.bind hx (hf _) } ha T l

theorem feed_within (ha : ∀ q, Within (ask q) 1 fun _ => True) {T : Sim} {n : Nat} (h : T.Asks n) (l : Seen) :
    Within (T.feed ask l) n fun r => r.2.Asks n := gradedProg.feed ha h l

/-- The feed as a program over the two hash functions. -/
def Sim.feedP (T : Sim) (l : Seen) : Orc (Seen × Sim) := T.feed (fun q => Prog.ask q .ret) l
theorem feedP_gives (O : Oracle) (T : Sim) (l : Seen) : Gives O (T.feedP l) (T.feedO O l) :=
  feed_gives (ask := fun q => Prog.ask q .ret) (fun _ => rfl) T l
theorem feedP_within {T : Sim} {n : Nat} (h : T.Asks n) (l : Seen) : Within (T.feedP l) n fun r => r.2.Asks n :=
  feed_within (ask := fun q => Prog.ask q .ret) (fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩) h l
theorem feedP_budget {T : Sim} {n : Nat} (h : T.Asks n) (l : Seen) : (T.feedP l).Budget (fun _ => 1) n := (feedP_within h l).budget

end MlDsa.Lang
