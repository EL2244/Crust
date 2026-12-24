import NunatakCores.Proof.Late.Room
/-! # The detached functionality as code over a store, with one cell for each item and one for each attempt -/
noncomputable section
namespace NunatakCores.Late
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α β γ : Type}

/-- Two maps of one draw. -/
theorem coupled_both {Rel : β → γ → Prop} (μ : PMF α) (f : α → β) (f' : α → γ) (h : ∀ a ∈ μ.support, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (μ.map f) (μ.map f') :=
  .of_joint (μ.map fun a => (f a, f' a)) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact h a ha

variable (p) in
inductive Cell | inl (y : Item p) | inr (a : Name)
variable (p) in
abbrev Cells := Cell p → PMF (Draw p)
variable (p) in
abbrev Code := Prog (Op (Cell p) (Draw p)) Op.Ans
/-- A nonce in a cell. -/
def asNonce (x : Nonce p) : Draw p := ⟨(x, fun _ => ⟨0, default⟩), 0, 0⟩
/-- A block in a cell. -/
def asCore (x : Core p) : Draw p := ⟨(⟨0, default, 0⟩, fun _ => x), 0, 0⟩
/-- The first cells. -/
def blank : Unit × Cells p := ((), fun _ => .pure (asNonce ⟨0, default, 0⟩))
/-- Reads a cell, and draws the reply. -/
def reads (i : Cell p) (k : Draw p → PMF γ) : Code p (γ × Unit) :=
  .ask (.get i) fun x => .draw (k x) fun y => .ret (y, ())
/-- Draws the reply, and sets a cell. -/
def sets (l : PMF γ) (i : Cell p) (law : γ → PMF (Draw p)) : Code p (γ × Unit) :=
  .draw l fun y => .ask (.put i (law y)) fun _ => .ret (y, ())
/-- A run of code on the store. -/
def run (late : Cell p → Prop) (x : Code p (γ × Unit)) (c : Cells p) : PMF (γ × Unit × Cells p) :=
  (lawWith (store late) x c).map fun r => (r.1.1, r.1.2, r.2)
theorem run_reads (late : Cell p → Prop) (i : Cell p) (k : Draw p → PMF γ) (c : Cells p) :
    run late (reads i k) c = (c i).bind fun x => (k x).map fun y => (y, (), update c i (.pure x)) := by
  simp only [run, reads, lawWith, store, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]
  rfl
theorem run_reads_pure (late : Cell p → Prop) {i : Cell p} (k : Draw p → PMF γ) {c : Cells p} {x : Draw p} (h : c i = .pure x) :
    run late (reads i k) c = (k x).map fun y => (y, (), c) := by
  rw [run_reads, h, PMF.pure_bind, ← h, update_eq_self]
theorem run_reads_map (late : Cell p → Prop) {i : Cell p} (k : Draw p → γ) {c : Cells p} {μ : PMF α} {f : α → Draw p}
    (h : c i = μ.map f) :
    run late (reads i fun x => .pure (k x)) c = μ.map fun a => (k (f a), (), update c i (.pure (f a))) := by
  rw [run_reads, h, PMF.bind_map]
  simp only [comp_def, PMF.pure_map]
  rfl
theorem run_sets_late (l : PMF γ) (i : Cell p) (law : γ → PMF (Draw p)) (c : Cells p) :
    run (fun _ => True) (sets l i law) c = l.map fun y => (y, (), update c i (law y)) := by
  simp only [run, sets, lawWith, store, if_true, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  rfl
theorem run_sets_early (l : PMF γ) (i : Cell p) (law : γ → PMF (Draw p)) (c : Cells p) :
    run (fun _ => False) (sets l i law) c =
      (l.bind fun y => (law y).map (y, ·)).map fun z => (z.1, (), update c i (.pure z.2)) := by
  simp only [run, sets, lawWith, store, if_false, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map, PMF.map_comp]
  rfl

variable (g : Bytes → Out) (key : Key)
/-- The draw of an attempt, given its cells. -/
def behindCells (A : Mat) (σ : Setting p) (own : Option (Vec 6 ℕ)) : PMF (Draw p) := p.fill own >>= σ.behind A
/-- An opening shows the true value under the true challenge alone. -/
def opening {β : Type} [Fintype β] [Nonempty β] (t : Try p) (c : Chal) (v : β) : PMF β := if t.chal = some c then .pure v else unif β
/-- The code. -/
def code : (x : Ask p) → Seen p → Unit → Code p (x.Shows × Unit)
  | .key, _, _ => pure (key.pub, ())
  | .nonce n v rest, _, _ => sets (unif _) (.inl (.nonce n)) fun y => (Birth.again ⟨v, rest, y⟩).map asNonce
  | .block b v, _, _ => sets (.pure ()) (.inl (.block b)) fun _ => (newCore v).map asCore
  | .enter a π R, s, _ => sets ((unif _).map p.cells) (.inr a) (behindCells key.1.2 (s.setting π R))
  | .showNonce n, _, _ => reads (.inl (.nonce n)) fun x => .pure x.items.1
  | .showBlock b, _, _ => reads (.inl (.block b)) fun x => .pure (x.items.2 b.2)
  | .spoil a, _, _ => reads (.inr a) fun x => .pure (x.items, x.dither)
  | .settle a msg ρ, s, _ => reads (.inr a) fun x =>
      .pure (x.top (s.tries a).setting ρ, chalOf g key.pub.pk msg (x.top (s.tries a).setting ρ))
  | .low a b c, s, _ => reads (.inr a) fun x => (opening (s.tries a) c (x.low key.2 (s.tries a).round.J c)).map (onSlot b)
  | .resp a c, s, _ => reads (.inr a) fun x => opening (s.tries a) c (x.resp key.2 c)
  | .release a, s, _ => reads (.inr a) fun x =>
      .pure (x.outcome key.2 (s.tries a).setting (s.tries a).round ((s.tries a).chal.getD 0)).2
theorem onStore_code (late : Cell p → Prop) (x : Ask p) (s : Seen p) (u : Unit × Cells p) :
    onStore late (code g key) x s u = run late (code g key x s ()) u.2 := rfl

/-- The answers that draw an attempt when it is settled or spoiled. -/
def lateAns : Answers p (Name → Outcome)
  | .key, _, O => .pure (key.pub, O)
  | .nonce .., _, O => (unif _).map (·, O)
  | .block .., _, O => .pure ((), O)
  | .enter .., _, O => (unif _).map fun d => (p.cells d, O)
  | .showNonce n, s, O => (s.births n).again.map (·, O)
  | .showBlock b, s, O => (newCore (s.named b)).map (·, O)
  | .spoil a, s, O => (behindCells key.1.2 (s.tries a).setting (s.tries a).own).map fun x => ((x.items, x.dither), O)
  | .settle a msg ρ, s, O => ((s.tries a).setting.real key.1.2 ((s.tries a).own.getD 0)).map fun x =>
      let c := chalOf g key.pub.pk msg (x.top (s.tries a).setting ρ)
      ((x.top (s.tries a).setting ρ, c), update O a (x.outcome key.2 (s.tries a).setting ρ c))
  | .low a b c, s, O => (opening (s.tries a) c (O a).1.2.1).map fun v => (onSlot b v, O)
  | .resp a c, s, O => (opening (s.tries a) c (O a).1.2.2).map (·, O)
  | .release a, _, O => .pure ((O a).2, O)

/-- A call that reads an attempt comes after its entry. -/
theorem entered_of_held {Q : ℕ} {s : Seen p} (w : s.Wf Q) {a : Name} (h : s.All a (.held a)) : (s.tries a).number ≠ none :=
  (w.held _ a (h _ (.inl rfl))).1
theorem entered_of_chal {Q : ℕ} {s : Seen p} (w : s.Wf Q) {a : Name} (h : (s.tries a).chal ≠ none) : (s.tries a).number ≠ none :=
  w.entered (w.settled a h).1
end NunatakCores.Late
