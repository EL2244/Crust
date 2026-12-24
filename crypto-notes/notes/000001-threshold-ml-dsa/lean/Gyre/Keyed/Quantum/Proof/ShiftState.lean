import Gyre.Keyed.Quantum.Proof.ShiftLook
/-! # The shifted state, and code that reads nothing hidden

A process of the shifted run differs from the process of the run only in the keys that it holds. Code whose reads and calls
touch no hidden value runs alike on both tables. The claims of ShiftClaims split the moves of honest code: a test, a
dealing, and every other move. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

section State
variable (δ : Shift p)
/-- The parties' state in the shifted run. -/
def Shift.state (s : State p π) : State p π := { s with procs := s.procs.map δ.proc }
theorem Shift.mem_state (m : Mem p π) : (δ.mem m).state = δ.state m.state := rfl
theorem Shift.proc_of_none {x : Proc p π} (h : x.batch = none) : δ.proc x = x := by unfold Shift.proc; rw [h]
theorem Shift.proc_of_some {x : Proc p π} {b : Batch p π} (h : x.batch = some b) :
    δ.proc x = { x with out := fun l => x.out l + δ.D b.sid x.party l, keys := fun i => (x.keys i).map (· + δ.D b.sid i x.party) } := by
  unfold Shift.proc; rw [h]
@[simp] theorem Shift.proc_party (x : Proc p π) : (δ.proc x).party = x.party := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_batch (x : Proc p π) : (δ.proc x).batch = x.batch := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_seen (x : Proc p π) : (δ.proc x).seen = x.seen := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_halted (x : Proc p π) : (δ.proc x).halted = x.halted := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_own (x : Proc p π) : (δ.proc x).own = x.own := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_said (x : Proc p π) : (δ.proc x).said = x.said := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_objected (x : Proc p π) : (δ.proc x).objected = x.objected := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_points (x : Proc p π) : (δ.proc x).points = x.points := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_job (x : Proc p π) : (δ.proc x).job = x.job := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_task (x : Proc p π) : (δ.proc x).task = x.task := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_key (x : Proc p π) : (δ.proc x).key = x.key := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_s1 (x : Proc p π) : (δ.proc x).s1 = x.s1 := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_nonce (x : Proc p π) : (δ.proc x).nonce = x.nonce := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_spare (x : Proc p π) : (δ.proc x).spare = x.spare := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_coins (x : Proc p π) : (δ.proc x).coins = x.coins := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_mine (x : Proc p π) : (δ.proc x).mine = x.mine := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_approved (x : Proc p π) : (δ.proc x).approved = x.approved := by unfold Shift.proc; split <;> rfl
theorem Shift.state_get (s : State p π) (n : ℕ) : (δ.state s).procs[n]? = (s.procs[n]?).map δ.proc := by
  simp [Shift.state]
theorem Shift.mem_shown (m : Mem p π) (sid : Digest) (i l : Party p) : (δ.mem m).Shown sid i l ↔ m.Shown sid i l := by
  simp only [Mem.Shown, Shift.mem, List.mem_map]
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, h1, h2⟩, h3⟩; exact ⟨⟨x, hx, by simpa using h1, by simpa using h2⟩, h3⟩
  · rintro ⟨⟨x, hx, h1, h2⟩, h3⟩; exact ⟨⟨δ.proc x, ⟨x, hx, rfl⟩, by simpa using h1, by simpa using h2⟩, h3⟩
end State

attribute [local irreducible] column
section Plain
/-- Points whose reads touch no hidden value. -/
def PlainIn : In p π → Prop | .coin _ | .hash _ | .nonce .. => True | _ => False
/-- Calls of the service that read no uniform link key. -/
def PlainSvc : Service p.N π → Prop | .link .. | .decaps .. => False | _ => True
/-- Honest code whose reads and calls touch no hidden value. -/
def PlainC : Code p π α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, PlainC (k b)
  | .ask (.inl x) k => PlainSvc x ∧ ∀ r, PlainC (k r)
  | .ask (.inr x) k => PlainIn x ∧ ∀ r, PlainC (k r)
theorem PlainC.pure (a : α) : PlainC (Pure.pure a : Code p π α) := trivial
theorem PlainC.bind {c : Code p π α} {f : α → Code p π β} (hc : PlainC c) (hf : ∀ a, PlainC (f a)) : PlainC (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hc b)
  | ask y k ih => rcases y with y | y <;> exact ⟨hc.1, fun r => ih r (hc.2 r)⟩
theorem PlainC.map {c : Code p π α} (f : α → β) (hc : PlainC c) : PlainC (f <$> c) := by
  rw [← bind_pure_comp]; exact hc.bind fun _ => trivial
theorem PlainC.each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, PlainC (f i)) : PlainC (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem PlainC.mapM {ι : Type} {f : ι → Code p π α} (h : ∀ i, PlainC (f i)) (L : List ι) : PlainC (L.mapM f) := by
  induction L with
  | nil => exact PlainC.pure _
  | cons a L ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem PlainC.ite {c : Prop} [Decidable c] {x y : Code p π α} (hx : PlainC x) (hy : PlainC y) : PlainC (if c then x else y) := by
  split <;> assumption
theorem PlainC.hash (x : Node p π) : PlainC (hash x) := ⟨trivial, fun _ => trivial⟩
theorem PlainC.ask {x : In p π} (hx : PlainIn x) : PlainC (ask x) := ⟨hx, fun _ => trivial⟩
theorem PlainC.use {x : Service p.N π} (hx : PlainSvc x) : PlainC (use x) := ⟨hx, fun _ => trivial⟩
theorem PlainC.sample (q : PMF α) : PlainC (sample q : Code p π α) := fun _ => trivial
theorem PlainC.closedC (c : Prog Empty Nil α) : PlainC (Gyre.Keyed.closed c : Code p π α) := by
  unfold Gyre.Keyed.closed
  induction c with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask e _ _ => exact e.elim
theorem PlainC.signOn (enc : Use × Digest → Bytes) (i : Party p) (u : Use) (x : Node p π) : PlainC (signOn enc i u x) :=
  (PlainC.hash x).bind fun _ => PlainC.use trivial
theorem PlainC.check (enc : Use × Digest → Bytes) (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) :
    PlainC (checked enc i u d s) := by
  unfold checked; cases s
  · exact PlainC.pure _
  · exact PlainC.use trivial
theorem PlainC.signed (enc : Use × Digest → Bytes) (i : Party p) (u : Use) (x : Node p π) (s : Option π.sig.Sig) :
    PlainC (signedBy enc i u x s) :=
  (PlainC.hash x).bind fun _ => PlainC.check ..

variable (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) (inlaid : Prop)
  (m m' : Mem p π)
theorem service_withU {x : Service p.N π} (hx : PlainSvc x) (u' : Party p → Party p → Key) (b : Book p.N π) :
    service (Q := Empty) (R := Nil) p.C True True (withU z₀ u') x b = service p.C True True (withU z₀ u) x b := by
  cases x <;> first | exact hx.elim | rfl
/-- Code that touches no hidden value runs alike on both tables. -/
theorem sim_plain {P : Book p.N π → Log p π → Prop} {c : Code p π α} (hc : PlainC c) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P c c fun a' a _ _ => a' = a := by
  induction c generalizing P with
  | ret a => exact Sim.pure fun _ _ _ => rfl
  | draw q k ih =>
    rw [show Prog.draw q k = Common.sample q >>= k from rfl]
    exact (Sim.sample q).bind fun a' a _ _ e => by subst e; exact ih _ (hc _)
  | ask y k ih =>
    rw [show Prog.ask y k = call y >>= k from rfl]
    rcases y with x | x
    · exact (Sim.use_eq x fun b => service_withU z₀ u hc.1 _ b).bind fun r' r _ _ e => by subst e; exact ih _ (hc.2 _)
    · cases x with
      | hash y => exact (Sim.hash (Shift.table_hash δ z₀ T) y).bind fun r' r _ _ e => by obtain ⟨e, -⟩ := e; subst e; exact ih _ (hc.2 _)
      | coin d =>
        exact (Sim.ask (x' := .coin d) (x := .coin d) (Q₁ := fun a' a _ _ => a' = a) trivial trivial fun _ _ _ => by rw [rd_coin, rd_coin]; rfl).bind
          fun r' r _ _ e => by subst e; exact ih _ (hc.2 _)
      | nonce n i t e =>
        exact (Sim.ask (x' := .nonce n i t e) (x := .nonce n i t e) (Q₁ := fun a' a _ _ => a' = a) trivial trivial fun _ _ _ => by rw [rd_nonce, rd_nonce]).bind
          fun r' r _ _ e => by subst e; exact ih _ (hc.2 _)
      | _ => exact hc.1.elim
end Plain
end Gyre.Keyed.Typed.Lifted
