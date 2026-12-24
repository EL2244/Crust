import Gyre.Records.Quantum.Proof.ShiftLook
/-! # The shifted state, and code that reads nothing hidden

A process of the shifted run differs from the process of the run only in the keys that it holds. Code whose reads and calls
touch no hidden value runs alike on both tables. The claims of ShiftClaims split the moves of honest code: a test, a
dealing, and every other move. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

section State
variable (δ : Shift p π)
/-- The parties' state in the shifted run. -/
def Shift.state (s : State p π) : State p π := { s with procs := s.procs.map δ.proc }
theorem Shift.mem_state (m : Mem p π) : (δ.mem m).state = δ.state m.state := rfl
theorem Shift.proc_of_none {x : Proc p π} (h : x.batch = none) : δ.proc x = x := by unfold Shift.proc; rw [h]
theorem Shift.proc_of_some {x : Proc p π} {b : Batch p π} (h : x.batch = some b) :
    δ.proc x = { x with
      out := fun l => x.out l + if (b.M l).isSome then δ.D b.sid (x.num x.party) (x.num l) else 0
      keys := fun i => (x.keys i).map (· + δ.D b.sid (x.num i) (x.num x.party)) } := by
  unfold Shift.proc; rw [h]
@[simp] theorem Shift.proc_party (x : Proc p π) : (δ.proc x).party = x.party := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_batch (x : Proc p π) : (δ.proc x).batch = x.batch := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_seen (x : Proc p π) : (δ.proc x).seen = x.seen := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_halted (x : Proc p π) : (δ.proc x).halted = x.halted := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_own (x : Proc p π) : (δ.proc x).own = x.own := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_said (x : Proc p π) : (δ.proc x).said = x.said := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_objected (x : Proc p π) : (δ.proc x).objected = x.objected := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_points (x : Proc p π) : (δ.proc x).points = x.points := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_duty (x : Proc p π) : (δ.proc x).duty = x.duty := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_slot (x : Proc p π) : (δ.proc x).slot = x.slot := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_num (x : Proc p π) : (δ.proc x).num = x.num := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_s1 (x : Proc p π) : (δ.proc x).s1 = x.s1 := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_nonce (x : Proc p π) : (δ.proc x).nonce = x.nonce := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_spare (x : Proc p π) : (δ.proc x).spare = x.spare := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_coins (x : Proc p π) : (δ.proc x).coins = x.coins := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_mine (x : Proc p π) : (δ.proc x).mine = x.mine := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_approved (x : Proc p π) : (δ.proc x).approved = x.approved := by unfold Shift.proc; split <;> rfl
@[simp] theorem Shift.proc_numAt (x : Proc p π) (l : Party p) : (δ.proc x).num l = x.num l := by rw [Shift.proc_num]
theorem Shift.proc_out {x : Proc p π} {b : Batch p π} (h : x.batch = some b) (l : Party p) :
    (δ.proc x).out l = x.out l + if (b.M l).isSome then δ.D b.sid (x.num x.party) (x.num l) else 0 := by rw [δ.proc_of_some h]
theorem Shift.proc_keys {x : Proc p π} {b : Batch p π} (h : x.batch = some b) (i : Party p) :
    (δ.proc x).keys i = (x.keys i).map (· + δ.D b.sid (x.num i) (x.num x.party)) := by rw [δ.proc_of_some h]
theorem Shift.state_get (s : State p π) (n : ℕ) : (δ.state s).procs[n]? = (s.procs[n]?).map δ.proc := by
  simp [Shift.state]
theorem Shift.place_proc (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (x : Proc p π) : place Γ H E (δ.proc x) = place Γ H E x := by
  unfold Shift.proc; split <;> rfl
theorem Shift.noted_mem (z : Seeds p.N π) (u u' : LinkKeys π) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (m : Mem p π) (mv : Move p π) :
    noted (withU z u') Γ H E (δ.mem m) mv = δ.mem (noted (withU z u) Γ H E m mv) := by
  cases mv <;> first | rfl | skip
  rename_i n
  simp only [noted, Shift.mem_state, Shift.state_get]
  cases m.state.procs[n]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Shift.place_proc, Shift.proc_duty, Shift.proc_batch, Shift.proc_num, Shift.proc_party]
    split <;> rfl
theorem Shift.linked_mem [Inhabited π.kem.EK] (z : Seeds p.N π) (m : Mem p π) (mv : Move p π) : Linked z (δ.mem m) mv = Linked z m mv := by
  unfold Linked
  congr 1
  cases mv <;> first | rfl | skip
  all_goals
    funext ct l
    simp only [linkedAt, Shift.mem_state, Shift.state_get]
    cases m.state.procs[‹ℕ›]? <;> simp [Shift.state]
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
theorem PlainC.check (enc : Use × Digest → Bytes) (c : Record p π) (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) :
    PlainC (checked enc c i u d s) := by
  unfold checked; cases s
  · exact PlainC.pure _
  · exact PlainC.ite (PlainC.pure _) (PlainC.use trivial)
theorem PlainC.signed (enc : Use × Digest → Bytes) (c : Record p π) (i : Party p) (u : Use) (x : Node p π) (s : Option π.sig.Sig) :
    PlainC (signedBy enc c i u x s) :=
  (PlainC.hash x).bind fun _ => PlainC.check ..
theorem PlainC.elim {γ : Type} (o : Option γ) {x : Code p π α} {f : γ → Code p π α} (hx : PlainC x) (hf : ∀ e, PlainC (f e)) :
    PlainC (o.elim x f) := by
  cases o
  · exact hx
  · exact hf _

variable (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π) (ψ : In p π → Prop) (ν : ℕ → Digest) (inlaid : Prop)
  (m m' : Mem p π)
theorem service_withU {x : Service p.N π} (hx : PlainSvc x) (u' : LinkKeys π) (b : Book p.N π) :
    service (Q := Empty) (R := Nil) p.C True True (withU z₀ u') x b = service p.C True True (withU z₀ u) x b := by
  cases x <;> first | exact hx.elim | rfl
/-- Code that touches no hidden value is the same program on both tables. -/
theorem serve_plain {c : Code p π α} (hc : PlainC c) (s : Book p.N π × Log p π) :
    c.serve (hostC ((δ.table z₀ T).blind ψ) (withU z₀ (δ.uni u)) ν inlaid m') s = c.serve (hostC T (withU z₀ u) ν inlaid m) s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hc b) s)
  | ask y k ih =>
    rcases y with x | x
    · show (hostC _ _ _ _ _ (.inl x) s).bind _ = (hostC _ _ _ _ _ (.inl x) s).bind _
      simp only [hostC, service_withU z₀ u hc.1]
      exact congrArg _ (funext fun r => ih r.1 (hc.2 r.1) r.2)
    · show (hostC _ _ _ _ _ (.inr x) s).bind _ = (hostC _ _ _ _ _ (.inr x) s).bind _
      cases x with
      | hash y => exact ih _ (hc.2 _) _
      | coin d => exact ih _ (hc.2 _) _
      | nonce n i t e => exact ih _ (hc.2 _) _
      | _ => exact hc.1.elim
theorem walk_plain {c : Code p π α} (hc : PlainC c) (b : Book p.N π) (l : Log p π) :
    walk ((δ.table z₀ T).blind ψ) (withU z₀ (δ.uni u)) ν inlaid m' c b l = walk T (withU z₀ u) ν inlaid m c b l :=
  serve_plain δ z₀ T u ψ ν inlaid m m' hc (b, l)
/-- Code that touches no hidden value runs alike on both tables. -/
theorem sim_plain {P : Book p.N π → Log p π → Prop} {c : Code p π α} (hc : PlainC c) :
    Sim T ((δ.table z₀ T).blind ψ) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P c c fun a' a _ _ => a' = a := fun b l _ => by
  rw [walk_plain δ z₀ T u ψ ν inlaid m m' hc]
  exact (Coupled.refl _).mono (fun a b e => e ▸ .inl ⟨rfl, rfl⟩) le_rfl le_rfl
end Plain

/-- Without inlays, honest code reads the memory only for the addresses that have dealt. -/
theorem walk_dealt (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) {inlaid : Prop} (hin : ¬ inlaid) {m m₁ : Mem p π}
    (h : m₁.dealt = m.dealt) (c : Code p π α) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m₁ c b l = walk T z ν inlaid m c b l := by
  have e : rd T z ν inlaid m₁ = rd T z ν inlaid m := funext fun x => by
    unfold rd look
    cases x <;> simp only [Mem.Dealt, h, hin, if_true, if_false]
  unfold walk
  congr 1
  funext x s
  cases x <;> simp only [hostC, e]
end Gyre.Records.Typed.Lifted
