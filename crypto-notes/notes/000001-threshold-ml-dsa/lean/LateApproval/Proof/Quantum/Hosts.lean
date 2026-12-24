import LateApproval.Statement.Quantum
import LateApproval.Proof.Keys
import LateApproval.Proof.Three.Counts
import LateApproval.Proof.Two.Counts
import MoulinTables.Proof.Keys.Lifts

/-! # The game and the forger around a quantum adversary -/
noncomputable section
namespace LateApproval.Keys
open Common Common.KeyOnly Common.Ladder Function Classical
open MoulinTables (Setup)
open MoulinTables.Keys (leaves_mapped leaves_serve leaves_any step_three step_two hosts_kept Short short_start)
open MoulinCores (Costs costs_iff costs_read Hosts)

/-- The book with the state of the simulator. -/
@[reducible] def Inner : Setup → Type
  | .three p .. => MoulinTables.Book p × Three.Sim p × List Bytes × Armed × Table
  | .two p .. => MoulinTables.Two.Book p × Two.Sim p × List Bytes × Armed × Table
def inner₀ : (s : Setup) → Inner s | .three .. => ({}, {}, [], [], fun _ => none) | .two .. => ({}, {}, [], [], fun _ => none)
def table : (s : Setup) → Inner s → Table | .three .., u => u.2.2.2.2 | .two .., u => u.2.2.2.2
def Fine : (s : Setup) → Inner s → Prop | .three .., u => MoulinTables.Counted.Short u.1 | .two .., u => u.1.Short
variable (m : ℕ)
/-- One move of the honest preparers over the simulator. -/
def move (k : Public) : (s : Setup) → (x : s.Call) → Inner s → P (s.Reply x × Inner s)
  | .three p C C' Q, x, u => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (MoulinTables.Book.step C C' Q x u.1).serve (sparseHost (caps m) (Three.sparing p) k) u.2
  | .two p C C' Q, x, u => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (MoulinTables.Two.Book.step C C' Q x u.1).serve (sparseHost (caps m) (Two.sparing p) k) u.2
def joined (s : Setup) (k : Public) : (x : Bytes ⊕ s.Call) → Inner s → P (Two (fun _ => Out) s.Reply x × Inner s)
  | .inl x, u => (·, u) <$> read (table s u) x
  | .inr x, u => move m k s x u
theorem forger_eq : ∀ (s : Setup) (A : s.Adversary) (k : Public), forger m s A k = Prod.fst <$> A.serve (joined m s k) (inner₀ s)
  | .three p C C' Q, A, k => by
    show Three.forger C C' Q m A k = _
    rw [Three.forger, toNmaStrict, serve_map, MoulinTables.around, serve_serve_pair, Functor.map_map, Functor.map_map]
    congr 2
    funext x u
    rcases x with x | x
    · simp only [joined, table, MoulinTables.hash, serve_map, serve_call, sparseHost, Functor.map_map]
    · rfl
  | .two p C C' Q, A, k => by
    show Two.forger C C' Q m A k = _
    rw [Two.forger, toNmaStrict, serve_map, MoulinTables.Two.around, serve_serve_pair, Functor.map_map, Functor.map_map]
    congr 2
    funext x u
    rcases x with x | x
    · simp only [joined, table, MoulinTables.Two.hash, serve_map, serve_call, sparseHost, Functor.map_map]
    · rfl
theorem fine₀ : ∀ s : Setup, Fine s (inner₀ s)
  | .three .. => fun _ _ _ e => nomatch e
  | .two .. => fun _ _ _ e => nomatch e
theorem move_kept (k : Public) : ∀ (s : Setup) (x : s.Call) (u : Inner s), Fine s u →
    Costs (fun _ => 1) (move m k s x u) 544 ∧ Leaves (Fine s ·.2) (move m k s x u)
  | .three p C C' Q, x, u, i => by
    have := step_three C C' Q (c := Sum.elim (fun _ => 1) Three.price) (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun x => by cases x <;> simp [Three.price]) le_rfl x i
    exact ⟨(Costs.serve (Opens.costs_host (S := MoulinTables.bare p) (start := ({} : Three.Sim p)) (step := Three.simulate) (caps m) rfl k
      (Three.costs_simulate k)) this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩
  | .two p C C' Q, x, u, i => by
    have := step_two C C' Q (c := Sum.elim (fun _ => 1) Two.price) (j := 1) (u := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
      (fun x => by cases x <;> simp [Two.price]) x i
    exact ⟨(Costs.serve (Opens.costs_host (S := MoulinTables.Two.bare p) (start := ({} : Two.Sim p)) (step := Two.simulate) (caps m) rfl k
      (Two.costs_simulate k)) this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩

/-- The gate, the honest preparers and the simulator, as one host. -/
def behind (s : Setup) (k : Public) : (x : Bytes ⊕ Call s) → Gate (profile s) × Inner s → P (Two (fun _ => Out) (Reply s) x × Gate (profile s) × Inner s)
  | .inl x, u => (·, u) <$> read (table s u.2) x
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((door s).step (.inr x) u.1).serve (joined m s k) u.2
theorem forger_shut (s : Setup) (A : Announcer (profile s) s.Reply (Bytes × Sig)) (k : Public) :
    forger m s ((door s).shut A) k = Prod.fst <$> A.serve (behind m s k) ({}, inner₀ s) := by
  rw [forger_eq, Door.shut, serve_map, Door.gated, serve_serve_pair, Functor.map_map, Functor.map_map]
  congr 2
  funext x u
  rcases x with x | x
  · simp only [behind, Door.step, serve_map, serve_call, joined, Functor.map_map]
  · rfl
theorem behind_kept (s : Setup) (k : Public) (x : Call s) (u) (i : Fine s u.2) :
    Costs (fun _ => 1) (behind m s k (.inr x) u) 544 ∧ Leaves (Fine s ·.2.2) (behind m s k (.inr x) u) := by
  rw [behind]
  rcases x with x | a
  · rcases (door s).step_cases x u.1 with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
    · have := move_kept m k s x u.2 i
      rw [serve_map, serve_call]
      exact ⟨this.1.map.map, leaves_mapped (leaves_mapped this.2 fun _ h => h) fun _ h => h⟩
    · exact ⟨trivial, i⟩
  · exact ⟨trivial, i⟩
theorem behind_keeps (s : Setup) (k x u) (i : Fine s u.2) : Leaves (Fine s ·.2.2) (behind m s k x u) := by
  rcases x with x | x
  exacts [leaves_mapped (leaves_any _) fun _ _ => i, (behind_kept m s k x u i).2]
/-- The reply to a move that is refused. -/
def refuse (s : Setup) : (x : Call s) → Reply s x | .inl x => MoulinTables.Keys.refuse s x | .inr _ => ()
theorem oneHost_keeps (s : Setup) (key : Key) (x t) (i : Short s t.2) : Leaves (Short s ·.2.2) (oneHost s key x t) := by
  rcases x with x | x
  exacts [fun _ => i, (whole_kept key 0 s x t i).2]
theorem calls_won (ν) (s : Setup) (key : Key) (a t) : Law.Calls (fun _ => true) (won ν s key a t) 4 :=
  costs_iff.1 (Costs.bind (Costs.of_calls (Prog.Calls.accepts Prog.Calls.call_one 55 _ _ _)) (fun _ => Costs.pure _ 0) (by omega))

end LateApproval.Keys

namespace LateApproval
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting Keys
open MoulinTables.Keys (hosts_kept Short short_start)
open MoulinCores (Hosts)

theorem quantumHosts : QuantumHosts := by
  intro s ν F q d h m sends B
  have all {β : Type} (last : Bytes × Sig → Public × _ → P β) (n) (hl : ∀ r u, Law.Calls (fun _ => true) (last r u) n) {G}
      (e : ∀ A k, G A k = A.serve (behind m s k) ({}, inner₀ s) >>= fun r => last r.1 (k, r.2)) : Hosts F q d h (544 * m + n) G :=
    hosts_kept sends pure (behind m s) _ last (fun u => table s u.2) (Fine s ·.2) (refuse s) (fine₀ s) (behind_keeps m s) (fun _ => trivial)
      (fun _ _ _ => rfl) (fun k x u i => (behind_kept m s k x u i).1) hl e
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  have e : B = fun A k => Prod.fst <$> A.serve (behind m s k) ({}, inner₀ s) := funext fun A => funext (forger_shut m s A)
  rw [e]
  exact ⟨hosts_kept sends (fun _ => sample (ideal Stock.key)) (oneHost s) ({}, s.start) (fun a u => won ν s u.1 a u.2) (fun _ _ => none)
      (Short s ·.2) (refuse s) (short_start s) (oneHost_keeps s) (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun k x u i => (whole_kept k 1 s x u i).1)
      (fun a u => calls_won ν s u.1 a u.2) fun A _ => game_whole ν s A,
    all (fun a _ => pure a) 0 (fun _ _ => trivial) fun _ _ => rfl,
    all (fun r u => accepts World.rom.hash 55 (.of u.1.1 u.1.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun A k => Law.map_bind Prod.fst (A.serve (behind m s k) _) _,
    all (fun r u => (fun x : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (x.1, x.2.1, r.2.z)) <$> recompute World.rom.hash (.of u.1.1 u.1.2) r.1 r.2) 3
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute (c := 1) _ _ _ hk)))
      fun A k => Law.map_bind Prod.fst (A.serve (behind m s k) _) _⟩

end LateApproval
