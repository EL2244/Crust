import Refine.Graupel.Proof.GameValue
import Refine.Graupel.Statement
import Common.Tools.Coupled
/-! # The machines and the model's parties side by side

At a fixed table O, a machine of the crate and the model's party keep a relation that each step preserves, where the
relay's record tells the phase of each run and the batches that no run holds. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function

namespace Deployment
variable (D : Deployment) (O : Table')

/-- The secrets fit the sizes and the table of the oracles. -/
structure Dealt (p : Secrets) : Prop where
  (T : p.T = D.T) (N : p.N = D.N) (A : p.table.A = O (.expandA p.table.ρ))
/-- The setting of a party of the key. -/
def setting (p : Secrets) (h : D.Dealt O p) (hi : p.id.val < D.N) : Setting :=
  ⟨D.X O, D.σ, O, D.F, D.oracles O, D.hashes O, D.prfs O, p, h.T ▸ h.N ▸ ⟨D.sizes.1, D.sizes.2.1, D.sizes.2.2, hi⟩, h.A,
    D.I, D.load p.table, D.law p.table, D.R, D.reports O, D.file p.table, D.ring _, D.signing _⟩

/-- A run's value in the crate, its run in the model and its phase. The batch map is the model's. -/
def HeldRel (p : Secrets) (hp : D.Dealt O p) (hi : p.id.val < D.N) (h : D.Held) (run : Run D.E) (ph : Phase)
    (batch : Digest → Option (Batch D.E)) : Prop :=
  let C := D.setting O p hp hi
  match h, ph with
  | .idle, .idle => True
  | .committed x, .committed t => ∃ string tid o c, run = .coinCommitted t string tid o c ∧ C.Committed x run
  | .opened x, .opened t => ∃ string tid o L, run = .coinOpened t string tid o L ∧ C.Opened x run
  | .bound x, .bound t rid => run = .bound rid ∧ dig x.batch = rid ∧ (∃ kept, batch rid = some (.committed t kept)) ∧
      C.Bound x (batch rid)
  | .requested x, .requested t rid I => ∃ view μ bodies taken, run = .opened t rid view μ bodies taken ∧ support taken = I ∧
      dig x.batch.id = rid ∧ C.Requested x run (batch rid)
  | .told x, .told t rid I => ∃ view live, run = .told t rid view live ∧ support live = I ∧ dig x.batch.id = rid ∧
      C.Told x run (batch rid)
  | _, _ => False
/-- The batch that a run holds. -/
def Phase.holds : Phase → Option Digest
  | .bound _ rid | .requested _ rid _ | .told _ rid _ => some rid
  | _ => none
/-- The batch that a signing session holds. -/
def Phase.session : Phase → Option Digest
  | .requested _ rid _ | .told _ rid _ => some rid
  | _ => none

/-- A machine and the model's party for the secrets p, with the phases and the free batches of the record. The runs
that have started are those that the game logs. -/
structure PartyRel (p : Secrets) (m : D.Machine) (s : State D.E) (ph : ℕ → Phase) (rd : Digest → Option Task)
    (started : ℕ → Prop) : Prop where
  secrets : s.secrets = p
  dealt : D.Dealt O p
  share : (∀ hi : p.id.val < D.N, ∃ k, m.share = some k ∧ (D.setting O p dealt hi).HoldsShare k ∧
    k.group.table = (D.load p.table).hash) ∧ (D.N ≤ p.id.val → m.share = none)
  table : m.table = p.table
  handle : m.handle = p.handle
  fresh : ∀ r, ¬ started r → m.run r = .idle ∧ s.run r = .idle ∧ ph r = .idle
  runs : ∀ r (hi : p.id.val < D.N), D.HeldRel O p dealt hi (m.run r) (s.run r) (ph r) s.batch
  outside : D.N ≤ p.id.val → (∀ r, m.run r = .idle ∧ ph r = .idle) ∧ ∀ rid, m.batch rid = none ∧ s.batch rid = none
  seen : ∀ rid, m.batch rid = none ↔ s.batch rid = none
  ready : ∀ rid b, m.batch rid = some (some b) → ∃ (hi : p.id.val < D.N) (t : Task) (view : Digest) (bodies : Bodies)
    (kept : ByAttempt (Kept D.E)), rd rid = some t ∧
    dig b.id = rid ∧ s.batch rid = some (.ready t view bodies kept) ∧ (D.setting O p dealt hi).Ready b (s.batch rid)
  task : ∀ rid t, rd rid = some t → ∃ b, m.batch rid = some (some b)
  held : ∀ r rid, (ph r).holds = some rid → m.batch rid = some none
  away : ∀ rid, m.batch rid = some none → (∃ t view bodies kept, s.batch rid = some (.ready t view bodies kept)) →
    ∃ r, (ph r).session = some rid
  unique : ∀ r r' rid, (ph r).holds = some rid → (ph r').holds = some rid → r = r'

/-- The model's step at a fixed table, with its notes, for a seed. A command that names no step of the model is refused. -/
def modelStep (s : State D.E) (r : ℕ) (x : Command types ⊕ Input) (seed : Seed) : (Output × List (Note types)) × State D.E :=
  match input s.secrets x with
  | none => ((.refused, []), s)
  | some x => let y := value (answers O D.F s.secrets.keys) seed (_root_.Graupel.step s r x); ((y.1, notes y.1), y.2)

theorem fixed_map' {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) (f : α → β) (p : Prog Q R α) :
    Common.fixed g (f <$> p) = (Common.fixed g p).map f := by
  rw [show f <$> p = p >>= fun a => pure (f a) from rfl, Common.Threshold.Witness.fixed_bind]; rfl
/-- The game's step of the model at a fixed table. -/
theorem fixed_scheme_step (bad : Party → Prop) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (s : State D.E)
    (c : (scheme D.F D.T D.N).Coins) (u : (scheme D.F D.T D.N).Shared) :
    Common.fixed O ((((scheme D.F D.T D.N).step i r x c s).serve ((scheme D.F D.T D.N).link bad i) u)) =
      (unif Seed).map fun seed => (D.modelStep O s r x seed, u) := by
  have hl : ∀ {α : Type} (q : Prog Oracle Oracle.Ans α) (u : (scheme D.F D.T D.N).Shared),
      (onOracles (Ask := (scheme D.F D.T D.N).Ask) (Ans := (scheme D.F D.T D.N).Ans) q).serve
        ((scheme D.F D.T D.N).link bad i) u = (·, u) <$> q := by
    intro α q u
    induction q with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  refine (congrArg (Common.fixed O) (hl _ _)).trans ?_
  refine (fixed_map' O _ _).trans ?_
  unfold modelStep
  cases h : input s.secrets x with
  | none => exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
  | some x' =>
    simp only [Option.elim]
    refine (congrArg (PMF.map _) ((fixed_map' O _ _).trans
      (congrArg (PMF.map _) (fixed_via_atMost O D.F _ (atMost_step s r x'))))).trans ?_
    exact (PMF.map_comp _ _ _).trans (PMF.map_comp _ _ _)

/-- The relay passes x' to the model for x. -/
def Forwarded (w : Record) (i : Party) (started : ℕ → Prop) (ph : ℕ → Phase) (r : ℕ) :
    Command types ⊕ Option Bytes → Command types ⊕ Input → Prop
  | .inl c, x' => ¬ started r ∧ x' = .inl (if Passes w i c then c else .other (.inr (0, ∅)))
  | .inr none, _ => False
  | .inr (some y), x' => ph r ≠ .idle ∧ y.length + 321 ≤ Usize.max ∧ x' = .inr (decode (ph r) y)
end Deployment
end Refine.Graupel
