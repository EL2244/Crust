import QuorumLock.Proof.Hiding.Trees
/-! # The bad events of the ideal run -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

abbrev IdealState (P : Params) := Payloads P × SimState P
def IdealState.init : IdealState P := (fun _ _ => none, {})

def logAdd : Query P → List P.LockInput → List P.LockInput
  | .lockHash c, l => c :: l
  | _, l => l

noncomputable def occurs (c : Coins P) (E : IdealState P → List P.LockInput → Query P → Prop) :
    Alg (Query P) (Answer P) Bool → IdealState P → List P.LockInput → Prop
  | .ret _, _, _ => False
  | .ask q k, st, log => E st log q ∨ occurs c E (k (idealStep c st q).1) (idealStep c st q).2 (logAdd q log)

def SeedHit (seed : P.Honest → P.Seed) (_ : IdealState P) (_ : List P.LockInput) : Query P → Prop
  | .saltHash (_, sv, i, _, _) => ∃ hi : i ∉ P.Corrupt, sv = seed ⟨i, hi⟩
  | _ => False

def ValueHit (c : Coins P) (st : IdealState P) (_ : List P.LockInput) : Query P → Prop
  | .lockHash (s, g, sa, i, k, y) => ∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), st.2.ψ s = some ψ ∧
      st.2.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧ y = P.val ψ (c.φ s) (c.H (s, g)) i k ∧
      ¬ Determined c.H (st.2.votes s) s g k
  | _ => False

def EarlyHit (c : Coins P) (st : IdealState P) (log : List P.LockInput) : Query P → Prop
  | .lock s i g _ => st.2.Accepts s i ∧ ∃ ψ, st.2.ψ s = some ψ ∧ ∃ k : P.Kind,
      ¬ Determined c.H (Function.update (st.2.votes s) i (some g)) s g k ∧
      (s, g, (c.e (s, i, none)).1, i.1, k, P.val ψ (c.φ s) (c.H (s, g)) i.1 k) ∈ log
  | _ => False

def SlotSpan (H : P.Slot × P.Msg → Fin P.K → P.F) (s : P.Slot) (votes : P.Honest → Option P.Msg) : Prop :=
  ∃ t, (∃ j, votes j = some t) ∧ (univ.filter fun j => votes j = some t).card < P.D ∧
    InSpan (fun i : P.Honest => P.x i.1) votes (fun g => H (s, g)) (tensor (D := P.D) (mult (H (s, t))) 0)

def SpanHit (c : Coins P) (st : IdealState P) (_ : List P.LockInput) : Query P → Prop
  | .lock s i g _ => st.2.Accepts s i ∧ SlotSpan c.H s (Function.update (st.2.votes s) i (some g))
  | _ => False

def AnyHit (c : Coins P) (seed : P.Honest → P.Seed) (st : IdealState P) (log : List P.LockInput) (q : Query P) : Prop :=
  SeedHit seed st log q ∨ ValueHit c st log q ∨ EarlyHit c st log q ∨ SpanHit c st log q

def BoundSeed : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (Q : ℕ) (c : Coins P), B.Bound Query.HashCall Q →
    Ex (unif (P.Honest → P.Seed)) (fun seed => ind (occurs c (SeedHit seed) B IdealState.init [])) ≤
      Q * (Fintype.card P.Seed : ℝ≥0∞)⁻¹

def BoundHit : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (Q : ℕ) (H : P.Slot × P.Msg → Fin P.K → P.F)
    (T : P.Input → P.Salt × P.Payload) (e : P.Label → P.Salt × P.Payload), B.Bound Query.HashCall Q →
    Ex (unif (P.Slot → P.Free)) (fun φ => ind (occurs ⟨φ, H, T, e⟩
      (fun st log q => ValueHit ⟨φ, H, T, e⟩ st log q ∨ EarlyHit ⟨φ, H, T, e⟩ st log q) B IdealState.init [])) ≤
      Q * (Fintype.card P.F : ℝ≥0∞)⁻¹

def BoundSpan : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (Q' : ℕ) (φ : P.Slot → P.Free) (T : P.Input → P.Salt × P.Payload)
    (e : P.Label → P.Salt × P.Payload), 3 * P.f + 1 ≤ P.N → P.g ≤ P.f → 3 ≤ Fintype.card P.F → B.Bound Query.MultCall Q' →
    Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) (fun H => ind (occurs ⟨φ, H, T, e⟩ (SpanHit ⟨φ, H, T, e⟩) B IdealState.init [])) ≤
      spanTerm P Q'

def Couple : Prop :=
  ∀ (P : Params) (B : Alg (Query P) (Answer P) Bool) (φ : P.Slot → P.Free) (H : P.Slot × P.Msg → Fin P.K → P.F)
    (seed : P.Honest → P.Seed),
    Ex (unif (P.Input → P.Salt × P.Payload)) (fun T => ind (runWith (World.step ⟨φ, H, T, seed⟩) B {} = true)) ≤
      (Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
        ind (runWith (idealStep ⟨φ, H, T, e⟩) B IdealState.init = true) + ind (occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init [])) ∧
    (Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
        ind (runWith (idealStep ⟨φ, H, T, e⟩) B IdealState.init = true)) ≤
      Ex (unif (P.Input → P.Salt × P.Payload)) (fun T => ind (runWith (World.step ⟨φ, H, T, seed⟩) B {} = true)) +
      (Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
        ind (occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init []))

theorem occurs_or (c : Coins P) (E1 E2 : IdealState P → List P.LockInput → Query P → Prop) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (st : IdealState P) (log : List P.LockInput),
      occurs c (fun st log q => E1 st log q ∨ E2 st log q) B st log → occurs c E1 B st log ∨ occurs c E2 B st log
  | .ret _, _, _, h => by simp [occurs] at h
  | .ask q k, st, log, h => by
    simp only [occurs] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases occurs_or c E1 E2 _ _ _ h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')

theorem ind_occurs_or (c : Coins P) (E1 E2 : IdealState P → List P.LockInput → Query P → Prop) (B : Alg (Query P) (Answer P) Bool)
    (st : IdealState P) (log : List P.LockInput) :
    ind (occurs c (fun st log q => E1 st log q ∨ E2 st log q) B st log) ≤ ind (occurs c E1 B st log) + ind (occurs c E2 B st log) :=
  ind_le_add (occurs_or c E1 E2 B st log)

end QuorumLock
