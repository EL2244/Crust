import Nunatak.Whole.Kmac.Proof.Transfer
import Nunatak.Whole.Kmac.Proof.Reads
import Nunatak.Whole.Proof.Top
/-! # The two solvers of key generation read one entry at each name -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L : ℕ} {H : Type} (prf : PairKey → Name → Raw L × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The calls of a solver's game, with the oracles last. -/
def swap : (x : Keygen.Call G κ ⊕ H × Name) → Prog ((Empty ⊕ H × Name) ⊕ Keygen.Call G κ)
    (Two (Two (fun _ => Unit) fun _ => Raw L × KRec G) Keygen.Call.Reply) (Two Keygen.Call.Reply (fun _ => Raw L × KRec G) x)
  | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Raw L × KRec G) Keygen.Call.Reply) (.inr x)
  | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => Raw L × KRec G) Keygen.Call.Reply) (.inl (.inr y))
/-- A source of records that is the function, a table, or one outer call at the name. -/
def Plain {J : Type} (src : Source G κ (Raw L) (H × Name) (fun _ => Raw L × KRec G) J) : Prop :=
  src = .byF ∨ src = .random ∨ ∃ f : J → H, src = .outer fun j x => outerCall (f j, x)
variable {mode : ℕ → Mode G κ (Raw L) (H × Name) fun _ => Raw L × KRec G}
  (hm : ∀ k, (mode k).kem = .uniform ∧ Plain (mode k).pair ∧ Plain (mode k).vals)
theorem lookup_via {N Q : Type} {R : Q → Type} (T : N → Option (Raw L × KRec G)) (x : N) {Q' : Type} {R' : Q' → Type}
    (k : (x : Q) → Prog Q' R' (R x)) : (lookupRec (R := R) T x).via k = lookupRec T x := by
  unfold lookupRec; split <;> rfl
theorem lookup_calls {N Q : Type} {R : Q → Type} (T : N → Option (Raw L × KRec G)) (x : N) (o : Q → Bool) (n : ℕ) :
    (lookupRec (R := R) T x).Calls o n := by
  unfold lookupRec; split
  exacts [trivial, fun _ => trivial]
include hm
theorem answer_mask (k r i x T) : ((Keygen.answer prf c (mode k) r i x T).via swap).via (Wire.beside masking) =
      (Keygen.answer prf c (mode k) r i x T).via swap ∧
    ((Keygen.answer prf c (mode k) r i x T).via swap).Calls (Sum.elim atRun fun _ => false) (1 * (isRecord x).toNat) := by
  obtain ⟨h1, h2, h3⟩ := hm k
  cases x
  case oracle x => exact ⟨rfl, le_rfl, fun _ => trivial⟩
  case decaps j ct => simp only [Keygen.answer, h1]; split <;> exact ⟨rfl, trivial⟩
  case derive p ss s =>
    simp only [Keygen.answer]
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases h2 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · simp only [pairRec, via_map, lookup_via]
      exact ⟨trivial, (lookup_calls ..).map.map⟩
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  case seed p k' s =>
    simp only [Keygen.answer]
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases h3 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · simp only [valsRec, via_map, lookup_via]
      exact ⟨trivial, (lookup_calls ..).map.map⟩
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  all_goals exact ⟨rfl, trivial⟩
theorem host_mask (x s) : ((Keygen.host prf c expandA mode x s).via swap).via (Wire.beside masking) =
      (Keygen.host prf c expandA mode x s).via swap ∧
    ((Keygen.host prf c expandA mode x s).via swap).Calls (Sum.elim atRun fun _ => false)
      (500 * (x matches .inr (.deliver ..)).toNat) := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ _ _ => trivial⟩
  · simp only [Keygen.host]
    split
    · exact ⟨rfl, trivial⟩
    rename_i r _
    split
    · exact ⟨rfl, trivial⟩
    simp only [runStep, via_bind, via_map, via_serve, via_pure, fun x T => (answer_mask prf c hm k r i x T).1]
    exact ⟨trivial, Prog.Calls.bind_le (a := 1 * 500) (b := 0) (Prog.Calls.map ((step_reads ..).serve
      (fun x T => (answer_mask prf c hm k _ i x T).2) _)) (fun _ => trivial) le_rfl⟩
  · exact ⟨rfl, trivial⟩
  · simp only [Keygen.host]
    split
    · exact ⟨rfl, trivial⟩
    split
    · exact ⟨rfl, trivial⟩
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases (hm k).2.2 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · simp only [valsRec, via_bind, via_map, via_pure, lookup_via]
      exact ⟨trivial, bind0 (lookup_calls ..).map fun _ => trivial⟩
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact ⟨rfl, trivial⟩
theorem solver_mask (A : KeyProg G κ (Raw L) Prop) : (aside Keygen.Call.law ((playWith prf c expandA mode A).via swap)).via masking =
    aside Keygen.Call.law ((playWith prf c expandA mode A).via swap) := by
  rw [Wire.via_aside]
  simp only [playWith, via_map, via_serve, fun x s => (host_mask prf c expandA hm x s).1]
theorem solver_calls {A : KeyProg G κ (Raw L) Prop} {n : ℕ} (hA : A.Calls (fun x => x matches .inr (.deliver ..)) n) :
    (aside Keygen.Call.law ((playWith prf c expandA mode A).via swap)).Calls atRun (500 * n) := by
  refine aside_calls _ ?_
  rw [playWith, via_map, via_serve]
  exact (hA.serve (fun x s => ((host_mask prf c expandA hm x s).2).mono (by rcases x with _ | _ | _ | _ | _ | _ <;> exact le_rfl)) _).map
omit hm
theorem shared_eq (A : KeyProg G κ (Raw L) Prop) : toPrfShared prf c expandA A = aside Keygen.Call.law
    ((playWith prf c expandA (fun k => ⟨.uniform, .outer fun _ x => outerCall (k, x), .byF⟩) A).via swap) :=
  congrArg (fun k => aside Keygen.Call.law (Prog.via k _)) (funext fun x => by cases x <;> rfl)
theorem pair_eq (A : KeyProg G κ (Raw L) Prop) : toPrfPair prf c expandA A = aside Keygen.Call.law
    ((playWith prf c expandA (fun k => ⟨.uniform, .random, .outer fun s x => outerCall ((k, s), x)⟩) A).via swap) :=
  congrArg (fun k => aside Keygen.Call.law (Prog.via k _)) (funext fun x => by cases x <;> rfl)
theorem blind : Blind := fun G κ L prf c expandA A => by
  rw [shared_eq, pair_eq]
  exact ⟨solver_mask prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) A,
    solver_mask prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) A⟩
theorem keyedTerms : Keyed := fun G κ L d K c expandA A n hA => by
  refine ⟨term_le d K (blind G κ L _ c expandA A).1 ?_, term_le d K (blind G κ L _ c expandA A).2 ?_⟩
  · rw [shared_eq]; exact solver_calls _ c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) hA
  · rw [pair_eq]; exact solver_calls _ c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) hA
end Nunatak.Whole.Kmac
