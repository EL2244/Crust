import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Whole.Commit.Store
open _root_.Common Moulin.Engine MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical Finset
open _root_.Common (lawWith)
variable {G : Setup} {ι X τ β γ Q : Type} {R : Q → Type} {D : Finset (Fin 256)}

def Sure (h : (x : Q) → τ → PMF (R x × τ)) (p : Prog Q R β) (t : τ) (P : β → τ → Prop) : Prop :=
  ∀ r ∈ (lawWith h p t).support, P r.1 r.2
section
variable {h : (x : Q) → τ → PMF (R x × τ)} {t : τ} {P P' : β → τ → Prop}
theorem sure_pure {a : β} (e : P a t) : Sure h (pure a) t P := fun r hr => by
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact e
theorem Sure.mono {p : Prog Q R β} (e : Sure h p t P) (i : ∀ a t, P a t → P' a t) : Sure h p t P' := fun r hr => i _ _ (e r hr)
theorem sure_bind {p : Prog Q R γ} {f : γ → Prog Q R β} (e : Sure h p t fun a t => Sure h (f a) t P) :
    Sure h (p >>= f) t P := by
  induction p generalizing t with
  | ret a => exact e (a, t) ((PMF.mem_support_pure_iff _ _).2 rfl)
  | draw q k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (fun s hs => e s ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hs⟩)) r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b.1 (fun s hs => e s ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hs⟩)) r hr
theorem sure_map {p : Prog Q R γ} {f : γ → β} (e : Sure h p t fun a t => P (f a) t) : Sure h (f <$> p) t P :=
  sure_bind (e.mono fun _ _ k => sure_pure k)
theorem sure_call {x : Q} {P : R x → τ → Prop} (e : ∀ r ∈ (h x t).support, P r.1 r.2) : Sure h (call x) t P := fun r hr => by
  obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact e b hb
theorem sure_sample {p : PMF β} (e : ∀ a, P a t) : Sure h (sample p) t P := fun r hr => by
  obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact e b
end
theorem look_cons {κ : Type} [BEq κ] [LawfulBEq κ] (x a : κ) (v : β) (l : List (κ × β)) :
    List.lookup x ((a, v) :: l) = if x = a then some v else l.lookup x := by
  rw [List.lookup_cons]
  by_cases h : x = a
  · simp [h]
  · rw [if_neg h, beq_false_of_ne h]
theorem look_filter {κ : Type} [BEq κ] [LawfulBEq κ] {_ : DecidableEq κ} (x a : κ) (l : List (κ × β)) :
    List.lookup x (l.filter (·.1 ≠ a)) = if x = a then none else l.lookup x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨b, v⟩ := y
    by_cases h : b = a <;> by_cases h' : x = b <;> by_cases h'' : x = a <;> simp_all [look_cons]
    all_goals exact ih
def spotOf : Source → Option Piece | .fixed _ => none | .string s _ => some s
def halfOf : Source → Bool | .fixed b => b | .string .. => false
def Below (N : ℕ) : Source → Prop | .fixed _ => True | .string _ n => n < N
structure Keyed (N : ℕ) (k : Store D G) : Prop where
  fixed : ∀ x, keyOf (cellsOf (k.fixed.1 x)) = k.fixed.1 x
  cells : ∀ i j, keyOf (cellsOf ((k.ring i).1 j)) = (k.ring i).1 j
  bound : ∀ s, Below N s → LatticeCommit.Bound (k.ring s.slot)
end MoulinUnaided.Whole.KeyStore.Chain
