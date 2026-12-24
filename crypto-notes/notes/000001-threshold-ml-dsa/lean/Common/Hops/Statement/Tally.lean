import Common.Hops.Game
import Common.OracleGames.Statement.Tally
/-! # The counts of a layer count the calls of its run

Each count of `Hops/Game` is tied in both directions to the counts of calls, or met by a small layer and not met below. -/
noncomputable section
namespace Common.Tally
open Hop
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The run of the layer around A in which the calls that o marks stay open. -/
def openRun (L : Layer I R α I' R' α') (o : Q → Bool) (A : I → Prog Q R α) (i : I') :
    Prog ((Q' ⊕ L.Z) ⊕ Q) (Two (Two R' L.V) R) α' :=
  left (L.first i) >>= fun y => (A y.1).serve (opened o L.host) y.2 >>= fun r => left (L.last r.1 r.2)
/-- **Own calls** are the marked calls of this run. **Messages** are the unmarked calls of each run on each input. **A profile**
asks for routines that keep the state, and **weight** at one is the count of a plain routine. -/
def Layers : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' A (n : ℕ),
  (∀ c, L.Own o c A n ↔ ∀ i, Law.Calls (Sum.elim c fun _ => false) (openRun L o A i) n) ∧
  ((∀ x, Nonempty (R x)) → (Sends o A n ↔ ∀ i, Runs (!o ·) (A i) fun _ c => c ≤ n)) ∧
  (∀ c, L.Profile o o' c ↔ ∀ x s, o x → Leaves (·.2 = s) (L.host x s) ∧ ∀ k, Weigh o' k (L.host x s) (c k)) ∧
  ∀ f : Prog (Q' ⊕ L.Z) (Two R' L.V) α', Weigh o' 1 f n ↔ Law.Plain (Sum.elim o' fun _ => true) f n

abbrev Bit {Q : Type} : Q → Type := fun _ => Bool
/-- Makes the call n times. -/
def times {Q : Type} {R : Q → Type} (x : Q) : ℕ → Prog Q R Unit | 0 => .ret () | n + 1 => .ask x fun _ => times x n
/-- The call true is an oracle call, which the layer answers by a call below and a private call. It makes a, b and c private
calls in its first step, for a message and in its last step, and draws for a message. -/
def layer (a b c : ℕ) : Layer Unit (Bit (Q := Bool)) Unit Unit (Bit (Q := Bool)) Unit where
  σ := Unit
  Z := Unit
  V := Bit
  ν _ := unif Bool
  first _ := (·, ()) <$> times (.inr ()) a
  host
    | true, s => .ask (.inl true) fun _ => .ask (.inr ()) fun y => .ret (y, s)
    | false, s => .draw (unif Bool) fun y => (fun _ => (y, s)) <$> times (.inr ()) b
  last _ _ := times (.inr ()) c
/-- An oracle call and two messages. -/
def player (_ : Unit) : Prog Bool Bit Unit := .ask true fun _ => .ask false fun _ => .ask false fun _ => .ret ()
/-- **Small layers.** Each count is met exactly from its value on. -/
def SmallLayers : Prop := ∀ a b c n : ℕ, let L := layer a b c
  (Sends id player n ↔ 2 ≤ n) ∧ (L.Own id Sum.isRight player n ↔ a + 2 * b + c ≤ n) ∧
  (∀ f, L.Profile id id f ↔ ∀ k, k + 1 ≤ f k) ∧ (∀ f, ¬ L.Profile id (!·) f) ∧
  (L.Steps id Sum.isRight (fun _ => True) n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n) ∧
  ∀ left N, L.Budget id Sum.isRight left N n ↔
    a + left () N ≤ n ∧ (∀ m, b + left () m ≤ left () (m + 1)) ∧ ∀ m, c ≤ left () m
end Common.Tally
