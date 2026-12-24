import Sylvanite.Spec.Tokens.Gate
import Sylvanite.Spec.Tokens.Stored
/-!
Unlinkability with no OPRF call refused on the code's behalf: clients load any short key and finalize without limit.
Seal and Check of sealing objects use the MAC under uniform secret keys. The adversary owns the lists, the stored keys and
periods. Assumed: wallets stay secret and intact; failure counts stay intact; `Gate.Limits` holds, where a store
that is cleared counts anew and the time of a count is the start of its operation; all objects have one token type.
An object runs one operation at a time: a start gives up the last.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Whole
open Final Final.Model

variable {Q : Type} {R : Q → Type} {Leak α ι : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- `Scheme.clients` without its two refusals. -/
def free : ∀ q : Cli (List Bytes), S.Clients → Comp Q R (q.Ans Leak × S.Clients)
  | .load (.short sh ref), s => do
    let (l, k) ← S.stored sh ref
    pure (([l], k.map S.cref), { s with
      keys := s.keys ++ [k], short := s.short ++ k.toList.map fun k => (S.cref k, sh)
      pinned := s.pinned ++ k.toList.map fun k => (ref, S.cref k) })
  | q, s => S.clients ⊤ q s

/-- What was shown of each object, and the name of its MAC key. -/
abbrev View (ι : Type) := Shown × List ι

/-- An object on wallet `j` has the key named `own j`. -/
def View.note (own : ℕ → ι) (v : View ι) (q : UQ) (a : q.Ans Leak) : View ι :=
  (v.1.note q a, match q, a with | .new _ j, true => v.2 ++ [own j] | _, _ => v.2)

def View.name (own : ℕ → ι) (v : View ι) : UQ → ι
  | .step n .. => v.2.getD n (own 0)
  | _ => own 0

abbrev Keys (ι : Type) := ι → Fin 32 → Byte

variable (mac : Bytes → Bytes → Comp Q R Bytes) (own : ℕ → ι)

/-- Seal and Check under the key that the object's name selects. -/
def sealings (keys : Keys ι) (q : UQ) (v : View ι) : M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × View ι) := do
  let x := q.put (Leak := Leak) (← v.1.fill (keyed mac (List.ofFn (keys (v.name own q)))) q)
  let a ← call (RG := UQ.Ans Leak) x.1
  pure (x.2 ▸ a, v.note own x.1 a)

variable [Fintype ι] [DecidableEq ι]

/-- The adversary behind the MAC and the keeper of the failure counts. -/
noncomputable def armed (l : Gate.Limits) (A : M.Adv UQ (UQ.Ans Leak) α) : M.Adv UQ (UQ.Ans Leak) α :=
  Gate.kept l false do
    let keys ← Comp.coin (PMF.uniformOfFintype (Keys ι))
    Prod.fst <$> wrap (sealings mac own keys) A ([], [])

noncomputable def game (l : Gate.Limits) (k : Kind) (b : Bool) (A : M.Adv UQ (UQ.Ans Leak) Bool) : PMF Bool :=
  M.run (Prod.fst <$> serve (free S) (Prod.fst <$> wrap (tokenClients k ⊤ b) (armed mac own l A) {}) {})

noncomputable def wholeAdv (l : Gate.Limits) (k : Kind) (A : M.Adv UQ (UQ.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (game S mac own l k false A) (game S mac own l k true A)

/-! ### The forgers -/

abbrev Many (ι : Type) (q : ι × MacQ) : Type := q.2.Ans

/-- One query, with Seal and Check sent to the holders of the keys. The clients are `S.clients ⊤`, which refuse a short key
under a reference that no client has validated. They agree with `free S` up to the first such refusal, which needs a forged tag. -/
noncomputable def relay (k : Kind) (b : Bool) (q : UQ) (s : View ι × World × S.Clients) :
    M.Adv (ι × MacQ) (Many ι) (q.Ans Leak × View ι × World × S.Clients) := do
  let x := q.put (Leak := Leak) (← s.1.1.fill (fun m => call (RG := Many ι) (s.1.name own q, m)) q)
  let o ← alone (serve (S.clients ⊤) (tokenClients k ⊤ b x.1 s.2.1) s.2.2)
  pure (x.2 ▸ o.1.1, s.1.note own x.1 o.1.1, o.1.2, o.2)

/-- Draws all keys but the one named `j`. -/
noncomputable def single (j : ι) (B : M.Adv (ι × MacQ) (Many ι) α) : M.Adv MacQ MacQ.Ans α := do
  let keys ← Comp.coin (PMF.uniformOfFintype (Keys ι))
  Prod.fst <$> wrap (fun q (u : Unit) => (·, u) <$>
    if q.1 = j then call (RG := MacQ.Ans) q.2 else keyed mac (List.ofFn (keys q.1)) q.2) B ()

/-- Runs the adversary once over `relay`, with the key `j` at the MAC's holder. -/
noncomputable def forger (l : Gate.Limits) (k : Kind) (b : Bool) (j : ι) (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    M.Adv MacQ MacQ.Ans Bool :=
  single mac j (Prod.fst <$> wrap (relay S own k b) (Gate.kept l false A) (([], []), {}, {}))

end Sylvanite.Tok.Whole
