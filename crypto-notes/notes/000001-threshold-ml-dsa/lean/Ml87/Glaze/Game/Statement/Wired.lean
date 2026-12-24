import Ml87.Glaze.Game.Statement.Generated
import Ml87.Glaze.Gyre.Links.Statement.Provider
-- A copy of `Glaze.Game.Statement.Wired` at the constants of ML-DSA-87.
/-! # Glaze with key generation, on signatures and a KEM

The parties run the code of `Statement/KeyGen`, and they now answer its calls of signatures and channels themselves (`answering`). Each party has an identity key and a
KEM key, as of ML-DSA-87 and ML-KEM-1024. In step 1 it encapsulates to each other party. A pair hashes its two keys with the view of step 1. Seeds travel under pads from
this key, and masks are expanded from it. A corrupt party may replace its two keys until an honest party first reads the description.

`Statement/WiredClaims` has the reductions and the claims.

**Ideal here.** The coins of a key, which open when an honest party loads the key. All parties read one description from a register, and no message names it. Identity and
KEM keys serve this protocol alone. Views are lists, and a signed text is a one-to-one code of place, view and message. The two primitives call no oracle, draw from a true
source and share no hash with the protocol, and the input checks of FIPS 203 are not modelled. Masks are exactly uniform, where proofs/glaze.md reduces 80 bits for a coefficient.
All that `Statement/KeyGen` says of draws holds here.

**Differences from proofs/glaze.md.**
* A mask names the view of step 1 and the pair, where that file names the salt.
* Identity signatures do not call the verifier's hash. At this set an identity key and the group key are both keys of ML-DSA-87, and the proof of Corollary 3 lets identity
  signatures call the verifier's hash at the same lengths, as queries that Game 7 tests and the solver forwards. Here the scheme of `Suite` calls no oracle, while the verifier
  calls a random oracle on bytes. So this step of the proof is in no claim, and no count of hash calls holds these calls. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {ρ : Row} {Γ : Setting} {α : Type}

/-- The key of one encapsulation. -/
abbrev Shared32 := Gyre.Links.Key
/-- A signature scheme and a KEM, with codes for signed texts and ciphertexts. -/
structure Suite (ρ : Row) extends Primitives where
  (text : Party ρ × Item ρ → Bytes) (toBytes : kem.CT → Bytes) (ofBytes : Bytes → kem.CT)
  text_inj : Injective text
  back : ∀ c, ofBytes (toBytes c) = c
/-- The key of a pair, the pad of a seed and a mask. -/
inductive Ora₆ (ρ : Row)
  | link (v : Entries ρ) (a b : Party ρ) (lo hi : Shared32) | pad (k : B32) (U : PieceSet ρ) | mask (k : B32) (v : Entries ρ) (a b : Party ρ)
abbrev Ora₆.Ans : Ora₆ ρ → Type | link .. | pad .. => B32 | mask .. => Part
def Ora₆.law : (z : Ora₆ ρ) → PMF z.Ans | link .. | pad .. | mask .. => Common.unif _
abbrev Hash₆ (Γ : Setting) := ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ.ρ) ⊕ Ora₆ Γ.ρ
abbrev Hashes₆ (Γ : Setting) : Hash₆ Γ → Type := Two (Hashes₅ Γ) Ora₆.Ans
def laws₆ : (z : Hash₆ Γ) → PMF (Hashes₆ Γ z)
  | .inl (.inl (.inl _)) => Common.unif Out
  | .inl (.inl (.inr (.inl (.inl z)))) | .inl (.inl (.inr (.inl (.inr z)))) | .inl (.inl (.inr (.inr z))) | .inl (.inr z) | .inr z => z.law
variable (π : Suite Γ.ρ)

/-! ## The resources and the steps of a party -/
/-- The description, whether an honest party has read it, the loaded keys and their coins. -/
structure Register where
  (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) (fixed : Prop := False) (live : Set (Ident Γ.ρ) := ∅) (coins : Ident Γ.ρ → Ideal Γ := fun _ => {})
inductive Ask₆ | enrol (vk : π.sig.PK) (ek : π.kem.EK) | describe | live (x : Ident Γ.ρ) | coins (x : Ident Γ.ρ) (y : Ask₃ Γ)
abbrev Ask₆.Ans {π : Suite Γ.ρ} : Ask₆ π → Type
  | enrol .. | live _ => Unit | describe => Party Γ.ρ → π.sig.PK × π.kem.EK | coins _ y => y.1.Ans
/-- The uses of the primitives. `encaps k l` is for the party `l` in the run number `k` of the caller. -/
inductive Crypt | sign (m : Bytes) | verify (l : Party Γ.ρ) (vk : π.sig.PK) (m : Bytes) (s : π.sig.Sig)
  | encaps (k : ℕ) (l : Party Γ.ρ) (ek : π.kem.EK) | decaps (c : π.kem.CT)
abbrev Crypt.Ans {π : Suite Γ.ρ} : Crypt π → Type
  | sign _ => Option π.sig.Sig | verify .. => Prop | encaps .. => π.kem.CT × Shared32 | decaps _ => Shared32
inductive In₆ | next (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) | last (sigs : Party Γ.ρ → Option π.sig.Sig)
  | session (x : Ident Γ.ρ) (y : (scheme₃ Γ).In)
/-- What a run keeps for its channels: the keys that it sent and got, its own seeds, the sealed seeds, and its last signature. -/
structure Wire where
  (sent got : Party Γ.ρ → Shared32 := 0) (kept : PieceSet Γ.ρ → B32 := 0) (sealed : PieceSet Γ.ρ × Party Γ.ρ → B32 := 0) (sig : Option π.sig.Sig := none)
abbrev Code₆ := Prog ((Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π) (Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans)
variable {π}
def register {Q : Type} {R : Q → Type} (bad : Party Γ.ρ → Prop) (c : Option (Party Γ.ρ)) : (x : Ask₆ π) → Register π → Prog Q R (x.Ans × Register π)
  | .enrol vk ek, z => pure ((), if z.fixed then z else c.elim z fun i => { z with keys := update z.keys i (vk, ek) })
  | .describe, z => pure (z.keys, { z with fixed := z.fixed ∨ ∃ i ∈ c, ¬ bad i })
  | .live x, z => pure ((), if ∃ i ∈ c, ¬ bad i then { z with live := insert x z.live } else z)
  | .coins x y, z => if x ∈ z.live then (fun r => (r.1, { z with coins := update z.coins x r.2 })) <$> sample (ideal₂ bad c y.1 (z.coins x))
      else (·.1, z) <$> sample (ideal₂ bad c y.1 {})
def ora₆ (z : Hash₆ Γ) : Code₆ π (Hashes₆ Γ z) := call (R := Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans) (.inl (.inl z))
def ask₆ (x : Ask₆ π) : Code₆ π x.Ans := call (R := Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans) (.inl (.inr x))
def crypt (x : Crypt π) : Code₆ π x.Ans := call (R := Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans) (.inr x)
/-- How party `i` answers the calls in its code, on the messages `es` with the signatures `sigs`. -/
def answering (i : Party Γ.ρ) (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) :
    (y : _ ⊕ Ask₅ Γ) → Wire π → Code₆ π (Two (Hashes₅ Γ) Ask₅.Ans y × Wire π) :=
  let key (v l) (w : Wire π) : Code₆ π B32 := if i < l then ora₆ (.inr (.link v i l (w.sent l) (w.got l))) else ora₆ (.inr (.link v l i (w.got l) (w.sent l)))
  fun
  | .inl z, w => (·, w) <$> ora₆ (.inl z)
  | .inr (.sign x), w => (fun s => ((), { w with sig := s })) <$> crypt (.sign (π.text (i, x)))
  | .inr (.check l x), w => (·, w) <$> (sigs l).elim (pure False) fun s => crypt (.verify l (keys l).1 (π.text (l, x)) s)
  | .inr (.send v U l s), w => if l = i then pure ((), { w with kept := update w.kept U s }) else do
      pure ((), { w with sealed := update w.sealed (U, l) (s + (← ora₆ (.inr (.pad (← key v l w) U)))) })
  | .inr (.read v U), w => (anyOf (Deals · U)).elim (pure (none, w)) fun l => if l = i then pure (some (w.kept U), w) else do
      pure (some ((es l).tag.2 (U, i) - (← ora₆ (.inr (.pad (← key v l w) U)))), w)
  | .inr (.mask v l), w => do (·, w) <$> ora₆ (.inr (.mask (← key v l w) v (min i l) (max i l)))
  | .inr (.coins x y), w => (·, w) <$> ask₆ (.coins x y)
variable (π) (test : ℕ → Pair → Prop)
/-- The state of `scheme₅`, the channels of each run, and the number of runs of key generation. -/
abbrev Inner₆ := (scheme₅ Γ test).State × (ℕ → Wire π) × ℕ
variable {π}
/-- One step of party `i`. It starts a run only if the listed keys differ from place to place. -/
def wired (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (s : Inner₆ π test) :
    Code₆ π (((Said₅ Γ × Option π.sig.Sig) × List (Note (types₅ Γ))) × Inner₆ π test) := do
  let keys ← ask₆ .describe
  let inner (es sigs y z) (w : Wire π) := ((scheme₅ Γ test).step i run y () z).serve (answering i keys es sigs) { w with sig := none }
  let out (k : ℕ) (r : ((Said₅ Γ × List (Note (types₅ Γ))) × (scheme₅ Γ test).State) × Wire π) :=
    (((r.1.1.1, r.2.sig), r.1.1.2), r.1.2, update s.2.1 run r.2, k)
  match x with
  | .inl (.keygen c a) =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then
      let e ← each _ fun l => if l = i then pure ([], 0) else Prod.map π.toBytes id <$> crypt (.encaps s.2.2 l (keys l).2)
      out (s.2.2 + 1) <$> inner (fun _ => {}) (fun _ => none) (.inl (.keygen c (a.1, (e · |>.1), 0))) s.1 { sent := (e · |>.2) }
    else pure (((.quiet, none), []), s)
  | .inl t => out s.2.2 <$> inner (fun _ => {}) (fun _ => none) (.inl t) s.1 (s.2.1 run)
  | .inr (.next es sigs) => do
    let w := s.2.1 run
    let got ← if ∃ r ∈ (s.1.1 run).1, r.trail = [] then each _ fun l => if l = i then pure 0 else crypt (.decaps (π.ofBytes ((es l).tag.1 i))) else pure w.got
    let r ← inner es sigs (.inr (.next es)) s.1 { w with got }
    out s.2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then inner es sigs (.inr (.seal (fun _ => [], r.2.sealed))) r.1.2 r.2 else pure r
  | .inr (.last sigs) => do
    let r ← inner (fun _ => {}) sigs (.inr .last) s.1 (s.2.1 run)
    match r.1.1.1 with | .loaded y => ask₆ (.live y) | _ => pure ()
    pure (out s.2.2 r)
  | .inr (.session y z) => out s.2.2 <$> inner (fun _ => {}) (fun _ => none) (.inr (.session y z)) s.1 (s.2.1 run)

/-! ## The scheme and the game -/
section Scheme
variable {O : Type} {RO : O → Type} (ora : (z : Hash₆ Γ) → Prog O RO (Hashes₆ Γ z))
  (use : Party Γ.ρ → π.sig.SK × π.kem.DK → (x : Crypt π) → Prog O RO x.Ans) (list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK)
/-- The scheme, where `ora` answers the oracles, `use` the primitives, and `list` gives the keys that are listed at first. -/
abbrev schemeOn : Scheme (types₅ Γ) O RO where
  In := In₆ π
  Out := Said₅ Γ × Option π.sig.Sig
  State := (π.sig.SK × π.kem.DK) × Inner₆ π test
  Shared := Register π
  Ask := Ask₆ π
  Ans := Ask₆.Ans
  setup := do
    let id ← each _ fun _ => closed π.sig.keygen; let kem ← each _ fun _ => closed π.kem.keygen
    pure ((), fun i => (((id i).2, (kem i).2), (fun _ => (none, {}), fun _ => none), fun _ => {}, 0), { keys i := list i ((id i).1, (kem i).1) })
  card _ i := i
  coins := pure ()
  step i run x _ s := (fun r => (r.1, s.1, r.2)) <$> (wired test i run x s.2).via fun
    | .inl (.inl z) => onOracles (ora z) | .inl (.inr y) => call (R := Two RO Ask₆.Ans) (.inr y) | .inr y => onOracles (use i s.1 y)
  ideal := register
  verify _ key M σ := accepts (fun b => ora (.inl (.inl (.inl b)))) 75 key M σ
variable {test ora use list}
/-- The log without signatures. -/
def unsigned (w : Log (schemeOn test ora use list)) : Log (scheme₅ Γ test) := ⟨(), w.events.map fun
  | .step i run x y notes => .step i run (x.map id fun | .next es _ => .next es | .last _ => .last | .session a b => .session a b) y.1 notes
  | .corrupt i => .corrupt i⟩
variable (test ora use list) in
def modelOn (R₀ Qa Qs Qr : ℕ) : Model (schemeOn test ora use list) := { Model.static fun c => c.T - 1 with
  allows w i run x := (model₅ Γ test True R₀ Qa Qs Qr).allows (unsigned w) i run
    (x.map id fun | .next es _ => .next es | .last _ => .last | .session a b => .session a b) }
abbrev Claimed (π : Suite Γ.ρ) := Ident Γ.ρ × (Party Γ.ρ → π.sig.Sig) × Bytes × Sig
/-- The goal `forged`, where the adversary shows the signatures of all parties on the identifier. -/
def forgedOn (verify : (l : Party Γ.ρ) → π.sig.PK → Bytes → π.sig.Sig → Prog O RO Prop) (R : ℕ) : Goal (schemeOn test ora use list) (Claimed π) :=
  fun (x, sigs, M, σ) g => do
    let ok ← each _ fun l => verify l (g.shared.keys l).1 (π.text (l, .inr x)) (sigs l)
    pure ((← accepts (fun b => ora (.inl (.inl (.inl b)))) 75 x.k.pk M σ) ∧ (∀ l, ok l) ∧ #(numbered (unsigned g.log)) ≤ R ∧
      ∀ i run r, g.log.Started i run (.sign r) → (plainRequest r).share = holding x.k → r.msg ≠ M)
end Scheme
/-- The primitives on the party's own keys. -/
def byKeys {O : Type} {RO : O → Type} (_ : Party Γ.ρ) (k : π.sig.SK × π.kem.DK) : (x : Crypt π) → Prog O RO x.Ans
  | .sign m => closed (π.sig.sign k.1 m) | .verify _ vk m s => pure (π.checks vk m s)
  | .encaps _ _ ek => closed (π.kem.encaps ek) | .decaps c => pure (π.opens k.2 c)
variable (π) in
/-- Glaze with key generation on signatures and a KEM, over ideal coins. -/
abbrev scheme₆ := schemeOn (π := π) test call byKeys fun _ k => k
variable (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R R₀ : ℕ) (A : Adversary (scheme₆ π test) (Claimed π))
/-- The chance of a forgery. -/
def generated₆ : ℝ := (Env.random laws₆).Pr ((modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game C (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) A)
variable {test} in
def Counted₆ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step .. | .ideal _ (.coins ..)) (A x) n.qM

end Glaze.Game.Generated
