import Ml87.Glaze.Centred.Statement.Rounds
-- A copy of `Glaze.Centred.Statement.Seeds` at the constants of ML-DSA-87.
/-! # The centred row: key generation from one secret

Step 0 of proofs/glaze-keygen.md. A party holds a lasting seed of 64 bytes, which gives its identity key and its KEM key. A run takes 64 fresh bytes and hashes them with the seed into the secret `run`.
It reads its coin, seeds, coins of encapsulation, fresh string, hedge and the key of its noise `ψ` under this secret. All else is `scheme₅`. `unseeded` makes up the seeds of the corrupt parties,
enrols the keys that they give, and answers the new oracles itself. The primitives are functions of their coins here, and they call no oracle. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed)
variable {Γ : Setting} {α : Type}

/-- Primitives as functions of uniform coins. -/
structure Coined extends Primitives where
  (idKey : B32 → sig.PK × sig.SK) (kemKey : Dig → kem.EK × kem.DK) (encapsAt : kem.EK → B32 → kem.CT × Shared32) (signAt : sig.SK → Bytes → B32 → Option sig.Sig)
  id_eq : Env.closed.law sig.keygen = (Common.unif B32).map idKey
  kem_eq : Env.closed.law kem.keygen = (Common.unif Dig).map kemKey
  encaps_eq : ∀ k, Env.closed.law (kem.encaps k) = (Common.unif B32).map (encapsAt k)
  sign_eq : ∀ k m, Env.closed.law (sig.sign k m) = (Common.unif B32).map (signAt k m)
/-- The labels enrol-identity, enrol-kem, run, draw with its kinds 0 to 5, and centre. -/
inductive Ora₀ (ρ : Row)
  | identity (seed : Dig) | kem (seed : Dig) | run (seed : Dig) (i : Party ρ) (count : ℕ) (bytes : Dig)
  | coin (run : Dig) | seed (run : Dig) (U : PieceSet ρ) | capsule (run : Dig) (j : Party ρ) | fresh (run : Dig) | hedge (run : Dig) | key (run : Dig)
  | centre (salt : Dig) (i : Party ρ) (key : Dig)
abbrev Ora₀.Ans {ρ : Row} : Ora₀ ρ → Type
  | identity _ | seed .. | capsule .. | fresh _ | hedge _ => B32 | kem _ | run .. | coin _ | key _ => Dig | centre .. => Pair
def Ora₀.law {ρ : Row} : (z : Ora₀ ρ) → PMF z.Ans
  | centre .. => ownNoise ρ | identity _ | seed .. | capsule .. | fresh _ | hedge _ | kem _ | run .. | coin _ | key _ => Common.unif _
variable (π : Coined)
abbrev Hash₀ (Γ : Setting) := Hash₅ Γ π.toPrimitives ⊕ Ora₀ Γ.ρ
abbrev Hashes₀ (Γ : Setting) : Hash₀ π Γ → Type := Two (Hashes₅ Γ π.toPrimitives) Ora₀.Ans
abbrev Calls₀ (Γ : Setting) := Prog (Hash₀ π Γ ⊕ Ask₅ Γ π.toPrimitives) (Two (Hashes₀ π Γ) Ask₅.Ans)
variable {π} {D : Draws Γ.Δ Γ.R} (test : ℕ → Pair → Prop) (i : Party Γ.ρ)
def laws₀ : (z : Hash₀ π Γ) → PMF (Hashes₀ π Γ z) | .inl z => laws₅ z | .inr z => z.law
def drawn (z : Ora₀ Γ.ρ) : Calls₀ π Γ z.Ans := call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inl (.inr z))
def hashed₀ (z : Ora₅ π.toPrimitives Γ.ρ) : Calls₀ π Γ z.Ans := call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inl (.inl (.inr z)))
/-- How party `i` with the lasting seed `seed` answers the operations of a run with the secret `x`. It forms its secret keys from the seed at each use. -/
def operate₀ (seed x : Dig) (run : ℕ) : (y : Op₅ π.toPrimitives Γ) → Secrets Γ.ρ × Stored D → Calls₀ π Γ (y.Ans × Secrets Γ.ρ × Stored D)
  | .crypt (.sign m), s => do pure (π.signAt (π.idKey (← drawn (.identity seed))).2 m (← drawn (.hedge x)), s)
  | .crypt (.verify _ vk m σ), s => pure (π.checks vk m σ, s)
  | .crypt (.encaps _ l ek), s => do pure (π.encapsAt ek (← drawn (.capsule x l)), s)
  | .crypt (.decaps c), s => do pure (π.opens (π.kemKey (← drawn (.kem seed))).2 c, s)
  | .toss, s => do let c ← drawn (.coin x); (·, { coin := c }, s.2) <$> hashed₀ (.coin i c)
  | .commit r, s => do
    let ψ ← if Γ.ρ.α₀ = none then pure 0 else do drawn (.centre r.salt i (← drawn (.key x)))
    let m ← forMembers (univ.erase i) 0 fun j => if Γ.ρ.α₀ = none then pure 0 else hashed₀ (.mask r.salt {i, j} (r.roots j))
    let v := if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ U with Deals i U, s.1.key.piece U) + signed univ i m
    let op : Opened₅ := (v, ∑ U, lagrange U (point i) • image r.a.2 (s.1.key.piece U), ← drawn (.fresh x))
    (·, { s.1 with op }, s.2) <$> hashed₀ (.commit r.sid i op)
  | y, s => (operate₅ i test run y s).via fun
    | .inl (.inl z) => call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inl (.inl z)) | .inl (.inr z) => call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inr z)
    | .inr (.sign _) => pure none | .inr (.verify ..) => pure False | .inr (.encaps _ _ ek) => pure (π.encapsAt ek 0) | .inr (.decaps _) => pure 0
/-- Round 1 on the seeds `s`, as in `first`. -/
def firstOn (keys : Listed Γ π.toPrimitives) (count : ℕ) (s : Box Γ.ρ) : Code₅ π.toPrimitives Γ (Said₅ π.toPrimitives Γ × Option (Run π.toPrimitives Γ.ρ)) := do
  let cm ← op₅ .toss
  let e ← others i none fun j => do
    let e ← op₅ (.crypt (.encaps count j (keys j).2)); let box := Box.only i j (s + (← hashed (.pad i j cm e)))
    pure (some (e, (⟨e.1, box, ← hashed (.tag i j cm e box)⟩ : Parcel π.toPrimitives Γ.ρ)))
  pure (.one cm fun j => (e j).map (·.2), some { round := 2, cm, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none })
variable (π D)
/-- **Glaze with key generation from one secret.** A start tests (G0) and (G1). -/
abbrev scheme₀ : Scheme (types₅ Γ) (Hash₀ π Γ) (Hashes₀ π Γ) where
  In := In₅ π.toPrimitives Γ
  Out := Said₅ π.toPrimitives Γ
  State := Dig × (ℕ → Dig × Option (Run π.toPrimitives Γ.ρ) × Secrets Γ.ρ) × Folder × Stored D
  Shared := Register Γ π.toPrimitives
  Ask := Ask₅ Γ π.toPrimitives
  Ans := Ask₅.Ans
  setup := do
    let seed ← sample (Common.unif (Party Γ.ρ → Dig)); let ora (z : Ora₀ Γ.ρ) := call (R := Hashes₀ π Γ) (.inr z)
    let keys ← each _ fun l => do pure ((π.idKey (← ora (.identity (seed l)))).1, (π.kemKey (← ora (.kem (seed l)))).1)
    pure ((), fun l => (seed l, fun _ => (0, none, {}), {}, fun _ => none), { keys })
  card _ i := i
  coins := pure ()
  step i run x _ s := do
    let (seed, runs, f, z) := s
    let go (y : Dig) (code : Code₅ π.toPrimitives Γ (Said₅ π.toPrimitives Γ × Option (Run π.toPrimitives Γ.ρ) × Folder)) :=
      (fun r => ((r.1.1, match r.1.1 with | .loaded k => [.key k] | _ => []), seed, update runs run (y, r.1.2.1, r.2.1), r.1.2.2, r.2.2)) <$>
        code.serve (operate₀ test i seed y run) ((runs run).2.2, z)
    if x matches .inl (.keygen ..) then
      let keys ← call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inr .describe); let bytes ← sample (Common.unif Dig)
      if (Injective (keys · |>.1) ∧ Injective (keys · |>.2)) ∧ seed ≠ 0 ∧ bytes ≠ 0 ∧ seed ≠ bytes then
        let y ← drawn (.run seed i (f.count + 1) bytes); let b ← across fun U => if Deals i U then drawn (.seed y U) else pure 0
        go y ((fun r => (r.1, r.2, { f with count := f.count + 1 })) <$> firstOn i keys f.count b)
      else go 0 (pure (.quiet, none, f))
    else go (runs run).1 (control₅ i True True x (runs run).2.1 f)
  ideal := register
  verify _ key M σ := accepts (fun b => call (R := Hashes₀ π Γ) (.inl (.inl (.inl (.inl b))))) 75 key M σ
variable {π D test}
/-- The same log, read as one of `scheme₅`. -/
def log₅ (w : Log (scheme₀ π D test)) : Log (scheme₅ π.toPrimitives D test) :=
  ⟨(), w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
variable (π D test) in
/-- The caps and the goal of `Statement/Rounds`. -/
def model₀ (R₀ Qa Qs Qr : ℕ) : Model (scheme₀ π D test) :=
  { Model.static fun c => c.T - 1 with allows w := (modelOn D test True True _ _ _ R₀ Qa Qs Qr).allows (log₅ w) }
def forged₀ (R : ℕ) : Goal (scheme₀ π D test) (Claimed π.toPrimitives Γ) := fun a g =>
  onOracles (forgedOn (ora := call) (use := byKeys) (list := fun _ k => k) (fun _ vk m s => pure (π.checks vk m s)) R a
    ⟨log₅ g.log, fun _ => (((π.idKey 0).2, (π.kemKey 0).2), fun _ => (none, {}), {}, fun _ => none), g.shared⟩)
variable (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R R₀ : ℕ) (A : Adversary (scheme₀ π D test) (Claimed π.toPrimitives Γ))
/-- The chance of a forgery. -/
def generated₀ : ℝ := (Env.random laws₀).Pr ((model₀ π D test R₀ n.Qa n.Qs Qr).game C (forged₀ R) A)
def Counted₀ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step .. | .ideal _ (.coins ..)) (A x) n.qM
/-- The adversary of `scheme₅`. -/
def unseeded₀ : Adversary (scheme₅ π.toPrimitives D test) (Claimed π.toPrimitives Γ) := fun _ => do
  let move (x : Move (scheme₅ π.toPrimitives D test)) : Prog (Move (scheme₅ π.toPrimitives D test)) Move.Reply x.Reply := call x
  let seed ← sample (Common.unif (Party Γ.ρ → Dig))
  let play : Prog (Move (scheme₀ π D test)) Move.Reply (Claimed π.toPrimitives Γ) := do
    let ora (z : Ora₀ Γ.ρ) := call (Q := Move (scheme₀ π D test)) (R := Move.Reply) (.oracle (.inr z))
    let _ ← forMembers C none fun l => do
      call (Q := Move (scheme₀ π D test)) (.ideal (some l) (.enrol (π.idKey (← ora (.identity (seed l)))).1 (π.kemKey (← ora (.kem (seed l)))).1))
    A ((), fun l => if l ∈ C then some (seed l, fun _ => (0, none, {}), {}, fun _ => none) else none)
  Prod.fst <$> play.serve (fun
    | .oracle (.inl z), T => (·, T) <$> move (.oracle z)
    | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
    | .step i run x, T => (·, T) <$> move (.step i run x)
    | .ideal c x, T => (·, T) <$> move (.ideal c x)
    | .corrupt _, T => pure (none, T)) (fun _ => none : (z : Ora₀ Γ.ρ) → Option z.Ans)
/-- Guessed or equal seeds, fresh bytes, secrets and keys of noises, and a test of (G1) that fails. A step makes at most three such values. -/
def secretLoss (N : ℕ) : ℝ := (n.q + 3 * n.qM + N + 1) ^ 2 / 2 ^ 512
/-- **Step 0.** Values from one secret act as fresh values. -/
def OneSecret : Prop := ∀ (Γ : Setting) (π : Coined) (D : Draws Γ.Δ Γ.R) test C (n : Numbers) Qr R R₀ (A : Adversary (scheme₀ π D test) _), Counted₀ n A →
  generated₀ C n Qr R R₀ A ≤ generated C n Qr R R₀ (unseeded₀ C A) + secretLoss n Γ.ρ.N ∧ Counted₅ n (unseeded₀ C A)

end Glaze.Game.Generated
