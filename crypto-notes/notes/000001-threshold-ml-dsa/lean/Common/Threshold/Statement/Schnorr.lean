import Common.Threshold.Faults
/-! # Schnorr signatures under faults of machines: statements

Schnorr signatures lose their key when a nonce repeats or the key leaks. These claims check that the game sees it. A
written-out adversary of at most three moves forges with chance 1 under restores and under repeated coins, if the
challenges on the messages 0 and 1 always differ, under a leak, and under mobile corruption after an erasure that did
not happen or was undone. A last claim checks that a key generation which leaves the whole key with one party loses to one adaptive corruption.
The challenge is a fixed function `e` of the commitment and the message. For a random challenge, a uniform key and fresh
nonces, unforgeability without the faults is the usual claim from discrete logarithms. It is not shown here.

Three limits. The premise that the challenges on the messages 0 and 1 differ at every commitment holds for a table that is
chosen to meet it; a uniformly random table over a group and a field of `p` elements meets it with chance `(1 - 1/p)^p`,
which is at most `1/e`. No control shows that a named adversary fails without its fault: the key of the toy is a discrete
logarithm, which an unbounded adversary finds with no fault at all. So each claim shows only that the game records the
named adversary's win under its fault. The scheme of the last claim never signs, so that claim is a control on keys
alone. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type}

/-- The adversary forges at each level, counted at approval or at release, with chance 1. -/
def Breaks {τ : Types} {S : Scheme τ O RO} (M : Model S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Forgery τ)) : Prop :=
  ∀ level, M.adv E C (M.unapproved level) A = 1 ∧ M.adv E C (M.unanswered level) A = 1

/-- Two machines, cards of type `Card`, public keys in `G` and numbered messages. -/
abbrev SchnorrTypes (F G Card : Type) : Types :=
  { Id := Bool, Card := Card, Pub := G, Key := G, Msg := ℕ, Sig := G × F, Label := Unit }
/-- The verifier's equation, for the generator `b` and the challenge `e`. -/
def Accepts (b : G) (e : G → ℕ → F) (X : G) (m : ℕ) (s : G × F) : Prop := s.2 • b = s.1 + e s.1 m • X
/-- The signature on `m` under the secret key `k` with the nonce `n`. -/
def signWith (b : G) (e : G → ℕ → F) (k n : F) (m : ℕ) : G × F := (n • b, n + e (n • b) m * k)
/-- The secret key, from two signatures with one nonce on the messages 0 and 1. -/
def extract (e : G → ℕ → F) (s s' : G × F) : F := (s.2 - s'.2) / (e s.1 0 - e s.1 1)

/-- The committee of the one party. -/
def alone : Committee (SchnorrTypes F G Unit) := ⟨1, {()}, ()⟩
/-- The scheme of one party with a dealt key, which a machine and its clone both hold. The nonce of a signature comes
from the machine, the key, the run number and the coins of the step. A machine refuses a request that names another
holding or other signers. -/
abbrev schnorr (b : G) (e : G → ℕ → F) (keys : PMF F) {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) :
    Scheme (SchnorrTypes F G Unit) O RO where
  In := Empty
  Out := Option (G × F)
  State := F
  Coins := C
  setup := (fun k => (k • b, fun _ => k, ())) <$> sample keys
  card _ _ := ()
  given X h := h = ⟨X, alone⟩
  coins := coins
  step i run x c k := match x with
    | .inl (.sign r) => if r.share = ⟨k • b, alone⟩ ∧ r.signers = {()} then
        pure ((some (signWith b e k (nonce i k run c) r.msg), [.release ()]), k)
      else pure ((none, []), k)
    | _ => pure ((none, []), k)
  ideal _ _ x _ := x.elim
  verify _ X m s := pure (Accepts b e X m s)
theorem schnorr_tossed (b : G) (e : G → ℕ → F) (keys : PMF F) {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) :
    (schnorr (O := O) (RO := RO) b e keys coins nonce).Tossed := by
  refine ⟨?_, fun _ _ x _ => x.elim⟩
  rintro i run ((_ | _ | _ | _ | _) | x) c k <;> first | trivial | exact x.elim | (dsimp only; split_ifs <;> trivial)
/-- The request to sign `m` under the dealt key `X`. -/
def ask (X : G) (m : ℕ) : Command (SchnorrTypes F G Unit) := .sign ⟨⟨X, alone⟩, {()}, m, ()⟩
/-- The forgery on `m` that the secret key `k` makes. -/
def forge (b : G) (e : G → ℕ → F) (X : G) (k : F) (m : ℕ) : Forgery (SchnorrTypes F G Unit) :=
  ⟨⟨X, alone⟩, m, signWith b e k 0 m⟩

section
variable (b : G) (e : G → ℕ → F) (keys : PMF F)

/-- The scheme with nonces from the key, the machine and the run number, as a scheme that keeps no state derives them,
under restores of snapshots. -/
abbrev byRun (prf : F → Bool → ℕ → F) (keeps : F → ℕ → Bool) : Scheme (SchnorrTypes F G Unit) O RO :=
  (schnorr b e keys (.pure ()) fun i k run _ => prf k i run).restoring id keeps
/-- The adversary that gets a signature in the inner run 0, restores the state before it, and gets a second signature in
the inner run 0. -/
def replay (prf : F → Bool → ℕ → F) (keeps : F → ℕ → Bool) :
    Adversary (byRun (O := O) (RO := RO) b e keys prf keeps) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let step (run : ℕ) (y) := call (R := Move.Reply) (Move.step (S := byRun (O := O) (RO := RO) b e keys prf keeps) false run y)
  let s ← step (Nat.pair 0 0) (.inl (ask x.1 0))
  let _ ← step (Nat.pair 0 0) (.inr (.inr 1))
  let s' ← step (Nat.pair 0 1) (.inl (ask x.1 1))
  let read (y : Option (Option (Option (G × F)) × List (Note (SchnorrTypes F G Unit)))) := ((y.bind (·.1)).bind id).getD 0
  pure (forge b e x.1 (extract e (read s) (read s')) 2)
/-- **A nonce from the run number is not fresh**, whatever record of runs a restored state keeps. The adversary wins if
the challenges on the messages 0 and 1 always differ. -/
def RestoreBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) (prf : F → Bool → ℕ → F) (keeps : F → ℕ → Bool) (E : Env O RO), (∀ R, e R 0 ≠ e R 1) →
  Breaks (Model.static (S := byRun b e keys prf keeps) fun c => c.T - 1) E ∅ (replay b e keys prf keeps)

/-- The scheme with nonces from the coins of each step, under coins that repeat. -/
abbrev byCoins (coins : PMF F) : Scheme (SchnorrTypes F G Unit) O RO :=
  (schnorr b e keys coins fun _ _ _ c => c).repeating (schnorr_tossed b e keys coins _)
/-- The adversary that gets a signature of one machine, then a signature of its clone with the same coins. -/
def cloned (coins : PMF F) : Adversary (byCoins (O := O) (RO := RO) b e keys coins) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let step (i : Bool) (run : ℕ) (y) := call (R := Move.Reply) (Move.step (S := byCoins (O := O) (RO := RO) b e keys coins) i run y)
  let s ← step false 0 (.inl (ask x.1 0))
  let _ ← step true 0 (.inr (.inr (false, 0)))
  let s' ← step true 0 (.inl (ask x.1 1))
  let read (y : Option (Option (Option (G × F)) × List (Note (SchnorrTypes F G Unit)))) := ((y.bind (·.1)).bind id).getD 0
  pure (forge b e x.1 (extract e (read s) (read s')) 2)
/-- **Coins that a clone repeats give the key away**, if the challenges on the messages 0 and 1 always differ. -/
def RepeatBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys coins : PMF F) (E : Env O RO), (∀ R, e R 0 ≠ e R 1) →
  Breaks (Model.static (S := byCoins b e keys coins) fun c => c.T - 1) E ∅ (cloned b e keys coins)

/-- The scheme with any rule for nonces, whose machines leak their state. -/
abbrev leaky {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) : Scheme (SchnorrTypes F G Unit) O RO :=
  (schnorr b e keys coins nonce).leaking id
/-- The adversary that looks once at an honest machine's state. -/
def peek {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (m : ℕ) :
    Adversary (leaky (O := O) (RO := RO) b e keys coins nonce) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let y ← call (R := Move.Reply) (Move.step (S := leaky (O := O) (RO := RO) b e keys coins nonce) false 0 (.inr (.inr ())))
  pure (forge b e x.1 ((y.bind (·.1.getRight?)).getD 0) m)
/-- **A leak of the key is a break, and no excuse.** The machine stays honest, so the key stays protected. -/
def LeakBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (m : ℕ) (E : Env O RO),
  Breaks (Model.static (S := leaky b e keys coins nonce) fun c => c.T - 1) E ∅ (peek b e keys coins nonce m)

/-- The scheme whose machines erase the key when they are told to do other work, and say so. -/
abbrev erasing {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) : Scheme (SchnorrTypes F G Unit) O RO :=
  { schnorr b e keys coins nonce with
    step := fun i run x c k => match x with
      | .inl (.other _) => pure ((none, [.erased ⟨k • b, alone⟩]), 0)
      | x => (schnorr (O := O) (RO := RO) b e keys coins nonce).step i run x c k }
theorem erasing_tossed {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) :
    (erasing (O := O) (RO := RO) b e keys coins nonce).Tossed := by
  refine ⟨?_, fun _ _ x _ => x.elim⟩
  rintro i run ((_ | _ | _ | _ | _) | x) c k <;> first | trivial | exact x.elim | (dsimp only; split_ifs <;> trivial)
/-- The same scheme on machines that cannot erase. -/
abbrev hoarding {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) : Scheme (SchnorrTypes F G Unit) O RO :=
  (erasing b e keys coins nonce).keeping (erasing_tossed b e keys coins nonce)
/-- The adversary that tells a machine to erase its key, then corrupts it and reads the state that it left. -/
def dig {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (m : ℕ) :
    Adversary (hoarding (O := O) (RO := RO) b e keys coins nonce) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let _ ← call (R := Move.Reply) (Move.step (S := hoarding (O := O) (RO := RO) b e keys coins nonce) false 0 (.inl (.other ())))
  let s ← call (R := Move.Reply) (Move.corrupt (S := hoarding (O := O) (RO := RO) b e keys coins nonce) false)
  pure (forge b e x.1 (((s.bind (·.2.head?)).map (·.1)).getD 0) m)
/-- **An erasure that did not happen loses the key** under mobile corruption, where the machine still counts as honest. -/
def KeepingBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (m : ℕ) (E : Env O RO),
  Breaks (Model.roaming (S := hoarding b e keys coins nonce) fun c => c.T - 1) E ∅ (dig b e keys coins nonce m)

/-- The scheme that erases, under restores of snapshots. -/
abbrev backedUp {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (keeps : F → ℕ → Bool) :
    Scheme (SchnorrTypes F G Unit) O RO := (erasing b e keys coins nonce).restoring id keeps
/-- The adversary that tells a machine to erase its key, restores the state before that step, and corrupts the machine. -/
def revive {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (keeps : F → ℕ → Bool) (m : ℕ) :
    Adversary (backedUp (O := O) (RO := RO) b e keys coins nonce keeps) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let step (y) := call (R := Move.Reply) (Move.step (S := backedUp (O := O) (RO := RO) b e keys coins nonce keeps) false 0 y)
  let _ ← step (.inl (.other ()))
  let _ ← step (.inr (.inr 1))
  let s ← call (R := Move.Reply) (Move.corrupt (S := backedUp (O := O) (RO := RO) b e keys coins nonce keeps) false)
  pure (forge b e x.1 ((s.map (·.1)).getD 0) m)
/-- **A restore of a snapshot undoes an erasure**, so a backup of the key loses it under mobile corruption. -/
def BackupBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) {C : Type} (coins : PMF C) (nonce : Bool → F → ℕ → C → F) (keeps : F → ℕ → Bool) (m : ℕ) (E : Env O RO),
  Breaks (Model.roaming (S := backedUp b e keys coins nonce keeps) fun c => c.T - 1) E ∅ (revive b e keys coins nonce keeps m)

/-- The scheme with a key generation after which the party that ran it holds the whole key. -/
abbrev lone : Scheme (SchnorrTypes F G Bool) O RO where
  In := Empty
  Out := Unit
  State := F
  Coins := F
  setup := pure (b, fun _ => 0, ())
  card _ i := i
  coins := keys
  step _ _ x c k := match x with
    | .inl (.keygen _ _) => pure (((), [.key (c • b)]), c)
    | _ => pure (((), []), k)
  ideal _ _ x _ := x.elim
  verify _ X m s := pure (Accepts b e X m s)
/-- The committee in which both parties must sign. -/
def both : Committee (SchnorrTypes F G Bool) := ⟨2, univ, ()⟩
/-- The adversary that lets one party end key generation, then corrupts it. -/
def seize (m : ℕ) : Adversary (lone (O := O) (RO := RO) b e keys) (Forgery (SchnorrTypes F G Bool)) := fun _ => do
  let _ ← call (R := Move.Reply) (Move.step (S := lone (O := O) (RO := RO) b e keys) false 0 (.inl (.keygen both ())))
  let k ← call (R := Move.Reply) (Move.corrupt (S := lone (O := O) (RO := RO) b e keys) false)
  pure ⟨⟨k.getD 0 • b, both⟩, m, signWith b e (k.getD 0) 0 m⟩
/-- **A key that one party holds whole is lost to one corruption**, though that party made the key. -/
def SeizureBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) (m : ℕ) (E : Env O RO),
  Breaks (Model.adaptive (S := lone b e keys) fun c => c.T - 1) E ∅ (seize b e keys m)
end
end Common.Threshold.Witness
