import Adaptive.Statement.Session
import Adaptive.Statement.ZeroSum

/-!
# Masked signing sessions

Each signer sends its commitment and its response under zero-sum masks, one family of masks for each kind of message.
The adversary schedules single messages, names the challenge of each session, and corrupts parties, which shows share,
nonces and all masks. The simulator joins those of `ZeroSum` and `Session`. It takes no guess of the corrupt set. For each
session it reads two values: the commitment `A` of a core of nonces, and `B`, the challenge times the secret plus the core's
part of the response. That these two values hide the secret is a further step. It needs wide nonces with an error part
that the response does not show, so a stock signing oracle does not serve. The masks of commitments are the *cover*, and
a party *falls* when it is corrupted.

What the model grants, and a protocol must earn:
* All signers of a session answer one challenge, the first that was named. Masks that cancel under two challenges can
  show the secret, so a protocol must key the masks of responses by the challenge or by a view that fixes it, and a
  signer must answer once for each nonce.
* Masks are uniform and independent for each session, which a programmable oracle on hidden pair keys gives.
* A session fixes its signers before any commitment is made, a trusted dealer shares the secret, and no image of a
  single share is public.
* Each response is released (no rejection), and the challenge is any linear map that the environment names at any time
  (no hash function, and no rule that ties it to the commitments).
-/

namespace Adaptive.Masked

open Finset Session

variable {N m d : ℕ} {L F V W X Γ : Type} [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [AddCommGroup Γ]

/-- A signer opens its masked commitment, the challenge of a session is named, a signer answers, or a party falls. -/
inductive Act (N : ℕ) (L F V : Type) [Field F] [AddCommGroup V] [Module F V]
  | opens (ℓ : L) (i : Fin N)
  | challenge (ℓ : L) (c : V →ₗ[F] V)
  | answers (ℓ : L) (i : Fin N)
  | corrupt (i : Fin N)

/-- What an act shows: the state of a party that falls, and the output of each family of masks. -/
structure Out (N : ℕ) (L V W X : Type) where
  state : Option (Session.Out L V W X)
  cover : Option (ZeroSum.Out N L W)
  response : Option (ZeroSum.Out N L V)

/-- The first challenge that was named for a session. -/
def challenge : List (Act N L F V) → L → Option (V →ₗ[F] V)
  | [], _ => none
  | .challenge ℓ' c :: as, ℓ => (challenge as ℓ).or (if ℓ = ℓ' then some c else none)
  | _ :: as, ℓ => challenge as ℓ

/-- The corruptions so far. -/
def falls : List (Act N L F V) → List (Session.Act N L F V)
  | [] => []
  | .corrupt i :: as => .corrupt i :: falls as
  | _ :: as => falls as

/-- The acts that send a commitment. -/
def opening (_ : List (Act N L F V)) : Act N L F V → Option (L × Fin N)
  | .opens ℓ i => some (ℓ, i)
  | _ => none

/-- The acts that send a response. A signer answers only once the challenge is named. -/
def answering (as : List (Act N L F V)) : Act N L F V → Option (L × Fin N)
  | .answers ℓ i => if (challenge as ℓ).isSome then some (ℓ, i) else none
  | _ => none

/-- Which acts send a message of one kind, given the earlier acts. -/
abbrev Kind (N : ℕ) (L F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  List (Act N L F V) → Act N L F V → Option (L × Fin N)

/-- An act as one family of masks sees it, where `v` gives the unmasked values. -/
def step (k : Kind N L F V) (v : List (Act N L F V) → L → Fin N → Γ) (as : List (Act N L F V)) :
    Act N L F V → Option (ZeroSum.Act N L Γ)
  | .corrupt i => some (.corrupt i)
  | a => (k as a).map fun x => .send x.2 x.1 (v as x.1 x.2)

/-- All acts so far, as one family of masks sees them. -/
def steps (k : Kind N L F V) (v : List (Act N L F V) → L → Fin N → Γ) : List (Act N L F V) → List (ZeroSum.Act N L Γ)
  | [] => []
  | a :: as => (step k v as a).toList ++ steps k v as

variable (P : Setting N L F V W X)

/-- The commitment of a signer, from its nonce. -/
def commitment (x : Option X) : W := x.elim 0 P.commit

/-- The response of a signer, from its nonce and its share. -/
noncomputable def response (as : List (Act N L F V)) (ℓ : L) (i : Fin N) (x : Option X) (u : V) : V :=
  x.elim 0 P.respond + (challenge as ℓ).getD 0 (weight P ℓ i • u)

/-- The nonce of a party in a session, if it is a signer. -/
def nonce (x : (ℓ : L) → {i // i ∈ P.signers ℓ} → X) (ℓ : L) (i : Fin N) : Option X :=
  if h : i ∈ P.signers ℓ then some (x ℓ ⟨i, h⟩) else none

/-- The share and nonces that a corruption shows. -/
def shown {T : Type} (sys : System (Session.Act N L F V) (Session.Out L V W X) T) (t : T) (as : List (Act N L F V)) :
    Act N L F V → Option (Session.Out L V W X)
  | .corrupt i => some (sys (falls as) (.corrupt i) t)
  | _ => none

/-- The protocol: nonces, the higher coefficients of the sharing, and two tapes of masks. -/
noncomputable def real (s : V) : System (Act N L F V) (Out N L V W X)
    ((((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V)) × ZeroSum.Tape N L W × ZeroSum.Tape N L V) := fun as a t =>
  let w := fun _ ℓ i => commitment P (nonce P t.1.1 ℓ i)
  let z := fun as ℓ i => response P as ℓ i (nonce P t.1.1 ℓ i) (share P s t.1.2 i)
  ⟨shown (Session.real P s) t.1 as a,
    (step opening w as a).map fun b => ZeroSum.real P.signers 0 (steps opening w as) b t.2.1,
    (step answering z as a).map fun b => ZeroSum.real P.signers 0 (steps answering z as) b t.2.2⟩

/-- What the simulator of one family of masks is told. It follows who has sent on a book with no values. It asks for
`total` only when a session closes, and for `own` only when a party that has sent falls. -/
def told (S : L → Finset (Fin N)) (k : Kind N L F V) (total : List (Act N L F V) → L → Γ)
    (own : List (Act N L F V) → L → Fin N → Γ) (as : List (Act N L F V)) (a : Act N L F V) :
    Option (ZeroSum.Leak N L Γ) :=
  let b := ZeroSum.book S (steps k (fun _ _ _ => (0 : Γ)) as)
  (step k (fun _ _ _ => (0 : Γ)) as a).map fun
    | .send i ℓ _ =>
      if b.MaySend S i ℓ then
        .send i ℓ (if (b.step S (.send i ℓ 0)).Closed S ℓ then some (total (a :: as) ℓ) else none)
      else .nothing
    | .corrupt i =>
      if i ∈ b.corrupt then .nothing
      else .corrupt i
        (fun ℓ => if b.MaySend S i ℓ ∧ (b.step S (.corrupt i)).Closed S ℓ then some (total (a :: as) ℓ) else none)
        fun ℓ => (b.sent ℓ i).map fun _ => own as ℓ i

/-- All that this simulator was told so far. -/
def allTold (S : L → Finset (Fin N)) (k : Kind N L F V) (total : List (Act N L F V) → L → Γ)
    (own : List (Act N L F V) → L → Fin N → Γ) : List (Act N L F V) → List (ZeroSum.Leak N L Γ)
  | [] => []
  | a :: as => (told S k total own as a).toList ++ allTold S k total own as

/-! The parts of an answer of the system below. -/
def sumW : Session.Out L V W X → W | .commitment w => w | _ => 0
def sumV : Session.Out L V W X → V | .response z => z | _ => 0
def nonceIn : Session.Out L V W X → L → Option X | .state _ x => x | _ => fun _ => none
def shareIn : Session.Out L V W X → V | .state u _ => u.getD 0 | _ => 0

/-- The simulator of the masked messages, on top of any system that answers sums and corruptions. -/
noncomputable def onTop {T : Type} (sys : System (Session.Act N L F V) (Session.Out L V W X) T) :
    System (Act N L F V) (Out N L V W X) (T × ZeroSum.Tape N L W × ZeroSum.Tape N L V) := fun as a t =>
  let state := fun as i => sys (falls as) (.corrupt i) t.1
  let tw := fun as ℓ => sumW (sys (falls as) (.commit ℓ) t.1)
  let tz := fun as ℓ => (challenge as ℓ).elim 0 fun c => sumV (sys (falls as) (.respond ℓ c) t.1)
  let ow := fun as ℓ i => commitment P (nonceIn (state as i) ℓ)
  let oz := fun as ℓ i => response P as ℓ i (nonceIn (state as i) ℓ) (shareIn (state as i))
  ⟨shown sys t.1 as a,
    (told P.signers opening tw ow as a).map fun l =>
      ZeroSum.simulator P.signers (allTold P.signers opening tw ow as) l t.2.1,
    (told P.signers answering tz oz as a).map fun l =>
      ZeroSum.simulator P.signers (allTold P.signers answering tz oz as) l t.2.2⟩

/-- **Masked sessions.** Under the hypotheses of `Session.Claim`, each event with at most `m` corrupted parties has one
chance in the protocol and beside the simulator, for each adaptive environment. -/
def Claim : Prop :=
  ∀ (N m d : ℕ) (L F V W X : Type) [Fintype L] [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Fintype W] [Fintype X] (P : Setting N L F V W X),
    Function.Injective P.point → (∀ i, P.point i ≠ 0) → m ≤ d → d ≤ N →
    (∀ ℓ, (P.signers ℓ).card = m + P.core ℓ ∧ d < (P.signers ℓ).card) →
    ∀ (s : V) (env : Env (Act N L F V) (Out N L V W X)) (n : ℕ) (E : List (Act N L F V × Out N L V W X) → Prop),
      (∀ v, E v → (order (falls (v.map Prod.fst))).length ≤ m) →
      chance (real (d := d) P s) env n E = chance (onTop P (Session.ideal (m := m) (d := d) P s)) env n E

/-- Each signer of the session has sent its message of this kind or is corrupted. -/
def Shut (Γ : Type) [AddCommGroup Γ] (S : L → Finset (Fin N)) (k : Kind N L F V) (as : List (Act N L F V)) (ℓ : L) : Prop :=
  (ZeroSum.book S (steps k (fun _ _ _ => (0 : Γ)) as)).Closed S ℓ

/-- **At closure alone.** The simulator of `Claim` is this one, with `A` and `B` from the core, by definition of
`Session.ideal`. It reads `A ℓ` only once each signer of `ℓ` has opened or is corrupted, and `B ℓ` only once each has answered
or is corrupted, at the one named challenge. -/
def AtClosure : Prop :=
  ∀ (N m d : ℕ) (L F V W X : Type) [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    (P : Setting N L F V W X) (A A' : L → W) (B B' : L → (V →ₗ[F] V) → V) (as : List (Act N L F V)) (a : Act N L F V),
    (∀ ℓ, Shut W P.signers opening (a :: as) ℓ → A ℓ = A' ℓ) →
    (∀ ℓ c, Shut V P.signers answering (a :: as) ℓ → challenge (a :: as) ℓ = some c → B ℓ c = B' ℓ c) →
    onTop P (Session.simulator (m := m) (d := d) P A B) as a = onTop P (Session.simulator (m := m) (d := d) P A' B') as a

end Adaptive.Masked
