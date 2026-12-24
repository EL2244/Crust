import Common.Threshold.Statement.Guess
/-! # Adaptive corruption from static corruption, with key generation among the parties

The reduction of `Statement/Guess` guesses the final corrupt set, runs the guessed machines itself and does not log
their steps. A key that only these machines announced does not count in its game. So without a dealer each claim below
covers a key only if it is *anchored*: the key is dealt, or a machine that the claim names announced it. A claim names
the machine by what the log shows of it at the end: never corrupted (`Log.Spared`); never corrupted and never
approving the forged message (`Log.Bystander`); or never corrupted and never releasing for it (`Log.Silent`). With
no anchor the guess fails (`GuessingUnanchored` is false), since a party may end key generation and then be corrupted.
`AnchorOfEnough` gives a premise under which a win at level 1 has an anchor: the corrupt parties and the parties that
announced the key number `T` or more.

**Scope.** The claims need a scheme with no ideal resource (`IsEmpty S.Ask`); restores and repeated coins, as
`Threshold/Faults` models them, call a store, so they are outside. The model's only rule on steps is `noResharing`, or
none in `GuessingSpared`, so a claim whose model caps honest work by reading the log does not plug in. Corruption only
grows: mobile corruption is outside, and so are quantum adversaries. `AdaptiveOne` asks that each machine carry a
distinct card and that the cards be the committee, for every public output. So cards are indices: cards that are
long-term public keys meet neither premise (`KeyCardsFail`), and one premise fails for a coordinator outside the committee or a
machine with a clone.

**Losses.** The loss is the number of sets that the reduction may guess. Level 0 against `f` corruptions costs
`N.choose f`. Level 1 costs `N.choose (T - 1)` over level 0 against `T - 1` static corruptions, whatever `f` is: about
2^1.6 at 2 of 3, 2^3.3 at 3 of 5, 2^7.7 at 7 of 10, 2^21.0 at 17 of 25 and 2^88.9 at 67 of 100, and above 2^192 from
143 of 214 on, with `T - 1` two thirds of `N` rounded down (computed). The smaller factor
`N.choose g / (T - 1).choose g`, for wins in which at most `g` parties are corrupt or take part, is not proven here, so
a claim whose wins have fewer such parties still pays the full factor: at 67 of 100 with `g = 33` the smaller factor
would be about 2^25.3. `GuessingSpared` sums over all sets of at most `n` machines, about 2^100 at 67 of 100 with
`n = 66`. `GuessCost` counts the reduction's steps of every kind, and not its signing requests alone. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The key is given, or a machine that meets `P` ended key generation with it. -/
def Log.Anchored (w : Log S) (h : Holding τ) (P : τ.Id → Prop) : Prop := S.given w.pub h ∨ ∃ c ∈ h.com.parties,
  w.Party c fun i => P i ∧ ∃ run aux, w.Started i run (.keygen h.com aux) ∧ w.Noted i run (.key h.key)
/-- The goal `win`, for keys that are given or that a machine meeting `P` announced. -/
def Goal.anchored (win : Goal S (Forgery τ)) (P : Log S → Forgery τ → τ.Id → Prop) : Goal S (Forgery τ) := fun f g => do
  pure ((← win f g) ∧ g.log.Anchored f.origin (P g.log f))
/-- The machine is never corrupted. -/
def Log.Spared (w : Log S) (_ : Forgery τ) (i : τ.Id) : Prop := ¬ w.Corrupt i
/-- The machine is never corrupted, and never approves the forged message under the key. -/
def Log.Bystander (w : Log S) (f : Forgery τ) (i : τ.Id) : Prop :=
  ¬ w.Corrupt i ∧ ∀ run r, r.share = f.origin → r.msg = f.msg → ¬ w.Started i run (.sign r)
/-- The machine is never corrupted, and no machine with its card releases for the forged message under the key. A
bystander whose card no other machine carries is silent, so with distinct cards this anchor covers more keys. -/
def Log.Silent (w : Log S) (f : Forgery τ) (i : τ.Id) : Prop :=
  ¬ w.Corrupt i ∧ ∀ r, r.share = f.origin → r.msg = f.msg → ¬ w.Answered (S.card w.pub i) r

/-- `Guessing` with no dealer, for keys that a machine announced which is never corrupted. -/
def GuessingSpared : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id] [IsEmpty S.Ask]
  (f : Committee τ → ℕ) (E : Env O RO) (A : Adversary S (Forgery τ)) (n : ℕ) (l : Fin 5), A.Corrupts n →
  let Ma : Model S := .adaptive f; let Ms : Model S := .static f; let Gs := (univ : Finset (Finset τ.Id)).filter (#· ≤ n)
  let B (G : Finset τ.Id) := guess true (fun _ => True) ∅ G A
  Ma.adv E ∅ ((Ma.unapproved l).anchored Log.Spared) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unapproved l) (B G) ∧
  Ma.adv E ∅ ((Ma.unanswered l).anchored Log.Spared) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unanswered l) (B G) ∧
  Ma.adv E ∅ ((Ma.unreleased l).anchored Log.Spared) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unreleased l) (B G)

/-- `Guessing` at approval, with no dealer and for all keys. This form is false. -/
def GuessingUnanchored : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id]
  [IsEmpty S.Ask] (f : Committee τ → ℕ) (E : Env O RO) (A : Adversary S (Forgery τ)) (n : ℕ) (l : Fin 5), A.Corrupts n →
  let Ma : Model S := .adaptive f; let Ms : Model S := .static f
  Ma.adv E ∅ (Ma.unapproved l) A ≤ ∑ G ∈ (univ : Finset (Finset τ.Id)).filter (#· ≤ n),
    Ms.adv E G (Ms.unapproved l) (guess true (fun _ => True) ∅ G A)

/-- One committee `c₀` that bears `f` corrupt parties and never moves its key, under static or adaptive corruption. -/
def Model.one (c₀ : Committee τ) (f : ℕ) (adaptive : Prop) : Model S :=
  { tolerates c B := c = c₀ ∧ #B ≤ f, corruptible _ _ := adaptive, allows _ _ _ x := Model.noResharing x }
/-- One committee of `N` parties whose cards are indices, and no resharing. Against `f < T` adaptive corruptions, level 0, counted at approval or at release,
follows from level 0 against `f` static ones by a sum of `N.choose f` terms, for keys that are dealt or that a machine
announced which is never corrupted. Level 1 follows from level 0 against `T - 1` static corruptions by a sum of
`N.choose (T - 1)` terms: the reduction guesses a set that holds the parties that are corrupted or take part in a request
for the message. Counted at approval, it covers keys that are dealt or that a machine announced which is never corrupted
and never approves the message; counted at release, keys that are dealt or that a machine announced which is never
corrupted and never releases for the message. -/
def AdaptiveOne : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id] [IsEmpty S.Ask]
  (c₀ : Committee τ) (f : ℕ) (E : Env O RO) (A : Adversary S (Forgery τ)),
  (∀ p, Function.Injective (S.card p)) → (∀ p, univ.image (S.card p) = c₀.parties) → f < c₀.T → c₀.T ≤ #c₀.parties →
  let Ma : Model S := .one c₀ f True; let Ms (g : ℕ) : Model S := .one c₀ g False
  let B (G : Finset τ.Id) := guess true Model.noResharing ∅ G A
  let static (g : ℕ) (win : Goal S (Forgery τ)) := ∑ G ∈ univ.powersetCard g, (Ms g).adv E G win (B G)
  Ma.adv E ∅ ((Ma.unapproved 0).anchored Log.Spared) A ≤ static f ((Ms f).unapproved 0) ∧
  Ma.adv E ∅ ((Ma.unanswered 0).anchored Log.Spared) A ≤ static f ((Ms f).unanswered 0) ∧
  Ma.adv E ∅ ((Ma.unapproved 1).anchored Log.Bystander) A ≤ static (c₀.T - 1) ((Ms (c₀.T - 1)).unapproved 0) ∧
  Ma.adv E ∅ ((Ma.unanswered 1).anchored Log.Silent) A ≤ static (c₀.T - 1) ((Ms (c₀.T - 1)).unanswered 0)

/-- When the anchor costs nothing at level 1: if the corrupt parties and the parties that announced the key number `T`
or more, then a win at level 1 has an anchor. Counted at approval, some machine that announced the key is never corrupted
and never approves the message; counted at release, some such machine is never corrupted and never releases for it.
Mobile corruption is left out, since there a corrupt party may count as honest for a holding that it erased. -/
def AnchorOfEnough : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (w : Log S)
  (f : Forgery τ), ¬ M.mobile →
  M.Enough w f.origin (fun c => w.Party c fun i => ∃ run aux, w.Started i run (.keygen f.origin.com aux) ∧
    w.Noted i run (.key f.origin.key)) →
  (M.New w w.Approved false 1 f → w.Anchored f.origin (w.Bystander f)) ∧
  (M.New w w.Answered true 1 f → w.Anchored f.origin (w.Silent f))

/-- **A control on the premises on cards.** If a machine's card is its long-term public key, read from the public output,
then with two machines and two values of a key, the cards of some public output collide, and no one set of cards is the
image for every public output. So `AdaptiveOne` and `AdaptiveHistory` do not reach cards that are keys. -/
def KeyCardsFail : Prop := ∀ (K : Type) [DecidableEq K] (a b : K), a ≠ b → ∀ (N : ℕ)
  (card : (Fin (N + 2) → K) → Fin (N + 2) → K), (∀ p i, card p i = p i) →
  ¬ (∀ p, Function.Injective (card p)) ∧ ¬ ∃ P : Finset K, ∀ p, univ.image (card p) = P

/-- With a dealer and no step that announces a key, every key that counts is given, so the restriction to anchored keys costs nothing. -/
def DealtAnchored : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (E : Env O RO)
  (C : Finset τ.Id) (A : Adversary S (Forgery τ)) (l : Fin 5) (P : Log S → Forgery τ → Prop)
  (Q : Log S → Forgery τ → τ.Id → Prop), S.Dealt → M.adv E C (M.forged l P) A ≤ M.adv E C ((M.forged l P).anchored Q) A

def Move.isStep : Move S → Bool | .step .. => true | _ => false
/-- The cost of the reduction: if the adversary makes at most `q` oracle calls and `s` steps, and each step of a machine
makes at most `c` calls, then the reduction makes at most `q + c * s` oracle calls and `s` steps, and corrupts no machine
during the game. -/
def GuessCost : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [IsEmpty S.Ask] (α : Type)
  (adaptive : Bool) (ok : Command τ ⊕ S.In → Prop) (C G : Finset τ.Id) (A : Adversary S α) (q s c : ℕ),
  (∀ x, (A x).Calls Move.isOracle q) → (∀ x, (A x).Calls Move.isStep s) →
  (∀ i run x t a, (S.step i run x t a).Calls (fun _ => true) c) →
  let B := guess adaptive ok C G A
  (∀ x, (B x).Calls Move.isOracle (q + c * s)) ∧ (∀ x, (B x).Calls Move.isStep s) ∧ B.Corrupts 0
end Common.Threshold
