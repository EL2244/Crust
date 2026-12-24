import Nunatak.Engine.Keygen.Statement.Game
/-! # The steps of the proof of `Realizes`

The proof passes through the game in which every run's honest pair takes its pair key and its records from random
functions (`simRun` of `Statement.Game`, the modes `Mode.sim`), which the simulator's honest parties run too.

* `HybridsClaim`: the real game and `simRun` differ by ML-KEM's failures and the IND-CCA terms, run by run, and by the two
  PRF terms under many keys.
* `SoundClaim`: in `simRun`, an honest verifier of the corrupt party's proof passes its test while the relations are
  false at the honest parties' values (`FalsePassed`) with chance at most one term for each call of `Chain`.
* `CouplingClaim`: `simRun` and the ideal game differ by that chance, and by calls that hit a key or salt of the honest
  pair. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- Modes with no outer calls. -/
abbrev PlainMode (G : FieldQ) (κ : Kem) (Yb : Type) := Mode G κ Yb Empty (fun e => e.elim)
/-- The game with the modes `mode` and no outer calls, with its last state. -/
def plainRun (mode : ℕ → PlainMode G κ Yb) (A : Adversary G κ Yb) : Prog (Call G κ) Call.Reply (Prop × List (Run G κ Yb)) :=
  (A.serve (host F c expandA mode) []).via fun
    | .inl x => call x
    | .inr e => e.elim
/-- The chance of the adversary's guess in that game, with random oracles. -/
def plainPr (mode : ℕ → PlainMode G κ Yb) (A : Adversary G κ Yb) : ℝ :=
  (Env.random Call.law).Pr (Prod.fst <$> plainRun F c expandA mode A)

/-! ## A false statement that passes -/

/-- The record of honest party `i`'s pair key `K_p` of a run at its `sid`, as `simGame` gives it: from the honest pair's
random function if `p = c`, and else `F` under the key. A record not yet drawn reads as an arbitrary one. -/
def Run.values (r : Run G κ Yb) (i p : Party) : KRec G :=
  let st := r.party i
  if p = c then ((r.tables.2 st.sid (.inr st.sid)).map (·.2)).getD (Classical.arbitrary _)
  else (F (st.keys p) (.inr st.sid)).2
/-- The relations of the corrupt party's proof at the honest parties' values: the dealer's proof if `c` is `D`, with `E₁`'s
digits and `o⁽¹⁾` and `E₂`'s digits and received `o⁽²⁾`; `E₁`'s proof if `c` is `E₁`, with `D`'s `o⁽¹⁾` and `s_A` and `E₂`'s
digits `x_C` and received `d₁`; `E₂`'s proof if `c` is `E₂`, with `D`'s `o⁽²⁾` and `s_B` and `E₁`'s digits `x_C` and
received `d₂`. A statement that did not arrive counts as holding. -/
def Run.Holds (r : Run G κ Yb) : Prop :=
  let (D, E₁, E₂) := (r.roles 0, r.roles 1, r.roles 2)
  let val (i : Party) (K : Piece) : KRec G := r.values F c i (r.roles (lacking K))
  if c = D then
    match (r.party E₂).got 2 D with
    | some (.dealt o₂ _) =>
      Check.Holds (shape 0) (u₀ (val E₁ 0).digit) (v₀ (val E₂ 1).digit) (negDealt (val E₁ 0).dealt) (negDealt o₂)
    | _ => True
  else if c = E₁ then
    match (r.party E₂).got 2 E₁ with
    | some (.signer _ d₁ _) =>
      Check.Holds (shape 1) (uOf (val D 0).dealt) (vOf (val E₂ 2).digit) (negPiece (val D 0).piece) (negPiece d₁)
    | _ => True
  else
    match (r.party E₁).got 3 E₂ with
    | some (.signerFinal _ d₂ _ _) =>
      Check.Holds (shape 2) (uOf (dealtTwo (val D 0).digit (val D 1).digit (val D 0).dealt)) (vOf (val E₁ 2).digit)
        (negPiece (val D 1).piece) (negPiece d₂)
    | _ => True
/-- An honest verifier of the corrupt party's proof has passed its test: it has answered the round in which it tests (its
stage went past that round), whatever it did after. -/
def Run.Passed (r : Run G κ Yb) : Prop :=
  let past (i : Party) (s : ℕ) := i ≠ c ∧ s < (r.party i).stage
  if c = r.roles 2 then past (r.roles 0) 5 ∨ past (r.roles 1) 5 else past (c + 1) 4 ∨ past (c + 2) 4
/-- **A false statement passed** in a run. -/
def FalsePassed (r : Run G κ Yb) : Prop := r.Passed c ∧ ¬ r.Holds F c
/-- The chance that a false statement passes in some run of the game where the honest pairs read random functions. -/
def falsePr (A : Adversary G κ Yb) : ℝ :=
  (Env.random Call.law).Pr ((fun o => ∃ r ∈ o.2, FalsePassed F c r) <$> simRun F c expandA A)

/-! ## The steps -/

/-- The count `t` of calls: the adversary's calls and deliveries, and the honest parties' calls. -/
def calls (n d q : ℕ) : ℝ := q + d + 2 ^ 12 * n

/-- **The hybrids over the runs and the keys.** -/
def HybridsClaim : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (A : Adversary G κ Yb) (n : ℕ),
    A.Calls (fun x => x matches .inr (.start _)) n →
    |realPr F c expandA A - simPr F c expandA A| ≤
      ∑ k ∈ range n, (κ.fails + |κ.drawn.cca .closed (toCca F c expandA A k)|) +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared F c expandA A)| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair F c expandA A)|

/-- **Soundness of the corrupt party's proof under Fiat–Shamir.** -/
def SoundClaim : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (A : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.deliver ..)) d →
    A.Calls Sum.isLeft q →
    falsePr F c expandA A ≤ calls n d q * 31 / ((Fintype.card G.E - 2 ^ 16 : ℕ) : ℝ) + 4 * calls n d q ^ 2 / 2 ^ 512

/-- **The simulation, up to a false statement that passes.** -/
def CouplingClaim : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (A : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.deliver ..)) d →
    A.Calls Sum.isLeft q →
    |simPr F c expandA A - idealPr F c expandA A| ≤
      falsePr F c expandA A + 2 ^ 8 * n * calls n d q / 2 ^ 256 + 4 * calls n d q ^ 2 / 2 ^ 512

end Nunatak.Engine.Keygen
