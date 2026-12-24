import LowerBounds.Signer.Statement.Beside
/-! # The delay after finality

The *lag* counts network delays from finality until some honest party holds the signature. One delay is `Δ` ticks, for
any `Δ`, so parties may act between deliveries. There are `N = 3f + 1` parties: `C` has `f` of them, `X` has `f + 1`,
and `Y` stands for the rest.

**Any view.** Each run starts at genesis with a *past*, in which all parties follow Simplex under any network. The
attack starts in a tick `t₀` in which all parties enter one view `v` on one parent. Packets of the past may still be
under way. If each packet takes one delay, each view begins in this way (`Steady`).

**(a) One delay.** In run 1 each packet from tick `t₀` on takes one delay, and the block `b` of view `v` is final after
three. In run 2 that block is never final, yet the copy of a party `g` passes through the states that `g` has in run 1
until one delay after finality. So whatever `g` holds in run 1 by then, the adversary holds in run 2. The two runs
corrupt different parties, so their common past has no fault.

**(b) One delay for each opening.** From tick `t₀` on, links with a corrupt end take one tick, which is as near to
instant as ticks allow, and links between honest parties take `Δ`.

All three adversaries are written out. They name no block that the party has not received, and write no payload. -/
noncomputable section
namespace LowerBounds.Signer.Lag
open Classical Finset MeasureTheory

variable {P Pay : Type}

/-- The network of the past, and the tick `t` and the view `v` in which the attack starts. -/
structure Past (P : Type) where
  net : ℕ → P → P → ℕ
  later : ∀ s a d, s < net s a d
  (t v : ℕ)

variable (E : Past P)

/-- All parties follow Simplex under the network of the past. The parties of `M` send a message of the signer only
where `tell` allows it. -/
def Past.play (M : Finset P) (tell : ℕ → P → P → Prop) : Adversary P Pay where
  bad := M
  net := E.net
  later := E.later
  hear _ _ _ := True
  keep _ _ _ := True
  tell := tell
  extra _ _ _ _ := ⟨∅, ∅⟩
  fake _ _ _ := ∅

/-- The run with no fault. -/
def Past.calm : Adversary P Pay := E.play ∅ fun _ _ _ => True

/-- Run 1. The parties of `C` are corrupt, and follow the code in the past. Then they hear one another alone, and their
code's packets go to `C` and `X` alone. After two delays they add bare votes to finalize the block of view `v` that
they voted to notarize. -/
def first (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P) : Adversary P Pay where
  bad := C
  net s a d := if s < E.t then E.net s a d else s + Δ
  later s a d := by have := E.later s a d; split_ifs <;> omega
  hear t _ a := t ≤ E.t ∨ a ∈ C
  keep t _ d := t < E.t ∨ d ∈ C ∨ d ∈ X
  tell t _ d := t < E.t ∨ d ∈ C ∨ d ∈ X
  extra t p _ n := ⟨∅, {e | t = E.t + 2 * Δ ∧ e.1 = p ∧ ∃ b, b.view = E.v ∧ e.2 = .finalize b ∧ .notarize b ∈ n.cast}⟩
  fake _ _ _ := ∅

/-- The links that carry the code's packets in run 1. -/
def Link (C X : Finset P) (a d : P) : Prop := if a ∈ C then d ∈ C ∨ d ∈ X else d ∉ C

/-- Run 2. The parties of `K` are corrupt, and run the honest code until three delays after `t₀`. Then they vote to
nullify view `v`, and to notarize and finalize the proposal of view `v + 1`. The copies are fed the votes to finalize
that `C` adds in run 1. A packet of the past arrives as in run 1, if its addressee reads it there. A later packet takes
one delay if it leaves
* on a link of run 1 before tick `t₀ + 2Δ`,
* on a link of run 1 to `g` before tick `t₀ + 3Δ`,
* from the timeout `t₀ + T` on, from any party but the honest ones of `X`, or
* from tick `t₀ + T + 4Δ` on.

Each other packet arrives in tick `t₀ + T + 5Δ`. -/
def second (Δ : ℕ) (hΔ : 0 < Δ) (T : ℕ) (C X K : Finset P) (g : P) : Adversary P Pay where
  bad := K
  net s a d :=
    if s < E.t then if E.net s a d ≤ E.t ∨ (d ∈ C → a ∈ C) then E.net s a d else E.t + T + 5 * Δ
    else if (s < E.t + 2 * Δ ∨ s < E.t + 3 * Δ ∧ d = g) ∧ Link C X a d ∨ E.t + T ≤ s ∧ (a ∉ X ∨ a ∈ K) then s + Δ
    else max s (E.t + T + 4 * Δ) + Δ
  later s a d := by have := E.later s a d; split_ifs <;> omega
  hear _ _ _ := True
  keep t _ _ := t < E.t + 3 * Δ
  tell t _ _ := t < E.t + 3 * Δ
  extra t p _ n := ⟨∅, {e | e.1 = p ∧ (t = E.t + T ∧ e.2 = .nullify E.v ∨ t = E.t + T + 2 * Δ ∧
    ∃ a b, (a, b) ∈ n.props ∧ b.view = E.v + 1 ∧ (e.2 = .notarize b ∨ e.2 = .finalize b))}⟩
  fake t _ n := {e | t = E.t + 3 * Δ ∧ e.1 ∈ C ∧ ∃ a b, b.view = E.v ∧ e.2 = .finalize b ∧ (a, .notarize b) ∈ n.seen}

variable (R : Simplex P) (D : Design P Pay)

/-- In tick `t₀` each party enters view `v` and may extend the block `a`. No block of a view between the two has been
voted for by `2f + 1` parties. -/
def Enters (A : Adversary P Pay) (ω : P → D.S) (a : Block Pay) : Prop :=
  (∀ p, let n := (state R D A ω E.t p).1; n.view = E.v ∧ n.since = E.t ∧ R.Extends n.seen E.v a) ∧
    ∀ c : Block Pay, c.view < E.v → R.Quorum {e | e.2 ∈ (state R D A ω E.t e.1).1.cast} (.notarize c) → c.view ≤ a.view

/-- The block on the parent `a` that the code of the leader of view `v` proposes in tick `t₀`. -/
def block (A : Adversary P Pay) (ω : P → D.S) (a : Block Pay) : Block Pay :=
  .mk E.v a (D.pay (R.lead E.v) ((run R D A ω E.t).st (R.lead E.v)).2 E.v a)

/-- The past in which each packet takes one delay, up to the start of view `k + 1`. -/
def steady (P : Type) (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) : Past P :=
  ⟨fun s _ _ => s + Δ, fun _ _ _ => Nat.lt_add_of_pos_right hΔ, 2 * Δ * k, k + 1⟩

/-- **Each view can be attacked.** If each packet takes one delay, all parties enter view `k + 1` in tick `2Δk` on a
parent of view `k`, whichever messages of the signer are held back. -/
def Steady : Prop :=
  ∀ (P Pay : Type) [Fintype P] (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (M : Finset P)
    (tell : ℕ → P → P → Prop) (ω : P → D.S), Fintype.card P = 3 * R.f + 1 → 3 * Δ ≤ R.T →
    let E := steady P Δ hΔ k
    ∃ a, a.view = k ∧ Enters E R D (E.play M tell) ω a

/-- The setting: `f ≥ 2`, no timer fires within three delays, and `C` holds the leader of view `v`. -/
def Setting [Fintype P] (Δ : ℕ) (C X : Finset P) : Prop :=
  Fintype.card P = 3 * R.f + 1 ∧ 2 ≤ R.f ∧ 3 * Δ ≤ R.T ∧ #C = R.f ∧ #X = R.f + 1 ∧ Disjoint C X ∧ R.lead E.v ∈ C

/-- The corrupt set of run 2 is `g` with `f - 1` other parties of `X`. The leader of view `v + 1` is outside `X` and
`K`. -/
def Second (C X K : Finset P) (g : P) : Prop :=
  g ∉ C ∧ g ∈ K ∧ K ⊆ insert g X ∧ #K = R.f ∧ R.lead (E.v + 1) ∉ X ∪ K

/-- Partial synchrony. At most `f` parties are corrupt. From some tick `H` on each packet takes one delay at most, and
earlier packets arrive by `H + Δ`. -/
def Settles (Δ : ℕ) (A : Adversary P Pay) : Prop :=
  #A.bad ≤ R.f ∧ ∃ H, ∀ s a d, A.net s a d ≤ max s H + Δ

/-- **The two runs**, in each world and after each past. In run 1 the block is final from tick `t₀ + 3Δ` on and not
before. In run 2 it is never final, another block that is neither its ancestor nor its descendant is, and the copy of
`g` follows `g` of run 1 until tick `t₀ + 4Δ`. Run 2 is partially synchronous and uses no fast link. -/
def TwoRuns : Prop :=
  ∀ (P Pay : Type) [Fintype P] (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (C X K : Finset P)
    (g : P) (ω : P → D.S) (a : Block Pay), Setting E R Δ C X → Second E R C X K g → Enters E R D E.calm ω a →
    let b := block E R D E.calm ω a
    let A := first E Δ hΔ C X
    let A' := second E Δ hΔ R.T C X K g
    (∀ t, Final R D A ω t b ↔ E.t + 3 * Δ ≤ t) ∧ (∀ t, ¬ Final R D A' ω t b) ∧
      (∃ b', Final R D A' ω (E.t + R.T + 4 * Δ) b' ∧ ¬ b.Below b' ∧ ¬ b'.Below b) ∧
      (∀ t < E.t + 4 * Δ, copy R D A' ω t g = state R D A ω t g) ∧
      Settles R Δ A' ∧ ∀ s a d, E.t ≤ s → s + Δ ≤ A'.net s a d

/-- Under `A` the signer signs final blocks alone: each block whose signature a copy holds is final at some time. -/
def FinalAlone (A : Adversary P Pay) (ω : P → D.S) : Prop :=
  ∀ g ∈ A.bad, ∀ t b, D.holds (copy R D A ω t g).2 b → ∃ u, Final R D A ω u b

/-- A weaker demand: under `A`, each block whose signature a copy holds lies on one chain with each final block. -/
def OnChain (A : Adversary P Pay) (ω : P → D.S) : Prop :=
  ∀ g ∈ A.bad, ∀ t b, D.holds (copy R D A ω t g).2 b → ∀ u b', Final R D A ω u b' → b.Below b' ∨ b'.Below b

/-- The second demand follows from the first. -/
def Weaker : Prop :=
  ∀ (P Pay : Type) [Fintype P] (R : Simplex P) (D : Design P Pay) (A : Adversary P Pay) (ω : P → D.S),
    Fintype.card P = 3 * R.f + 1 → #A.bad ≤ R.f → FinalAlone R D A ω → OnChain R D A ω

/-- In run 1 an honest party holds the signature on `b` less than one delay after tick `t₀ + 3Δ`. -/
def Early (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P) (ω : P → D.S) (b : Block Pay) : Prop :=
  ∃ h ∉ C, ∃ t < E.t + 4 * Δ, D.holds (state R D (first E Δ hΔ C X) ω t h).2 b

/-- **(a)** Let `C` hold the leader of view `v + 1` as well. A signer that stays on the chain in each form of run 2 lags
one delay or more in run 1. This holds world by world, with run 2 chosen for the party that signs in run 1. -/
def OneDelay : Prop :=
  ∀ (P Pay : Type) [Fintype P] (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P)
    (ω : P → D.S) (a : Block Pay), Setting E R Δ C X → R.lead (E.v + 1) ∈ C → Enters E R D E.calm ω a →
    (∀ K g, Second E R C X K g → OnChain R D (second E Δ hΔ R.T C X K g) ω) →
    ¬ Early E R D Δ hΔ C X ω (block E R D E.calm ω a)

/-- **Random worlds.** Some form of run 2, chosen before the world, gives its adversary the signature on a block that
conflicts with a final one. Its chance is at least a share `1 / (2f + 1)` of the chance that all parties enter view
`v` as `Enters` says and the lag in run 1 is below one delay. -/
def Guess : Prop :=
  ∀ (P Pay : Type) [Fintype P] (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → P → D.S), Setting E R Δ C X → R.lead (E.v + 1) ∈ C →
    ∃ K g, Second E R C X K g ∧ Settles R Δ (second (Pay := Pay) E Δ hΔ R.T C X K g) ∧
      μ {ω | ∃ a, Enters E R D E.calm (w ω) a ∧ Early E R D Δ hΔ C X (w ω) (block E R D E.calm (w ω) a)} ≤
        (2 * R.f + 1) * μ {ω | ¬ OnChain R D (second E Δ hΔ R.T C X K g) (w ω)}

/-- On the blocks that are due, the lag is below one delay in each run in which all packets take one delay. A block
holds its ancestors and their payloads, so `Due` may read the chain. -/
def Quick (Due : Block Pay → Prop) (Δ : ℕ) (ω : P → D.S) : Prop :=
  ∀ A : Adversary P Pay, #A.bad ≤ R.f → (∀ s a d, A.net s a d = s + Δ) → ∀ u b, Due b → Final R D A ω u b →
    ∃ g ∉ A.bad, ∃ t < u + Δ, D.holds (state R D A ω t g).2 b

/-- **(a), for a signer that may skip blocks.** Let `f ≥ 2`, and let the timeout last three delays or more. Let some
block be due that the run with no fault and one delay for each packet proposes. Then a signer that stays on the chain
in each form of run 2 does not always lag less than one delay on due blocks. -/
def NotQuick : Prop :=
  ∀ (P Pay : Type) [Fintype P] (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (ω : P → D.S)
    (Due : Block Pay → Prop) (k : ℕ) (a : Block Pay), Fintype.card P = 3 * R.f + 1 → 2 ≤ R.f → 3 * Δ ≤ R.T →
    let E := steady P Δ hΔ k
    Enters E R D E.calm ω a → Due (block E R D E.calm ω a) →
    (∀ C X K g, Setting E R Δ C X → Second E R C X K g → OnChain R D (second E Δ hΔ R.T C X K g) ω) →
    ¬ Quick R D Due Δ ω

/-- The party has received the block `b` or a descendant, in a proposal or in a vote. -/
def Knows (n : Node P Pay) (b : Block Pay) : Prop :=
  ∃ a b', b.Below b' ∧ ((a, b') ∈ n.props ∨ (a, .notarize b') ∈ n.seen ∨ (a, .finalize b') ∈ n.seen)

/-- In the run under `A` the signature on `b` needs the openings `1, .., r`. `point m k` says that the message `m`
carries a point of opening `k`, or a value made from such points, and `carries x k` says the same of the payload `x`.
`got s k` says that the party has received one, from another party or in a block. A party sends or proposes a point of
opening 1 only once it has received `b`, and a point of a later opening only after the opening before. The signature
needs the last opening. -/
structure Openings (A : Adversary P Pay) (ω : P → D.S) (b : Block Pay) (r : ℕ) where
  point : D.M → ℕ → Prop
  carries : Pay → ℕ → Prop
  got : D.S → ℕ → Prop
  start : ∀ p k, ¬ got (ω p) k
  arrives : ∀ t p k, got (state R D A ω t p).2 k → got ((run R D A ω t).st p).2 k ∨
    (∃ u a m, a ≠ p ∧ A.net u a p = t ∧ ((run R D A ω t).sent u a p).2 = some m ∧ point m k) ∨
    ∃ w c x, Knows (state R D A ω t p).1 (.mk w c x) ∧ carries x k
  makes : ∀ t p d k, let q := (run R D A ω (t + 1)).sent t p d
    (∃ m, q.2 = some m ∧ point m (k + 1)) ∨ (∃ w c x, .mk w c x ∈ q.1.props ∧ carries x (k + 1)) →
    if k = 0 then Knows (state R D A ω t p).1 b else got (state R D A ω t p).2 k
  last : ∀ t p, D.holds (state R D A ω t p).2 b → got (state R D A ω t p).2 r

/-- The corrupt party `l` follows Simplex until it has proposed in tick `t₀`. In the past it sends the messages of the
signer that `tell` allows. Then it passes on each vote that it receives, and sends nothing else. -/
def instant (Δ : ℕ) (hΔ : 0 < Δ) (l : P) (tell : ℕ → P → P → Prop) : Adversary P Pay where
  bad := {l}
  net s a d := if s < E.t then E.net s a d else if a = l ∨ d = l then s + 1 else s + Δ
  later s a d := by have := E.later s a d; split_ifs <;> omega
  hear _ _ _ := True
  keep t _ _ := t ≤ E.t
  tell t p d := t < E.t ∧ tell t p d
  extra t _ _ n := ⟨∅, {e ∈ n.seen | E.t ≤ t}⟩
  fake _ _ _ := ∅

/-- **(b)** The block is final in tick `t₀ + 5`, and no honest party holds its signature before tick `t₀ + rΔ + 1`. So
the lag is at least `r` delays less four ticks, however many ticks a delay has. The premise on openings is asked of the
written run alone. If the code of the leader `l` makes points on its block ahead of time, `tell` can hold them back. -/
def Delays : Prop :=
  ∀ (P Pay : Type) [Fintype P] (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (r : ℕ)
    (ω : P → D.S) (tell : ℕ → P → P → Prop) (a : Block Pay),
    Fintype.card P = 3 * R.f + 1 → 1 ≤ R.f → 2 ≤ Δ → 3 ≤ R.T → 1 ≤ r →
    let l := R.lead E.v
    let b := block E R D (E.play {l} tell) ω a
    let A := instant E Δ hΔ l tell
    Enters E R D (E.play {l} tell) ω a → Openings R D A ω b r →
    Settles R Δ A ∧ Final R D A ω (E.t + 5) b ∧
      ∀ g ∉ A.bad, ∀ t, D.holds (state R D A ω t g).2 b → E.t + r * Δ + 1 ≤ t

end LowerBounds.Signer.Lag
