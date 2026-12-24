import Aggregate.Inner.Statement.Basics
/-! # The inner proof for unregistered keys: parts and their joining

This module cuts the inner verifier for unregistered keys (section 5 of specs/unregistered-keys.md) into parts and
states what each part must satisfy. The verifier is a tree of prover messages and verifier draws, and one node of the
tree draws one round. `Doomed ε R p` says that each round of `p` leaves a doomed state with chance at most `ε`, and
that a doomed end refuses or returns an output that fails `R`. The module ends with two statements: sound parts give a
sound verifier, and, as a control, live parts give a verifier that is not doomed. A name declared here replaces the
same name of the base inner proof, and every other name keeps its meaning there. -/
open Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- The ranges of words that links 0 to 3 cover in a slot. Link q starts at word `linkBase q` and covers 2^(`linkLen q`)
words. The values are the bases and counts of word coordinates in the table of links on O1, in section 5 of specs/unregistered-keys.md. -/
def linkBase : Fin 4 → ℕ := ![114688, 114688, 126976, 122880]
@[inherit_doc linkBase] def linkLen : Fin 4 → ℕ := ![14, 13, 12, 13]

/-- The output of the checks on the arithmetic table and of the link. `link0` and `link2` are the claims VL and VA on O1,
`onC2` is the link's claim on O2, `onC3` holds the four claims on O3 (the two of R6, then R4 and R8), and `wires`
holds the claims on gamma, beta, alpha and omega. `u` and `u'` are the draws that fix links 1 and 3. -/
structure Machine (E : Type) where
  (link0 link2 : Link E)
  onC2 : Claim E
  onC3 : Fin 4 → Claim E
  wires : Fin 4 → Leaving E
  (u u' : E)

section Holds
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The claim `l` holds on the table `a` of O1 over the word range of link `q`. The sum runs over slots i below 2^`n`,
offsets j below 2^(`linkLen q`) and bits b below 64. Each term is eq(`l.pl`, i) times `l.wt b j` times bit b of word
`linkBase q + j` of slot i, and the sum equals `l.val`. -/
def LinkAt (n lr0 : ℕ) (q : Fin 4) (l : Link E) (a : Tab K) : Prop :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ linkLen q), ∑ b : Fin 64,
    eqv n l.pl i * l.wt b j * bitE β (slot n lr0 a i (linkBase q + j)) b = l.val

/-- The sample claim on the table `a` of O1, for slots of 2^17 words. The first `n` coordinates of `p` are the slot point
and the next 17 are the word point. The extension of the slots' words, read in `E`, equals `v` at this point. -/
def Sample1 [Algebra K E] (n lr0 : ℕ) (p : ℕ → E) (v : E) (a : Tab K) : Prop :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ 17),
    eqv n p i * eqv 17 (fun k => p (n + k)) j * algebraMap K E (slot n lr0 a i j) = v

end Holds

/-- The inner verifier of one size class on one statement, cut into parts. `β` is the basis that gives the bits of a word,
`cm` gives the points of the code, `n` is the count of slot bits, and `lr0` is the count of word bits that go into a
row index of O1. `g₀` and `g₁` are the two groups of the opening, `ids₁`, `ids₂` and `ids₃` are the sent columns of
O1, O2 and O3, and `data` holds the tables on which the leaving claims lie: the two circuits, gamma, beta, alpha and
omega. `frontA` is the ring check up to phi, `frontB` is its rest, `machine` is the arithmetic table with the link,
`link1` and `link3` build these links from their draws, `boolean` is the Boolean half and `opening` is the opening.
`Good`, `Ring`, `Tie`, `Pub` and `Circuit` are conditions on a table of O1, `Middle` also reads the clear items, and
`Checks` and `Rows` read the clear items, a table of O1 and a table of group 1. -/
structure Parts (K E : Type) [Field K] [Algebra (ZMod 2) K] where
  β : Module.Basis (Fin 64) (ZMod 2) K
  cm : ℕ → K
  (n lr0 : ℕ)
  (g₀ g₁ : Group)
  (ids₁ ids₂ ids₃ : Finset ℕ)
  data : Data E
  frontA : Prot (Items K)
  frontB : Items K → Prot (Items K)
  machine : Items K → Prot (Machine E)
  (link1 link3 : E → Link E)
  boolean : (Fin 4 → Link E) → (ℕ → E) → E → Prot (PointClaim E × Leaving E × Leaving E)
  opening : Tab K → Tab K → PointClaim E → (Fin 7 → Claim E) → Prot Unit
  (Good Ring Tie Pub Circuit : Tab K → Prop)
  Middle : Items K → Tab K → Prop
  (Checks Rows : Items K → Tab K → Tab K → Prop)

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  (P : Parts K E)

/-- The seven claims of group 1, in the order of the opening. They are the samples `s₂` of O2 and `s₃` of O3, the link's
claim on O2, and the four claims on O3. -/
def seven (s₂ s₃ : Claim E) (m : Machine E) : Fin 7 → Claim E :=
  Fin.cons s₂ (Fin.cons s₃ (Fin.cons m.onC2 m.onC3))

/-- The four links on O1, in order. Links 0 and 2 come from `m`. Links 1 and 3 are built from the draws `m.u` and `m.u'`. -/
def links (m : Machine E) : Fin 4 → Link E := ![m.link0, P.link1 m.u, m.link2, P.link3 m.u']

/-- The whole inner verifier after the first message, which ends with the word `f₁` of O1. It samples O1, runs `frontA`,
takes and samples the word of O2, runs `frontB`, takes and samples the word of O3, and then runs `machine`, `boolean`
and `opening`. It returns the six claims that leave: the two of the Boolean half (signature circuit, then block
circuit) and the four of `wires`. -/
noncomputable def tree (f₁ : Tab K) : Prot (List (Leaving E)) :=
  draw (Fin (P.n + 17) → E) fun p₁ => send E fun v₁ =>
  P.frontA.bind fun t₀ =>
  send (Tab K) fun f₂ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₂ =>
  send E fun v₂ =>
  (P.frontB t₀).bind fun t =>
  send (Tab K) fun f₃ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₃ =>
  send E fun v₃ =>
  (P.machine t).bind fun m =>
  (P.boolean (P.links m) (point p₁) v₁).bind fun o =>
  (P.opening f₁ (joinWords P.ids₂ f₂ f₃) o.1
    (seven (sample P.g₁ 0 (point p₂) v₂) (sample P.g₁ 1 (point p₃) v₃) m)).bind fun _ =>
  ret (o.2.1 :: o.2.2 :: List.ofFn m.wires)

/-- All claims in `m` are true. Links 0 and 2 hold on the table `a` of O1, the claims on O2 and O3 hold on the table `b`
of group 1, and the four claims of `wires` hold on `data`. -/
def MachineTrue (m : Machine E) (a b : Tab K) : Prop :=
  LinkAt P.β P.n P.lr0 0 m.link0 a ∧ LinkAt P.β P.n P.lr0 2 m.link2 a ∧ m.onC2.Holds P.β P.g₁ b ∧
    (∀ i, (m.onC3 i).Holds P.β P.g₁ b) ∧ ∀ i, (m.wires i).Holds P.data

/-- Soundness of the ring check up to phi. If a table `a` of O1 fails `Ring`, then `frontA` is doomed at error `κ` for the
goal that its clear items meet `Middle` with `a`. `Ring` stands for the ring equations of the signatures and of the
digest, and `Middle` for check 1 together with the right value of the batch under phi on the pair table, in both
halves. -/
def FrontAOk (κ : ℚ) : Prop :=
  ∀ a, ¬ P.Ring a → Doomed (ENNReal.ofReal κ) (fun t => P.Middle t a) P.frontA

/-- Soundness of the rest of the ring check: the queries to the pair table, mq and the rounds that follow. Take clear
items `t`, a table `a` of O1, and a table `c` of group 1 on the columns of O2. If `Middle t a` fails, then `frontB t`
is doomed at error `κ` for the goal that its clear items meet `Checks` with `a` and `c`. -/
def FrontBOk (κ : ℚ) : Prop :=
  ∀ t a c, On P.g₁ P.ids₂ c → ¬ P.Middle t a →
    Doomed (ENNReal.ofReal κ) (fun t' => P.Checks t' a c) (P.frontB t)

/-- True rows of the arithmetic table give the four checks of the ring check. If `Rows t a b` holds, then `Checks` holds
on `t`, `a` and the part of `b` on the columns of O2. -/
def StepOk : Prop := ∀ t a b, P.Rows t a b → P.Checks t a (only P.ids₂ b)

/-- Soundness of the checks on the arithmetic table with the link, for one pair of tables. Take clear items `t`, a table
`a` of O1, and a table `b` of group 1 on the columns of O2 and O3. If `Rows t a b` fails, then `machine t` is doomed
at error `κ` for the goal `MachineTrue` on `a` and `b`. -/
def MachineOk (κ : ℚ) : Prop :=
  ∀ t a b, On P.g₁ (P.ids₂ ∪ P.ids₃) b → ¬ P.Rows t a b →
    Doomed (ENNReal.ofReal κ) (fun m => P.MachineTrue m a b) (P.machine t)

/-- The draws `u` and `u'` act as a uniform pair that follows all messages of `machine`. If a relation `R` holds with
chance at most `ε` on a uniform pair, then `machine t` is doomed at error `ε` for the goal `R m.u m.u'`. -/
def DrawsOk : Prop :=
  ∀ t (R : E → E → Prop) (ε : ℚ), chance {d : E × E | R d.1 d.2} ≤ ε →
    Doomed (ENNReal.ofReal ε) (fun m => R m.u m.u') (P.machine t)

/-- Soundness of link 1. If a table `a` of O1 fails `Tie`, then the claim `link1 u` holds on `a` with chance at most `κ`
over a uniform `u`. `Tie` stands for the condition that the spare slots hold the digest words. -/
def LinkOneOk (κ : ℚ) : Prop := ∀ a, ¬ P.Tie a → chance {u | LinkAt P.β P.n P.lr0 1 (P.link1 u) a} ≤ κ

/-- Soundness of link 3. If a table `a` of O1 fails `Pub`, then the claim `link3 u` holds on `a` with chance at most `κ`
over a uniform `u`. `Pub` stands for the condition that the public addresses hold the records and that the copies
equal their sources. -/
def LinkThreeOk (κ : ℚ) : Prop := ∀ a, ¬ P.Pub a → chance {u | LinkAt P.β P.n P.lr0 3 (P.link3 u) a} ≤ κ

/-- Soundness of the Boolean half for one table `a` of O1, at the error `κ₀` of one table. Suppose that `Circuit a`, one
of the four links `l`, or the sample claim at `p` with value `v` fails. Then `boolean l p v` is doomed for the goal
that its point claim holds on `a` and its two leaving claims hold on `data`. `Circuit` stands for the condition that
each slot meets the block circuit and the signature circuit. -/
def BooleanOk (κ₀ : ℚ) : Prop :=
  ∀ l p v a, ¬ (P.Circuit a ∧ (∀ q, LinkAt P.β P.n P.lr0 q (l q) a) ∧ Sample1 P.n P.lr0 p v a) →
    Doomed (ENNReal.ofReal κ₀)
      (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.1.Holds P.data ∧ o.2.2.Holds P.data) (P.boolean l p v)

/-- Soundness of the opening (section 9 of specs/aggregate-inner-proof.md). Take each table `a` in the list of the word
`f₁` of group 0 and each table `b` in the list of the word `f` of group 1. If for every such pair the claim `c` fails
on `a` or one of the seven claims `cs` fails on `b`, then the opening is doomed at error `κ`, and a doomed end
refuses. -/
def OpeningOk (κ : ℚ) : Prop :=
  ∀ f₁ f c cs, (∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ∀ b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) f,
      ¬ (c.Holds P.β P.g₀ a ∧ ∀ i, (cs i).Holds P.β P.g₁ b)) →
    Doomed (ENNReal.ofReal κ) (fun _ => True) (P.opening f₁ f c cs)

/-- A table of O1 that meets `Ring`, `Tie`, `Pub` and `Circuit` meets `Good`. -/
def GoodOk : Prop := ∀ a, P.Ring a → P.Tie a → P.Pub a → P.Circuit a → P.Good a

/-- The layout of the two groups, for slots of 2^17 words. Group 0 has 17 - `lr0` column bits and `n` + `lr0` row bits,
with `lr0` at most 17 and `ids₁` among its column numbers. Group 1 has at least one column bit, with `ids₂` in the
lower half of its column numbers and `ids₃` in the upper half. -/
def Layout : Prop :=
  P.lr0 ≤ 17 ∧ P.g₀.kappa = 17 - P.lr0 ∧ P.g₀.logMsg = P.n + P.lr0 ∧
    P.ids₁ ⊆ range (2 ^ P.g₀.kappa) ∧ 1 ≤ P.g₁.kappa ∧ P.ids₂ ⊆ range (2 ^ (P.g₁.kappa - 1)) ∧
    P.ids₃ ⊆ Ico (2 ^ (P.g₁.kappa - 1)) (2 ^ P.g₁.kappa)

/-- Bounds on list sizes and the errors that depend on them. `L₀` bounds each list of O1, and `L₁` bounds each list of O2
and each list of O3. For each group, (list bound choose 2) times (row bits + column bits + 6) over the size of `E` is
at most `κ`, and `κ₀` is non-negative with `L₀` times `κ₀` at most `κ`. -/
def Lists (L₀ L₁ : ℕ) (κ₀ κ : ℚ) : Prop :=
  (∀ f, (listAt P.cm P.g₀ P.ids₁ f).encard ≤ L₀) ∧ (∀ f, (listAt P.cm P.g₁ P.ids₂ f).encard ≤ L₁) ∧
    (∀ f, (listAt P.cm P.g₁ P.ids₃ f).encard ≤ L₁) ∧
    (L₀.choose 2 : ℚ) * (P.g₀.logMsg + P.g₀.kappa + 6 : ℕ) / Fintype.card E ≤ κ ∧
    (L₁.choose 2 : ℚ) * (P.g₁.logMsg + P.g₁.kappa + 6 : ℕ) / Fintype.card E ≤ κ ∧
    0 ≤ κ₀ ∧ L₀ * κ₀ ≤ κ

/-- All soundness conditions on the parts, one a field. `frontA`, `frontB`, `machine`, `one` (link 1), `three` (link 3)
and `opening` hold at error `κ`, and `boolean` holds at error `κ₀`. `step`, `draws` and `good` hold `StepOk`,
`DrawsOk` and `GoodOk`, which take no error. -/
structure Sound (κ₀ κ : ℚ) : Prop where
  frontA : P.FrontAOk κ
  frontB : P.FrontBOk κ
  step : P.StepOk
  machine : P.MachineOk κ
  draws : P.DrawsOk
  one : P.LinkOneOk κ
  three : P.LinkThreeOk κ
  boolean : P.BooleanOk κ₀
  opening : P.OpeningOk κ
  good : P.GoodOk

/-- The control on the parts for one table `a` of O1, needed because a verifier that refuses all proofs is sound. `frontA`
is not doomed at `δ` for `Middle`, and once `Middle` holds, `frontB` is not doomed for `Checks` with some table on the
columns of O2. For each table `c` on the columns of O2 that meets `Checks`, `machine` is not doomed for `MachineTrue`
with some table on the columns of O2 and O3 whose part on O2 is `c`. `links` says that links 1 and 3 hold on `a` at
every draw, and `boolean` is not doomed for the goal of three true output claims when the four links and the sample
claim are true. `opening` is not doomed for acceptance when the two words commit `a` and a table on the columns of O2
and O3, and all eight claims are true of these tables. -/
structure Live (δ : ℚ) (a : Tab K) : Prop where
  frontA : ¬ Doomed (ENNReal.ofReal δ) (fun t => P.Middle t a) P.frontA
  frontB : ∀ t, P.Middle t a →
    ∃ c, On P.g₁ P.ids₂ c ∧ ¬ Doomed (ENNReal.ofReal δ) (fun t' => P.Checks t' a c) (P.frontB t)
  machine : ∀ t c, On P.g₁ P.ids₂ c → P.Checks t a c → ∃ b, On P.g₁ (P.ids₂ ∪ P.ids₃) b ∧
    only P.ids₂ b = c ∧ ¬ Doomed (ENNReal.ofReal δ) (fun m => P.MachineTrue m a b) (P.machine t)
  links : ∀ u, LinkAt P.β P.n P.lr0 1 (P.link1 u) a ∧ LinkAt P.β P.n P.lr0 3 (P.link3 u) a
  boolean : ∀ l p v, (∀ q, LinkAt P.β P.n P.lr0 q (l q) a) → Sample1 P.n P.lr0 p v a →
    ¬ Doomed (ENNReal.ofReal δ)
      (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.1.Holds P.data ∧ o.2.2.Holds P.data) (P.boolean l p v)
  opening : ∀ b f₁ f c cs, On P.g₁ (P.ids₂ ∪ P.ids₃) b → Commits P.cm P.g₀ P.ids₁ a f₁ →
    Commits P.cm P.g₁ (P.ids₂ ∪ P.ids₃) b f → c.Holds P.β P.g₀ a →
    (∀ i, (cs i).Holds P.β P.g₁ b) → ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (P.opening f₁ f c cs)

end Parts

/-- Sound parts give a sound inner verifier. Let `E` be a finite field of characteristic 2 over `K`, and let the parts
meet `Layout`, `Lists` and `Sound`. Suppose that no table in the list of the word `f₁` of O1 is `Good`. Then each
round of `tree f₁` leaves doom with chance at most `κ`. A doomed end refuses or leaves a claim that is false on
`data`. -/
def PairsStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (L₀ L₁ : ℕ) (κ₀ κ : ℚ) (f₁ : Tab K),
    P.Layout → P.Lists L₀ L₁ κ₀ κ → P.Sound κ₀ κ →
    (∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ¬ P.Good a) →
    Doomed (ENNReal.ofReal κ) (fun out => ∀ c ∈ out, c.Holds P.data) (P.tree f₁)

/-- The control of `PairsStmt`. Let `E` be a finite field of characteristic 2 over `K`, let the parts meet `Layout`, and
let 0 <= `δ` < 1. Suppose that the parts are `Live` at `δ` for a table `a` that the word `f₁` commits. Then `tree f₁`
is not doomed at `δ` for the goal that all leaving claims hold on `data`. -/
def PairsLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (δ : ℚ) (a f₁ : Tab K),
    P.Layout → 0 ≤ δ → δ < 1 → P.Live δ a → Commits P.cm P.g₀ P.ids₁ a f₁ →
    ¬ Doomed (ENNReal.ofReal δ) (fun out => ∀ c ∈ out, c.Holds P.data) (P.tree f₁)

end Aggregate.Iop.Inner.Any
