import Pingo.Folding.Statement.Fold
import Common.Tools.OracleTable

/-! # Pingo: the folding with coins from a hash

The prover makes the coins of the folding itself. A first call reads the name of the proof, the score and all masked entries,
and gives a digest `h₀` and the weights. The call of level `l` reads `l`, the digest `h_l` and the two values of the level, and
gives `h_(l+1)` and the coin. A last call reads `h_n` and `x`, and gives `γ`. A call under another label, *view*, reads all proofs of an
attempt and gives a digest and one weight for each proof. The check value of the view is the weighted sum of the values `Δ`
of its proofs.

**What is modelled.** The four kinds of call are random oracles. A new call gets a digest from `D` and independent field values from
`ν`. Calls under all other labels are a fifth kind, with any distribution of answers. One program stands for the adversary and
all honest parties together, and a *log* lists its calls with their answers. The events are read off the log, so one bound
covers all views of a run.

**Claims.** Lemma 4 (a) is `FiatShamirRead`: the chance that a false proof passes with no clash of digests under fold is at most
`Q · 2ε`, for `Q` calls under fold and view and values of largest mass `ε`. `FiatShamir` is the special case in which a first input
alone fixes the equations and a view alone fixes its proofs. A clash has chance at most `Q² η` for digests of largest mass `η`
(`Clashes`). The same bound holds for clashes under all labels, and without them a digest has at most one preimage, which precedes each
call that holds it (`Digests`, the fact (P2) of proofs/pingo.md). The checker's calls put a chain into the log (`Logs`). An honest proof
has `Δ = 0` (`CompleteHashed`), and the values of honest proofs are near uniform (`Joined`, `HidesHashed` and `HidesMany`,
Lemma 4 (b)). In `Digests` and in the claims on hiding, `Q` counts the calls under all labels.

**Departures and premises.** Inputs are values and not strings, so the encodings are taken as free of ambiguity. A call
returns field values and not the bytes behind them. Calls are classical.
* The maps from a first input to its system, and from a view to its proofs, are fixed before the run. They read the log before
  the call and the other labels at most. Seeds are part of the maps, and the term `2^-384` of the lemma, for a name that was hashed
  before the seeds were fixed, is not part of these claims.
* The event asks that both maps find the same system. In the design this follows from (P2) along the digests of the content, the
  toss, the list and the pool. That step is not stated here. Only with it does `Q · 2ε + Q² η` bound false proofs of the design,
  where the second `Q` is the load under all labels.
  The special case has no instance in the design, since a view names its pool, block and provers through the content alone.
* The event asks that the log answers the maps. If they read values that no party of the run asks for, the run is to be extended
  by these calls, which do not count in `FiatShamirRead` (`ClashAll` is read on the run before it is extended), or the values are
  drawn first and are part of the maps.
* In the claims on hiding nothing else reads the masks or `x_*`. In the design the points that honest checkers hold of them enter
  the last step, so these claims apply after the values of that step have been replaced (Lemma 6 (d)). -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

/-- The types and sizes of the calls: first inputs, views, calls under other labels with their answers, and digests, with `m`
equations, `n` levels and `k` proofs in a view. -/
structure Shape where
  In : Type
  View : Type
  Other : Type
  Reply : Other → Type
  Digest : Type
  m : ℕ
  n : ℕ
  k : ℕ

/-- The calls: the three stages under the label fold, the label view, and all other labels. -/
inductive Call (S : Shape) (F : Type) : Type
  | first (y : S.In)
  | level (l : ℕ) (h : S.Digest) (v : F × F)
  | last (h : S.Digest) (x : F)
  | view (u : S.View)
  | other (z : S.Other)

/-- What each call returns. -/
def Ans (S : Shape) (F : Type) : Call S F → Type
  | .first _ => S.Digest × (Fin S.m → F)
  | .level .. => S.Digest × F
  | .last .. => F
  | .view _ => S.Digest × (Fin S.k → F)
  | .other z => S.Reply z

/-- A list of calls with their answers, the newest first. -/
abbrev Log (S : Shape) (F : Type) := List (Σ c : Call S F, Ans S F c)

variable {S : Shape} {F α : Type}

/-- The distribution of the answer to a new call: a digest from `D`, independent field values from `ν`, and `O z` under
another label. -/
def answers (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) : (c : Call S F) → PMF (Ans S F c)
  | .first _ => (do pure (← D, ← each S.m fun _ => ν) : PMF (S.Digest × (Fin S.m → F)))
  | .level .. => (do pure (← D, ← ν) : PMF (S.Digest × F))
  | .last .. => (ν : PMF F)
  | .view _ => (do pure (← D, ← each S.k fun _ => ν) : PMF (S.Digest × (Fin S.k → F)))
  | .other z => (O z : PMF (S.Reply z))

/-- The calls that count: all calls under fold and view. -/
def Call.counts : Call S F → Bool
  | .other _ => false
  | _ => true

/-- Runs a program and adds its calls to the log `L`. -/
def logs (P : Prog (Call S F) (Ans S F) α) (L : Log S F) : Prog (Call S F) (Ans S F) (α × Log S F) :=
  P.serve (fun c L => (fun a => (a, ⟨c, a⟩ :: L)) <$> call c) L

/-- The chance that the log of a run of `P` on random oracles meets `E`. -/
def chance (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (P : Prog (Call S F) (Ans S F) α)
    (E : Log S F → Prop) : ℝ≥0∞ :=
  mean ((Env.random (answers D ν O)).law (logs P [])) fun r => ind (E r.2)

/-- The entry `e` of the log `L` is a *new* call, and `A` is the log before it. -/
def Enters (L A : Log S F) (e : Σ c : Call S F, Ans S F c) : Prop := e :: A <:+ L ∧ ∀ e' ∈ A, e'.1 ≠ e.1

/-- The digest that a call under fold returns. -/
def gives : (Σ c : Call S F, Ans S F c) → Option S.Digest
  | ⟨.first _, a⟩ => some (Prod.fst a)
  | ⟨.level .., a⟩ => some (Prod.fst a)
  | _ => none

/-- The digest that a call under fold holds in its input. -/
def Call.holds : Call S F → Option S.Digest
  | .level _ h _ => some h
  | .last h _ => some h
  | _ => none

/-- A *clash*: a new call under fold returns a digest that an earlier call under fold returned (a collision) or held (a late
preimage). -/
def Clash (L : Log S F) : Prop :=
  ∃ A e d, Enters L A e ∧ gives e = some d ∧ ∃ e' ∈ A, gives e' = some d ∨ e'.1.holds = some d

/-- The digest that a call under any label returns, where `out` reads it from an answer under another label. -/
def givesAll (out : (z : S.Other) → S.Reply z → Option S.Digest) : (Σ c : Call S F, Ans S F c) → Option S.Digest
  | ⟨.view _, a⟩ => some (Prod.fst a)
  | ⟨.other z, a⟩ => out z a
  | e => gives e

/-- A clash under all labels, where `held c` lists the digests in the input of `c`: a new call returns a digest that an earlier call
returned, or that an earlier call or the call itself held. -/
def ClashAll (out : (z : S.Other) → S.Reply z → Option S.Digest) (held : Call S F → List S.Digest) (L : Log S F) : Prop :=
  ∃ A e d, Enters L A e ∧ givesAll out e = some d ∧ ((∃ e' ∈ A, givesAll out e' = some d) ∨ ∃ e' ∈ e :: A, d ∈ held e'.1)

/-- The count of a log if a call counts once for each digest that it holds, and at least once. -/
def load (held : Call S F → List S.Digest) (L : Log S F) : ℕ := (L.map fun e => max 1 (held e.1).length).sum

/-- No call has two answers in the log. -/
def Single (L : Log S F) : Prop := ∀ c a a', ⟨c, a⟩ ∈ L → ⟨c, a'⟩ ∈ L → a = a'

/-- The log answers all calls of a program on the other labels, which draws nothing and then returns `b`. -/
def Reads {β : Type} (L : Log S F) : Prog S.Other S.Reply β → β → Prop
  | .ret a, b => a = b
  | .draw .., _ => False
  | .ask z k, b => ∃ r, ⟨.other z, r⟩ ∈ L ∧ Reads L (k r) b

/-- A proof as the checker hashes it: the first input, the pair of each level and the last value. -/
structure Proof (S : Shape) (F : Type) where
  y : S.In
  v : Fin S.n → F × F
  x : F

/-- The digests and coins of a proof. -/
structure Coins (S : Shape) (F : Type) where
  h : Fin (S.n + 1) → S.Digest
  w : Fin S.m → F
  s : Fin S.n → F
  γ : F

/-- The log holds all calls of the proof `π`, with the digests and coins `c`. -/
def Chain (L : Log S F) (π : Proof S F) (c : Coins S F) : Prop :=
  ⟨.first π.y, (c.h 0, c.w)⟩ ∈ L ∧ (∀ l : Fin S.n, ⟨.level l (c.h l.castSucc) (π.v l), (c.h l.succ, c.s l)⟩ ∈ L) ∧
    ⟨.last (c.h (Fin.last _)) π.x, c.γ⟩ ∈ L

/-- The calls of `r` levels from level `l` on, from the digest `h`: all digests from `h` on, and the coins. -/
def levels : (r l : ℕ) → S.Digest → (Fin r → F × F) → Prog (Call S F) (Ans S F) ((Fin (r + 1) → S.Digest) × (Fin r → F))
  | 0, _, h, _ => pure (fun _ => h, Fin.elim0)
  | r + 1, l, h, v => do
    let a : S.Digest × F ← call (Call.level l h (v 0))
    let t ← levels r (l + 1) a.1 (Fin.tail v)
    pure (Fin.cons h t.1, Fin.cons a.2 t.2)

/-- The checker's calls for one proof. -/
def coins (π : Proof S F) : Prog (Call S F) (Ans S F) (Coins S F) := do
  let a : S.Digest × (Fin S.m → F) ← call (Call.first π.y)
  let t ← levels S.n 0 a.1 π.v
  let γ : F ← call (Call.last (t.1 (Fin.last _)) π.x)
  pure ⟨t.1, a.2, t.2, γ⟩

/-- The host that gives the prover its coins (Fold, line 2). It keeps the level and the last digest. -/
def chain (v : F × F) (a : ℕ × S.Digest) : Prog (Call S F) (Ans S F) (F × (ℕ × S.Digest)) :=
  (fun r : S.Digest × F => (r.2, (a.1 + 1, r.1))) <$> call (Call.level a.1 a.2 v)

variable [Field F]

/-- The prover's calls and its proof, for the first input `y` and the system `E` that it fixes. -/
def prove (y : S.In) (E : System F S.m S.n) : Prog (Call S F) (Ans S F) (Proof S F) := do
  let a : S.Digest × (Fin S.m → F) ← call (Call.first y)
  let t ← (fold S.n (E.claim a.2).X (E.claim a.2).Y E.mask).serve chain (0, a.1)
  pure ⟨y, t.1.v, t.1.x⟩

/-- The check value `Δ` of the proof `π` for the system `E`, under the coins `c`. -/
def delta (E : System F S.m S.n) (π : Proof S F) (c : Coins S F) : F := point S.n π.v c.s π.x c.γ E.mask (E.claim c.w)

/-- The values `Δ` of a view let the false proof at place `p` pass: its own value is zero, or the values at all honest places
and the check value of the view are zero. -/
def Passes (γ Δ : Fin S.k → F) (honest : Fin S.k → Prop) (p : Fin S.k) : Prop :=
  Δ p = 0 ∨ ((∀ q, honest q → Δ q = 0) ∧ total γ Δ = 0)

/-- **A false proof passes.** `sys y` is the system that the first input `y` fixes. `see u p` is the proof at place `p` of the
view `u` if a cheater has this place, and `none` at an honest place. The log holds a call on a view `u` and the chains of all
proofs in cheaters' places, one of these proofs has a false equation, and it passes. -/
def Fooled (sys : S.In → System F S.m S.n) (see : S.View → Fin S.k → Option (Proof S F)) (L : Log S F) : Prop :=
  ∃ u d γ Δ, ⟨.view u, (d, γ)⟩ ∈ L ∧ (∀ p π, see u p = some π → ∃ c, Chain L π c ∧ Δ p = delta (sys π.y) π c) ∧
    ∃ p π, see u p = some π ∧ ¬ (sys π.y).Holds ∧ Passes γ Δ (see u · = none) p

/-- **The same, with maps that read the log and the other labels.** `sys B y` finds the system of the first input `y`. It knows
the log `B` before the new call on `y`, and it may ask for values under other labels, which the run may draw before or after this
call. In the same way `see A u` finds the proofs in cheaters' places with their systems, from the log `A` before the new call on
the view `u`. The event asks that the log answers these programs and that both find the same system. In the design both read
the preimages of the content digest, which the two inputs hold, and then the rotation, the challenge and the masks. -/
def FooledRead (sys : Log S F → S.In → Prog S.Other S.Reply (System F S.m S.n))
    (see : Log S F → S.View → Prog S.Other S.Reply (Fin S.k → Option (Proof S F × System F S.m S.n))) (L : Log S F) : Prop :=
  ∃ A u d γ Δ g, Enters L A ⟨.view u, (d, γ)⟩ ∧ Reads L (see A u) g ∧
    (∀ p π E, g p = some (π, E) →
      ∃ c B, Chain L π c ∧ Δ p = delta E π c ∧ Enters L B ⟨.first π.y, (c.h 0, c.w)⟩ ∧ Reads L (sys B π.y) E) ∧
    ∃ p π E, g p = some (π, E) ∧ ¬ E.Holds ∧ Passes γ Δ (g · = none) p

/-- **Soundness with fixed maps.** For each program with at most `Q` calls under fold and view, the chance that a false proof
passes with no clash is at most `Q · 2ε`, and the chance that it passes at all is at most `Q · 2ε + Q² η`. -/
def FiatShamir : Prop :=
  ∀ {S : Shape} {F α : Type} [Field F], (2 : F) ≠ 0 → ∀ (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
    (ε η : ℝ≥0∞), (∀ a, ν a ≤ ε) → (∀ d, D d ≤ η) →
    ∀ (sys : S.In → System F S.m S.n) (see : S.View → Fin S.k → Option (Proof S F))
      (P : Prog (Call S F) (Ans S F) α) (Q : ℕ), P.Calls Call.counts Q →
      chance D ν O P (fun L => Fooled sys see L ∧ ¬ Clash L) ≤ Q * (2 * ε) ∧
      chance D ν O P (Fooled sys see) ≤ Q * (2 * ε) + Q ^ 2 * η

/-- **Soundness** (Lemma 4 (a)), with maps that read the log and the other labels. -/
def FiatShamirRead : Prop :=
  ∀ {S : Shape} {F α : Type} [Field F], (2 : F) ≠ 0 → ∀ (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
    (ε : ℝ≥0∞), (∀ a, ν a ≤ ε) →
    ∀ (sys : Log S F → S.In → Prog S.Other S.Reply (System F S.m S.n))
      (see : Log S F → S.View → Prog S.Other S.Reply (Fin S.k → Option (Proof S F × System F S.m S.n)))
      (P : Prog (Call S F) (Ans S F) α) (Q : ℕ), P.Calls Call.counts Q →
      chance D ν O P (fun L => FooledRead sys see L ∧ ¬ Clash L) ≤ Q * (2 * ε)

/-- **Clashes are rare.** -/
def Clashes : Prop :=
  ∀ {S : Shape} {F α : Type} (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (η : ℝ≥0∞), (∀ d, D d ≤ η) →
    ∀ (P : Prog (Call S F) (Ans S F) α) (Q : ℕ), P.Calls Call.counts Q → chance D ν O P Clash ≤ Q ^ 2 * η

/-- **Digests under all labels** (P2). Let each digest have mass at most `η` under each label, and let the load of the run be at
most `Q` on each path. Then a clash has chance at most `Q² η`. With no clash, one new call at most returns a digest, and this call
precedes each call that holds the digest. If `held` lists the digests of the chain, each clash under fold is such a clash. -/
def Digests : Prop :=
  ∀ {S : Shape} {F : Type} (out : (z : S.Other) → S.Reply z → Option S.Digest) (held : Call S F → List S.Digest),
    (∀ {α : Type} (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (η : ℝ≥0∞), (∀ d, D d ≤ η) →
      (∀ z d, mean (O z) (fun r => ind (out z r = some d)) ≤ η) → ∀ (P : Prog (Call S F) (Ans S F) α) (Q : ℕ),
      Leaves (fun r => load held r.2 ≤ Q) (logs P []) → chance D ν O P (ClashAll out held) ≤ Q ^ 2 * η) ∧
    (∀ L A e d, ¬ ClashAll out held L → Enters L A e → givesAll out e = some d → ∀ A' e', Enters L A' e' →
      (givesAll out e' = some d → e' = e ∧ A' = A) ∧ (d ∈ held e'.1 → e :: A <:+ A')) ∧
    ((∀ c d, c.holds = some d → d ∈ held c) → ∀ L, Clash L → ClashAll out held L)

/-- **The events read what the programs do.** The checker makes at most `n + 2` calls for a proof, and they put a chain with its
coins into the log. The prover makes at most `n + 1` calls. A run on random oracles never logs two answers to one call. -/
def Logs : Prop :=
  ∀ {S : Shape} {F : Type} [Field F],
    (∀ (π : Proof S F) (L : Log S F), (coins π).Calls Call.counts (S.n + 2) ∧
      Leaves (fun r => L <:+ r.2 ∧ Chain r.2 π r.1) (logs (coins π) L)) ∧
    (∀ (y : S.In) (E : System F S.m S.n), (prove y E).Calls Call.counts (S.n + 1)) ∧
    ∀ {α : Type} (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z)) (P : Prog (Call S F) (Ans S F) α),
      chance D ν O P (fun L => ¬ Single L) = 0

/-- **An honest proof has `Δ = 0`** (Lemma 4 (b)), under the coins of each chain in a later log with single answers. -/
def CompleteHashed : Prop :=
  ∀ {S : Shape} {F : Type} [Field F], (2 : F) ≠ 0 → ∀ (y : S.In) (E : System F S.m S.n), E.Holds → ∀ L : Log S F,
    Leaves (fun r => ∀ L', r.2 <:+ L' → Single L' → ∀ c, Chain L' r.1 c → delta E r.1 c = 0) (logs (prove y E) L)

/-- **The prover with drawn masks is the first call followed by `real`.** Let `E a` be the system for the masks and the value `x_*`
in `a`, which enter `X` at the place `p` alone and do not enter `Y`. Then under each host, a draw of `a` followed by `prove` is the same
as the first call followed by `real`. -/
def Joined : Prop :=
  ∀ {S : Shape} {F : Type} [Field F] (y : S.In) (E : (Fin S.n → F × F) × F → System F S.m S.n) (X Y : (Fin S.m → F) → ℕ → F)
    (p : ℕ), (∀ a w, (E a).mask = a.1 ∧ ((E a).claim w).X = update (X w) p a.2 ∧ ((E a).claim w).Y = Y w) →
    ∀ (M : PMF ((Fin S.n → F × F) × F)) {σ : Type} (h : (c : Call S F) → σ → PMF (Ans S F c × σ)) (s : σ),
      lawWith h (do prove y (E (← sample M))) s = lawWith h (do
        let a : S.Digest × (Fin S.m → F) ← call (Call.first y)
        let t ← (real S.n (X a.2) (Y a.2) p M).serve chain (0, a.1)
        pure (⟨y, t.1.v, t.1.x⟩ : Proof S F)) s

/-- **The values of an honest proof are near uniform** (Lemma 4 (b)). The oracles start from any table `T`, which holds at most
`Q` calls together with the `n` calls of the prover, and the chain starts from any digest `h₀`. The values, the coins, the log
and the table after an honest folding are near those after `ideal`, whose coins come from the same oracles. The distance is
at most that of the masks and `x_*` from uniform, plus `2ε` a level for a coin that is 0 or 1, plus `Q / |F|²` a level for an
input that is not new. -/
def HidesHashed : Prop :=
  ∀ {S : Shape} {F : Type} [Field F] [Fintype F] (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
    (ε : ℝ≥0∞), ν 0 ≤ ε → ν 1 ≤ ε → ∀ (X Y : ℕ → F) (p : ℕ), p < 2 ^ S.n → ∀ (M : PMF ((Fin S.n → F × F) × F))
    (h₀ : S.Digest) (L : Log S F) (T : Tab (Ans S F)) (Q : ℕ), Tab.size T + S.n ≤ Q →
      ENNReal.ofReal (statDist (lawWith (ro (answers D ν O)) (logs ((real S.n X Y p M).serve chain (0, h₀)) L) T)
        (lawWith (ro (answers D ν O)) (logs ((ideal S.n).serve chain (0, h₀)) L) T)) ≤
        ENNReal.ofReal (statDist M (unif _)) + S.n * (2 * ε + Q / (Fintype.card F : ℝ≥0∞) ^ 2)

/-- A request for one honest folding: the first digest, the vectors, the place of `x_*`, and a distribution of the masks and
`x_*` within `δ` of uniform. -/
structure Job (S : Shape) (F : Type) [Field F] [Fintype F] (δ : ℝ) where
  h₀ : S.Digest
  X : ℕ → F
  Y : ℕ → F
  p : ℕ
  place : p < 2 ^ S.n
  M : PMF ((Fin S.n → F × F) × F)
  near : statDist M (unif _) ≤ δ

/-- A program that calls the oracles and requests foldings. -/
abbrev Client (S : Shape) (F : Type) [Field F] [Fintype F] (δ : ℝ) := Prog (Call S F ⊕ Job S F δ) (Two (Ans S F) fun _ => Shown F S.n)

/-- The distribution of the result and the log, when each request `j` is answered by the folding `g j` with coins from the oracles. -/
def Client.run [Fintype F] {δ : ℝ} (A : Client S F δ α) (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
    (g : Job S F δ → Prog (F × F) (fun _ => F) (Shown F S.n)) : PMF (α × Log S F) :=
  (Env.random (answers D ν O)).law (logs (A.via fun
    | .inl c => call c
    | .inr j => Prod.fst <$> (g j).serve chain (0, j.h₀)) [])

/-- **Many honest proofs.** A program makes at most `q` calls of its own and requests at most `r` foldings, which it picks as the
run goes. Each folding draws masks of its own. Then the distances of `HidesHashed` add up, with `q + n r` calls in all. -/
def HidesMany : Prop :=
  ∀ {S : Shape} {F α : Type} [Field F] [Fintype F] (D : PMF S.Digest) (ν : PMF F) (O : (z : S.Other) → PMF (S.Reply z))
    (ε : ℝ≥0∞), ν 0 ≤ ε → ν 1 ≤ ε → ∀ (δ : ℝ) (A : Client S F δ α) (q r : ℕ), A.Calls Sum.isLeft q → A.Calls Sum.isRight r →
      ENNReal.ofReal (statDist (A.run D ν O fun j => real S.n j.X j.Y j.p j.M) (A.run D ν O fun _ => ideal S.n)) ≤
        r * (ENNReal.ofReal δ + S.n * (2 * ε + (q + S.n * r : ℕ) / (Fintype.card F : ℝ≥0∞) ^ 2))

end Pingo.Folding
