import SeedEngine.Setup.Statement.Kem

/-! # The set-up of keys: honest runs, the families of the designs, and figures

The claims on honest runs take all holders honest. One corrupt holder can stop each run, or let only some holders store. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links (eachOf)

namespace Setting
variable {G : Setting} {L Q : Type} {R : Q → Type} (τ : G.Terms) (run : G.H → G.Id)

/-- One action for each holder. -/
def atHolders {β : Type} (f : G.H → Prog Q R (Option β)) : Prog Q R (G.H → Option β) :=
  eachOf fun j => if j ∈ G.holders τ then f j else pure none

/-- An honest coordinator from the padded keys on: it hands each holder the parts toward it, and returns all results. -/
def relayEnd (sent : G.H → Option (G.H → G.S → G.K)) (echo : G.Id → (G.S → G.K) → Prog Q R (Option (G.H → G.K)))
    (finish : G.Id → (G.H → G.K) → Prog Q R Prop) (result : G.Id → Prog Q R (Option G.Result)) :
    Prog Q R (G.H → Option G.Result) := do
  let macs ← atHolders τ fun j => echo (run j) fun U => (sent (G.maker τ U)).getD 0 j U
  let _ ← atHolders τ fun j => some <$> finish (run j) fun l => (macs l).getD 0 j
  atHolders τ fun j => result (run j)

/-- An honest coordinator for one set-up on given links. Holder `j` runs as `run j`. -/
def relay (links : G.H → G.H → L) : Prog (G.Call L) Call.Ans (G.H → Option G.Result) := do
  let salts ← atHolders τ fun j => .ask (.inl (.start (run j) j τ)) .ret
  let _ ← atHolders τ fun j => .ask (.inl (.name (run j) fun l => (salts l).getD (Classical.arbitrary _))) .ret
  let sent ← atHolders τ fun j => .ask (.inl (.deal (run j) (links j))) .ret
  relayEnd τ run sent (fun m x => .ask (.inl (.echo m x)) .ret) (fun m x => .ask (.inl (.finish m x)) .ret)
    fun m => .ask (.inr (.result m)) .ret

/-- The same with ciphertexts. The string `c₀` fills the places that nobody reads. -/
def wiredRelay {W : G.Wiring} (c₀ : W.κ.CT) : Network W (G.H → Option G.Result) := do
  let salts ← atHolders τ fun j => .ask (.inl (.start (run j) j τ)) .ret
  let cts ← atHolders τ fun j => .ask (.inl (.name (run j) fun l => (salts l).getD (Classical.arbitrary _))) .ret
  let sent ← atHolders τ fun j => .ask (.inl (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀)) .ret
  relayEnd τ run sent (fun m x => .ask (.inl (.echo m x)) .ret) (fun m x => .ask (.inl (.finish m x)) .ret)
    fun m => .ask (.inr (.result m)) .ret

/-- All holders have stored, under one name and with one key for each set. -/
def AllStored (r : G.H → Option G.Result) : Prop := ∃ (n : G.Dg) (k : G.S → G.K), ∀ j ∈ G.holders τ, ∃ a ∈ r j,
  a.party = j ∧ a.terms = τ ∧ a.name = n ∧ ∀ U, a.keys U = if j ∈ G.members τ U then some (k U) else none

/-- The terms of the solvers and finders in `wiredBound`. -/
def wiredTerms {W : G.Wiring} (A : Network W Prop) : ℝ :=
  ∑ x, W.κ.kem.cca Env.closed (GyreHelped.Links.Kem.opener Slot.host (client A) x) +
    prfTerms W.F (Fintype.card G.Id * Fintype.card G.H) (game (fun r => r.1 ∨ r.2.Twice) (inner A)) +
    finds G.hashName (fun s => s.names ×ˢ s.names) (inner A) + finds G.hashKey State.keys (inner A) +
    finds G.hashList State.lists (inner A)

end Setting
open Setting

/-- **An honest run stores.** If all holders are honest and both ends of each pair have one origin, all store. -/
def Stores : Prop := ∀ (G : Setting), G.Ok → ∀ (O : Type) (τ : G.Terms) (run : G.H → G.Id) (links : G.H → G.H → G.Link O),
  (∀ j ∈ G.holders τ, j ∉ G.corrupt) → Set.InjOn run (G.holders τ) → (∀ j l, (links j l).1 = (links l j).1) →
  (G.real O).Pr (AllStored τ <$> relay τ run links) = 1

/-- **An honest run on a KEM stores,** but for one failure of decapsulation for each slot. -/
def WiredStores : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (τ : G.Terms) (run : G.H → G.Id) (c₀ : W.κ.CT),
  (∀ j ∈ G.holders τ, j ∉ G.corrupt) → Set.InjOn run (G.holders τ) →
  1 - Fintype.card G.Slot * W.κ.failure ≤ wired (AllStored τ <$> wiredRelay τ run c₀)

/-! ## The families of the designs -/

/-- The member of rank `i` modulo the size of the set, or `j₀` if the set is empty. -/
def ranked {N : ℕ} (j₀ : Fin N) (B : Finset (Fin N)) (i : ℕ) : Fin N := (B.sort (· ≤ ·)).getD (i % #B) j₀

/-- The holders of a seed are those outside a set of `f` holders. The holders of a key for covers are an anchor and one more
holder. A name that is neither has no member. -/
def family {N : ℕ} (f : ℕ) (holders : Finset (Fin N)) (anchors : Finset (Finset (Fin N))) :
    Finset (Fin N) ⊕ Finset (Fin N) → Finset (Fin N)
  | .inl U => if U ⊆ holders ∧ #U = f then holders \ U else ∅
  | .inr B => if ∃ A ∈ anchors, ∃ j ∈ holders \ A, B = insert j A then B else ∅

/-- **Seeds and covers are a family.** Take `f + 2` or more holders and anchors that are sets of holders and not empty. For any
number `σ` that a public rule gives to a set, such as the sum of the members of `U`, the members of ranks `σ` and `σ + 1` are two
members of the set. And the seed of a set that holds all corrupt holders has honest members only. -/
def Families : Prop := ∀ (N f : ℕ) (j₀ : Fin N) (holders : Finset (Fin N)) (anchors : Finset (Finset (Fin N))),
  f + 2 ≤ #holders → (∀ A ∈ anchors, A ⊆ holders ∧ A.Nonempty) →
  (∀ U σ, let B := family f holders anchors U
    B ⊆ holders ∧ (B.Nonempty → ranked j₀ B σ ∈ B ∧ ranked j₀ B (σ + 1) ∈ B ∧ ranked j₀ B σ ≠ ranked j₀ B (σ + 1))) ∧
  ∀ U C, C ∩ holders ⊆ U → ∀ j ∈ family f holders anchors (.inl U), j ∉ C

/-- **Figures.** With salts of 64 bytes, keys of 32 bytes, `2⁶⁴` runs among at most 32 parties and `2¹²⁸` calls of the hash for pair keys,
repeated salts and guessed MACs cost under `2⁻¹⁹¹`, and guessed secrets under `2⁻¹²⁶`. At these sizes there are `2⁶⁹` terms each for the
KEM, its failures and the PRF, and a failure rate of `2⁻¹⁷⁴` gives `2⁻¹⁰⁵` in all. So the loss of the reductions is the number of runs times
the number of parties. A search for a key of 256 bits with work `2¹²⁸` gives `2⁻¹²⁸` for one PRF term and `2⁻⁵⁹` for their sum. A search
over the 32 bytes of coins of an encapsulation gives the same for the terms of the KEM. `Statement.Oracle` removes the share of the PRF
alone. The share of the KEM is in part real: one trial encapsulation under a lasting key tests all ciphertexts under it, which gives
`2⁻⁶⁴` at these sizes. -/
def Figures : Prop := ∀ n N q : ℕ, n ≤ 2 ^ 64 → N ≤ 32 → q ≤ 2 ^ 128 →
  (n : ℝ) ^ 2 / 2 ^ 512 + n / 2 ^ 256 < 1 / 2 ^ 191 ∧ 2 * ((q : ℝ) + (n * N : ℕ)) / 2 ^ 256 < 1 / 2 ^ 126 ∧
    ((n * N : ℕ) : ℝ) * (1 / 2 ^ 174) ≤ 1 / 2 ^ 105

/-- **The bound at these sizes.** Beside the terms of the solvers and finders, the bound for pair keys from a KEM with a failure rate of
`2⁻¹⁷⁴` or less is under `2⁻¹²⁵`, with `2⁻¹⁶⁹` more for each run. -/
def AtSize : Prop := ∀ (G : Setting) (W : G.Wiring) (A : Network W Prop) (q : ℕ),
  Fintype.card G.K = 2 ^ 256 → Fintype.card G.Dg = 2 ^ 512 → Fintype.card G.Id ≤ 2 ^ 64 → Fintype.card G.H ≤ 32 →
  W.κ.failure ≤ 1 / 2 ^ 174 → q ≤ 2 ^ 128 →
  wiredBound A q < wiredTerms A + 1 / 2 ^ 125 + Fintype.card G.Id / 2 ^ 169

end SeedEngine.Setup
