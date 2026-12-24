import ExactSeeds.Joined.Statement.KeyClaims
import SeedEngine.Setup.Statement.Engine
/-! # The whole protocol: set-up, key generation, batches and runs, on keys and a PRF

The holders make pair keys from a KEM and seeds by the set-up of `SeedEngine.Setup`. Each stream of key generation, of batches and of runs
is then `F` under a stored key. A party asks only for labels under keys that it has, and under the name or digest of its step. It asks
for more than the step needs, which only raises the counts. The game is that of `Joined.Statement.Keys` on these streams. The claims
have the form of Theorem 10 of `proofs/yedoma.md` with the terms for the KEM, the set-up and `F`, for one set-up and with the
departures below and in `Joined.Statement.Keys`. *Set-up* means the set-up of keys here, and `Setup` is the design of batches under a matrix.

**Model.** Key generation, and the batches and the runs under each key, call random oracles of their own. The asks that name known
streams name nothing here, and under a key they only let parties draw salts. Streams have a fixed length, and `δ` pays for strings
that are refused. `F` may be any function, so its term holds all that long streams from a cipher cost.
`Joined.Statement.WholeLong` splits this term into terms for a short function, terms for the cipher and the squares of the blocks.

**Departures from `proofs/yedoma.md`.**
* One set-up among all holders serves all keys, and its pair keys come from the same run. Code that all parties share refuses a
  second name, which is a premise on callers. So honest parties that admit different set-ups, further set-ups for a key and set-ups
  among fewer holders are outside the game. The terms for the KEM and for pair keys count each run and peer (`Setup.Statement.Kem`).
* Labels of key generation, of batches and of runs are apart, and the last two hold the name of their key. In `proofs/yedoma.md` they share
  names and differ by digests, so an implementation needs such labels and oracles apart, or further terms for equal digests. One
  label holds all masks and blinds of an attempt.
* Each party keeps a memory of its own for each key: its newest salt, batches, items, runs and approvals. So the tests of `kid` in
  requests are no code here, and an implementation must keep these memories apart or make these tests.

**What stays ideal:** the agreement of all honest parties on the set-up that they admit, authentic KEM keys, the random oracles with classical calls, uniform salts and coins, memory that is never
copied or rolled back, static corruption, and the circuits as premises. `Joined.Statement.Parties`, `Claims` and `Keys` list further
limits. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine (Sets)
open SeedEngine.Setting (Call Hash KCall asks hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Top Down Gate Joint Wire Look Draw gate onNames above wired wiredBound wiredSimulator setTerms)

/-! ## The labels of runs -/

section Labels
variable {Γ : Profile} (G : Engine Γ)
/-- Masks and blinds of an attempt under a seed, pads, pads of Verdict and MACs under a pair key. -/
inductive Use
  | seed (x : G.Tag) (U : Sets G.H Γ.f)
  | pad (r : ZMod (2 ^ 16)) (g : G.Dg) (a : Sym2 G.H)
  | verdict (g : G.Dg) (v : G.H) (a : Sym2 G.H)
  | mac (g : G.Dg) (j v : G.H)
instance : Fintype (Use G) := Fintype.ofEquiv _ (proxy_equiv% Use G)
variable {G}
@[reducible] def Use.Ans : Use G → Type
  | .seed .. => G.One × (Fin 3 → G.H → G.Blinds) | .pad .. => G.Msg | .verdict .. => G.Ver | .mac .. => G.Mac
instance : (u : Use G) → Fintype u.Ans | .seed .. | .pad .. | .verdict .. | .mac .. => inferInstance
instance : (u : Use G) → Nonempty u.Ans | .seed .. | .pad .. | .verdict .. | .mac .. => ⟨0⟩
def Use.key : Use G → Sets G.H Γ.f ⊕ Sym2 G.H
  | .seed _ U => .inl U | .pad _ _ a | .verdict _ _ a => .inr a | .mac _ j v => .inr s(j, v)
def Use.table (t : (u : Use G) → u.Ans) : G.Streams :=
  ⟨fun x U => (t (.seed x U)).1, fun x U => (t (.seed x U)).2, fun r g a => t (.pad r g a), fun g v a => t (.verdict g v a),
    fun g j v => t (.mac g j v)⟩
/-- The labels that party `j` asks for on the view `u`. Seeds are read under the names of the batches of its attempts. -/
def Use.Wanted {J : Setup Γ G} (books : List J.Book) (j : G.H) (u : G.Sight) : Use G → Prop
  | .seed x U => j ∉ U.1 ∧ ∃ a < u.req.attempts.length, x.2 = (u.seen a).tag.2 ∧
      x.1 = ((Setup.byDigest books (u.seen a).tag.1).bind (books[·]?)).elim (u.seen a).tag.1 (J.digest ·.rid)
  | .pad r g a => j ∈ a ∧ ¬ a.IsDiag ∧ r = (u.round + 1 : ℕ) ∧ g = u.g
  | .verdict g _ a => j ∈ a ∧ ¬ a.IsDiag ∧ g = u.g
  | .mac g l v => (l = j ∨ v = j) ∧ l ≠ v ∧ g = u.g
end Labels

namespace Suite
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)

/-! ## Keys -/

/-- Keys, and the streams under the labels of key generation, of batches and of runs, with the ways to read them. -/
structure Keyring where
  Key : Type
  [key : Fintype Key] [key' : Nonempty Key]
  (Raw₀ : S.E.Use → Type) (Raw₁ : (A : Mat) → (S.J A).E.Use → Type) (Raw₂ : Use G → Type)
  [raw₀ : ∀ u, Fintype (Raw₀ u)] [raw₁ : ∀ A u, Fintype (Raw₁ A u)] [raw₂ : ∀ u, Fintype (Raw₂ u)]
  [some₀ : ∀ u, Nonempty (Raw₀ u)] [some₁ : ∀ A u, Nonempty (Raw₁ A u)] [some₂ : ∀ u, Nonempty (Raw₂ u)]
  read₀ : S.E.Program → (u : S.E.Use) → Raw₀ u → u.Ans
  read₁ : (A : Mat) → (S.J A).E.Program → (u : (S.J A).E.Use) → Raw₁ A u → u.Ans
  read₂ : (u : Use G) → Raw₂ u → u.Ans
  degree : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f
attribute [instance] Keyring.key Keyring.key' Keyring.raw₀ Keyring.raw₁ Keyring.raw₂ Keyring.some₀ Keyring.some₁ Keyring.some₂
variable {S} (Y : S.Keyring)
/-- The labels under a key, and their streams. -/
abbrev Label (kid : S.Kid) := kid.J.E.Use ⊕ Use G
abbrev Keyring.Raw (kid : S.Kid) : Label kid → Type := Two (Y.Raw₁ _) Y.Raw₂
/-- For the engine of key generation, all labels under keys are labels of other steps. -/
def Keyring.keying : S.E.Keying where
  Key := Y.Key
  Raw := Y.Raw₀
  read := Y.read₀
  Other := (kid : S.Kid) × Label kid
  Out x := Y.Raw x.1 x.2
  out | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => inferInstance
  out' | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => inferInstance
/-- For the engine of batches, the labels of runs are. -/
def Keyring.batches (A : Mat) : (S.J A).E.Keying :=
  { Key := Y.Key, Raw := Y.Raw₁ A, read := Y.read₁ A, Other := Use G, Out := Y.Raw₂ }
/-- The stored key that a label names. -/
def Keyring.name (kid : S.Kid) : Label kid → S.E.KeyName :=
  let e := (kid.J.holder.symm.trans S.holder).toEmbedding
  fun
  | .inl u => match u.key with
    | .inl U => .inl ⟨U.1.map e, (card_map _).trans (U.2.trans (Y.degree.2 _))⟩
    | .inr (.inl a) => .inr (.inl (a.map e))
    | .inr (.inr B) => .inr (.inr (B.map e))
  | .inr u => match u.key with
    | .inl U => .inl ⟨U.1.map S.holder.toEmbedding, (card_map _).trans (U.2.trans Y.degree.1)⟩
    | .inr a => .inr (.inl (a.map S.holder))

/-! ## The parties under a key, on stored keys -/

/-- The parties, the state of the engine, and the tables of the two oracles. -/
abbrev Store (kid : S.Kid) :=
  kid.J.State × kid.J.E.Real × ((z : kid.J.E.Hash) → Option (Hash.Ans _ z)) × ((z : G.Hash) → Option z.Ans)
abbrev Stores (S : Suite Γ G) := (kid : S.Kid) → Store kid
def Stores.start : S.Stores := fun _ => (.start _, .first (Classical.arbitrary _), fun _ => none, fun _ => none)
section Store
variable {Q : Type} {R : Q → Type} (H : Bytes → Out) (C : Finset G.H) (kid : S.Kid)
  (stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l))
/-- The calls of honest code: the engine, the oracle of runs, and reads of labels of runs. -/
abbrev Needs := (kid.J.E.Call ⊕ G.Hash) ⊕ G.H × Use G
abbrev Needs.Ans : Needs kid → Type := Two (Two (Call.Ans kid.J.E) Engine.Hash.Ans) fun y => y.2.Ans
/-- A party reads each label that it asks for, and all other entries get a fixed value. -/
def gathers (st : kid.J.State) (i : G.H) (u : G.Sight) : Prog (Needs kid) (Needs.Ans kid) G.Streams :=
  (fun t => Setup.labelled (st.party i).books (Use.table t)) <$>
    (univ.filter (Use.Wanted (st.party i).books i u)).toList.foldlM
      (fun t l => update t l <$> call (R := Needs.Ans kid) (.inr (i, l))) (Classical.arbitrary _)
/-- The engine in query form, the oracles and the reads. -/
def supplies : (c : Needs kid) → kid.J.E.Real × ((z : kid.J.E.Hash) → Option (Hash.Ans _ z)) × ((z : G.Hash) → Option z.Ans) →
    Prog Q R (c.Ans × kid.J.E.Real × ((z : kid.J.E.Hash) → Option (Hash.Ans _ z)) × ((z : G.Hash) → Option z.Ans))
  | .inl (.inl c), (s, T, T') => (fun y => (y.1.1, y.1.2, y.2, T')) <$> (asks kid.J.X c s).serve (fun
      | .inl z, T => fetch (Hash.law _) z T
      | .inr (j, P, u), T => (fun v => (Y.read₁ _ P u v, T)) <$> stream (S.holder (kid.J.holder.symm j)) (.inl u)) T
  | .inl (.inr z), (s, T, T') => (fun y => (y.1, s, T, y.2)) <$> fetch G.uniform z T'
  | .inr (i, u), w => (fun v => (Y.read₂ u v, w)) <$> stream (S.holder i) (.inr u)
/-- The parties under a key. They drop the tables in the ask that names known streams. -/
def asking (key : G.H → G.Wires) : (x : kid.J.Calls) → kid.J.State → Prog (Needs kid) (Needs.Ans kid) (kid.J.Answers x × kid.J.State) :=
  let run := Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid)
  fun
  | .inr (.fix ..) => run (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0))
  | x => run x
/-- A call under a key. -/
def onStore (key : G.H → G.Wires) (x : kid.J.Calls) (w : S.Stores) : Prog Q R (kid.J.Answers x × S.Stores) :=
  (fun y => (y.1.1, update w kid (y.1.2, y.2))) <$> (asking H C kid key x (w kid).1).serve (supplies Y kid stream) (w kid).2
end Store

/-! ## The game -/

variable {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
variable (S P) in
/-- The calls of the adversary: messages of the set-up and looks at set-ups that are not admitted, the admission of a stored run, and
the calls of `Statement.Keys`. -/
abbrev Acts := ((Wire W ⊕ P.Look) ⊕ G.H × P.Id) ⊕ S.Calls
abbrev Acts.Ans : Acts S P W → Type := Two (Two (Two Wire.Ans Look.Ans) fun _ => Unit) S.Answers
variable (S) in
abbrev Attacker := Prog (Acts S P W) (Acts.Ans W) (S.Kid × Bytes × Sig)
/-- The calls of set-up and engine. -/
abbrev Above := (Wire W ⊕ P.Look) ⊕ Top Y.keying P
abbrev Above.Ans : Above Y W → Type := Two (Two Wire.Ans Look.Ans) Top.Ans
/-- The honest parties, with `up` for set-up and engine, and `below` for calls under a key. -/
def parties {Q τ : Type} {R : Q → Type} (up : (c : Above Y W) → Prog Q R c.Ans) (C : Finset G.H)
    (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)) :
    (c : Acts S P W) → S.Memory × τ → Prog Q R (c.Ans × S.Memory × τ)
  | .inl (.inl c), s => (·, s) <$> up (.inl c)
  | .inl (.inr (i, m)), s => (·, s) <$> up (.inr (.admit (S.holder i) m))
  | .inr c, s => host (fun c => up (.inr (.run c))) C below c s
/-- A party reads a label under its stored key. -/
def streamed (kid : S.Kid) (j : S.E.H) (l : Label kid) : Joint Y.keying P (Wire W) Wire.Ans (Y.Raw kid l) :=
  (·.getD (Y.keying.out' ⟨kid, l⟩).some) <$> call (R := Above.Ans Y W) (.inr (.stream j (Y.name kid l) ⟨kid, l⟩))
variable (H : Bytes → Out) (C : Finset G.H)
/-- The forger with the parties of the signer, as an environment of set-up and engine. -/
def whole (cap : ℕ) (strong : Bool) (B : S.Attacker W) : Joint Y.keying P (Wire W) Wire.Ans Prop := do
  let ((kid, msg, σ), m, w) ← B.serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  pure (Wins H C cap strong m kid (w kid).1 msg σ)
/-- **The game on the whole protocol.** -/
def wholeGame (cap : ℕ) (strong : Bool) (B : S.Attacker W) : ℝ := wired (above T S.X F (whole Y W H C cap strong B))
end Suite
end ExactSeeds.Joined
