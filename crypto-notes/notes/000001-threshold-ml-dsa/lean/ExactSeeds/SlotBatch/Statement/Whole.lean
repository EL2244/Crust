import ExactSeeds.SlotBatch.Statement.KeyClaims
import SeedEngine.Setup.Statement.Engine
/-! # The whole protocol on slots: set-up, key generation, batches and runs, on keys and a PRF

This is the game of `Joined.Statement.Whole`, whose header describes the model, the departures from proofs/yedoma.md and what stays ideal. The set-up
of `SeedEngine.Setup` also makes the keys for covers. Key generation, batches and runs take their covers from `F` under these keys, for one
family of sets. The claims have the form of Theorem 5 of proofs/exact-on-slots.md.

**Limits, in one list.** The headers of the files below give the details.
* Corruption is static, oracles take classical calls, salts are uniform, and memory is never copied or rolled back.
* Lines come from a code. Lines from leaders, which three columns of Table 3 take, are not covered. Each leader of a gate takes its bits over all sets without
  it, where the specification takes groups of sets.
* Circuits are premises. The batch has the shared stocks of digits, the powers and the openings of Table 3, and a design names the nodes
  that a request keeps. No instance has the counts of the priced batch (`Statement.Met`).
* Routes, positions of lines, the nodes that a request keeps, slots, the sharings of the key and the online set are free public rules. Honest code and the reductions run
  them, so the bounds say something for cheap rules only.
* The reductions draw the coins of `rule` conditionally at each spoil of a batch. `Statement.Written`, `Statement.WrittenMore` and
  `Statement.Runs` have the forms with a written draw. No
  claim counts the cost of a reduction.
* Layouts are fixed at the start. Lever (a), short verdicts in batches and key generation, Lemma 11 of proofs/yedoma.md, outside
  servers and all that the header of `SlotRuns.Statement.Simulator` leaves out of runs are not covered.
* The factor `r + 1` counts inputs for key generation. `Statement.Runs` counts the names that all honest holders have started, which is still
  more than the runs in which the seed shows. `Statement.WholeLong` splits long streams in the game with no cap.
* A suite fits one corrupt set, and `Statement.DeployedClaims` gives the form for one deployment.
* The instances have 25 holders, all online with no fold (`Statement.Met`), or 17 online with folds in runs. The claims cover batches and
  key generation with folds, and no instance is shown for them.
* `Statement.Completes` and `Statement.Beside` say that parties sign under one ideal key. `Statement.Played` plays the games with key
  generation, to a signature or an odd key. There the whole game has honest holders only, exact values and uniform functions, and the
  forgers that the proofs show make no call under a key. No claim shows a run on a carried part. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine (Sets)
open SeedEngine.Setting (Call Hash KCall asks hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Top Down Gate Joint Wire Look Draw gate onNames above wired wiredBound wiredSimulator setTerms)

/-! ## The labels of runs -/

section Labels
variable {Γ : Profile} (G : Engine Γ)
/-- Masks and blinds of an attempt under a seed, pads, pads of Verdict and MACs under a pair key, and covers under the key of a set. One label of covers serves
all rings, where proofs/exact-on-slots.md has one for each ring. -/
inductive Use
  | seed (x : G.Tag) (U : Sets G.H Γ.f)
  | pad (r : ZMod (2 ^ 16)) (g : G.Dg) (a : Sym2 G.H)
  | verdict (g : G.Dg) (v : G.H) (a : Sym2 G.H)
  | mac (g : G.Dg) (j v : G.H)
  | cover (r : ZMod (2 ^ 16)) (g : G.Dg) (B : Finset G.H)
instance : Fintype (Use G) := Fintype.ofEquiv _ (proxy_equiv% Use G)
variable {G}
@[reducible] def Use.Ans : Use G → Type
  | .seed .. => G.One × (Fin 3 → G.H → G.Blinds) | .pad .. => G.Msg | .verdict .. => G.Ver | .mac .. => G.Mac
  | .cover .. => G.Packet
instance : (u : Use G) → Fintype u.Ans | .seed .. | .pad .. | .verdict .. | .mac .. | .cover .. => inferInstance
instance : (u : Use G) → Nonempty u.Ans | .seed .. | .pad .. | .verdict .. | .mac .. | .cover .. => ⟨0⟩
def Use.key : Use G → Sets G.H Γ.f ⊕ Sym2 G.H ⊕ Finset G.H
  | .seed _ U => .inl U | .pad _ _ a | .verdict _ _ a => .inr (.inl a) | .mac _ j v => .inr (.inl s(j, v))
  | .cover _ _ B => .inr (.inr B)
def Use.table (t : (u : Use G) → u.Ans) : G.Streams :=
  ⟨fun x U => (t (.seed x U)).1, fun x U => (t (.seed x U)).2, fun r g a => t (.pad r g a), fun g v a => t (.verdict g v a),
    fun g j v => t (.mac g j v), fun r g B => t (.cover r g B)⟩
/-- The labels that party `j` asks for on the view `u`. Seeds are read under the names of the batches of its attempts. -/
def Use.Wanted {J : Setup Γ G} (books : List J.Book) (j : G.H) (u : G.Sight) : Use G → Prop
  | .seed x U => j ∉ U.1 ∧ ∃ a < u.req.attempts.length, x.2 = (u.seen a).tag.2 ∧
      x.1 = ((Setup.byDigest books (u.seen a).tag.1).bind (books[·]?)).elim (u.seen a).tag.1 (J.digest ·.rid)
  | .pad r g a => j ∈ a ∧ ¬ a.IsDiag ∧ r = (u.round + 1 : ℕ) ∧ g = u.g
  | .verdict g _ a => j ∈ a ∧ ¬ a.IsDiag ∧ g = u.g
  | .mac g l v => (l = j ∨ v = j) ∧ l ≠ v ∧ g = u.g
  | .cover r g B => j ∈ B ∧ B ∈ G.family ∧ r = (u.round + 1 : ℕ) ∧ g = u.g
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
    | .inr (.inl a) => .inr (.inl (a.map S.holder))
    | .inr (.inr B) => .inr (.inr (B.map S.holder.toEmbedding))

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
end ExactSeeds.SlotBatch.Joined
