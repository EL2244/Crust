import SeedEngine.Keyed.Statement.Parts

/-! # The engine on seeds: long streams from a cipher in counter mode

The remark *Long streams* of `proofs/seed-engine.md` takes a long stream from a block cipher in counter mode, under a key of its own.
Each term for a generator in `LongStreams`, `LongTerms` and `LongParts` is then a term for the cipher and a term in the square of the
blocks of the stream. Calls are classical.

**Not covered.** The price counts each start, each long part and the longest stream at the full length of its type, spare strings
among it. `proofs/seed-engine.md` counts joined batches and the blocks that are read, so its figures for AES are no instance. No claim gives a
figure. `Setup.SetCipher` applies these terms to the seeds of a set-up whose function reads the name of the set-up. `CipherTerms` and
`CipherKey` ask that streams under labels of other steps be exactly uniform, so they miss the uses `release`, `runmask` and `runblind`
of the specification in the form with AES (`ExactSeeds.Joined.WholeLong` splits the terms for one protocol with such labels). -/
noncomputable section
namespace SeedEngine.Keyed
open Finset Function Classical Common Setting

/-- Counter mode. A label has a number of blocks with distinct counters, and its stream is the tuple of the enciphered counters. -/
structure Counter (L : Type) (Y : L → Type) (Blk : Type) where
  len : L → ℕ
  ctr : (l : L) → Fin (len l) ↪ Blk
  join : (l : L) → (Fin (len l) → Blk) ≃ Y l

section Games
variable {O L Blk κ : Type} {RO : O → Type} {Y : L → Type}

/-- **The game of a cipher.** Tell `enc k` under a uniform key from a uniform permutation of blocks, by calls in the forward direction. -/
def prp [Fintype Blk] [Fintype κ] [Nonempty κ] (E : Env O RO) (enc : κ → Equiv.Perm Blk)
    (D : Prog (O ⊕ Blk) (Two RO fun _ => Blk) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif κ); D.via (answering (enc k))) -
    E.Pr (do let π ← sample (unif (Equiv.Perm Blk)); D.via (answering π))

namespace Counter
variable (C : Counter L Y Blk)

/-- The stream under the key `k`. -/
def gen (enc : κ → Equiv.Perm Blk) (l : L) (k : κ) : Y l := C.join l fun i => enc k (C.ctr l i)

/-- Asks the cipher for each counter of a label and joins the blocks. -/
def asking : (c : O ⊕ L) → Prog (O ⊕ Blk) (Two RO fun _ => Blk) (Two RO Y c)
  | .inl y => call (R := Two RO fun _ => Blk) (.inl y)
  | .inr l => C.join l <$> every (C.len l) fun i => call (R := Two RO fun _ => Blk) (.inr (C.ctr l i))
end Counter

/-- The same for counter mode at the long labels. Other labels get a fixed value, and the solvers below do not ask for them. -/
def Counter.atLong [∀ l, Nonempty (Y l)] {long : L → Prop} (C : Counter {l // long l} (fun l => Y l) Blk) :
    (c : O ⊕ L) → Prog (O ⊕ Blk) (Two RO fun _ => Blk) (Two RO Y c)
  | .inl y => C.asking (.inl y)
  | .inr l => if h : long l then C.asking (.inr ⟨l, h⟩) else pure (Classical.arbitrary (Y l))
end Games

/-- **From a generator to a cipher.** Let `gen` be counter mode at each long label, with at most `b` blocks. For a solver that asks once and
for a long label, the term for the generator lies within `b (b - 1) / 2` over the number of values of a block of the term for the
cipher. The solver
against the cipher asks at most `b` times, and it calls the other oracles as often. -/
def InCounterMode : Prop := ∀ (O L Blk κ : Type) (RO : O → Type) (Y : L → Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ]
  [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (E : Env O RO) (enc : κ → Equiv.Perm Blk) (long : L → Prop)
  (C : Counter {l // long l} (fun l => Y l) Blk) (Y₀ : L → Type) [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)]
  (gen : (l : L) → Y₀ l → Y l) (b : ℕ), (∀ l, C.len l ≤ b) → (∀ l : {l // long l}, expanded gen l = (unif κ).map (C.gen enc l)) →
  ∀ B : Prog (O ⊕ L) (Two RO Y) Prop, B.Calls Sum.isRight 1 → B.Calls (Sum.elim (fun _ => false) fun l => ¬ long l) 0 →
    |prg gen E B - prp E enc (B.via C.atLong)| ≤ b * (b - 1) / 2 / Fintype.card Blk ∧ (B.via C.atLong).Calls Sum.isRight b ∧
      ∀ n, B.Calls Sum.isLeft n → (B.via C.atLong).Calls Sum.isLeft n

/-- **Long streams from a cipher, in the engine.** Under the premises of `LongParts`, let `gen` be counter mode at each long base label, with at
most `b` blocks. Then the PRF terms lie close to one term for `F₀` under each hidden key and `c` terms for the cipher for each hidden seed
and start. Each of the latter costs `b (b - 1) / 2` over the number of values of a block. -/
def CipherTerms : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (π : Parts K.Label K.Ans) (Y₀ : π.B → Type)
  [∀ b, Fintype (Y₀ b)] [∀ b, Nonempty (Y₀ b)] (F₀ : K.Key → (b : π.B) → Y₀ b) (gen : (b : π.B) → Y₀ b → π.Z b)
  (long : π.B → Prop) (c : ℕ), (∀ l i, long (π.part l i) → K.Seeded l) → (∀ l, K.Seeded l → π.count l ≤ c) →
  (∀ b, ¬ long b → expanded gen b = unif _) →
  ∀ (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
  (C : Counter {l // long l} (fun l => π.Z l) Blk) (b : ℕ), (∀ l, C.len l ≤ b) →
  (∀ l : {l // long l}, expanded gen l = (unif κ).map (C.gen enc l)) →
  ∀ (S : Finset G.Sets) (A : K.Holder Prop) (n : ℕ), A.Calls (KCall.mark Call.starts) n →
  let F : K.Fn := π.joined fun k b => gen b (F₀ k b)
  |terms X S F ∅ A - (∑ a ∈ hiddenKeys S, prf G.oracle F₀ (((solver X S F ∅ a A).via π.asking).via (expanding gen)) +
    ∑ U ∈ S, ∑ m ∈ range (c * n),
      prp G.oracle enc ((toLabel gen long m ((solver X S F ∅ (.inl U) A).via π.asking)).via C.atLong))| ≤
    #S * (c * n) * (b * (b - 1) / 2 / Fintype.card Blk)

/-- **The same for one key,** where the keys in `T` are random functions already. -/
def CipherKey : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (π : Parts K.Label K.Ans) (Y₀ : π.B → Type)
  [∀ b, Fintype (Y₀ b)] [∀ b, Nonempty (Y₀ b)] (F₀ : K.Key → (b : π.B) → Y₀ b) (gen : (b : π.B) → Y₀ b → π.Z b)
  (long : π.B → Prop) (c : ℕ), (∀ l i, long (π.part l i) → K.Seeded l) → (∀ l, K.Seeded l → π.count l ≤ c) →
  (∀ b, ¬ long b → expanded gen b = unif _) →
  ∀ (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
  (C : Counter {l // long l} (fun l => π.Z l) Blk) (b : ℕ), (∀ l, C.len l ≤ b) →
  (∀ l : {l // long l}, expanded gen l = (unif κ).map (C.gen enc l)) →
  ∀ (S : Finset G.Sets) (T : Finset G.KeyName) (a : G.KeyName) (A : K.Holder Prop) (n : ℕ), A.Calls (KCall.mark Call.starts) n →
  let F : K.Fn := π.joined fun k b => gen b (F₀ k b)
  let D := (solver X S F T a A).via π.asking
  |prf G.oracle F (solver X S F T a A) - (prf G.oracle F₀ (D.via (expanding gen)) +
    ∑ m ∈ range (c * n), prp G.oracle enc ((toLabel gen long m D).via C.atLong))| ≤ c * n * (b * (b - 1) / 2 / Fintype.card Blk)

end SeedEngine.Keyed
