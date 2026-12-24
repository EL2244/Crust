import Common.Oracle
/-! # Seeded Graupel: one transcript, one hidden piece, and the price of seeded noise

Each value that the parties open is a sum of messages, one for each set `B` of a family. The parties outside `B` hold a seed
and compute the same message from it. This file states claims on one transcript and on one hidden piece, two facts on runs, and Lemma 1 of proofs/graupel-seeded.md.

A run lists the acts of honest parties and the corruptions. The adversary holds the network and every coordinator, so it
shows only in the tags that hold. Four premises are built into the model.
* No tag or cookie is forged and no hash collides (`Holds`, `Computes`). No reduction to the MAC or the hash is stated.
* All honest holders of a piece compute equal bits: the engine is exact, a set has one seed, and the corrections are true.
  This lies in the type `Messages`, which has no index for the party.
* A tag names its sender, its receiver, the step, and the kind of message (`named`).
* Points of a check and slices of a point pass the same gate as the point itself (`Computes`).

The model allows more runs than the protocol. An honest party may send any linear image of its point, with tags for all
parties. Approvals and the digest of the block are left out: they read no message of a piece, and they only remove runs.
There is no game on forgery here, no ciphertext and no statement on progress. -/
noncomputable section
namespace Graupel.Seeded
open Common Classical Finset Matrix Polynomial MeasureTheory ProbabilityTheory
variable {N M e f n : ℕ}

/-! ## Points -/
/-- Every prime of the modulus exceeds the number of parties. -/
def Large (N M : ℕ) : Prop := ∀ p, p.Prime → p ∣ M → N < p
/-- The parties stand at the places 1 to `N`. -/
def place (i : Fin N) : ZMod M := (i : ℕ) + 1
/-- The polynomial `g_B`, which is 1 at 0 and vanishes on `B`. -/
def g (M : ℕ) (B : Finset (Fin N)) : (ZMod M)[X] := ∏ b ∈ B, (1 - C (place b)⁻¹ * X)
/-- The value of a vector of polynomials at a place. -/
def valueAt (c : Fin n → (ZMod M)[X]) (x : ZMod M) : Fin n → ZMod M := fun a => (c a).eval x

/-- The public part of a protocol for `N` parties, with degree `e` and at most `f` corruptions. -/
structure Scheme (N e f : ℕ) where
  /-- The sets of the family, and the empty set, whose message is the public part `m₀`. -/
  sets : Finset (Finset (Fin N))
  small : ∀ B ∈ sets, #B ≤ e
  /-- The openings. A step names the digest of the key, the message, the attempt and the kind of value. -/
  Step : Type
  (modulus : Step → ℕ+) (length : Step → ℕ)
  large : ∀ s, Large N (modulus s)
  /-- `ready s D t`: a party that took the values `t k` at the steps `k ∈ D` may act at the step `s`. This gate reads
  no other value. -/
  ready : Step → Set Step → ((s : Step) → Fin (length s) → ZMod (modulus s)) → Prop
  reads : ∀ s D t t', ready s D t → (∀ k ∈ D, t' k = t k) → ready s D t'
  /-- The slices of the form with no coordinator, with zero rows below. Any `N - 2f` of them fix the vector. -/
  slice : (s : Step) → Fin N → Matrix (Fin (length s)) (Fin (length s)) (ZMod (modulus s))
  code : ∀ s v (D : Finset (Fin N)), N ≤ #D + 2 * f → (∀ i ∈ D, slice s i *ᵥ v = 0) → v = 0

namespace Scheme
variable (S : Scheme N e f)
abbrev Vec (s : S.Step) (n : ℕ := S.length s) := Fin n → ZMod (S.modulus s)
/-- A linear image of the vector of a step: the whole vector (`1`), the forms of a check, or a slice. -/
abbrev Map (s : S.Step) (n : ℕ) := Matrix (Fin n) (Fin (S.length s)) (ZMod (S.modulus s))
/-- One value for each step. -/
abbrev Values := (s : S.Step) → S.Vec s
/-- `m s B t` is the message of the piece `B` at the step `s`, if the values of the other steps are `t`. -/
abbrev Messages := (s : S.Step) → Finset (Fin N) → S.Values → S.Vec s
/-- A claimed value at a step that the checked form may serve: the modulus is `p_w` or `q`. -/
structure Claim where
  (s : S.Step) (value : S.Vec s) (prime : (S.modulus s : ℕ) = 16381 ∨ (S.modulus s : ℕ) = q)
/-- The forms for a claim: 19 modulo `p_w`, and 12 modulo `q`. -/
abbrev Forms (z : S.Claim) := S.Map z.s (if (S.modulus z.s : ℕ) = q then 12 else 19)
/-- A query for forms: a claim, with the true value of its step. The oracle of the protocol has no such input. It records
here that the value was fixed before the query. -/
abbrev Query := (z : S.Claim) × S.Vec z.s
/-- A party sends the image under `F` of its point, or takes `y` as the image under `F` of the value. Either act goes out
with tags for all parties. For a slice of the sum that a party took, this is its message to all. -/
inductive Act
  | send (s : S.Step) {n : ℕ} (F : S.Map s n) (y : S.Vec s n)
  | take (s : S.Step) {n : ℕ} (F : S.Map s n) (y : S.Vec s n)
inductive Event
  | corrupt (i : Fin N)
  | act (i : Fin N) (a : S.Act)
variable {S} (m : S.Messages) (G : (z : S.Claim) → Option (S.Forms z))
  (covers : Fin N → Fin N → S.Act → Fin N × Fin N × S.Act)

/-- Messages read only values that were taken: the values that let a party act at a step fix the messages of that step. -/
def Reads : Prop := ∀ s D t t', S.ready s D t → (∀ k ∈ D, t' k = t k) → ∀ B, m s B t' = m s B t
/-- The true values: each is the sum of the messages that the true values give. -/
def IsTrue (t : S.Values) : Prop := ∀ s, t s = ∑ B ∈ S.sets, m s B t
/-- The point of party `i`, from the pieces that it holds. -/
def point (s : S.Step) (i : Fin N) (t : S.Values) : S.Vec s :=
  ∑ B ∈ S.sets with i ∉ B, (g (S.modulus s) B).eval (place i) • m s B t
/-- Party `i` computes `y` as the image of its point, from values that it took itself. It may use any part of them, as after a
reset or with cookies that the coordinator picks. The gate `ready` of the step holds for every image, so a party answers a
check on the response only where it may send the response. -/
def Computes (past : List S.Event) (i : Fin N) (s : S.Step) (F : S.Map s n) (y : S.Vec s n) : Prop :=
  ∃ D t, S.ready s D t ∧ (∀ k ∈ D, .act i (.take k 1 (t k)) ∈ past) ∧ y = F *ᵥ point m s i t
/-- What a tag covers in the protocol: sender, receiver and the act. A slice of a point (`send`) and a slice of the sum (`take`)
are of two kinds. The label, the kind and the two parties fix the matrix. -/
def named (a r : Fin N) (x : S.Act) : Fin N × Fin N × S.Act := (a, r, x)
/-- A tag from `i` to `j` holds on an act. Either `i` is corrupt by now, or one holder `a` of the pair's key made a tag on the same
input for the other holder `r`. -/
def Holds (past : List S.Event) (i j : Fin N) (x : S.Act) : Prop :=
  .corrupt i ∈ past ∨ ∃ a r x', s(a, r) = s(i, j) ∧ covers a r x' = covers i j x ∧ .act a x' ∈ past

/-- The runs, with the newest event first. `G` holds the forms for the claims on which the oracle was queried. -/
inductive Run : List S.Event → Prop
  | start : Run []
  | corrupt {past} (i) : Run past → Run (.corrupt i :: past)
  | send {past i s n} {F : S.Map s n} {y} : Run past → Computes m past i s F y → Run (.act i (.send s F y) :: past)
  /-- `T = e + f + 1` points fit a polynomial of degree `e`. The party's own point counts whether or not it has been sent.
  Only parties count. The coordinator holds keys too, and its tags do not count. -/
  | decode {past j s n} {F : S.Map s n} (c : Fin n → (ZMod (S.modulus s))[X]) (D : Finset (Fin N)) :
      Run past → (∀ a, (c a).natDegree ≤ e) → #D = e + f + 1 →
      (∀ i ∈ D, if i = j then Computes m past j s F (valueAt c (place j))
        else Holds covers past i j (.send s F (valueAt c (place i)))) →
      Run (.act j (.take s F (valueAt c 0)) :: past)
  /-- The checked form: the forms opened to their values on the claim. -/
  | check {past j} (z : S.Claim) {F} : Run past → G z = some F → .act j (.take z.s F (F *ᵥ z.value)) ∈ past →
      Run (.act j (.take z.s 1 z.value) :: past)
  /-- No coordinator: `N - f` slices fit the vector. For `i = j` the condition says that the party took its own slice. -/
  | gather {past j s} (v) (D : Finset (Fin N)) : Run past → #D + f = N →
      (∀ i ∈ D, Holds covers past i j (.take s (S.slice s i) (S.slice s i *ᵥ v))) → Run (.act j (.take s 1 v) :: past)

/-- The parties that a run corrupts. -/
def corrupted (run : List S.Event) : Finset (Fin N) := {i | .corrupt i ∈ run}
/-- A point that is sent is the true point, and a value that is taken is the true value. -/
def Event.True (t : S.Values) : S.Event → Prop
  | .corrupt _ => _root_.True
  | .act i (.send s F y) => y = F *ᵥ point m s i t
  | .act _ (.take s F y) => y = F *ᵥ t s
/-- No false claim passes its forms. With no checks `G` is empty, and this holds. -/
def Sound (t : S.Values) : Prop := ∀ z F, G z = some F → F *ᵥ z.value = F *ᵥ t z.s → z.value = t z.s
/-- A party outside `B` has sent its point at the step, or an image of it. -/
def Opened (B : Finset (Fin N)) (past : List S.Event) (s : S.Step) : Prop :=
  ∃ i ∉ B, ∃ (n : ℕ) (F : S.Map s n) (y : S.Vec s n), .act i (.send s F y) ∈ past
/-- The messages at the place `a` of a step open a ciphertext of `v` modulo `T`. The phases sum to `v/T` modulo 1, up to an error below
`ε`. The public part is rounded. Each piece draws within 28.52 of some centre within 1 of its scaled phase, that is within 29.52 of this phase (the sampler
stays within 28.53 of its own centre, which lies within 2^-54 of the phase). These are
the premises on the evaluator and the sampler. The phases are any reals, and `v` is any integer that they fit. -/
def Draws (t : S.Values) (s : S.Step) (a : Fin (S.length s)) (T : ℕ) (ε : ℝ) (v : ℤ) : Prop :=
  ∃ (φ centre : Finset (Fin N) → ℝ) (draw : Finset (Fin N) → ℤ) (error : ℝ) (k : ℤ),
    |error| < ε ∧ ∑ B ∈ S.sets, φ B = v / T + error + k ∧ draw ∅ = round ((S.modulus s : ℕ) * φ ∅) ∧
    ∀ B ∈ S.sets, m s B t a = draw B ∧ (B ≠ ∅ → |centre B - (S.modulus s : ℕ) * φ B| ≤ 1 ∧ |draw B - centre B| ≤ 28.52)
end Scheme
open Scheme

/-! ## One transcript -/
/-- If the messages of a step read only steps of lower rank, there is exactly one list of true values. -/
def TrueValues : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) (rank : S.Step → ℕ),
  (∀ s B t t', (∀ k, rank k < rank s → t' k = t k) → m s B t' = m s B t) → ∃! t, IsTrue m t
/-- If messages read only taken values, then in every run with at most `f` corruptions in which no false claim can pass, each point sent and each value taken is true. -/
def OneTranscript : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) G t (run : List S.Event),
  Reads m → IsTrue m t → Sound G t → Run m G named run → #(corrupted run) ≤ f → ∀ x ∈ run, x.True m t
/-- The checked form. The forms come from a random oracle with classical queries. `A` stands for the adversary and the honest
parties together. It makes `Q` queries and returns messages, true values and a run. With each query it names the true value
of the step, so this value is fixed before the forms are drawn, while other messages may depend on the forms. The run
holds a false point or value with chance at most `Q 2^-265.9`. -/
def CheckedForm : Prop := ∀ N e f (S : Scheme N e f) (Q : ℕ)
    (A : Prog S.Query (fun x => S.Forms x.1) (S.Messages × S.Values × List S.Event)),
  A.Calls (fun _ => true) Q →
  ((lawWith (Env.random fun x : S.Query => unif (S.Forms x.1)).answer A fun _ => none).toOuterMeasure
    {((m, t, run), table) | Reads m ∧ IsTrue m t ∧ Run m (fun z => table ⟨z, t z.s⟩) named run ∧ #(corrupted run) ≤ f ∧
      ∃ x ∈ run, ¬ x.True m t}).toReal ≤ Q * 2 ^ (-265.9 : ℝ)
/-- With a guard `P'` above `62 K + 2` for `K` pieces, a statistic or verdict `y` that a party takes decodes to the plaintext `v`, as
`⌊(y + ⌊P'/2⌋)/P'⌋` modulo `T`. The errors may reach `2^-101` and `2^-118`, a little above the bounds on the
evaluator. Beside `OneTranscript` this is the arithmetic of the guard. -/
def Decodes : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) G t (run : List S.Event),
  Reads m → IsTrue m t → Sound G t → Run m G named run → #(corrupted run) ≤ f →
  ∀ s a (P' T : ℕ) (ε : ℝ) (v : ℤ), (T = 769 ^ 4 ∧ ε = 2 ^ (-101 : ℝ)) ∨ (T = 769 ∧ ε = 2 ^ (-118 : ℝ)) →
  (S.modulus s : ℕ) = P' * T → 62 * #(S.sets.erase ∅) + 2 < P' → Draws m t s a T ε v →
  ∀ j y, .act j (.take s 1 y) ∈ run → ((((y a).val + P' / 2) / P' : ℕ) : ℤ) ≡ v [ZMOD T]

/-! ## One hidden piece

The family covers every set of `f` parties, so the corrupt parties lie in one of its sets. Here this set `B` is given. -/
/-- A point is the point without the piece `B`, plus `g_B(i)` times the message of `B`. The factor is 0 for a party in `B`. -/
def PointSplits : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages), ∀ B ∈ S.sets, ∀ s i t,
  point m s i t = point (fun s B' t => if B' = B then 0 else m s B' t) s i t
    + (g (S.modulus s) B).eval (place i) • m s B t ∧ (i ∈ B → (g (S.modulus s) B).eval (place i) = 0)
/-- Let the corrupt parties lie in `B`. A value, or an image of it, is taken only after it has been opened. -/
def TakenIsOpened : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) G, ∀ B ∈ S.sets, 1 ≤ f → e + f + 1 ≤ N →
  ∀ past j s n (F : S.Map s n) y, Run m G named (.act j (.take s F y) :: past) → corrupted past ⊆ B → Opened B past s
/-- No act reads a hidden message before it is opened. Let `m'` differ from `m` only in the piece `B`, and let the true messages
of `B` agree at the steps that the run opens. Then a run under `m` with true events, as `OneTranscript` gives, is a run under `m'`.
This compares sets of runs. That the hidden messages are secret, as a distribution, is not claimed. -/
def HiddenPiece : Prop := ∀ N e f (S : Scheme N e f) (m m' : S.Messages) G t t' (run : List S.Event), ∀ B ∈ S.sets,
  1 ≤ f → e + f + 1 ≤ N → Reads m → Reads m' → IsTrue m t → IsTrue m' t' → (∀ s B', B' ≠ B → m' s B' = m s B') →
  (∀ s, Opened B run s → m' s B t' = m s B t) → corrupted run ⊆ B → (∀ x ∈ run, x.True m t) →
  Run m G named run → Run m' G named run

/-! ## Two facts on runs -/
/-- In a run with true events, a point leaves only at a step whose gate is open on true values. -/
def GateIsTrue : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) G t (run : List S.Event),
  Run m G named run → (∀ x ∈ run, x.True m t) → ∀ i s n (F : S.Map s n) y, .act i (.send s F y) ∈ run →
  ∃ D, S.ready s D t
/-- Behind each value that is taken stand `T` parties that acted at its step or are corrupt. Where a party does nothing on a
message before it approves, this is the count of approvals. -/
def Quorum : Prop := ∀ N e f (S : Scheme N e f) (m : S.Messages) G (run : List S.Event),
  2 * f < N → Run m G named run → #(corrupted run) ≤ f → ∀ j s n (F : S.Map s n) y, .act j (.take s F y) ∈ run →
  e + f + 1 ≤ #{i | .corrupt i ∈ run ∨ ∃ (n : ℕ) (F : S.Map s n) (y : S.Vec s n),
    .act i (.send s F y) ∈ run ∨ .act i (.take s F y) ∈ run}

/-! ## Lemma 1: no cheaper seeded noise -/
/-- The linear form `u` on the centred values at 0 of a vector of polynomials. -/
def form (u : Fin n → ℝ) (c : Fin n → (ZMod M)[X]) : ℝ := ∑ a, u a * (valueAt c 0 a).valMinAbs
/-- The term `k` lies on polynomials of degree at most `e`, modulo an `M` whose primes exceed `N`, that vanish at the parties in `lack k`. The terms are independent and are
added as integers. If the terms hidden from each set of `f` parties have variance at least `v` along `u`, the sum has variance
at least `v C(N, f)/C(e, f)` along `u`. A covariance of at least `σ² I` gives `v = σ²` for each unit vector `u`.
For the draws of the protocol a term is the draw less its rounded centre, at fixed centres and on independent uniform streams. -/
def NoCheaperNoise : Prop := ∀ (N M e f n : ℕ) [NeZero M] (Ω ι : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] (c : ι → Ω → Fin n → (ZMod M)[X]) (lack : ι → Finset (Fin N)) (u : Fin n → ℝ) (v : ℝ),
  Large N M → (∀ k ω a, (c k ω a).natDegree ≤ e ∧ ∀ i ∈ lack k, (c k ω a).eval (place i) = 0) →
  (∀ k, Measurable fun ω => form u (c k ω)) → iIndepFun (fun k ω => form u (c k ω)) μ →
  (∀ C : Finset (Fin N), #C = f → v ≤ Var[fun ω => ∑ k with C ⊆ lack k, form u (c k ω); μ]) →
  v * N.choose f ≤ e.choose f * Var[fun ω => ∑ k, form u (c k ω); μ]
end Graupel.Seeded
