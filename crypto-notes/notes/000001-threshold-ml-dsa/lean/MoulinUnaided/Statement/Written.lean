import MoulinUnaided.Statement.InUse
/-! # Contexts in the shape of the specification

In the games of `Crossed`, `Active` and `InUse` the PRF under an encapsulated secret reads a context that holds the task whole and marks a corrupt
sender. The specification gives it a hash of the task (of the committee, in a key generation), the numbers of sender and receiver, and both
ciphertexts in rising order of sender. Here the PRF reads an input of that shape, with a hash of the model's tasks that is fixed before the game.
The step costs one collision of this hash, and the number of terms for the PRF under one key stays as it was: one for each encapsulation laid
out, or `2 t` for `t` calls to the exchange.

*Premises.* A task gives distinct parties distinct numbers, and a task with a pair fixes the origin (`Format.Fits`). Streams are read under pairs
in rising order (`Rising`), which the game on unaided Moulin meets (`Rises`). A host gives its half for a peer only if this peer holds no honest key.
This is read from the specification, where a holder builds each context itself, from the task and the pair that it runs.

*The hash is not the specification's.* A task of the model holds numbers of committees and sessions and a set of memberships. The specification hashes
the KEM keys of a committee and, in a resharing, the last digest of the session that wrote the share and the hash of the public key. These values
come from the game, so no choice of `hash` gives that input. `KeysFirst` lets the hash read the honest KEM keys. The other two values are public and each
solver could compute them, but that this step is harmless is a guess and no claim. The term stands beside the term for the hash of digests.

*Contexts with no bytes.* The adversary may name any task, any corrupt sender and any second ciphertext, and it may hand ciphertexts to any honest pair
on any task. Some of these have no bytes in the specification: tasks that fail its first check, two numbers for one session, and memberships outside
the task, whose numbers pass two bytes at the caps. The bounds say something only if these are kept apart too, since two tasks with one hash and one
numbering make the term 1. So `hash` and `G` are read on a one-to-one encoding of tasks and of `Input` that extends the specification's label and bytes.

*Prices* (`Sizes`). At `2^180` evaluations a search for a collision of 512 bits gives `2^-153`. The keys cost what `Active` and `InUse` print, at `2^-76`
for each term: `2^-36` at `2^38` encapsulations, 32 bits above the `2^-68` of the figure. By use the PRF alone costs `2^-36` at `2^38` calls and `2^-3` at
`2^71` calls, beside the KEM under many keys. All else is as these files list it. -/
noncomputable section
namespace MoulinUnaided.Written
open Classical Common Common.Channels Function
open KeyChain (Plan Context)
open Crossed (Reader encoded toTwins Makes Asking faults terms Spread toSession toStored)
open InUse (Uses Laid ccaMany toCcaMany)
variable {O K₀ K X Y : Type} {RO : O → Type}

/-! ## Any encoding -/
/-- **By use.** The step of `Crossed.Encodes` costs `2 t` terms under one key for a program that makes `t` calls of each kind, whatever the layout. -/
def ByUse : Prop := Crossed.Always fun _ K₀ K _ _ _ _ _ _ _ party _ _ _ _ _ _ F₀ F hashed D E => ∀ (W : Type) (G : K₀ → W → K) enc x₀ t, Uses D t →
  (∀ k x, F₀ k x = G k (enc x)) → let B := toPrfOfSlots F₀ (Crossed.network party F hashed D)
  prfMany E F₀ B ≤ oneKey E G (encoded enc B) (2 * t) + collision E (fun x => pure (enc x)) (toTwins enc B x₀)
/-- Both solvers of that step call the oracles `k` times. The solvers against `G` under one key call their challenge `U d + 2 r` times, and `t + 2 r`
times by use. All are upper bounds. -/
def Makers {Z W : Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype K₀] [Inhabited K₀]
    (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO Z K Y)
    (G : K₀ → W → K) (enc : Half κ σ (Context π κ σ Z) → W) (k r d : ℕ) : Prop := let B := toPrfOfSlots F₀ (Crossed.network party F hashed D)
  (∀ x₀, (toTwins enc B x₀).Calls (fun _ => true) k) ∧ (∀ m, Makes (toOneKey G m (encoded enc B)) k (σ.U * d + 2 * r)) ∧
  ∀ t, Uses D t → ∀ m, Makes (toOneKey G m (encoded enc B)) k (t + 2 * r)
/-- **They are counted**, for a program that calls the oracles `k` times, reads `r` streams and makes each host decapsulate `d` ciphertexts. -/
def Counted : Prop := Crossed.Always fun _ K₀ K _ _ _ _ _ _ _ party _ _ _ _ _ _ F₀ F hashed D _ => ∀ (W : Type) (G : K₀ → W → K) enc k r d,
  Asking D k r d → Makers party F₀ F hashed D G enc k r d

/-! ## An encoding in the shape of the specification -/
/-- Tasks with their hash, the task of an origin, the number of a party in a task, and the parties that hold no honest key. -/
structure Format (π : Plan) : Type 1 where
  (Task Digest : Type) (hash : Task → Digest) (task : π.Org → Task) (number : Task → π.Id → ℕ) (corrupt : π.Id → Prop) (spare : Task)
variable {π : Plan} (φ : Format π) (κ : Capsule K₀) {σ : Slots}
/-- Numbers name parties, a task with a pair names an origin, and each host belongs to an honest party of its own. -/
def Format.Fits (party : Fin σ.U → π.Id) : Prop := (∀ t, Injective (φ.number t)) ∧
  (∀ o o', φ.task o = φ.task o' → π.ends o = π.ends o' → o = o') ∧ Injective party ∧ ∀ u, ¬ φ.corrupt (party u)
/-- What names a corrupt sender: a task, the sender, and the ciphertext that went the other way. -/
abbrev Sender := φ.Task × {i // φ.corrupt i} × κ.CT
/-- The input of the PRF: the hash of the task, the numbers of sender and receiver, and both ciphertexts. -/
abbrev Input := φ.Digest × ℕ × ℕ × κ.CT × κ.CT
variable {κ}
/-- Party `i` sent `c` to party `j`, which sent `c'`. -/
def input (t : φ.Task) (i j : π.Id) (c c' : κ.CT) : Input φ κ :=
  (φ.hash t, φ.number t i, φ.number t j, if φ.number t i < φ.number t j then (c, c') else (c', c))
/-- The input for a context. The first line serves a call that the network of `Crossed` never makes. -/
def write (party : Fin σ.U → π.Id) : Half κ σ (Context π κ σ (Sender φ κ)) → Input φ κ
  | .inl (_, c) => (φ.hash φ.spare, 0, 0, c)
  | .inr (.inl ((t, i, c'), u, c)) => input φ t i (party u) c c'
  | .inr (.inr (o, false, c, c')) => input φ (φ.task o) (π.ends o).1 (π.ends o).2 c c'
  | .inr (.inr (o, true, c, c')) => input φ (φ.task o) (π.ends o).2 (π.ends o).1 c' c
def taskOf : Half κ σ (Context π κ σ (Sender φ κ)) → φ.Task
  | .inl _ => φ.spare | .inr (.inl (z, _)) => z.1 | .inr (.inr (o, _)) => φ.task o
/-- The program reads streams under pairs in rising order alone. -/
def Rising [LinearOrder π.Id] {Z : Type} (D : Reader π κ σ O RO Z K Y) : Prop :=
  D.Calls (Sum.elim (fun _ => false) fun y => decide (∃ k ∈ π.root y.2, (π.ends (π.origin k.1)).2 < (π.ends (π.origin k.1)).1)) 0
variable [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → π.Id) (G : K₀ → Input φ κ → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO (Sender φ κ) K Y)
/-- The PRF on contexts is `G` on their inputs. -/
def onInput (k : K₀) (x : Half κ σ (Context π κ σ (Sender φ κ))) : K := G k (write φ party x)
/-- The solver against `G` under many keys. -/
def toInputs : Prog (O ⊕ Fin σ.n × Input φ κ) (Two RO fun _ => K) Prop :=
  encoded (write φ party) (toPrfOfSlots (onInput φ party G) (Crossed.network party F hashed D))
/-- The solver against the hash of tasks. It returns the tasks of two contexts that it met under one secret with one input. -/
def toTasks (x₀ : Half κ σ (Context π κ σ (Sender φ κ))) : Prog O RO (φ.Task × φ.Task) := (fun y => (taskOf φ y.1, taskOf φ y.2)) <$>
  toTwins (write φ party) (toPrfOfSlots (onInput φ party G) (Crossed.network party F hashed D)) x₀
def clash (E : Env O RO) (x₀ : Half κ σ (Context π κ σ (Sender φ κ))) : ℝ :=
  collision E (fun t => pure (φ.hash t)) (toTasks φ party G F hashed D x₀)
/-- Each solver against `G` or `F` under one key gains `ε'` at most. -/
def Random (E : Env O RO) (ε' : ℝ) : Prop := ∀ m, prf E (fun k x => pure (G k x)) (toOneKey G m (toInputs φ party G F hashed D)) ≤ ε' ∧
  prf E (fun k x => pure (F k x)) (toOneKey F m (toSession party (onInput φ party G) F hashed D)) ≤ ε' ∧
  prf E (fun k x => pure (F k x)) (toOneKey F m (toStored party (onInput φ party G) hashed D)) ≤ ε'
abbrev Always (p : ∀ (O K₀ K X Y : Type) (RO : O → Type) (π : Plan) (φ : Format π) (κ : Capsule K₀) (σ : Slots) [Inhabited Y] [AddCommGroup K]
    [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → π.Id) (_ : K₀ → Input φ κ → K) (_ : K → X ⊕ π.Lab → Y × K) (_ : π.H → X)
    (_ : Reader π κ σ O RO (Sender φ κ) K Y) (_ : Env O RO) (_ : Half κ σ (Context π κ σ (Sender φ κ))), Prop) : Prop :=
  ∀ O K₀ K X Y RO π φ κ σ [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] [LinearOrder π.Id] party G F hashed D E x₀,
    φ.Fits party → Rising D → p O K₀ K X Y RO π φ κ σ party G F hashed D E x₀
/-- **Two contexts with one input give two tasks with one hash.** -/
def ToHash : Prop := Always fun _ _ _ _ _ _ _ φ _ _ _ _ _ _ _ _ party G F hashed D E x₀ =>
  collision E (fun x => pure (write φ party x)) (toTwins (write φ party) (toPrfOfSlots (onInput φ party G) (Crossed.network party F hashed D)) x₀) ≤
    clash φ party G F hashed D E x₀
/-- **The solver against the hash of tasks is counted.** -/
def Tasks : Prop := Always fun _ _ _ _ _ _ _ φ _ _ _ _ _ _ _ _ party G F hashed D _ x₀ => ∀ k r d, Asking D k r d →
  (toTasks φ party G F hashed D x₀).Calls (fun _ => true) k
/-- **So the keys cost what they cost on whole contexts, and one collision of the hash of tasks**: by slots, at `ε` for each solver against
IND-CCA under one key, or by use, at `ε` for the solver under many keys. -/
def Priced : Prop := Always fun _ _ _ _ _ _ _ φ κ σ _ _ _ _ _ _ party G F hashed D E x₀ => ∀ ε ε', Random φ party G F hashed D E ε' →
  let F₀ := onInput φ party G; let N := Crossed.network party F hashed D
  ((∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → terms party F₀ F hashed D E ≤ σ.n * (ε + 3 * ε') + clash φ party G F hashed D E x₀) ∧
  ∀ t c γ, Uses D t → Laid σ c → Spread κ γ → ccaMany E (toCcaMany F₀ N) ≤ ε → faults κ σ + terms party F₀ F hashed D E ≤
    ε + 4 * t * ε' + clash φ party G F hashed D E x₀ + 5 * σ.n * κ.failure + (σ.n + 4 * t) * c * γ

/-! ## The claims on unaided Moulin -/
section
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R))
/-- The task of an origin is its task in the engine, and the corrupt memberships are those of the game. -/
@[reducible] def format {Dg : Type} (hash : Job Z C R → Dg) (number : Job Z C R → Fin Z.n → ℕ) : Format (plan T) :=
  ⟨Job Z C R, Dg, hash, Prod.fst, number, fun i => Z.card i ∈ C, ⟨.make 0⟩⟩
/-- The numbers of the specification: a party's index in its committee, plus 128 for a new party of a resharing. Memberships outside the task get
numbers above 256. -/
def numbers (t : Job Z C R) (i : Fin Z.n) : ℕ := let x := (Z.setup C R).point i
  match t.kind with
  | .make ρ | .batch _ ρ .. => if Z.home i = ρ then x else 257 + i
  | .hand _ old _ ρ => if Z.home i = old then x else if Z.home i = ρ then 128 + x else 257 + i
/-- **These numbers fit.** -/
def Numbered : Prop := ∀ (Z : Members) C R, Z.Ok C → ∀ t : Job Z C R, Injective (numbers t)
/-- **The game reads streams under rising pairs.** -/
def Rises : Prop := Active.Always fun Q _ _ _ T L n _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ =>
  Rising (π := plan T) (Active.game ((Active.board Q T L n).unanswered 4) A)
/-- **Calls of the two solvers** around an adversary with the counts of `Active.Solvers`. -/
def Solvers : Prop := Active.Always fun Q _ _ _ T L n K₀ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d => ∀ (W : Type) (G : K₀ → W → Octets 32) enc,
  Makers party F₀ Ψ.prf (flat T) (Active.game ((Active.board Q T L n).unanswered 4) A) G enc (k + 39 * s + 5) (1280 * (s + m)) d
/-- **In numbers**, at the caps and premises of `Active.Figure` and of `InUse.Figure`, where the PRF under encapsulated secrets is `G` on these inputs.
Each bound has one more term, for a collision of the hash of tasks, and `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (hash : Job Z C R → Dg) number (party : Fin σ.U → Fin Z.n) G Ψ
  (A : Player Q T L n κ σ (Sender (format T hash number) κ) (Forgery τ)) k s m w p d x₀ ε ε',
  let φ := format T hash number; let F₀ := onInput φ party G; let E := Env.random IdealSigner.Oracle.law
  let V := Active.game ((Active.board Q T L n).unanswered 4) A; let N := Crossed.network party Ψ.prf (flat T) V
  Active.Bounded A k s m w p d → Z.Ok C → Injective party → (∀ u, Z.card (party u) ∉ C) → (∀ t, Injective (number t)) →
  AtCaps Q Z L n k m w p → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → Random φ party G Ψ.prf (flat T) V E ε' →
  let D := reduction Q C (Active.reduce party F₀ A)
  let Holds (keys : ℝ) := let rest := keys + clash φ party G Ψ.prf (flat T) V E x₀ + Active.lattices party F₀ A + Active.collisions party F₀ A + 1 / 2 ^ 68
    Active.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
    Active.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
  let ν := EngineWire.naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  (σ.n ≤ 2 ^ 38 → (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → Holds (2 ^ 38 * (ε + 3 * ε'))) ∧
  ∀ t, Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → Uses V t → ccaMany E (toCcaMany F₀ N) ≤ ε → Holds (ε + 4 * t * ε')
end
/-- **The arithmetic of the prices above.** -/
def Sizes : Prop := let ε : ℝ := 2 ^ 180 / 2 ^ 256
  ((2 : ℝ) ^ 180) ^ 2 / 2 / 2 ^ 512 = 1 / 2 ^ 153 ∧ 2 ^ 38 * (ε + 3 * ε) = 1 / 2 ^ 36 ∧ 4 * 2 ^ 38 * ε = 1 / 2 ^ 36 ∧ 4 * 2 ^ 71 * ε = 1 / 2 ^ 3 ∧
  257 + 65279 = 2 ^ 16
end MoulinUnaided.Written
