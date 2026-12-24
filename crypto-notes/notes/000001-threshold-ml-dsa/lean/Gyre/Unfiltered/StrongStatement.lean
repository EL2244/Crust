import Gyre.Unfiltered.Signature
/-! # Strong unforgeability: a valid triple that no accepted attempt gives on its message

This module uses the same game as the unforgeability specification. It also records, beside the state, the triple that
each accepted signing attempt gives. The adversary wins with any triple that the verifier accepts and that is not on
this list. A win counts even on a message on which attempts were run. The hash `H` is a random oracle that the
reductions program. -/
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

/-- Reads ahead the openings of steps 6, 7 and 8 that the signature reads: E, psi and the mask m (`lam`). It skips the
opening between psi and the mask. The mask list is empty for a rejected attempt. -/
def ahead (H : Bytes → Coin.P Out) (c : Attempt) : Coin.P (List Fq × List Fq × List Fq) := do
  let (e, c) ← next H c; let (psi, c) ← next H c; let (_, c) ← next H c; let (lam, _) ← next H c
  pure (e, psi, lam)
/-- Gives the triple that the attempt `c` produces on the message `m`. The list holds that triple if the attempt is
accepted, which means the mask m (`lam`) is nonempty, and is empty otherwise. The game reads ahead to build this list,
and the adversary never sees it. The two calls of `H` give the two answers that `signature` reads: `o'` for an input
of length 48 and `o` for any other input. -/
def gives (H : Bytes → Coin.P Out) (A : Mat) (t d : Vec 6 Fq) (m mu : Bytes) (c : Attempt) : Coin.P (List Forgery) := do
  let (e, psi, lam) ← ahead H c
  let w1 : Vec 6 (ZMod 16) := fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d k).val
  if lam = [] then pure [] else do
    let o ← H (mu ++ w1Encode w1); let o' ← H (take 48 o)
    pure [signature (fun x => if x.length = 48 then o' else o) A t d m mu e psi lam]
/-- Answers calls as `respond` does, and keeps beside the state the list of triples that accepted attempts give. On a
message call for a prepared attempt it hashes the message, runs the finisher, adds the triple that the attempt gives
to the list, and moves the attempt to its next opening. A message call for any other attempt gets an empty reply and
changes nothing. -/
def respondListing (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (fin : Finisher) :
    (x : Call) → St × List Forgery → Coin.P (x.Reply × St × List Forgery)
  | .message i m, (s, made) => match s.attempts i with
    | .ret (some r) => do
      let mu := take 64 (← s.hash (tr ++ m))
      let (c, s') ← fin s r mu
      let made := (← gives s'.hash A t r.d m mu c) ++ made
      let (v, s') ← St.step { s' with attempts := Function.update s'.attempts i c, msgs := m :: s'.msgs } i
      pure (v, s', made)
    | _ => pure ([], s, made)
  | x, (s, made) => (fun (v, s') => (v, s', made)) <$> respond tr fin x s
/-- Plays as `game` does, for a finisher that reads the key (`s1` and `t`), and keeps the list of triples beside the
state. It draws `rho` and runs key generation on `A`. If key generation fails, it returns `void`. Otherwise it serves
the adversary and passes the forgery and the final state with its list to `last`. -/
def gameListing {α : Type} (𝒜 : Attacker) (A : Mat) (fin : Vec 5 Fq → Vec 6 Fq → Finisher) (void : α)
    (last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P α) : Coin.P α := do
  let rho ← Coin.unif (Fin 32 → Fin 256)
  let (masked, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  let .ret (some (s1, t)) := c | pure void
  let tr := take 64 (← Coin.call (pkEncode rho t))
  let (f, s) ← (𝒜 rho A t [masked, cubes]).serve (respondListing A t tr (fin s1 t))
    (⟨fun _ => prepare A, [], fun _ => none⟩, [])
  last rho t f s
/-- Tells whether the adversary wins strongly. The adversary wins if `verify` accepts the triple `f` and `f` is not on the
list of triples that accepted attempts gave. -/
def winsStrongly (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St × List Forgery) : Coin.P Bool := do
  pure ((← verify s.1.hash rho A t f) && decide (f ∉ s.2))
/-- Defines the strong unforgeability game. It uses a uniform matrix `A`, the honest finisher `finish` and the winning
test `winsStrongly`. -/
def strong (𝒜 : Attacker) : Coin.P Bool := do
  let A ← Coin.unif Mat; gameListing 𝒜 A (fun s1 t s r mu => pure (finish A t s1 r mu, s)) false (winsStrongly A)

/-- Defines success against MSIS for [I | A]: a nonzero `z` such that both `z` and `A z` have infinity norm at most
1,048,184. -/
def short (A : Mat) (z : Vec 5 Fq) : Prop := z ≠ 0 ∧ infNorm z ≤ 1048184 ∧ infNorm (A.app z) ≤ 1048184
/-- Gives the probability that the solver `B`, given a uniform matrix `A`, outputs a vector that is `short` for `A`. -/
def msis (B : Mat → Coin.P (Vec 5 Fq)) : ℝ := Coin.Pr do let A ← Coin.unif Mat; pure (decide (short A (← B A)))
/-- Works as `draw` does, with one difference. If an attempt was rejected and its view was swapped, the hash state stays
as it was before the attempt. -/
def drawFree (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) : Finisher :=
  fun s r mu => do
  let (c, s') ← draw A s1 s2 t b swap s r mu
  pure (c, if (← ahead s.hash c).2.2 = [] ∧ swap s.msgs.length then s else s')
/-- Defines the MLWE distinguisher for hybrid step `τ` of the mask argument. It plays the strong game with `drawFree` and
places the sample `b + 1` at attempt `τ`. It swaps the views of the attempts before `τ`, and also the view of attempt
`τ` when `second` holds. It accepts when the adversary wins strongly. -/
def toMasks' (𝒜 : Attacker) (τ : ℕ) (second : Bool) (A : Mat) (b : Vec 6 Fq) : Coin.P Bool :=
  gameListing 𝒜 A (fun s1 t => drawFree A s1 (t - A.app s1) 0 (fun j => if j = τ then some (b + 1) else none)
    fun j => j < τ ∨ j = τ ∧ second) false (winsStrongly A)
/-- Defines the MSIS solver. It makes its own key and plays the strong game with every view swapped. It then subtracts the
`z` of each listed triple from the adversary's `z`. It returns the first difference that is `short`, or 0 if there is
none. -/
def toMsis (𝒜 : Attacker) (A : Mat) : Coin.P (Vec 5 Fq) :=
  gameListing 𝒜 A (fun s1 t => drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => True) 0
    fun _ _ f s => pure (((s.2.map fun g => f.z - g.z).find? fun z => decide (short A z)).getD 0)
/-- Gives the key for reductions that do not know the secret. It keeps the public `t` and uses `drawFree` with zero
secrets, no planted samples and every view swapped. It ignores its two key arguments. -/
def keyless' (A : Mat) (t : Vec 6 Fq) (_ : Vec 5 Fq) (_ : Vec 6 Fq) :=
  (t, drawFree A 0 0 t (fun _ => none) fun _ => True)
/-- Defines the MLWE distinguisher for the key. It plays the game without the secret. It accepts if `verify` accepts the
forgery at an input of `H` that the reduction has not set. -/
def toKey' (𝒜 : Attacker) (A : Mat) (t : Vec 6 Fq) : Coin.P Bool := game 𝒜 A (keyless' A t) false fun rho t f s => do
  let (mu, w1) ← recompute s.hash rho A t f
  pure ((← verify s.hash rho A t f) && (s.set (mu ++ w1Encode w1)).isNone)
/-- Defines the self-target MSIS solver. It plays the game without the secret. It outputs the values `mu` and `w1` that it
recomputes from the forgery, together with the forgery's `z`. -/
def toSis' (𝒜 : Attacker) (A : Mat) (t : Vec 6 Fq) : Coin.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) :=
  game 𝒜 A (keyless' A t) ([], 0, 0) fun rho t f s => (fun (mu, w1) => (mu, w1, f.z)) <$> recompute s.hash rho A t f

/-- States the claim for any adversary that makes at most `qH` hash calls and `N` message calls. Its probability of
winning `strong` is at most the sum of the following terms:
- the self-target MSIS term;
- the MSIS term;
- the MLWE term for the key;
- the MLWE mask terms, one for each attempt `τ < N` and each value of `second`;
- terms for hitting the input of a swapped view;
- a collision term for `H`.

The claim also states that `toSis'` makes at most `qH + 2 * N + 4` oracle calls. -/
def StronglyUnforgeable : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ),
  (∀ rho A t v, (𝒜 rho A t v).Calls (· matches .hash _) qH ∧ (𝒜 rho A t v).Calls (· matches .message ..) N) →
  Coin.Pr (strong 𝒜) ≤ stmsis (toSis' 𝒜) + msis (toMsis 𝒜) + mlwe (box 5 (-4) 8) (box 6 (-4) 8) (toKey' 𝒜)
         + ∑ τ ∈ range N, ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks' 𝒜 τ second)
         + N * (qH + 3 * N + 4) / 2 ^ 1023 + N * (qH + 3 * N + 4) / 2 ^ 6144 + (qH + 3 * N + 4) ^ 2 / 2 ^ 512
  ∧ ∀ A t, (toSis' 𝒜 A t).Calls (fun _ => true) (qH + 2 * N + 4)
end Gyre.Unfiltered
