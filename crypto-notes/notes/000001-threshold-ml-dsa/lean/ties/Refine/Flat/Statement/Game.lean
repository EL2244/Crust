import Refine.Flat.Statement.Framing
import Aggregate.Statement

/-! # The game of unforgeability on the code

An adversary calls the honest signers, whom it may corrupt, and the hash. It ends with the inputs of a check, and the code
runs on them. The adversary wins if the code does not return, or if it accepts a pair of a key that was not corrupted and
a message that was never signed under it.

Limits that all bounds on these games share. Signers run the hedged Sign_internal on any string, so EUF-CMA is that of the
internal interface, and no game calls formatted. Key generation and signing stop at loop bounds b, past which the key is empty or no signature comes, and each
bound holds for every b, with the same b in the forger's term. The adversary gets no honest object, so its n calls include those of
provers and of registrations. SHA-512 extends lengths, so it stands for a random oracle only on frames of which none
begins another, which the witnesses prefixFree show. The reductions draw a whole function on byte strings and find frames
by choice, and no lemma gives draws on demand or a parser. No clause counts a forger's signing calls. Each term but the
error is paid for each of the U honest keys, and one form by the digest pays the error so too. The price of a list
decoding counts products, and leaves out fewer than 4,096 tests of the relation. Ring-LWE has degree 4,096, modulus
2^41 - 1,318,911, a CBD_8 secret and CBD_128 errors, and is no problem of ML-DSA-65. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ) (Play : Type)
/-- An adversary that calls SHA-512, and one that holds the model's table and calls the model's hash. -/
abbrev OnBytes := (Fin U → Γ.PK) → Prog (F.Call U ⊕ Slice U8) (Two Call.Answer fun _ => Block) Play
@[inherit_doc OnBytes]
abbrev OnCells := (Fin U → Γ.PK) → D.Table → Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) Play
variable {F U Play}

/-- Calls of the hash are answered by H, and all other calls are passed on. -/
def hashedBy {Q C V : Type} {A : Q → Type} (H : C → V) : (c : Q ⊕ C) → Prog Q A (Two A (fun _ => V) c)
  | .inl x => call x
  | .inr c => pure (H c)
/-- The adversary among honest signers, and then the code, which gives the pairs that it accepts. -/
def contest (code : Play → Result (Option (List (Γ.PK × Bytes)))) (A : (Fin U → Γ.PK) → Prog (F.Call U) Call.Answer Play) :
    Closed Prop := do
  let keys ← each U fun _ => Γ.keygen
  let (y, v) ← (A (pub keys)).serve (host (fun u => (keys u).2)
    (fun u m => inside (Γ.sign (keys u).2 m)) fun _ => sample (unif F.Salt)) ⟨[], [], []⟩
  pure (∀ r, code y = .ok r → ∃ pairs ∈ r, ∃ u, ∃ e ∈ pairs, e.1 = pub keys u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed)

variable (code : Sha → Play → Result (Option (List (Γ.PK × Bytes))))
/-- The game with a uniform function H on byte strings. Both sides take sha H for SHA-512. -/
def onBytes [Fintype (Slice U8)] [Fintype Block] (sha : Sha → Sha) (A : OnBytes F U Play) : ℝ := chance do
  let H ← sample (unif Sha)
  contest (code (sha H)) fun pk => (A pk).via (hashedBy (sha H))
/-- The game with the model's hash and table, from which sha makes the function in place of SHA-512. -/
def onCells [Fintype F.proof.In] (sha : (F.proof.In → F.proof.Out) → D.Table → Sha) (A : OnCells F U Play) : ℝ := chance do
  let G ← sample (unif (F.proof.In → F.proof.Out))
  let T ← sample (unif D.Table)
  contest (code (sha G T)) fun pk => (A pk T).via (hashedBy G)

/-- The function H, but for the streams, which are T. -/
def withStreams (T : (Fin 8 → Fin 256) → Fin 5474 → Word) (H : Sha) : Sha :=
  (Framing.withStreams ⟨fun (c : Empty) => c.elim, fun c => c.elim⟩).patch (Sum.elim (·.elim) fun α => padded (T α)) H

/-! ## Extraction on the code -/

/-- The chance that the code does not return, or accepts while found fails on the log. SHA-512 is a uniform function but for
the streams, which are T. The model's hash G has the words that SHA-512 gives on the frames Φ, and fresh words past them.
The log holds all words of G at each input of which A asked for one frame, and at each input that the model's check calls.
The further calls of SHA-512 that would fill it are not priced. -/
def missed {C Y β : Type} {w : ℕ} [Fintype C] [Fintype (Slice U8)] [Fintype Block] (Φ : Framing C)
    (T : (Fin 8 → Fin 256) → Fin 5474 → Word) (code : Sha → Y → Result (Option β))
    (check : Y → Prog C (fun _ => Fin w → Word) Prop) (found : Y → (C → Option (Fin w → Word)) → Prop)
    (A : Prog (Slice U8) (fun _ => Block) Y) : ℝ := chance do
  let h := withStreams T (← sample (unif Sha))
  let spare ← sample (unif (C → Fin w → Word))
  let G (c : C) (i : Fin w) := if i.val < Φ.width c then Φ.read h c i else spare c i
  let note (c : C) (log : C → Option (Fin w → Word)) := Function.update log c (some (G c))
  let (y, log) ← A.serve (fun x log => pure (h x, (Φ.source x).elim log fun z => note z.1 log)) fun _ => none
  let (_, log) ← (check y).serve (fun c log => pure (G c, note c log)) log
  pure (∀ r, code h y = .ok r → r.isSome ∧ ¬ found y log)

/-! ## The model's adversaries -/

variable (read : Play → F.Sub × F.proof.Pf)
/-- An adversary on cells, whose end is read as a submission and a proof. -/
def OnCells.model (A : OnCells F U Play) : F.Adversary U := fun pk T _ => read <$> A pk T
/-- An adversary on bytes, inside a program with calls Q. Frames are answered by ask, and other inputs by a function that
the program draws. -/
def relayed [Fintype (Slice U8)] [Fintype Block] {In Q : Type} {R : Q → Type} (Φ : Framing In)
    (party : (c : F.Call U) → Prog Q R c.Answer) (ask : In → Prog Q R (ℕ → Word)) (A : OnBytes F U Play)
    (pk : Fin U → Γ.PK) : Prog Q R (F.Sub × F.proof.Pf) := do
  let r ← sample (unif Sha)
  read <$> (A pk).via fun
    | .inl c => party c
    | .inr x => (Φ.source x).elim (pure (r x)) fun z => (Φ.block z · (r x)) <$> ask z.1

/-- The same adversary among the signers of another form. The form F has no registration. -/
def OnBytes.moved (A : OnBytes F U Play) (none : F.List' → Empty) {Place' : Type} [Fintype Place'] {D' : DigestScheme Place'}
    (F' : Form Γ D') : OnBytes F' U Play := fun pk => (A pk).via fun
  | .inl (.sign u m) => call (Sum.inl (Call.sign u m))
  | .inl (.corrupt u) => call (Sum.inl (Call.corrupt u))
  | .inl (.register l) => (none l).elim
  | .inr x => call (Sum.inr x)
/-- The forger that draws t, and then runs B t. -/
def drawing {T α : Type} [Fintype T] [Nonempty T] (B : T → Γ.Forger α) : Γ.Forger α := fun pk => do B (← sample (unif T)) pk

/-- **Some prover.** Under the streams T, some program with at most n calls of SHA-512 ends with a value on which win holds,
but with a chance of ε. The claim names no prover. It is chosen after the statement and T, may restart within its calls,
need not read a signature, and has no bound on its other work. So ε bounds no run of a specified prover. -/
def SomeProver {Y : Type} [Fintype (Slice U8)] [Fintype Block] (T : (Fin 8 → Fin 256) → Fin 5474 → Word) (n : ℕ) (ε : ℝ)
    (win : Sha → Y → Prop) : Prop :=
  ∃ P : Prog (Slice U8) (fun _ => Block) Y, P.Calls (fun _ => true) n ∧ 1 - ε ≤ chance do
    let h := withStreams T (← sample (unif Sha))
    let y ← P.via fun x => pure (h x)
    pure (win h y)

end Refine.Flat
