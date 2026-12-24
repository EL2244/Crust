import Seed.Statement.Prob
/-! # A signature scheme on coins, and EUF-CMA with coins that the caller gives

This game is a stronger assumption than stock EUF-CMA, where the signer draws its coins. Take a scheme of ML-DSA's
shape: one seed gives the key and a secret K, and the coins enter only through a hash under K, with the public key and
the message. Then the game follows from the game with fresh coins at the core, a PRF and a generator (Shaped). That
game is not the hedged signer's: the step to it, one more generator term, one more PRF term and a collision of coins, follows steps 1 and 3 of Lemma 13 in proofs/low-bits.md. No
instance by ML-DSA is given here, and the games have no oracle, so Common's are not joined. A signer that gives up
returns a value of Sg that does not verify. -/
noncomputable section
namespace Seed
open Classical Common

/-- A signature scheme whose algorithms are functions of their coins, as ML-DSA's internal algorithms are. M is a type
of messages, which a scheme on bytes reads through a one-to-one encoding. -/
structure Sig (Sd VK SK M Rn Sg : Type) where
  keygen : Sd → VK × SK
  sign : SK → M → Rn → Sg
  verify : VK → M → Sg → Prop

variable {Sd VK SK M Rn Sg : Type} [Fintype Sd] [Nonempty Sd] (sig : Sig Sd VK SK M Rn Sg)
/-- A forger asks for the verification key, or for a signature on a message with coins of its choice. -/
abbrev Sig.Reply (VK Sg : Type) : Option (M × Rn) → Type | none => VK | some _ => Sg
/-- EUF-CMA for B: it names a message on which it asked for no signature, with a signature that verifies. The caller
gives the coins of each signature, so the game covers hedged signing whose coins leak, and with zeros the deterministic
variant of FIPS 204. -/
def Sig.euf (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg))) : ℝ :=
  chance (fun sd x (log : List M) => match x with
      | none => ((sig.keygen sd).1, log)
      | some y => (sig.sign (sig.keygen sd).2 y.1 y.2, y.1 :: log)) [] B
    fun o sd log => ∃ y ∈ o, sig.verify (sig.keygen sd).1 y.1 y.2 ∧ y.1 ∉ log
/-- The chance that two seeds give one verification key, one under each scheme. -/
def Sig.meets (sig' : Sig Sd VK SK M Rn Sg) : ℝ := share fun d : Sd × Sd => (sig.keygen d.1).1 = (sig'.keygen d.2).1

/-! ## Keys with a label -/
/-- The scheme whose verification key carries the label l, which verification does not read. -/
def Sig.labelled {L : Type} (sig : Sig Sd VK SK M Rn Sg) (l : L) : Sig Sd (VK × L) SK M Rn Sg :=
  ⟨fun sd => (((sig.keygen sd).1, l), (sig.keygen sd).2), sig.sign, fun vk => sig.verify vk.1⟩
/-- The forger B, with the label added to the key that it is given. -/
def Sig.unlabel {L : Type} (l : L) (B : Prog (Option (M × Rn)) (Sig.Reply (VK × L) Sg) (Option (M × Sg))) :
    Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg)) := B.via fun
  | none => (fun vk : VK => (vk, l)) <$> call (R := Sig.Reply VK Sg) none
  | some y => call (R := Sig.Reply VK Sg) (some y)
/-- A label changes no forger's chance, and makes equal keys no likelier. -/
def Sig.Labels (L : Type) : Prop := (∀ (l : L) B, (sig.labelled l).euf B = sig.euf (Sig.unlabel l B)) ∧
  ∀ (sig' : Sig Sd VK SK M Rn Sg) (l l' : L), (sig.labelled l).meets (sig'.labelled l') ≤ sig.meets sig'

/-! ## Signatures on digests -/
/-- The scheme that signs H(m), from one on digests. -/
def Sig.hashed {D : Type} (sig : Sig Sd VK SK D Rn Sg) (H : M → D) : Sig Sd VK SK M Rn Sg :=
  ⟨sig.keygen, fun sk m => sig.sign sk (H m), fun vk m => sig.verify vk (H m)⟩
/-- The forger B, with its messages sent through H. -/
def Sig.onDigests {D : Type} (H : M → D) (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg))) :
    Prog (Option (D × Rn)) (Sig.Reply VK Sg) (Option (D × Sg)) := do
  let o ← B.via fun
    | none => call (R := Sig.Reply VK Sg) none
    | some (m, c) => call (R := Sig.Reply VK Sg) (some (H m, c))
  pure (o.map fun y => (H y.1, y.2))
/-- The chance that B's forgery shares its digest with another message that was signed. -/
def Sig.clash {D : Type} (sig : Sig Sd VK SK D Rn Sg) (H : M → D)
    (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg))) : ℝ :=
  chance (fun sd x (log : List M) => match x with
      | none => ((sig.keygen sd).1, log)
      | some y => (sig.sign (sig.keygen sd).2 (H y.1) y.2, y.1 :: log)) [] B
    fun o _ log => ∃ y ∈ o, ∃ m ∈ log, m ≠ y.1 ∧ H m = H y.1
/-- A forgery on a message is one on its digest, or shows a collision. -/
def Sig.Hashes {D : Type} (sig : Sig Sd VK SK D Rn Sg) (H : M → D) : Prop :=
  ∀ B, (sig.hashed H).euf B ≤ sig.euf (Sig.onDigests H B) + sig.clash H B

/-! ## Coins that enter through a keyed hash -/
variable {Cs Kk : Type} (core : Sig Sd VK SK M Cs Sg) (prf : Kk → VK × M × Rn → Cs)
/-- The signer hashes its key, message and coins under a secret of its own, as ML-DSA does under K. -/
def Sig.keyed : Sig (Kk × Sd) VK (Kk × VK × SK) M Rn Sg :=
  ⟨fun d => ((core.keygen d.2).1, d.1, core.keygen d.2), fun k m r => core.sign k.2.2 m (prf k.1 (k.2.1, m, r)),
    core.verify⟩
variable [Fintype VK] [Fintype M] [Fintype Rn] [Fintype Cs] [Nonempty Cs] [Fintype Kk] [Nonempty Kk]
  (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg)))
/-- EUF-CMA in which each new request gets fresh uniform coins, and a repeated one its old signature. -/
def Sig.eufFresh : ℝ := (core.keyed fun T : VK × M × Rn → Cs => T).euf B
/-- The distinguisher plays the signer for B, with coins from its oracle. -/
def Sig.toPrf : Prog (VK × M × Rn) (fun _ => Cs) Bool := do
  let sd ← sample (unif Sd)
  let o ← B.serve (fun x (log : List M) => match x with
    | none => pure ((core.keygen sd).1, log)
    | some y => (fun c => (core.sign (core.keygen sd).2 y.1 c, y.1 :: log)) <$> call ((core.keygen sd).1, y)) []
  pure (decide (∃ y ∈ o.1, core.verify (core.keygen sd).1 y.1 y.2 ∧ y.1 ∉ o.2))
def Sig.KeyedCoins : Prop := ∀ B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg)),
  (core.keyed prf).euf B ≤ core.eufFresh B + |odds prf (fun _ => core.toPrf B) (fun b _ => b = true) -
    odds (fun T : VK × M × Rn → Cs => T) (fun _ => core.toPrf B) fun b _ => b = true|

/-! ## One seed for the key and the secret of the hash -/
variable {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
/-- The scheme whose seed is expanded by g. -/
def Sig.expanded (sig : Sig Sd VK SK M Rn Sg) (g : Ξ → Sd) : Sig Ξ VK SK M Rn Sg :=
  ⟨sig.keygen ∘ g, sig.sign, sig.verify⟩
/-- The distinguisher for g asks for one value, g(ξ) or a uniform one, and plays the signer for B on it. -/
def Sig.toGen (sig : Sig Sd VK SK M Rn Sg) : Prog Unit (fun _ => Sd) Bool := do
  let sd ← call ()
  let o ← B.serve (fun x (log : List M) => match x with
    | none => pure ((sig.keygen sd).1, log)
    | some y => pure (sig.sign (sig.keygen sd).2 y.1 y.2, y.1 :: log)) []
  pure (decide (∃ y ∈ o.1, sig.verify (sig.keygen sd).1 y.1 y.2 ∧ y.1 ∉ o.2))
variable (g : Ξ → Kk × Sd)
/-- The bound for B against a scheme of ML-DSA's shape: fresh coins at the core, the PRF and the generator. -/
def Sig.shapedBound : ℝ := core.eufFresh B +
  |odds prf (fun _ => core.toPrf B) (fun b _ => b = true) -
    odds (fun T : VK × M × Rn → Cs => T) (fun _ => core.toPrf B) fun b _ => b = true| +
  |odds (fun ξ _ => g ξ) (fun _ => Sig.toGen B (core.keyed prf)) (fun b _ => b = true) -
    odds (fun d (_ : Unit) => d) (fun _ => Sig.toGen B (core.keyed prf)) fun b _ => b = true|
def Sig.Shaped : Prop := ∀ B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg)),
  ((core.keyed prf).expanded g).euf B ≤ core.shapedBound prf B g
end Seed
