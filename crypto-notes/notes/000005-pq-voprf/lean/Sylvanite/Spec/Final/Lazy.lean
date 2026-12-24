import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Instance
/-!
Sylvanite with parties that never hash a string of a kind that the Lean model sets aside
(0x3d, 0x3e, 0x7f, 0xbf), hash only short strings, and read one block for a nonce that fails the
grinding test. And the wrapper that answers such queries of an adversary itself.
-/
namespace Sylvanite.Final
open Bridge Hash Nizk

/-- The kinds that only the model uses. -/
def Spare (b : Bytes) : Prop := kindOf b ∈ [0x3d, 0x3e, 0x7f, 0xbf]
instance : DecidablePred Spare := fun _ => inferInstanceAs (Decidable (_ ∈ _))

/-- A short string of a kind in use. -/
def Used (b : Bytes) : Prop := ¬ Spare b ∧ b.length < 2 ^ 22
instance : DecidablePred Used := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Any other string reads as zero. -/
def askUsed (b : Bytes) : Comp Bytes (RB Bytes Block) Block :=
  if Used b then Comp.ask b else pure 0

/-- Blocks `0, …, n - 1` of the strings `s`; zero from there on. -/
def askBlocks (s : ℕ → Bytes) : ℕ → Comp Bytes (RB Bytes Block) (ℕ → Block)
  | 0 => pure 0
  | n + 1 => do
    let f ← askBlocks s n
    Function.update f n <$> askUsed (s n)

/-- The stream of a nonce: its first block, and `nonceBlocks` blocks if the low `g` bits are zero. -/
def askNonce (B dom g : ℕ) (h : Digest) (nonce : ℕ) : Comp Bytes (RB Bytes Block) (Raw B) := do
  let s := fun j : ℕ => streamIn (tag (dom + 6) 0) h (BitVec.ofNat 64 nonce) (BitVec.ofNat 64 j)
  let b ← askUsed (s 0)
  let f ← if Sampler.low g (b 0) = 0 then askBlocks s num(nonceBlocks) else pure 0
  pure fun _ j => Function.update f 0 b j

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  (β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q (C.seeding (proofs C.hashes c k)).R)

/-- `dom` of Spec/Nizk/Wire for the proof system `sys`. -/
def domOf (C : Consts P) (sys : ℕ) : ℕ := 0x5301 * 2 ^ 16 + C.id * 2 ^ 8 + sys

/-- Answers a typed query from the strings that matter. -/
noncomputable def lazyRead : ∀ q : TQ C (proofs C.hashes c k),
    Comp Bytes (RB Bytes Block) (TR C (proofs C.hashes c k) q)
  | .inl b => Comp.ask (R := RB Bytes Block) b
  | .inr (.inl (.inr (.inl (.inr (.query h n))))) => askNonce c.B (domOf C 0x40) c.g h n
  | .inr (.inl (.inr (.inr (.inr (.query h n))))) => askNonce k.B (domOf C 0x80) k.g h n
  | .inr q => (β.read q).subst askUsed

/-- The scheme that reads in this way. -/
noncomputable def lazy {Leak : Type} (W : (C.suite (proofs C.hashes c k)).Codec)
    (Y : Parties C (proofs C.hashes c k) Leak) (Good : P.PkWit → Prop) :
    Scheme Bytes (RB Bytes Block) Leak := (typed W Y Good).lower (lazyRead β)

/-- The strings that no party hashes and that only the model can decode: the spare kinds, and long
strings of the key-id kind, which encode ill-formed proofs. -/
def Aside (b : Bytes) : Prop := Spare b ∨ kindOf b = 0 ∧ 2 ^ 22 ≤ b.length
instance : DecidablePred Aside := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The adversary `A`, keeping its own table for the strings that are `Aside`. -/
noncomputable def ownSpare {G : Type} {RG : G → Type} {α : Type}
    (A : (rom Bytes (RB Bytes Block)).Adv G RG α) : (rom Bytes (RB Bytes Block)).Adv G RG α :=
  Prod.fst <$> A.sim (σ := Log Bytes (RB Bytes Block)) (fun
    | .inl (.inr b), L => if Aside b then Comp.coin (ro (unif _) b L) else
      (·, L) <$> Model.alone (Model.hon (Comp.ask b))
    | q, L => (·, L) <$> Comp.ask q) []

end Sylvanite.Final
