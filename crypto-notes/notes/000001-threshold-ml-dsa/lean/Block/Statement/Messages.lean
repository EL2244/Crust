import Block.Statement.Prep
/-! # A party's messages in key generation, resharing and a batch

Each message is a function of the party's shares and of the replies so far. The messages of an online attempt are those
of `MoulinUnaided.Statement.Online`, on the kit's row. -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset Classical
open MoulinTracked.Signer (Kit Slot)
variable [kit : Kit]

/-- The fields of a message. -/
inductive Field | load | conv | seed | opened | dw | W | v | masked | z
  deriving DecidableEq
instance : Fintype Field := ⟨{.load, .conv, .seed, .opened, .dw, .W, .v, .masked, .z}, fun f => by cases f <;> simp⟩
abbrev Field.T : Field → Type
  | load => Auth | conv => Wide Fp | seed => Fin 4 → F | opened => (Fin 7 → F) × F × (Fin 256 × Fin 2 → F)
  | dw => Slot → Fin 768 → Fp | W => Fin 768 → Fp | v => Fp | masked => F | z => Vec 5 Fp
instance : (f : Field) → AddCommGroup f.T
  | .load | .conv | .seed | .opened | .dw | .W | .v | .masked | .z => inferInstance
instance : (f : Field) → Fintype f.T
  | .load | .conv | .seed | .opened | .dw | .W | .v | .masked | .z => inferInstance
abbrev Val := (f : Field) → f.T
/-- The message with the one field `f`. -/
def Field.of (f : Field) (x : f.T) : Val := Pi.single f x

def openings {ι κ : Type} [Fintype κ] (r : ι → Held κ) (c : ι → Claim κ) : ι → F := fun i => (r i).opening (c i)
def checks {ι κ : Type} [Fintype ι] [Fintype κ] (r : ι → Held κ) (c : ι → Claim κ) : F := ∑ i, (r i).check (c i)
/-- A share in `F` of a value of `F_P`, read in `F_P`. -/
def fst (x : F) : Fp := coords x 0

/-! ## Key generation (`gen`) and resharing -/
namespace KeyingShare
variable (x : KeyingShare) (gen : Bool)
/-- The load `L_i sh_i - M` for `held = L_i sh_i`, in a resharing, and the shares of `(s₁, mb)` less the wide masks. -/
def first (wide : Wide ℤ) (held : Auth) : Val :=
  (if gen then 0 else Field.load.of (held - x.1)) + Field.conv.of (fun k => fst ((x.2.2.1 0).2.1 (.inl k)) - wide.1 k,
    fun l => fst ((x.2.2.1 ⟨l / 3, by omega⟩).2.1 (.inr ⟨l % 3, by omega⟩)) - wide.2 l)
/-- The shares of the late seed. -/
def seed : Val := Field.seed.of (openings x.2.2.2.1 fun _ => bare 0)
/-- The check share for the returned seed and, in a resharing, the returned load. -/
def seedCheck (sd : LateSeed) (D : Auth) : F :=
  checks x.2.2.2.1 (fun ι => bare (group sd ι)) + if gen then 0 else checks x.2.1 (keyRowClaim D)
/-- The shares of the conversion rows and, in key generation, of the test bits and `t~`. -/
def opened (g : Weights) (A : Mat) : Val := Field.opened.of (openings x.2.2.1 (convClaim g 0),
  if gen then (x.2.2.2.2.1.opening (bitsClaim 0), openings x.2.2.2.2.2 (tildeClaim A 0)) else 0)
/-- The check share for these values as returned. -/
def openedCheck (g : Weights) (A : Mat) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : F :=
  checks x.2.2.1 (convClaim g X) + if gen then x.2.2.2.2.1.check (bitsClaim b) + checks x.2.2.2.2.2 (tildeClaim A t) else 0
end KeyingShare
/-- The values `⟨cw_l, f^q(i)⟩ + f^q_β(i)` that a receiver lists. -/
def listing (g : Weights) (x : Wide Fq) (l : Fin 21) : Fq := ∑ k, (cw g l k : Fq) * x.1 k + x.2 l
/-- `dq = (a + s₁(d)) mod± P`. -/
def dqOf (D : Auth) (a : Vec 5 Fp) : Vec 5 ℤ := fun k => (a k + D.1.s1 k).valMinAbs
def keyOf (sd : LateSeed) (t : Vec 6 Fp) : Key := (sd.rho, high (reduceQ t))
/-- The session's name as the hash of the weights reads it. -/
def label (sid : ℕ) : Dig := fun j => .ofNat 256 (sid / 256 ^ j.val)

/-! ## A batch -/
/-- The packed commitment to a lifted share. -/
def packed (A : Mat) (y : Vec 5 Fq × Vec 6 Fq) : Fin 768 → Fp := pack (phase (A.app y.1 + y.2))
/-- The load for `held = L_i sh_i`, and each packed commitment `w` less the share of `mw`. -/
def BatchShare.first (x : BatchShare) (held : Auth) (w : Slot → Fin 768 → Fp) : Val :=
  Field.load.of (held - x.1) + Field.dw.of fun a => w a - (x.2.2 a).2.2
/-- The check share for the returned load. -/
def BatchShare.check (x : BatchShare) (D : Auth) : F := checks x.2.1 (keyRowClaim D)
/-- The digits of the public part of a nonce's sharing, which is lifted with no dither. This part is not the coin. -/
def pubDigits (A : Mat) (x : Vec 5 Fp × Vec 6 Fp) : Digits :=
  phase (A.app (liftVec kit.size.lift₁ x.1 0) + liftVec kit.size.lift₂ x.2 0)
/-- Caps on resharings, on blocks whose coin is drawn and on attempts, and on the number of values that a check of the core may
name. -/
structure Caps where (resharings blocks attempts : ℕ) (names : ℕ := 1)
end Block
