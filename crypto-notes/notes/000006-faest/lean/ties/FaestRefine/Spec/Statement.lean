import FaestRust.Funs
import Faest.Spec.Tables.All
import Potluck.Spec.Scheme
import Rep3.Spec.Keccak
/-!
# The crate faest, as translated, computes the schemes FAEST v3 and FAEST′ of the model

`f x = ok y` says that the call returns `y`, without a panic or an overflow.
-/
namespace FaestRefine
open Aeneas Aeneas.Std Result Faest TfCore faest

/-- With SHAKE128 as its oracle, the program draws no coins and outputs `a`. -/
def Gives {m : Nat} {α : Type} (p : Prog (RO m) α) (a : α) : Prop :=
  p.lift (S' := Sig.empty) (fun q => .pure (Rep3.shakeHash m q)) = .pure a

/-- The four parameter sets of the crate. -/
inductive Set : ParamSet → params.Params → Prop where
  | f128s : Set .f128s params.FAEST_128S
  | f128f : Set .f128f params.FAEST_128F
  | em128s : Set .em128s params.EM_128S
  | em128f : Set .em128f params.EM_128F

def verifier (C : Ctx) : params.Variant → PK C.P → Bits → Bits → Prog C.O Bool
  | .V3 => C.verifyBits
  | .Prime => C.verifyBits'

/-- The key with the encoding `x ‖ y`. -/
def parseKey (P : Params) (key : Bits) : PK P := ⟨ofBits _ key, ofBits _ (key.drop P.nx)⟩

def Verifies : Prop := ∀ s skWithX (sch : params.Scheme) key (msg sig : Slice U8), Set s sch.params → ∃ k b,
  keys.PublicKey.from_bytes sch key = ok k ∧ verify.PublicKey.verify k msg sig = ok b ∧
  Gives (verifier (Faest.faest s s.regenTables skWithX) sch.variant (parseKey _ (bits key.val))
    (bits msg.val) (bits sig.val)) b

def signer (C : Ctx) : params.Variant → C.Key → PK C.P → Bits → C.Key → Prog C.O (Option (Signature C.P))
  | .V3 => C.sign
  | .Prime => C.sign'

/-- The model of a set. The crate hashes the secret key without `x`. -/
abbrev model (s : ParamSet) : Ctx := Faest.faest s s.regenTables false
def block (n : Nat) {N : Usize} (a : Std.Array U8 N) : BitVec n := ofBits n (bits a.val)
def pkOf (P : Params) (k : keys.PublicKey) : PK P := ⟨block _ k.x, block _ k.y⟩

/-- `new` refuses the keys whose two low bits are set, and gives a valid pair for all others. -/
def Generates : Prop := ∀ s (sch : params.Scheme) k x, Set s sch.params → ∃ o, keys.SecretKey.new sch k x = ok o ∧
  match o with
  | none => (block 128 k).getLsbD 0 ∧ (block 128 k).getLsbD 1
  | some sk => sk.k = k ∧ sk.public.scheme = sch ∧ sk.public.x = x ∧ (model s).validKey (pkOf _ sk.public) (block _ k) ∧
    sk.secret = ok k ∧ sk.public_key = ok sk.public ∧ ∃ b, sk.public.to_bytes = ok b ∧ b.val = x.val ++ sk.public.y.val

/-- The call returns the encoding of `σ`, and panics if there is none. -/
def Returns {P : Params} (call : Result (alloc.vec.Vec U8)) : Option (Signature P) → Prop
  | some σ => ∃ b, call = ok b ∧ bits b.val = σ.toBits
  | none => call = fail .panic

def Signs : Prop := ∀ s (sk : keys.SecretKey) (msg : Slice U8) rho, Set s sk.public.scheme.params →
  (model s).validKey (pkOf _ sk.public) (block _ sk.k) → ∃ σ,
  Gives (signer (model s) sk.public.scheme.variant (block _ sk.k) (pkOf _ sk.public) (bits msg.val) (block _ rho)) σ ∧
  Returns (scheme.SecretKey.sign_with sk msg rho) σ

/-- The crate's verifier accepts the crate's signatures. -/
def SignaturesVerify : Prop := ∀ s (sch : params.Scheme) k x sk msg rho b, Set s sch.params →
  keys.SecretKey.new sch k x = ok (some sk) → scheme.SecretKey.sign_with sk msg rho = ok b →
  verify.PublicKey.verify sk.public msg b.deref = ok true

/-- The reference for the threshold signers of FAEST′: presigning on given coins, then the last step. -/
def SignsWithCoins : Prop := ∀ s (sk : keys.SecretKey) mu (c : scheme.Coins), Set s sk.public.scheme.params →
  sk.public.scheme.variant = .Prime → (model s).validKey (pkOf _ sk.public) (block _ sk.k) → ∃ σ,
  Gives (((model s).preSign (block _ sk.k) (pkOf _ sk.public) (c.root.val.setWidth _) (block _ c.iv_pre)).bind
    ((model s).finish · (block _ mu))) σ ∧ Returns (scheme.SecretKey.sign_with_coins sk mu c) σ

end FaestRefine
