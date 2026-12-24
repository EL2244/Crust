import Refine.Freshet.Statement.Prepare.Signer
import Refine.Nilas.Statement.Bodies
import Fips204.Statement.DerivedFixed
/-! # The game from Hello on, with FIPS 204 as its identity scheme -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas.Std Common Fips204
open Refine.Mldsa (used)

/-- The identity keys are ML-DSA-65 as the standard computes it on the functions X: KeyGen on a uniform seed, and the hedged Sign. A call that passes a
bound of its loops gives empty keys or an empty signature. -/
def Setting.stock [Lock] (Y : Setting) (X : Xof) : Setting := { Y with
  SK := Bytes
  keygen := (unif (Fin 32 → Fin 256)).map fun ξ => (keyGenInternal ml65 X used (.ofFn ξ)).getD ([], [])
  sign sk m := (unif (Fin 32 → Fin 256)).map fun r => (signInternal ml65 X used sk m (.ofFn r)).getD [] }
/-- A forger of such a key that calls no table, as a forger of the standard. It passes each request on. -/
def toStandard (B : Bytes → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Bytes) (Bytes × Bytes)) : Fixed.Forger := fun pk => (B pk.1).via fun
  | .inl _ => pure 0
  | .inr m => (fun σ : Option Bytes => some (σ.getD [])) <$> call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Bytes) (.inr m)
/-- The forger B calls no H and makes at most n requests. Its chance against the keys of Z is at most its chance in the standard's game on X, which
Fips204.Fixed.Back bounds by a forgery against ML-DSA-65 on uniform draws and by its terms for the derived values. -/
def AsStandard [Lock] (Z : Setting) (X : Xof) (n : ℕ) (B : Z.scheme.Forger (Bytes × Bytes)) : Prop := let F := toStandard B
  Z.scheme.euf World.rom.env B ≤ Fixed.chance X used false false F ∧ (∀ pk, (F pk).Calls (·.isRight) n) ∧
    Fixed.chance X used false false F ≤ Fixed.ideal X used false false (Fixed.toIdeal false F) + Fixed.advantage X used false false F n +
      n ^ 2 / 2 ^ 256 + Fixed.runsOut X used false false F
/-- **The term of an identity key is a forgery against FIPS 204.** Let the fixed functions be the standard's on a pair of hashes X, as SettingMet gives for each X
and BodiesFit for SHAKE. These keys keep the premises of Carried, and their signatures verify if the key passes the test on listed keys. Each forger that calls no H is a forger of the standard, and so
are those of Carried and of NotarizationCost. X is a fixed pair and apart from the table H, so each term for Carried is an assumption on the written program alone. The
forgers of NotarizationCost each hold a table, and only the mean of their terms can be assumed small (StockMean), for cheap hashes O. At 2^64
requests the terms n²/2^256 of N keys add up to 2^-123.4 at N = 25 and 2^-121 at N = 128 (computed), once for each of the two families of forgers. -/
def StockKeys : Prop := ∀ [Lock] (Y : Setting) (X : Xof), Y.Ok → Refine.Nilas.IsStandard X Y.O.toRange.toOracles → let Z := Y.stock X
  Z.Ok ∧ (∀ k ∈ Z.keygen.support, k.1 ≠ [] → k.1.length = 1952 ∧ ∀ m, ∀ σ ∈ (Z.sign k.2 m).support, σ ≠ [] → σ.length = 3309 ∧
    (Refine.Mldsa.Filled ml65 k.1 → Z.O.verify 65 k.1 m σ = true)) ∧
  (∀ n (B : Z.scheme.Forger (Bytes × Bytes)), (∀ pk, (B pk).Calls (·.isLeft) 0 ∧ (B pk).Calls (·.isRight) n) → AsStandard Z X n B) ∧
  ∀ (q n u : ℕ) i, (∀ E (A : Adversary Z), Counted A q n u → AsStandard Z X n (toForger E A i)) ∧
    ∀ T O (B : Giving Z (Code.Output × Slice U8 × Slice U8)), Counted (fun j => Prod.fst <$> B j) q n u → AsStandard Z X n (toSigner T i O B)
/-- **The mean over tables.** The term of NotarizationCost is at most the mean of the standard's terms for these forgers with n²/2^256 for each key. This holds
with any further term under both means, such as the failed link of Beside. The advantages are signed, but their sum with the other terms is not negative, so
nothing is cut at zero. No claim splits the mean into those of its terms. The forgers run the hashes O with no count, so the mean is an assumption on
ML-DSA only where O is cheap, as the hashes that read the table are (Beside). -/
def StockMean : Prop := ∀ [Lock] (Y : Setting) (X : Xof), Y.Ok → Refine.Nilas.IsStandard X Y.O.toRange.toOracles → let Z := Y.stock X
  ∀ (q n u : ℕ) (O : Z.Table → Rho × Mat → Spec.Oracles) (B : Giving Z (Code.Output × Slice U8 × Slice U8)),
    Counted (fun j => Prod.fst <$> B j) q n u →
    let terms (F : Fixed.Forger) := Fixed.ideal X used false false (Fixed.toIdeal false F) + Fixed.advantage X used false false F n + Fixed.runsOut X used false false F
    let bound T := ∑ i, terms (toStandard (toSigner T i (O T) B)) + Y.s.n * (n ^ 2 / 2 ^ 256)
    (∀ T, 0 ≤ bound T) ∧ ∀ more : Z.Table → ENNReal,
      overTables (fun T => .ofReal (∑ i, Z.scheme.euf World.rom.env (toSigner T i (O T) B)) + more T) ≤ overTables fun T => .ofReal (bound T) + more T

end Refine.Freshet.Whole
