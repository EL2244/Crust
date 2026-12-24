import Fips204.Statement.Model
import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Samplers
/-!
# The crate mldsa computes FIPS 204

The namespace mldsa holds the translation of the whole crate, down to Keccak-p. The standard means Fips204.Statement at the
real SHAKE128 and SHAKE256, with the bounds on loops that the code takes (used). In f x ⦃ r => P r ⦄ the call f x returns
some r for which P r holds, so it ends with no panic, overflow or index out of range. The calls on bytes, and assemble under
an expanded key, do so on every input. The calls on polynomials do so under the printed premises. Statement/Parts.lean lists the other public
functions.

**What false means.** It joins the standard's refusal, its error value and a passed bound. So true carries over to the
standard with larger bounds (Fips204.Monotone), and false does so unless a bound was passed. Fips204.Main.rare bounds the
chance of that for the samplers. No claim here bounds the chance that 1,000 attempts fail.

**Limits.** The hashed forms start from the digest, and the forms on mu from mu. Signing is Algorithm 7 on any secret key of
the right length, and its output need verify only under a key of keygen (Witness.accepts). The hashes are the real ones, so
a bound in the random oracle model reaches these calls by the usual heuristic, apart from those of HashFree.

**Trusted.** The compiler, Charon, Aeneas with its library, the edits of code/tools/translate.py, and the models in Rust/Std,
where the marks of ct (in ordinary builds) and black_box change nothing. A drop is read as no step, so clearing lies outside, and so do time and
the size of the stack.
-/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP mldsa Fips204 Rust

/-- The three verifiers accept exactly where Algorithms 3, 5 and 8 accept. -/
def Verifies : Prop := ∀ set (pk ctx M sig : Slice U8) (oid : Array U8 11#usize),
  verify.verify set pk ctx M sig ⦃ r => (r = true ↔
    Fips204.verify (par set) real used (bytes pk.val) (bytes M.val) (bytes sig.val) (bytes ctx.val) = some (some true)) ⦄ ∧
  verify.verify_hashed set pk ctx oid M sig ⦃ r => (r = true ↔ hashVerify (par set) real used (bytes pk.val) (bytes sig.val)
    (bytes ctx.val) (bytes oid.val) (bytes M.val) = some (some true)) ⦄ ∧
  verify.verify_internal set pk M sig ⦃ r => (r = true ↔
    verifyInternal (par set) real used (bytes pk.val) (bytes M.val) (bytes sig.val) = some true) ⦄

/-- A call that writes into a buffer. It says true exactly if the lengths fit and the standard gives a value s, and the buffer
then holds s. Else the buffer is as before. -/
def Wrote {α β : Type} (read : α → β) (before : α) (lengths : Prop) (s : Option β) (done : Bool) (after : α) : Prop :=
  (done = true ↔ lengths ∧ s.isSome) ∧ (done = false → after = before) ∧ (done = true → s = some (read after))
abbrev WroteBytes := Wrote fun x : Slice U8 => bytes x.val

/-- keygen is Algorithm 6. -/
def Generates : Prop := ∀ set (seed : Array U8 32#usize) (pk sk : Slice U8),
  sign.keygen set seed pk sk ⦃ done keys => Wrote (fun k : Slice U8 × Slice U8 => (bytes k.1.val, bytes k.2.val)) (pk, sk)
    (pk.val.length = (par set).pkLen ∧ sk.val.length = (par set).skLen) (keyGen (par set) real used (bytes seed.val)) done keys ⦄

/-- sign is Algorithm 2. -/
def Signs : Prop := ∀ set (sk ctx M : Slice U8) (rnd : Array U8 32#usize) (sig : Slice U8),
  sign.sign set sk ctx M rnd sig ⦃ done r => WroteBytes sig (sk.val.length = (par set).skLen ∧ sig.val.length = (par set).sigLen)
    (Fips204.sign (par set) real used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join done r ⦄

/-- Both calls expand give the expansion of the key, unless it has another length or ExpandA passes its bound. -/
def Expands : Prop := ∀ set (k : Slice U8),
  let whole := (expandA (par set) real used (part (bytes k.val) 0 32)).isSome
  verify.PublicKey.expand set k ⦃ r => (r.isSome ↔ k.val.length = (par set).pkLen ∧ whole) ∧
    ∀ key ∈ r, key.set = set ∧ IsPublic key (bytes k.val) ⦄ ∧
  sign.SigningKey.expand set k ⦃ r => (r.isSome ↔ k.val.length = (par set).skLen ∧ whole) ∧
    ∀ key ∈ r, key.set = set ∧ IsSigning key (bytes k.val) ⦄

/-- Under an expanded secret key, sign, sign_hashed and sign_mu are Algorithms 2, 4 and 7. -/
def SignsExpanded : Prop := ∀ key sk, IsSigning key sk → ∀ (ctx M : Slice U8) (oid : Array U8 11#usize)
    (mu : Array U8 64#usize) (rnd : Array U8 32#usize) (sig : Slice U8),
  let P := par key.set
  let W := WroteBytes sig (sig.val.length = P.sigLen)
  sign.SigningKey.sign key ctx M rnd sig ⦃ done r =>
    W (Fips204.sign P real used sk (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join done r ⦄ ∧
  sign.SigningKey.sign_hashed key ctx oid M rnd sig ⦃ done r =>
    W (hashSign P real used sk (bytes ctx.val) (bytes oid.val) (bytes M.val) (bytes rnd.val)).join done r ⦄ ∧
  sign.SigningKey.sign_mu key mu rnd sig ⦃ done r => W (signMu P real used sk (bytes mu.val) (bytes rnd.val)) done r ⦄

/-- Under an expanded public key, verify and verify_mu are Algorithms 3 and 8, and assemble is the step of
Fips204.Statement.Interface from a public response to a signature. assemble takes any z and w1. It refuses a z with fewer
than l rows or a word that is not below q, and a w1 with fewer than k rows. -/
def VerifiesExpanded : Prop := ∀ key pk, IsPublic key pk →
  let P := par key.set
  (∀ ctx M sig : Slice U8, verify.PublicKey.verify key ctx M sig ⦃ r =>
    (r = true ↔ Fips204.verify P real used pk (bytes M.val) (bytes sig.val) (bytes ctx.val) = some (some true)) ⦄) ∧
  (∀ (mu : Array U8 64#usize) (sig : Slice U8), verify.PublicKey.verify_mu key mu sig ⦃ r =>
    (r = true ↔ verifyMu P real used pk (bytes mu.val) (bytes sig.val) = some true) ⦄) ∧
  ∀ (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8), verify.PublicKey.assemble key ct z w1 sig ⦃ done r =>
    WroteBytes sig (P.lambda / 4 ≤ ct.val.length ∧ sig.val.length = P.sigLen ∧ AllRed z.val P.l ∧ P.k ≤ w1.val.length)
      (assemble P real used pk ((bytes ct.val).take (P.lambda / 4)) (vq z.val _) (vi w1.val _)) done r ⦄

/-- estimate gives A z - c t1 2^d, and recompute gives the cells that UseHint finds on it. Here c is the polynomial that
SampleInBall's loop holds after 256 bytes, which is the standard's challenge where that exists. -/
def Recomputes : Prop := ∀ key pk, IsPublic key pk →
  let P := par key.set
  ∀ A ∈ expandA P real used (pkDecode P pk).1, ∀ (ct : Slice U8) (z w : Slice Poly) (h : Slice Hint),
    P.lambda / 4 ≤ ct.val.length → AllRed z.val P.l → P.k ≤ w.val.length → P.k ≤ h.val.length →
    let c := centre1 (toRq (ballLoop real used P.tau ((bytes ct.val).take (P.lambda / 4))).1)
    let v := approximation P A (Fips204.centre (vq z.val _)) c (pkDecode P pk).2
    verify.PublicKey.estimate key ct z w ⦃ r => AllRed r.val P.k ∧ SameFrom P.k r.val w.val ∧ vq r.val _ = v ⦄ ∧
    verify.PublicKey.recompute key ct z h w ⦃ r => SameFrom P.k r.val w.val ∧
      vi r.val _ = Vector.zipWith (Vector.zipWith (useHint P)) (v2 h.val _) v ⦄

/-- The calls that take the matrix, tr and the challenge from their caller give results in which no hash occurs, so a game with
random oracles can be played on code that calls them. The parts, in order. An expanded key is the case of the real hashes.
Assemble is assembleOn at the values of its samplers, whatever the hashes are. A clone is a copy. with_matrix gives a key
exactly if pk has the set's length and the matrix its shape, and the key holds what the matrix holds. If the words of the
matrix are below q, which with_matrix does not test, then under such a key and a reduced challenge c, estimate_for and recompute_for give the estimate and the
cells on a z whose first l rows are reduced and slices w and h of at least k rows, and assemble_for is assembleOn, with the
refusals of assemble. -/
def HashFree : Prop :=
  (∀ key pk, IsPublic key pk ↔
    ∃ A ∈ expandA (par key.set) real used (pkDecode (par key.set) pk).1, IsPublicOn key pk A (real.h pk 64)) ∧
  (∀ P X b pk ct z w1, ∀ A ∈ expandA P X b (pkDecode P pk).1, ∀ c ∈ sampleInBall P X b ct,
    assemble P X b pk ct z w1 = assembleOn P A c pk ct z w1) ∧
  ((∀ a, ring.Matrix.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄) ∧
    ∀ key, verify.PublicKey.Insts.CoreCloneClone.clone key ⦃ r => r = key ⦄) ∧
  (∀ set (pk : Slice U8) (a : ring.Matrix) (tr : Array U8 64#usize), verify.PublicKey.with_matrix set pk a tr ⦃ r =>
    (r.isSome ↔ pk.val.length = (par set).pkLen ∧ a.k.val = (par set).k ∧ a.l.val = (par set).l) ∧
    ∀ key ∈ r, key.set = set ∧ key.a = a ∧ ∀ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix a A →
      IsPublicOn key (bytes pk.val) A (bytes tr.val) ⦄) ∧
  ∀ (key : verify.PublicKey) pk (A : Vector (Vector Rq (par key.set).l) (par key.set).k) tr, IsPublicOn key pk A tr →
    let P := par key.set
    ∀ c : Poly, Red c →
      (∀ (z w : Slice Poly) (h : Slice Hint), AllRed z.val P.l → P.k ≤ w.val.length → P.k ≤ h.val.length →
        let v := approximation P A (Fips204.centre (vq z.val _)) (centre1 (rq c)) (pkDecode P pk).2
        verify.PublicKey.estimate_for key c z w ⦃ r => AllRed r.val P.k ∧ SameFrom P.k r.val w.val ∧ vq r.val _ = v ⦄ ∧
        verify.PublicKey.recompute_for key c z h w ⦃ r => SameFrom P.k r.val w.val ∧
          vi r.val _ = Vector.zipWith (Vector.zipWith (useHint P)) (v2 h.val _) v ⦄) ∧
      ∀ (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8), verify.PublicKey.assemble_for key c ct z w1 sig ⦃ done r =>
        WroteBytes sig (P.lambda / 4 ≤ ct.val.length ∧ sig.val.length = P.sigLen ∧ AllRed z.val P.l ∧ P.k ≤ w1.val.length)
          (assembleOn P A (centre1 (rq c)) pk ((bytes ct.val).take (P.lambda / 4)) (vq z.val _) (vi w1.val _)) done r ⦄

def Claim : Prop := Verifies ∧ Generates ∧ Signs ∧ Expands ∧ SignsExpanded ∧ VerifiesExpanded ∧ Recomputes ∧ HashFree

/-! ## Two consequences for threshold signers -/

/-- Under an expanded key, if c_tilde is the commitment hash of mu and w1, a signature that assemble writes passes verify_mu. -/
def AssembledVerifies : Prop := ∀ key pk, IsPublic key pk →
  let P := par key.set
  ∀ (mu : Array U8 64#usize) (ct : Slice U8) (z w1 : Slice Poly) (sig0 sig : Slice U8),
    (bytes ct.val).take (P.lambda / 4) = real.h (bytes mu.val ++ w1Encode P (vi w1.val _)) (P.lambda / 4) →
    verify.PublicKey.assemble key ct z w1 sig0 = .ok (true, sig) → verify.PublicKey.verify_mu key mu sig = .ok true

/-- What the code accepts at ML-DSA-65, the algebraic verifier of the security games accepts, with SHAKE256 as its hash and
the matrix of ExpandA. It speaks of acceptance alone, on the formatted message. -/
def MeetsGames : Prop := ∀ pk M sig : Slice U8, verify.verify_internal .MlDsa65 pk M sig = .ok true →
  ∃ A ∈ expandA ml65 real used (pkDecode ml65 (bytes pk.val)).1, ∃ ct z h, sigDecode ml65 (bytes sig.val) = (ct, z, some h) ∧
    Common.fixed real.out (Common.accepts (Common.call : Bytes → Common.P Common.Out) 55 (toPK (bytes pk.val) A) (bytes M.val)
      (toSig ct z h)) = PMF.pure True

end Refine.Mldsa
