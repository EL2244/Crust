import Refine.Serac.Statement.Answer
import Rust.Serac.Funs.Sealed
/-! # Seals on the top and the stages

The second kind in section 10 of specs/serac.md. Step i is 0 for the top and s + 1 for stage s. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (keyBytes)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The tag of signer a toward signer b, under their layer key. -/
def stepTag (key kid d : Bytes) (i a b : ℕ) : Bytes := short key "serac/seal-tag" (kid ++ d ++ le 1 i ++ le 1 a ++ le 1 b)
/-- The message b of signer j plus the stream of its seal, which reads all tags toward j. -/
def covered (S : ℕ) (d : Bytes) (i j : ℕ) (tags b : Bytes) : Bytes :=
  xorBytes b (read (oracle "serac/seal" (le 4 S ++ le 1 i ++ le 1 j ++ d ++ tags)) 0 b.length)
/-- The message b under its seal, and then the own tags. A step with no seal sends b. -/
def sealMessage (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes) (i : ℕ) (b : Bytes) : Bytes :=
  let (j, others, tag) := (sh.me.val, (padsOf sh layer S d).others, fun l => stepTag layer[l]! (bytes sh.group.kid.val) d i)
  if SealsAt sh.group.profile i then covered S d i j (others.flatMap fun l => tag l l j) b ++ others.flatMap fun l => tag l j l else b
/-- The answers of the signers without tags and seals. Answer number l ends with its tags toward the others, in their order. -/
def unsealAll (p : profile.Profile) (S : ℕ) (d : Bytes) (i : ℕ) (answers : List Bytes) : List Bytes :=
  let tail := sealBytes p i
  let toward (j l : ℕ) := (answers[l]!.drop (answers[l]!.length - tail + 32 * if l < j then j - 1 else j)).take 32
  if SealsAt p i then answers.mapIdx fun j a =>
    covered S d i (listed S)[j]! (((List.range answers.length).erase j).flatMap (toward j)) (a.take (a.length - tail))
  else answers

variable [X : serac.Ext]
/-- **seal** puts the seal on what out holds from a place on. **open** returns on all answers that are long enough for their tags. -/
def Seals : Prop := Words64 →
  (∀ sh layer L (st : sign.Step) (i start : Usize) (out : alloc.vec.Vec U8), Signer sh layer L st.signers.val → out.val.length < 2 ^ 59 →
    start.val ≤ out.val.length → sealed.Step.seal st sh layer L i (out, start) ⦃ r => bytes r.val = (bytes out.val).take start.val ++
      sealMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) i.val ((bytes out.val).drop start.val) ⦄) ∧
  ∀ L p (S : U32) d (i : Usize) (answers : Slice (alloc.vec.Vec U8)), Row p → IsLimits L p → Chosen p S.val → answers.val.length = T p →
    (∀ a ∈ answers.val, sealBytes p i.val ≤ a.val.length) →
    sealed.open L (S, d) i answers ⦃ r => strings r.val = unsealAll p S.val (bytes d.val) i.val (strings answers.val) ⦄

end Refine.Serac
