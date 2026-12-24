import Aggregate.Honest.Statement.Complete
import Aggregate.Honest.Statement.Registration
import Aggregate.Honest.Statement.TestMeaning
import Aggregate.Unregistered.Statement.Circuit
import Aggregate.Unregistered.Statement.SampleTest
open Aggregate.Circuit.Rounds Aggregate.Honest.Value

/-!
# A test that an aggregate for unregistered keys passes the check's tests and has a witness

The test computes the statement from the keys, the messages, the salts and the bytes, and runs the test on the table. The
commitment to the table of streams is an argument. The list, the key and the table are free, and the test checks no
signature. The script run/aggregate-forms.sh runs the test on the list of system 111 (SHA-256 c5d1852b471f26e6ecbabe51aa750dd18ee2684083bc60c7baab8afcbd096ae1) and
the prover's table (4111ea13525422df8c8969c0452eff6ead67cbed6bc811b97264ecc0711ef5ca).
-/

namespace Aggregate.Unregistered.Sample
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Reader Aggregate.Hashed Aggregate.Honest Aggregate.Circuit.Unregistered
open Aggregate.Iop.Mod.Compiled (pinOf)
open Common (Bytes)
open Aggregate.Honest.Reg (squeeze)

/-- The words of a record: 244 of the key and 8 of the message representative. -/
def row (e : Bytes × Bytes) : List (BitVec 64) :=
  let bits := (Circuit.bytesToBits e.1).toArray
  let mu := (squeeze 136 ((squeeze 136 e.1 64).toList ++ e.2) 64).toList
  (List.range 252).map fun x => if x < 4 then Shake.laneOf e.1 x else if x < 244 then
    .ofFnLE fun u : Fin 64 => bits.getD (256 + 10 * (64 * ((x - 4) / 10) + u.val) + (x - 4) % 10) false
    else Shake.laneOf mu (x - 244)
/-- The digest of a list of records, and the value of their table at the powers of `z`. -/
def digest (s : List UInt64) (rows : List (List (BitVec 64))) : List UInt64 :=
  Reg.counted s 0x2a (rows.flatMap fun r => Reg.hash s 1 0x2b ((r.take 244).map .ofBitVec) ++ (r.drop 244).map .ofBitVec)
@[inherit_doc digest] def value (n : ℕ) (rows : List (List (BitVec 64))) (z : Q) : Q :=
  let cs := eqTable (fun i => z.frob (13 + i)) n
  let cw := eqTable (fun i => z.frob i) 13
  ((List.range (2 ^ n)).map fun j => cs.getD j 0 * (pubAt.map fun a =>
    cw.getD a 0 * Q.of4 (slotWord (rows.map fun r x => r.getD x 0) j a).toNat 0 0 0).sum).sum

variable (key top : Seven) (o : Sub)
/-- The statement. -/
def words : List UInt64 :=
  let up (l : List Word) : List UInt64 := l.map (.ofFin ·)
  let sorted := (o.entries.map row).mergeSort fun r r' => sortKey r ≤ sortKey r'
  up ([1, 65535] ++ List.ofFn key ++ List.ofFn top ++ salted o.id ++ List.replicate 9 0 ++ o.acc) ++
    (List.range (proofs o.cls)).flatMap fun c =>
      let rows := (placesOf o.entries.length (o.bit c)).map (sorted.getD · (row ([], [])))
      let z := up (List.ofFn (o.point c))
      let v := value (slots o.cls) rows ⟨z.getD 0 0, z.getD 1 0, z.getD 2 0, z.getD 3 0⟩
      (16 + rows.length).toUInt64 :: digest (up (salted (o.salt c))) rows ++ up (salted (o.salt c)) ++ z ++ [v.a, v.b, v.c, v.d]
/-- The test on a list of terms and a table. -/
def test (list : List UInt8) (W : Array UInt64) : Bool :=
  let p := pinOf More.pinned o.cls
  let ly : Lay := ⟨p.ly.mu, p.ly.lu, p.ly.nn, p.ly.nb, p.ly.na, p.ly.mi, p.ly.sl, p.ly.cut, p.MU, p.M, p.lty⟩
  let n := o.entries.length
  let st := words key top o
  1 ≤ n && n ≤ 4032 && o.entries.all (·.1.length = 1952) && (systems.lookup o.cls.val).isSome &&
    (List.range (proofs o.cls)).all (fun c => let m := (placesOf n (o.bit c)).length; 1 ≤ m && 16 + m ≤ 2 ^ slots o.cls) &&
    (placesOf n fun i => (List.range (proofs o.cls)).any fun c => o.bit c i).length = n &&
    (Tie.read list).any fun L => Run.witness ly W L 0 st && Run.claim ly L 0 0 (fun _ _ _ => 0) st

/-- **A witness at the matrices of the list.** If the test passes at the setting's key and commitment, the check's tests pass, the table
meets the relation, and some prover is accepted on the statement. The script run/aggregate-forms.sh runs the test on one sample, as compiled code, and
run/aggregate-forms.last records a pass. This run is no part of the theorem. -/
def Witnessed : Prop := ∀ ts key file P T (o : Sub) W, let F := fixed ts key file P
  test (key o.cls) (F.top (slots o.cls) T) o (file o.cls.val) W = true → o.Passes F ∧
    (More.system F.Ms len).rel (o.claim F T) (Run.tableOf W) ∧ Completes (More.capped F.Ms len) (o.claim F T) (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.Unregistered.Sample
