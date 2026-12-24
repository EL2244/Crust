import Aggregate.Honest.Statement.Pairs
import Aggregate.Honest.Statement.Served
import Aggregate.Honest.Statement.Shown
import Aggregate.RingForm.Statement.Sample
import Aggregate.Unregistered.Statement.Shown
import Standards.Fips180

/-! # The registration of the samples, on the streams of the specifications

The scripts run/aggregate-registered*.sh prove the first three claims in the kernel, in modules that they generate. -/

namespace Aggregate.Honest.Registered
open Fips204 Aggregate.Honest.Sample
open Common (Bytes)

/-- SHA-512 of note 000014, on strings of `Fin 256`. -/
def sha512 (m : Bytes) : Bytes :=
  let x : Standards.Bytes := m.map BitVec.ofFin
  if h : x.length < 2 ^ 125 then (Standards.Fips180.SHA512.bytes x h).toList.map BitVec.toFin else []
/-- A label, filled with zero bytes to 128 bytes. -/
def label (s : String) : Bytes := (s.toList.map (fun c : Char => Fin.ofNat 256 c.toNat) ++ List.replicate 128 0).take 128
/-- Block j of the stream of an address, and the stream as n draws of six bytes (specs/moraine-two-layer.md and specs/unregistered-keys.md, section 3). -/
def block (s : String) (address : Bytes) (j : ℕ) : Bytes :=
  sha512 (label s ++ integerToBytes j 4 ++ integerToBytes (address.length / 8) 4 ++ address)
@[inherit_doc block] def stream (s : String) (n : ℕ) (address : Bytes) : Fin n → Fin (2 ^ 48) := fun i =>
  .ofNat _ (Value.leNat ((List.range 6).map fun k => (block s address ((6 * i + k) / 64)).getD ((6 * i + k) % 64) 0))
/-- The keys with the streams of their addresses. -/
def streams (s : String) (n : ℕ) (keys : List Bytes) : List (Bytes × (Fin n → Fin (2 ^ 48))) := keys.map fun k => (k, stream s n (real.h k 8))

/-- The header of the sample on the module digest passes the test on registration. -/
def Module : Prop := Reg.test (streams "aggregate/matrix" 9656 [key0, key1, key2]) absent salt (header.map (·.toFin)) = true
/-- The same for the sample on the ring digest. -/
def Ring : Prop := Reg.Pair.test 0x77 (streams "aggregate/ring-pair" 8600 [key0, key1, key2, Unregistered.Sample.key3]) absent salt
  (RingForm.Sample.header.map (·.toFin)) = true
/-- The constant salt0 of specs/unregistered-keys.md, the salt cleared(salt0) of the table, and the streams of the slots 16 to 63. -/
def salt0 : Bytes := (sha512 (label "aggregate/any-salt" ++ integerToBytes 0 8)).take 56
@[inherit_doc salt0] def tableSalt : List UInt64 :=
  (List.range 7).map fun i => .ofFin (Iop.KeyLists.cleared i (.ofNat _ (Value.leNat (part salt0 (8 * i) 8))))
@[inherit_doc salt0] def slots : List (Digest.Family.Draws 8600) :=
  (List.range 48).map fun j => stream "aggregate/any-pair" 8600 (salt0 ++ integerToBytes (16 + j) 8)
/-- These streams are long enough and give the commitment of the sample for unregistered keys. -/
def Table : Prop := (∀ x ∈ slots, 8192 ≤ (Digest.Family.keptIn x).length) ∧ Reg.Pair.top tableSalt slots = Unregistered.Sample.top

/-- **What the claims serve.** `Module` is the registration premise of `Sample.Served` and `Sample.Joined`; with `Shown` at the list of system 18 it gives
the end of `Joined`. By `Ring`, the header of the sample on the ring digest is the registration of its four keys on some table. By `Table`, some table has
the commitment that `Unregistered.Sample.Shown` assumes, at the salt that `Kernel.Dump.PassesUnregistered` names. -/
def Serves : Prop :=
  (Module → ∀ file P sol F₀ b, Kernel.Shown (file 18) → (∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) → F₀.eA = Built.expand →
    F₀.absent = absent → let G := Built.form (Iop.Mod.Fidelity.End.fixed F₀ file P sol) b Built.onRequest
    ∃ T, ∀ s₀, (∀ π, G.admitted T [(.inl sub.list, salt)] (whole π)) ∧
      Hashed.Completes (G.proof.apart () fun _ π => G.stmt T s₀ (whole π)) claim (2 ^ 34) (1 / 2 ^ 35)) ∧
  (Ring → ∀ F₀ file P sol, F₀.eA = Built.expand → F₀.absent = absent →
    let l := [(key0, 1), (key1, 1), (key2, 1), (Unregistered.Sample.key3, 1)]
    ∃ T, RingForm.Taken T l ∧ Iop.KeyLists.build (RingForm.fixed F₀ file P sol) 0x77 l (RingForm.pairs T l) salt = RingForm.Sample.claim.com) ∧
  (Table → ∀ key file P, ∃ T, (Unregistered.fixed [7048132957655204542, 17474300588860352656, 13633248509176334265, 14498002123531039607,
    12002783651135655682, 14763913741280315808, 18269248724196326650] key file P).top 6 T = Unregistered.Sample.wordsAt Unregistered.Sample.top)

end Aggregate.Honest.Registered
