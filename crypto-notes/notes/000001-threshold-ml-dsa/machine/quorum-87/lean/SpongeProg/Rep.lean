import SpongeProg.Facts
import MoulinProg.SRep
/-! The store of a process. Only state 1 speaks of ML-KEM. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.Moulin.Ora
variable [Kit] {size plan first next : Lang.Proc} (E : Engine (fun _ => True) size plan first next) (W : Num → Com) (U : Setup) (o : Ops)

/-- State 1: round 1 has left. The own ciphertexts stand in out, after the nonce. -/
structure Hello (P : SP) (pub sec : Vec) : Prop where
  fresh : P.rid = none ∧ P.cs = none ∧ P.t = .init ∧ P.ω = zeroOm ∧ P.round = 1 ∧ P.phases = [] ∧ P.key = none
  dk : ∃ seed, Octs 64 seed ∧ P.dk = (keyGen seed).2 ∧ Has pub 9344 (keyGen seed).1 ∧ Has sec 0 (P.dk.take 1536 ++ P.dk.drop 3136)
  sv : Has sec 1576 P.sv ∧ P.sv.length = 64
  cts : P.cts.map (·.1) = keyPlaces (U.par P.hd) P.i ∧ ∀ (n : Nat) x, P.cts[n]? = some x → x.2.1.length = 1568 ∧ x.2.2.length = 32 ∧
    Has pub (108800 + word pub 9008 + 64 + 1568 * n) x.2.1 ∧ Has sec (38568 + 32 * x.1.val) x.2.2
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i → pkAt (ksOf sec) j = P.pk j
  zero : (∀ n, n < word pub 9008 → rd (pxOf pub) n = 0) ∧ ∀ n, n < word pub 9024 → rd (sxOf sec) n = 0
def State0 (P : SP) (pub sec : Vec) : Prop :=
  (0 < pub.size ∧ (rd pub 0 = 5 ∨ rd pub 0 = 6) ∧ Over U P) ∨ (Pub E W U P pub sec ∧
    ((rd pub 0 = 1 ∧ Live U P pub sec ∧ Unready pub ∧ Hello U P pub sec) ∨
    (rd pub 0 = 2 ∧ Live U P pub sec ∧ Unready pub ∧ ∃ rid J, Keyed U P rid pub sec ∧ Running E U o P rid J pub sec) ∨
    (rd pub 0 = 3 ∧ Live U P pub sec ∧ Unready pub ∧ ∃ rid cs, Keyed U P rid pub sec ∧ Kept3 U o P rid cs pub sec) ∨
    (rd pub 0 = 4 ∧ P.hd.kind = .batch ∧ (P.i ∈ (U.par P.hd).S ∧ P.round = (U.par P.hd).k + 10) ∧
      ((Live U P pub sec ∧ ∃ rid, Keyed U P rid pub sec ∧ Ready o U P rid pub sec 85672) ∨
        (P.dead = true ∧ rd sec 1568 = 0 ∧ ReadyPub U P pub)))))
def State (P : SP) (pub sec : Vec) : Prop := State0 E W U o P pub sec ∧ Clean pub sec
def Rep : Option SP → Store → Prop
  | none, s => s.1.headD 0 = 0 ∧ Zero s.2 0 s.2.length
  | some P, s => State E W U o P s.1.toArray s.2.toArray
end Threshold.JPf.Ora
