import Rime.Counted.Proof.Chain.End
import Rime.Counted.Proof.Chain.Forgery
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal

structure Nums where
  (mark : Marking) (turn euf : Turning) (kem prf lat : Boxing) (pair rand : Gaming) (key sis : Latting) (fipsSize : ℕ) (fips : Rates)
  (fipsCell : Price) (perms work cm : ℕ) (ans : ℕ → ℕ → ℕ) (size : ℕ → ℕ)
def Boxing.Up (K : Boxing) (x : Caps) (spare : Bool) : Prop :=
  SendCert x K.s₁ K.p₁ K.e₁ ∧ UpperCert x K.s₂ K.p₂ K.e₂ ∧ BoxWay x spare K.sw K.w K.c
def Latting.Up (T : Latting) (x : Caps) : Prop :=
  SumsCert x T.s₄ T.p₄ T.e₄ ∧ IdealCert x T.s₅ T.p₅ T.e₅ ∧ SideWay x T.sw T.w T.c ∧ PatchCert x T.sp T.draw
structure Proved (x : Caps) (n : Nums) : Prop where
  mark : n.mark.Holds x
  turn : n.turn.Holds x (RelabelCert x)
  euf : n.euf.Holds x (EufCert x)
  kemUp : n.kem.Up x false
  kem : KemCert x n.kem.s₃ n.kem.p₃ n.kem.e₃
  pair : PairCert x n.pair.s n.pair.p
  pairWay : PairWay x n.pair.sw n.pair.w n.pair.c
  prfUp : n.prf.Up x false
  prf : PrfCert x n.prf.s₃ n.prf.p₃ n.prf.e₃
  rand : RandCert x n.rand.s n.rand.p n.rand.e
  keyWay : KeyWay x n.rand.sw n.rand.w n.rand.c
  latUp : n.lat.Up x true
  bottom : BottomCert x n.lat.s₃ n.lat.p₃ n.lat.e₃
  keyUp : n.key.Up x
  key : KeyCert x n.key.s₆ n.key.p₆ n.key.e₆ n.key.a
  fipsWay : FipsWay x n.fipsSize n.fips n.fipsCell
  sisUp : n.sis.Up x
  sis : SisCert x n.sis.s₆ n.sis.p₆ n.sis.e₆ n.sis.a
  laws : Laws x
  eufLaw : EufLaw x
  kemAns : KemAns x (n.size 1) (n.ans 1)
  prfAns : PrfAns x (n.size 2) (n.ans 2)
  keyAns : KeyAns x (n.size 3) (n.ans 3)
  sisAns : SisAns x (n.size 4) (n.ans 4)
  perms : perms x 1 .all ≤ n.perms
  work : work x.G (Share.work x.ρ) ≤ n.work
  cm : cmBits x ≤ n.cm
def Checked (c : ℕ → ℕ → ℕ) (n : Nums) : Prop := EufCovers (c 0) n.mark n.euf n.perms ∧
  KemCovers (c 1) (n.ans 1) n.mark n.turn n.kem n.pair n.perms (n.size 1) ∧
  PrfCovers (c 2) (n.ans 2) n.mark n.turn n.prf n.rand n.perms (n.size 2) n.work ∧
  LatCovers (c 3) (n.ans 3) n.mark n.turn n.lat n.key n.perms (n.size 3) n.work n.cm n.fipsSize 8 (wayL n.fips n.fipsCell (tollL n.perms)) ∧
  LatCovers (c 4) (n.ans 4) n.mark n.turn n.lat n.sis n.perms (n.size 4) n.work n.cm 0 2 hashL
instance {c n} : Decidable (Checked c n) := by unfold Checked; infer_instance
theorem parts_of {c : Row → ℕ → ℕ → ℕ} (n : Row → Nums) (P : ∀ x D, Hyps x D → Proved x (n x.ρ)) (C : ∀ ρ ∈ Rime.rows, Checked (c ρ) (n ρ)) :
    Parts c := fun x D H => by
  have P := P x D H
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := C x.ρ H.row
  exact ⟨euf_solved H P.mark P.euf P.eufLaw P.perms c₀, fun r hr =>
    ⟨fun j hj m => kem_solved H P.mark P.turn P.kemUp.1 P.kemUp.2.1 P.laws P.perms hr m P.kem P.pair P.kemUp.2.2 P.pairWay P.kemAns hj c₁,
      fun j => prf_solved H P.mark P.turn P.prfUp.1 P.prfUp.2.1 P.laws P.perms hr j P.prf P.rand P.prfUp.2.2 P.keyWay P.prfAns P.work c₂,
      key_solved H P.mark P.turn P.latUp.1 P.latUp.2.1 P.laws P.perms hr P.bottom P.keyUp.1 P.keyUp.2.1 P.latUp.2.2 P.keyUp.2.2.1 P.keyUp.2.2.2
        P.work P.cm P.key P.fipsWay P.keyAns c₃,
      sis_solved H P.mark P.turn P.latUp.1 P.latUp.2.1 P.laws P.perms hr P.bottom P.sisUp.1 P.sisUp.2.1 P.latUp.2.2 P.sisUp.2.2.1 P.sisUp.2.2.2
        P.work P.cm P.sis P.sisAns c₄⟩⟩
end Rime.Counted
