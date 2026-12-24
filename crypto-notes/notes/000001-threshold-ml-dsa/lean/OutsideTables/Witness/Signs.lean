import OutsideTables.Proof.Honest.Wire.Top
import OutsideTables.Witness.Rings
import MoulinCores.Witness.Oracle
import Common.Threshold.Proof.MldsaDiagonal
import Common.KeyOnly.Proof.Fixed

/-! # On each row the premises of honest runs hold, and both lists sign on messages -/
noncomputable section
namespace OutsideTables.Witness
open Common Common.KeyOnly Finset Function Classical Wire
open MoulinCores (bits)
open MoulinTables (KeyTest gram prime)
open MoulinTables.Witness (answer answer_admitted)
variable {p : Profile} {R : Rings p}

/-- **The premises of honest runs are met,** by the zero key and a constant hash, under each profile with the ranking of Pick in specs/moulin-signing.md and at most 25 makers. -/
theorem runs_met (ok : p.Ok) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) {C : Finset p.Helper} {Cs : Finset p.Holder} (hC : #C ≤ p.h) (hs : #Cs < p.T)
    (v : Choices p) (hS : #v.signers = p.T) (k1 : 1 ≤ v.stock) (k2 : v.stock ≤ 16) (most : 2 * v.stock ≤ p.most) (r : 11 ≤ v.digits) (A : Rho × Mat)
    (msg msg' : Bytes) : Stands C Cs v.stock v (A, 0) ∧ Tame v (fun _ => answer) (A, 0) msg msg' :=
  ⟨⟨ok, hC, hs, ⟨hS, show v.stock ≤ _ by omega, most, show 2 ≤ _ by omega⟩, k1, k2, le_rfl,
      by simp [KeyTest, gram, MoulinTables.cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]⟩,
    rk, r, hT, size_zero.trans_le (by norm_num), size_zero.trans_le (by norm_num), fun _ _ => answer_admitted.2⟩

/-- **On each row both lists are served on messages and all tests pass,** at one end under fixed oracles that meet `Shut`, on rings in bounds at `2^-256` and
`P^-4` with `κ = M - 2h` slots, beside any
`h` helpers and `T - 1` holders that are corrupt and follow the steps. -/
theorem rows_sign : ∀ s ∈ sizes, ∀ N T : ℕ,
    let p := row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 32
    ∃ R : Rings p, R.κ + 2 * p.h = p.M ∧ ∀ (C : Finset p.Helper) (Cs : Finset p.Holder) (v : Choices p) named (ν : Named R) msg msg' i,
      #C = p.h → #Cs + 1 = T → #v.signers = T → i + 1 < v.stock → v.stock ≤ 16 → 11 ≤ v.digits → Fine C C Cs R (bits 256) (1 / prime ^ 4) ∧
      ∃ H key g, Stands C Cs v.stock v key ∧ Tame v H key msg msg' ∧ Shut C Cs v g ν ∧
        ∃ r ∈ (noted C C Cs v.stock H g key (Wire.coordinate C Cs v named ν msg msg')).support,
          BothMet H key r.2.1.2 (trueNoise C v r.2.2) v i r.1 ∧ BothServed H key r.2.1.2 (trueNoise C v r.2.2) r.2.1.1.book v msg msg' r.1 := by
  intro s hs N T p
  obtain ⟨ok, -, maj, big, hT, -, rk⟩ := rows_ok s hs N T 32
  obtain ⟨R, a, -, -, -, hR⟩ := Wire.Witness.rings_exist p (p.M - 2 * p.h - 1) (by change 2 * p.h + 1 ≤ p.M at maj; omega) (big.trans (by norm_num))
  refine ⟨R, by change 2 * p.h + 1 ≤ p.M at maj; omega, fun C Cs v named ν msg msg' i hC hs hS k1 k2 r => ?_⟩
  have fine : Fine C C Cs R (bits 256) (1 / prime ^ 4) := ⟨ok, hR, subset_rfl, hC, show #Cs < T by omega⟩
  obtain ⟨runs, tame⟩ := runs_met ok rk hT hC.le fine.few v hS (by omega) k2 (show _ ≤ 32 by omega) r 0 msg msg'
  obtain ⟨⟨g, hg⟩, ends⟩ := maySignOnMessages p R C C Cs _ v named ν _ _ msg msg' _ _ i runs fine tame k1
  obtain ⟨e, he, met⟩ := ends g hg
  exact ⟨fine, _, _, g, runs, tame, hg, e, he, met, signsOnMessages p R C C Cs _ v named ν _ g _ msg msg' _ _ runs fine hg e he⟩

end OutsideTables.Witness
