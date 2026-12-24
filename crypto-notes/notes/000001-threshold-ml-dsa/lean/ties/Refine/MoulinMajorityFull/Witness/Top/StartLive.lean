import Refine.MoulinMajorityFull.Proof.ClaimKeepsAll
import Refine.MoulinMajorityFull.Witness.Top.Ready
import Refine.MoulinMajorityFull.Witness.Top.StartAt
open MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal

theorem starter_eq (pk : MoulinMajority.Party big → Bytes) : starter pk = .ask (mv1 pk) fun _ => .ask (mv2 pk) fun y => .ask (mv3 pk) fun _ =>
    .ask mv4 fun _ => .ask (mv5 y) fun z => .ret (mark z) := rfl

set_option maxHeartbeats 1000000 in
theorem fed_live' (hG : big.Ok) (hk : kitB.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → kitB.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hpq : (qParts extOf).Sound) (N : ℕ) (hN : 2 ≤ N) (r : Rest) (d : Drawn)
    (hR : Reach kitB 4) :
    FedLive N r d := by
  unfold FedLive
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro e he ⟨hm, hS⟩
  simp only [Fed.play, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at he
  obtain ⟨s, -, t0, ht0, e', he', rfl⟩ := he
  rw [starter_eq] at he'
  simp only [distOn, PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff] at he'
  obtain ⟨q1, hq1, q2, hq2, q3, hq3, q4, hq4, q5, hq5, rfl⟩ := he'
  obtain ⟨u1, res1, hres1, rfl⟩ := host_mem hq1
  obtain ⟨u2, res2, hres2, rfl⟩ := host_mem hq2
  obtain ⟨u3, res3, hres3, rfl⟩ := host_mem hq3
  obtain ⟨u4, res4, hres4, rfl⟩ := host_mem hq4
  obtain ⟨u5, res5, hres5, rfl⟩ := host_mem hq5
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
  obtain ⟨⟨⟨⟨⟨hc, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hm
  have T0 := tied_first kitB N finEnd outEnd (lost 0) (qParts extOf) r d s hc t0 ht0
  have K := fun (x : Move big) => keeps_step kitB N finEnd outEnd (lost 0) (qParts extOf) r 4 hG hk hkt hw64 hpq hR d x
  obtain ⟨c1, c3, c4⟩ := code_replies (N := N) (r := r) (d := d) hw64 hN s hc u1 u2 u3 u4
  have S0 := side_first kitB N finEnd outEnd (lost 0) (qParts extOf) r d s t0 ht0
  have N0 := names_first kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) s t0 ht0
  obtain ⟨q1, T1⟩ := K (mv1 _) 0 _ t0.1 t0.2 u1 T0 S0 N0 (fun _ => by omega) res1 hres1 hs1
  have S1 := side_step kitB N finEnd outEnd (lost 0) (qParts extOf) (mv1 _) u1 T0 S0 res1 hres1 q1 T1
  have N1 := names_step kitB N finEnd outEnd (lost 0) (mv1 _) u1 N0 res1 hres1 hs1
  obtain ⟨q2, T2⟩ := K (mv2 _) _ _ res1.2.1 _ u2 T1 S1 N1 (fun h => absurd h (by simp [mv2, Move.isOra])) res2 hres2 hs2
  have S2 := side_step kitB N finEnd outEnd (lost 0) (qParts extOf) (mv2 _) u2 T1 S1 res2 hres2 q2 T2
  have N2 := names_step kitB N finEnd outEnd (lost 0) (mv2 _) u2 N1 res2 hres2 hs2
  obtain ⟨q3, T3⟩ := K (mv3 _) _ _ res2.2.1 _ u3 T2 S2 N2 (fun _ => by simp [mv1, mv2, Move.isOra]) res3 hres3 hs3
  have S3 := side_step kitB N finEnd outEnd (lost 0) (qParts extOf) (mv3 _) u3 T2 S2 res3 hres3 q3 T3
  have N3 := names_step kitB N finEnd outEnd (lost 0) (mv3 _) u3 N2 res3 hres3 hs3
  obtain ⟨q4, T4⟩ := K mv4 _ _ res3.2.1 _ u4 T3 S3 N3 (fun _ => by simp [mv1, mv2, mv3, Move.isOra]) res4 hres4 hs4
  have hready := ready_after N hN r d s t0 ht0 u1 u2 u3 u4 res1 res2 res3 res4 hres1 hres2 hres3 hres4
    (q1.symm.trans c1) (q3.symm.trans c3) (q4.symm.trans c4)
  exact hS (start_shows_at hG hk hkt hw64 hpq hR N r d _ _ _ res4.2.1 T4 (by simp [mv1, mv2, mv3, mv4, Move.isOra]) res2.1 hready u5 res5 hres5 hs5)
theorem start_shows_live (hG : big.Ok) (hk : kitB.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → kitB.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hpq : (qParts extOf).Sound) (N : ℕ) (hN : 2 ≤ N) (r : Rest)
    (hKP : Keeps kitB N (signerProgram (G := big) extOf) r 4 (sideB N) (fun _ _ _ => False)) :
    0 < startChance N r :=
  start_shows N r hKP fun d => fed_live' hG hk hkt hw64 hpq N hN r d reach_four
end Refine.MoulinMajorityFull.TopWitness
