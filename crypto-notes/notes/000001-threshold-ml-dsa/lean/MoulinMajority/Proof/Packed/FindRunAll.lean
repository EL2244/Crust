import MoulinMajority.Proof.Packed.CheckRoots
import MoulinMajority.Proof.Packed.CheckRounds
import MoulinMajority.Proof.Packed.FindRunCheck
import MoulinMajority.Proof.Packed.FindRunSure
import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Proof.Packed.ShapeAll
import MoulinMajority.Proof.Packed.SizeAll
noncomputable section
namespace MoulinMajority.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Packed.Tru
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ}

theorem trueRun_of (hz : Sizes) (hs : Shapes) (hm : Summed) (hc : Complete) : TrueRun := by
  intro G t ht γ o N hN T hb
  have Z := hz G t ht
  have S (h : 3 ≤ N) := hs G t ht γ (T.audited h)
  have R (h : 3 ≤ N) := rooted ht T rfl hs h hb
  have M (h : 11 ≤ N) := masked_all ht T rfl (S (by omega)) Z h
  have met (h : 11 ≤ N) := (Prog.splits G t ht γ _ (S (by omega))).2 ⟨R (by omega), M h⟩
  refine ⟨squared ht T rfl hs hN hb, fun e he => ?_, met⟩
  by_cases h3 : e = 3
  · exact h3 ▸ T.audited (by omega)
  by_cases h11 : e = 11
  · exact h11 ▸ Tru.test_eleven ht (S (by omega)) (R (by omega)) (M (by omega)).1 (M (by omega)).2
  by_cases lo : e < 12
  · exact test_other (by omega)
  have full (b) := trueFit G t ht γ o N hN T b
  choose c hcv using full
  have hcv (b j) (hj : j ∈ holders t b) : pointsOf t o b j = curve (degree t b) (c b) (G.point j) := by
    rw [← hcv b j hj, min_eq_right (by omega)]
    simp only [pointsOf, points, if_pos hj, cut_cut, min_self]
  have first := list_first ht Z T hcv (by omega)
  have σ : (course t γ).σ ≠ 0 := fun z => hb (.inr (.inl (first.2 ▸ z)))
  have hi : e ≤ 17 := by omega
  have lo := not_lt.1 lo
  interval_cases e
  · exact ⟨first.1, σ⟩
  · trivial
  · exact (list_one ht Z T hcv (n := 14) (m := 16) (by omega) (by omega) fun j hj => if_pos hj).1
  · trivial
  · have l := list_one ht Z T hcv (n := 16) (m := 24) (by omega) (by omega) fun j hj => if_pos hj
    exact test_sixteen.2 ⟨l.1, fun x hx z => hb (.inr (.inr ⟨x, hx, l.2.symm.trans z⟩))⟩
  · have L := Halt.Chn.lists (S (by omega))
    exact test_gate ht Z T hcv (by omega) L (gap_true ht Z T hcv hm hc (by omega) L (met (by omega)) σ)
theorem trueRun : TrueRun :=
  trueRun_of sizes shapes (Check.summed sizes Check.added) (Check.complete sizes Check.metGap Check.rounds)
theorem cx_fit (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) : ∃ c, ∀ j ∈ t.signers,
    cut (2816 * t.candidates, 2816 * t.candidates) (t.plan.nonceMask t j (o j)) = curve t.f c (G.point j) := by
  have F := ht.facts
  have hc : 0 < polysPerUnit t := by have := F.c_pos; omega
  let at' (n : ℕ) := tieAt t (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (n % 256 / polysPerUnit t)
  obtain ⟨c, h⟩ := (deg_pi (g := fun e n => (((dealtAt t o true e (at' n)).1, (dealtAt t o true e n).2) : Twin)) fun n =>
    (((deg_at (dealtAt_deg (o := o) ht true) (at' n)).smul (1, 0)).add
      ((deg_at (dealtAt_deg (o := o) ht true) n).smul (0, 1))).of_eq fun e => by simp [Prod.ext_iff]).map
    (cutL (2816 * t.candidates, 2816 * t.candidates))
  refine ⟨c, fun j hj => ?_⟩
  have hj' : j ∈ holders t true := mem_seats.2 hj
  rw [Plan.cx_packed ht.packed]
  refine Eq.trans (funext fun n => ?_) (h _)
  simp only [cutL_apply, cut]
  split_ifs with lt
  · have a : polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t < polysPerUnit t * (11 * t.candidates) := split_lt (Nat.mod_lt _ hc) (by omega)
    have b : n % 256 / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hc).2 (by have := F.c_k.1; rw [mul_comm]; omega)
    have := F.tieAt_lt (n := polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (by linarith) b
    exact Prod.ext (dealt_fst ht T hN hj' (by simp only [count, if_true]; omega))
      (dealt_snd ht T hj' (by simp only [count, if_true]; omega))
  · rfl
end MoulinMajority.Packed
