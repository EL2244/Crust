import MoulinMajority.Proof.AlgShift
import MoulinMajority.Witness.Runs.BatchNfKeep
import MoulinMajority.Witness.Runs.Find2Stores
import MoulinMajority.Witness.Runs.ReqGen
import MoulinMajority.Witness.Runs.RestQuadTable
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def quadReplies : ℕ → Broadcast quad := fun n => if n = 0 then
  { nonces := fun j => if j ∈ hon mkq then .inl (numberedC mkq 0 j) else .inr 0 } else {}

theorem quadReplies_nonce : ∀ j ∈ hon mkq, (quadReplies 0).nonces j = .inl (numberedC mkq 0 j) ∧
    ∀ j' i, (quadReplies 0).nonces j' = .inl i → i < 3 := by
  intro j hj
  refine ⟨by simp [quadReplies, hj], fun j' i h => ?_⟩
  by_cases hj' : j' ∈ hon mkq
  · simp only [quadReplies, if_true, hj', Sum.inl.injEq] at h
    subst h
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
    rw [length_sort, quad_hon_card] at this
    simpa only [numberedC, zero_add] using this
  · simp [quadReplies, hj'] at h

theorem quad_table (t : Task quad) (htm : t = .keygen 0) (δ : Row → ℕ → Pair) :
    ∃ T : Table quad, (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧ (∀ i j, T i j .online = 0) ∧
      ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n := by
  have ht : t.Ok := htm ▸ quad_make_ok
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, h1, h2, hT⟩ := exists_totalsC shifts quad_ok t ht hn (planned quad quad_ok t ht (by rw [htm]; rfl)) δ
    fun n => if n < t.plan.signs then sg0 n else 0
  obtain ⟨T', a, b, -, d, e⟩ := exists_seen shifts quad_ok t htm ht (planned quad quad_ok t ht (by rw [htm]; rfl)) δ T h1 sg0
    fun n hn => by rw [hT n (by omega), if_pos (by omega)]
  refine ⟨T', a, fun i j => (b i j .online nofun nofun).trans (h2 i j), bad_congr d (not_bad_of t ht _ (fun n hn => ?_) fun c hc => ?_), e⟩
  · rw [hT n (by omega), if_pos hn]; exact sg0_ne n
  · rw [hT _ (by omega), if_neg (by omega)]

theorem padOver_late {G : Setup} (j : Party G) (s : Finset (Party G)) (keys : Party G → PairStreams × PairStreams)
    (h : ∀ i, (keys i).1 .online = 0 ∧ (keys i).2 .online = 0) : padOver j s keys .online = 0 := by
  simp [padOver, fun i => (h i).1, fun i => (h i).2, nth_zero']

theorem keepC_eq {T : Table quad} (hT : ∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast quad) {N : ℕ} (hN : 1 < N) (κ : PrepResult quad) (j : Party quad) :
    keepC T δ r N (fun _ => κ) (fun _ => 0) j =
      κ.out j (own' mkq T δ j) + Pi.single .pad (padOver j mkq.parties (own' mkq T δ j).streams .online) := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepC, entryAt, hN1, own_ge_twoC mkq T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
    Pi.single_zero]

theorem quad_algebra3' : QuadAlgebra3 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Row → ℕ → Pair, ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support :=
    ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩
  obtain ⟨T, hT, hlate, hb, hsg⟩ := quad_table mkq rfl δ
  refine ⟨T, δ, quadReplies, hT, hδ, quadReplies_nonce, rfl, fun t htm => ?_, fun N κ he => ?_⟩
  · refine ⟨by rw [htm]; exact hb, program_sure_make t 0 htm _ fun n h1 h2 => ?_⟩
    rw [htm]; exact (hsg n h2).trans (sg0_gate n h1)
  have hne : (hon mkq).Nonempty := card_pos.1 (by rw [quad_hon_card]; norm_num)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨c1, c3, hgo⟩ := key_goes_gen quad_ok mkq 0 rfl quad_make_ok T δ quadReplies rfl N κ hsg i (he.done i hi)
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) Chain.table (fun _ _ _ _ => rfl)
    (hon mkq) ⟨i, hi⟩ (keepC T δ quadReplies N (fun _ => κ) fun _ => 0)
    (fun j _ => keepC_eq hT δ quadReplies he.long κ j) (D mkq T δ quadReplies N)
  refine ⟨Chain.table, fun _ => 0, fun _ => wide_zero _, fun j _ => ⟨c1, (hgo j).1⟩, fun j _ => (hgo j).2.1,
    fun j _ c1' h1 => ⟨c3, (hgo j).2.2.1, ?_⟩⟩
  obtain rfl : c1' = c1 := Option.some.inj (h1.symm.trans (hgo j).1)
  exact (hgo j).2.2.2

end MoulinMajority.Witness
