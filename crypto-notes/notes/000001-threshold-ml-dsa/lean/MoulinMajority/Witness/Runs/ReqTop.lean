import MoulinMajority.Witness.Runs.ReqGen
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem mk0_dealers : mk0.dealers.toFinset = mk0.parties := by
  refine (dealers_subset mk0).antisymm fun j hj => List.mem_toFinset.2 ?_
  exact mk0_seats false j hj

theorem keepK_zero (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) {N : ℕ} (hN : 2 ≤ N) (κ : PrepResult (trio 1))
    (j : Party (trio 1)) : keepK T δ r N (fun _ => κ) (fun _ => 0) j =
      κ.out j (own' mk0 T δ j) + Pi.single .pad (padOver j mk0.parties (own' mk0 T δ j).streams .online) := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepK, entryAt, hN1, own_ge_two mk0 T δ r rfl hN j, passedAfter]
  simp

theorem key_goes_trio {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} (haud : (r 2).audited = ∅) {N : ℕ}
    {κ : PrepResult (trio 1)} (hT : ∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg0 n) (hE : KeyEarly T δ r N fun _ => κ)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    KeyGoes g mk0 univ (keepK T δ r N (fun _ => κ) fun _ => 0) (D mk0 T δ r N) :=
  have i₀ : Party (trio 1) := ⟨0, by decide⟩
  key_goes_gen (trio_ok 1) mk0 0 rfl mk0_ok T δ r haud N κ hT i₀ (hE.done i₀) (pad_cancel_all mk0 T δ mk0_dealers) g hA univ
    ⟨i₀, mem_univ _⟩ _ (fun j _ => keepK_zero T δ r hE.long κ j) _

theorem key_req_zero : ∃ (sg : ℕ → Moulin.Fp) (δ : Row → ℕ → Pair), (∀ n, sg n ≠ 0) ∧
    (∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n) ∧
    (∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) ∧
    ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals),
      (∀ rho c j k, g (Ora.a rho) c j k = 0) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      ∀ j c1 c3, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
      fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 →
      KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1 := by
  refine ⟨sg0, fun row => (PMF.support_nonempty _).some, sg0_ne, fun n h _ => sg0_gate n h,
    fun row => (PMF.support_nonempty _).some_mem, fun T N κ hT hE => ⟨Chain.table, fun _ => 0, fun _ _ _ _ => rfl,
      fun _ => wide_zero _, fun j c1 c3 h1 h3 => ?_⟩⟩
  obtain ⟨d1, d3, h⟩ := key_goes_trio rfl hT hE Chain.table fun _ _ _ _ => rfl
  obtain ⟨e1, -, e3, hreq⟩ := h j
  obtain rfl := Option.some.inj (h1.symm.trans e1)
  obtain rfl := Option.some.inj (h3.symm.trans e3)
  exact hreq

end MoulinMajority.Witness
