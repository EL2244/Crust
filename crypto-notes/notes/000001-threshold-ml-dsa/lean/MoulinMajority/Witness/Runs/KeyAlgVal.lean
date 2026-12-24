import MoulinMajority.Witness.Runs.KeyAlgProg
import MoulinMajority.Witness.Runs.KeyLate
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem key_early_of' (planned : Planned) (hS : Shifts) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) (δ : Row → ℕ → Pair)
    (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) (r : ℕ → Broadcast (trio 1))
    (hnonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (haud : (r 2).audited = ∅)
    (hgood : ∀ t : Task (trio 1), t = .keygen 0 → ∀ T : Table (trio 1),
      (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n) → ProgramSure t (own' t T δ)) :
    ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)),
      (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) ∧ KeyEarly T δ r N (fun _ => κ) := by
  obtain ⟨t, htm⟩ : ∃ t : Task (trio 1), t = .keygen 0 := ⟨_, rfl⟩
  have hF : t.plan.Fits t := planned (trio 1) (trio_ok 1) t (htm ▸ mk0_ok) (by rw [htm]; rfl)
  obtain ⟨T, hb, hT⟩ : ∃ T : Table (trio 1), ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n := by
    subst htm; exact make_values hS hF δ sg hsg
  have hg : ProgramSure t (own' t T δ) := hgood t htm T hT
  obtain ⟨N, κ, hE⟩ := make_early planned t htm T δ r hδ hnonce haud hb hg
  subst htm
  exact ⟨T, N, κ, hT, hE⟩

def KeyAlg : Prop := ∃ (sg : ℕ → Fp) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)), (∀ n, sg n ≠ 0) ∧
  (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task (trio 1), t = .keygen 0 → ∀ T : Table (trio 1),
    (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n) → ProgramSure t (own' t T δ)) ∧
  (∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
    KeyEarly T δ r N (fun _ => κ) →
    ∃ (g : Oracles) (wd : Party (trio 1) → Vals) (key : KeyInfo), (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      (∀ n < 5, ∀ j, lq g mk0 univ (keepK T δ r N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ r N)) n j ≠ .fail) ∧
      (∀ j, ∃ m ≤ 5, ∃ sh, Ask.store key sh ∈
        (lateAt g mk0 univ (keepK T δ r N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ r N)) m j).1) ∧
      (∀ j, ∃ m ≤ 5, Ask.report key ∈ (lateAt g mk0 univ (keepK T δ r N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ r N)) m j).1) ∧
      key.committee = 0)

theorem key_values_alg (planned : Planned) (hS : Shifts) (h : KeyAlg) :
    ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key := by
  obtain ⟨sg, δ, r, hsg, hδ, hn, ha, hg, hl⟩ := h
  obtain ⟨T, N, κ, hT, hE⟩ := key_early_of' planned hS sg hsg δ hδ r hn ha hg
  obtain ⟨g, wd, key, hwd, hnf, hst, hre, hh⟩ := hl T N κ hT hE
  exact ⟨g, T, δ, r, N, fun _ => κ, wd, 5, key, hE, key_late_of' hwd hnf hst hre hh⟩

def keyR : ℕ → Broadcast (trio 1) := fun n => if n = 0 then { nonces := fun j => .inl j.val } else {}

theorem key_alg_of (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) (hgate : ∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n)
    (δ : Row → ℕ → Pair) (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (hfits : ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals), (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      (∀ j, ∃ c1, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1) ∧
      (∀ j, ∃ oa, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 2 j).2 = some oa) ∧
      (∀ j c1, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
        ∃ c3, fit (trio 1).point mk0.parties mk0.f
          (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 ∧
          KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
            (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1)) :
    KeyAlg := by
  refine ⟨sg, δ, keyR, hsg, hδ, fun j => ⟨rfl, fun j' i h => ?_⟩, rfl, fun t htm T hT => ?_, fun T N κ hT hE => ?_⟩
  · simp only [keyR, if_true, Sum.inl.injEq] at h; subst h; exact j'.2
  · exact program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (hgate n h1 h2)
  · obtain ⟨g, wd, hwd, h1, h2, h3⟩ := hfits T N κ hT hE
    have hnf := nofail_of g h1 h2 h3
    obtain ⟨key, hst, hre, hh⟩ := stores_of_nofail g hnf
    exact ⟨g, wd, key, hwd, hnf, hst, hre, hh⟩
end MoulinMajority.Witness
