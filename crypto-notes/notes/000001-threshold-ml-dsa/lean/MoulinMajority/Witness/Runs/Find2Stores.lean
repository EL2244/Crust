import MoulinMajority.Witness.Runs.Find2Quad
import MoulinMajority.Witness.Runs.KeyLate
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable (g : Oracles)

abbrev mkq : Task quad := .keygen 0

theorem stores_of_nofailC {T : Table quad} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ}
    {κ : Party quad → PrepResult quad} {wd : Party quad → Vals}
    (hnofail : ∀ n < 5, ∀ j ∈ hon mkq, lq g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) n j ≠ .fail) :
    ∃ key : KeyInfo, (∀ j ∈ hon mkq, ∃ m ≤ 5, ∃ sh, Ask.store key sh ∈
        (lateAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) m j).1) ∧
      (∀ j ∈ hon mkq, ∃ m ≤ 5, Ask.report key ∈ (lateAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) m j).1) ∧
      key.committee = 0 := by
  have hw : ∀ n j, lateAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) n j =
      walkLog g (keyQ mkq (D mkq T δ r N) j)
        ((List.range n).map fun m => heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) m j) :=
    fun n j => lateAt_walk g mkq (hon mkq) _ _ j n
  have hnf : ∀ n < 5, ∀ j ∈ hon mkq, (walkLog g (keyQ mkq (D mkq T δ r N) j)
      ((List.range n).map fun m => heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) m j)).2 ≠ .fail :=
    fun n hn j hj => by rw [← hw]; exact hnofail n hn j hj
  set γ := fun m j => heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) m j with hγ
  have e0 : ∀ i j, γ 0 i = γ 0 j := heard_same g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 0
    (not_spread_key g mkq (hon mkq) (keepC T δ r N κ wd) (D mkq T δ r N) 0 rfl)
  have e1 : ∀ i j, γ 1 i = γ 1 j := heard_same g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 1
    (not_spread_key g mkq (hon mkq) (keepC T δ r N κ wd) (D mkq T δ r N) 1 rfl)
  have e3 : ∀ i j, γ 3 i = γ 3 j := heard_same g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 3
    (not_spread_key g mkq (hon mkq) (keepC T δ r N κ wd) (D mkq T δ r N) 3 rfl)
  have hfit1 : ∀ j ∈ hon mkq, ∃ c1, fit quad.point mkq.parties mkq.f (γ 1 j).2 = some c1 := fun j hj =>
    fit_one_of g mkq _ j (γ 0 j) (γ 1 j) (by simpa [List.range_succ] using hnf 2 (by norm_num) j hj)
  have hfit2 : ∀ j ∈ hon mkq, ∃ oa, fit quad.point mkq.parties mkq.f (γ 2 j).2 = some oa := fun j hj => by
    obtain ⟨c1, h1⟩ := hfit1 j hj
    exact fit_two_of g mkq _ j (γ 0 j) (γ 1 j) (γ 2 j) h1 (by simpa [List.range_succ] using hnf 3 (by norm_num) j hj)
  let i₀ : Party quad := ⟨1, by decide⟩
  have hi₀ : i₀ ∈ hon mkq := by
    exact mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, by rw [show quad.corrupt = {⟨0, by decide⟩} from rfl]; decide⟩
  obtain ⟨c1, h1⟩ := hfit1 i₀ hi₀
  obtain ⟨oa, ha⟩ := hfit2 i₀ hi₀
  have hnf4 : ∀ j ∈ hon mkq, (walkLog g (keyQ mkq (D mkq T δ r N) j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j]).2 ≠ .fail := fun j hj => by
    simpa [List.range_succ] using hnf 4 (by norm_num) j hj
  obtain ⟨key, sh, hlog, hhome⟩ := walk_four_store g mkq _ i₀ (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 3 i₀) h1 ha (hnf4 i₀ hi₀)
  have hsame : ∀ j ∈ hon mkq, walkLog g (keyQ mkq (D mkq T δ r N) j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j] =
      walkLog g (keyQ mkq (D mkq T δ r N) i₀) [γ 0 i₀, γ 1 i₀, γ 2 i₀, γ 3 i₀] := fun j hj => by
    obtain ⟨ob, hb⟩ := hfit2 j hj
    rw [e0 j i₀, e1 j i₀, e3 j i₀]
    exact (walk_four_eq g mkq _ i₀ j (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 2 j) (γ 3 i₀) h1 ha hb).symm
  refine ⟨key, fun j hj => ⟨4, by norm_num, sh, ?_⟩, fun j hj => ⟨5, le_rfl, ?_⟩, hhome⟩
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    rw [hsame j hj, hlog]; exact List.mem_singleton_self _
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    obtain ⟨c1j, h1j⟩ := hfit1 j hj
    obtain ⟨oaj, haj⟩ := hfit2 j hj
    rw [walk_five_report g mkq _ j (γ 0 j) (γ 1 j) (γ 2 j) (γ 3 j) (γ 4 j) h1j haj ((congrArg Prod.fst (hsame j hj)).trans hlog) (hnf4 j hj)]
    exact List.mem_singleton_self _

def QuadAlgebra2 : Prop := ∃ (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad),
  (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task quad, t = .keygen 0 → ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ProgramSure t (own' t T δ)) ∧
  ∀ (N : ℕ) (κ : PrepResult quad), KeyEarlyC T δ r N (fun _ => κ) → ∃ (g : Oracles) (wd : Party quad → Vals),
    (∀ z, g z ∈ (Ora.law z).support) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
    ∀ n < 5, ∀ j ∈ hon (Task.keygen 0 : Task quad), lq g (.keygen 0) (hon (Task.keygen 0 : Task quad))
      (keepC T δ r N (fun _ => κ) wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) n j ≠ .fail

theorem quadAlgebra_of (h : QuadAlgebra2) : QuadAlgebra := by
  obtain ⟨T, δ, r, hT, hδ, hn, ha, hv, hl⟩ := h
  refine ⟨T, δ, r, hT, hδ, hn, ha, hv, fun N κ he => ?_⟩
  obtain ⟨g, wd, hg, hwd, hnf⟩ := hl N κ he
  obtain ⟨key, hst, hrep, hh⟩ := stores_of_nofailC g hnf
  exact ⟨g, wd, key, hg, hwd, hnf, hst, hrep, hh⟩

theorem nofail_ofC {T : Table quad} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ}
    {κ : Party quad → PrepResult quad} {wd : Party quad → Vals}
    (hfit1 : ∀ j ∈ hon mkq, ∃ c1, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 1 j).2 = some c1)
    (hfit2 : ∀ j ∈ hon mkq, ∃ oa, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 2 j).2 = some oa)
    (hfit3 : ∀ j ∈ hon mkq, ∀ c1, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 1 j).2 = some c1 →
      ∃ c3, fit quad.point mkq.parties mkq.f (heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 3 j).2 = some c3 ∧
        KeyReq g mkq (D mkq T δ r N) c1 c3 (heardAt g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) 0 j).1) :
    ∀ n < 5, ∀ j ∈ hon mkq, lq g mkq (hon mkq) (keepC T δ r N κ wd) (keyQ mkq (D mkq T δ r N)) n j ≠ .fail := by
  intro n hn j hj
  interval_cases n
  · obtain ⟨m, k, h, -⟩ := lq_zero_fly g mkq (hon mkq) (keepC T δ r N κ wd) (D mkq T δ r N) j
    rw [h]; simp
  · obtain ⟨m, k, h, -⟩ := lq_one_fly g mkq (hon mkq) (keepC T δ r N κ wd) (D mkq T δ r N) j
    rw [h]; simp
  · show (lateAt g mkq (hon mkq) _ _ 2 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j hj
    simpa [List.range_succ] using walk_two_fly g mkq (D mkq T δ r N) j _ _ h1
  · show (lateAt g mkq (hon mkq) _ _ 3 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j hj
    obtain ⟨oa, ha⟩ := hfit2 j hj
    simpa [List.range_succ] using walk_three_fly g mkq (D mkq T δ r N) j _ _ _ h1 ha
  · show (lateAt g mkq (hon mkq) _ _ 4 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j hj
    obtain ⟨oa, ha⟩ := hfit2 j hj
    obtain ⟨c3, h3, hreq⟩ := hfit3 j hj c1 h1
    simpa [List.range_succ] using walk_four_fly g mkq (D mkq T δ r N) j _ _ _ _ h1 ha h3 hreq

theorem ora_law_all (g : Oracles) : ∀ z, g z ∈ (Ora.law z).support := by
  intro z; cases z <;> exact PMF.mem_support_uniformOfFintype _

def QuadAlgebra3 : Prop := ∃ (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad),
  (∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0) ∧
  (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
  (∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3) ∧ (r 2).audited = ∅ ∧
  (∀ t : Task quad, t = .keygen 0 → ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ProgramSure t (own' t T δ)) ∧
  ∀ (N : ℕ) (κ : PrepResult quad), KeyEarlyC T δ r N (fun _ => κ) → ∃ (g : Oracles) (wd : Party quad → Vals),
    (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
    (∀ j ∈ hon mkq, ∃ c1, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (keyQ mkq (D mkq T δ r N)) 1 j).2 = some c1) ∧
    (∀ j ∈ hon mkq, ∃ oa, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (keyQ mkq (D mkq T δ r N)) 2 j).2 = some oa) ∧
    ∀ j ∈ hon mkq, ∀ c1, fit quad.point mkq.parties mkq.f
      (heardAt g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (keyQ mkq (D mkq T δ r N)) 1 j).2 = some c1 →
      ∃ c3, fit quad.point mkq.parties mkq.f (heardAt g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (keyQ mkq (D mkq T δ r N)) 3 j).2
        = some c3 ∧ KeyReq g mkq (D mkq T δ r N) c1 c3
          (heardAt g mkq (hon mkq) (keepC T δ r N (fun _ => κ) wd) (keyQ mkq (D mkq T δ r N)) 0 j).1

theorem quadAlgebra2_of (h : QuadAlgebra3) : QuadAlgebra2 := by
  obtain ⟨T, δ, r, hT, hδ, hn, ha, hv, hl⟩ := h
  refine ⟨T, δ, r, hT, hδ, hn, ha, hv, fun N κ he => ?_⟩
  obtain ⟨g, wd, hwd, h1, h2, h3⟩ := hl N κ he
  exact ⟨g, wd, ora_law_all g, hwd, nofail_ofC g h1 h2 h3⟩
end MoulinMajority.Witness
