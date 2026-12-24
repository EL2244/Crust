import Refine.MoulinMajorityFull.Proof.BatchEarlyFiveInit
import Refine.MoulinMajorityFull.Proof.BatchRunGameEnd
import Refine.MoulinMajorityFull.Proof.BatchRunSix
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.OpenFit
import MoulinMajority.Proof.Simulation.ShapeDigest
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem CircuitAt.land {m : Prog} {x : batch.Circuit} {K : ℕ} {e : ℕ → Fp} {made p : ℕ → Ys → ℕ → Fp}
    (h : CircuitAt m x K e made p) (s : List Fp) : CircuitAt (m.land s) x K e made p := by
  refine ⟨h.blocks, fun b hb => ?_, h.coins, fun i hi => ?_⟩
  · obtain ⟨a, l, hs⟩ := h.block b hb
    exact ⟨a.land s, l, hs.land s⟩
  · obtain ⟨B, Q, hB, hQ, hs⟩ := h.coin i hi
    exact ⟨B, Q, hB.land s, hQ.land s, hs⟩
theorem fourModel_more (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (K : ℕ) (r : Broadcast G) :
    let M := fourModel sz pts0 pt K r
    M.used = ∅ ∧ M.dealt = sizesDealt sz ∧ M.lists = [] ∧ M.wires = sizesDealt sz false + sizesDealt sz true + 1 ∧
      M.products = sz.signs.val ∧ M.first true = sizesDealt sz false ∧ M.one = sizesDealt sz false + sizesDealt sz true := by
  intro M
  have tsq : ∀ m : Prog, m.testSquares.used = m.used ∧ m.testSquares.dealt = m.dealt ∧ m.testSquares.lists = m.lists ∧
      m.testSquares.wires = m.wires ∧ m.testSquares.claims = m.claims := by
    intro m; unfold Prog.testSquares; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [M, fourModel, Prog.products, Prog.first, Prog.one]
  obtain ⟨a1, a2, a3, a4, a5⟩ := tsq ((afterTakes (startOf sz pts0 pt) (5632 * K)).land (landedSums sz.signs.val r))
  rw [a1, a2, a3, a4, a5]
  unfold afterTakes startOf
  split <;> simp [Prog.land, Prog.take, Prog.start, Function.comp_def]
theorem live_facts {t : MoulinMajority.Task G} {r : Broadcast G} (hk0 : t.slots = 0) (hc : r.audited.card = t.audits) (hw : r.audited ⊆ range t.candidates) :
    ((List.range (2 * t.attempts)).filter (· ∉ r.audited)).length = t.attempts ∧
      (∀ k < t.attempts, candidateOf t r k < 2 * t.attempts) ∧ ∀ k k', k < k' → k' < t.attempts → candidateOf t r k < candidateOf t r k' := by
  rw [audits_two hk0] at hc
  rw [cands_two hk0] at hw
  have len : ((List.range (2 * t.attempts)).filter (· ∉ r.audited)).length = t.attempts := by
    have a := List.length_eq_length_filter_add (l := List.range (2 * t.attempts)) (· ∉ r.audited)
    have b : ((List.range (2 * t.attempts)).filter fun y => !decide (y ∉ r.audited)).length = r.audited.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact congrArg _ (Finset.ext fun y => by simpa using fun u => Finset.mem_range.1 (hw u))
    rw [b, hc, List.length_range] at a; omega
  set l := (List.range (2 * t.attempts)).filter (· ∉ r.audited) with hl
  have sorted : l.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  refine ⟨len, fun k hk => ?_, fun k k' hkk hk' => ?_⟩
  · simp only [candidateOf, cands_two hk0, ← hl]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
  · simp only [candidateOf, cands_two hk0, ← hl]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.1 sorted _ _ _ _ hkk
theorem lw_wire {sz : dealt.Sizes} {pts0 : dealt.Points} {pt : Bool → ℕ → Fp} {K : ℕ} {t : MoulinMajority.Task G} {r3 : Broadcast G}
    {lw cx : program.Wires} {m7 : Prog}
    (hlwG : ∀ j < 2816 * K, (wv lw).get m7.lists j = (wv cx).get (fourModel sz pts0 pt K r3).lists (2816 * candidateOf t r3 (j / 2816) + j % 2816))
    (hcxV : wv cx = ((startOf sz pts0 pt).take true (5632 * K)).1) :
    ∀ j < 2816 * K, (wv lw).get m7.lists j = sizesDealt sz false + (2816 * candidateOf t r3 (j / 2816) + j % 2816) := by
  intro j hj
  rw [hlwG j hj, hcxV]
  unfold startOf
  split <;> simp [Prog.take, Prog.start, Prog.first, Wv.run, Wv.get]

theorem lw_room {sz : dealt.Sizes} {pts0 : dealt.Points} {pt : Bool → ℕ → Fp} {K : ℕ} {t : MoulinMajority.Task G} (hK : t.attempts = K)
    {r3 : Broadcast G} {lw : program.Wires} {c5 c7 : program.Program} {m7 : Prog} {n : ℕ}
    (hw : Went pt c5 (fourModel sz pts0 pt K r3) c7 m7 n)
    (hwire : ∀ j < 2816 * K, (wv lw).get m7.lists j = sizesDealt sz false + (2816 * candidateOf t r3 (j / 2816) + j % 2816))
    (hlive : (∀ k < t.attempts, candidateOf t r3 k < 2 * t.attempts) ∧ ∀ k k', k < k' → k' < t.attempts → candidateOf t r3 k < candidateOf t r3 k')
    (hkept : 5632 * K + 2816 ≤ sizesDealt sz true) (s : List Fp) :
    let m := m7.land s
    (∀ j < 2816 * K, (wv lw).get m.lists j < m.one ∧ (wv lw).get m.lists j ∉ m.used ∧
      ∀ b k, m.taken b ≤ k → k < m.dealt b → (wv lw).get m.lists j ≠ m.first b + k) ∧
    (∀ j < 2816 * K, ∀ j' < 2816 * K, (wv lw).get m.lists j = (wv lw).get m.lists j' → j = j') := by
  intro m
  obtain ⟨u0, d0, -, -, -, f0, o0⟩ := fourModel_more sz pts0 pt K r3
  obtain ⟨-, -, -, -, -, tt0, -⟩ := fourModel_facts sz pts0 pt K r3
  have hd7 : m7.dealt = sizesDealt sz := hw.grows.same.2.2.1.trans d0
  have htk : ∀ b, (fourModel sz pts0 pt K r3).taken b ≤ m7.taken b := hw.grows.taken
  have hf7 := hw.fine
  have hlists : m.lists = m7.lists := rfl
  have hidx : ∀ j < 2816 * K, 2816 * candidateOf t r3 (j / 2816) + j % 2816 < 5632 * K := by
    intro j hj
    have := hlive.1 (j / 2816) (by rw [hK]; omega)
    rw [hK] at this
    have : j % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    nlinarith
  refine ⟨fun j hj => ⟨?_, ?_, fun b k hk hk' => ?_⟩, fun j hj j' hj' e => ?_⟩
  · rw [hlists, hwire j hj]
    show _ < m7.one
    simp only [Prog.one, hd7]
    have := hidx j hj; omega
  · rw [hlists, hwire j hj]
    show _ ∉ m7.used
    intro hu
    rcases hw.grows.used _ hu with h | ⟨b, k, hk1, hk2, he⟩
    · rw [u0] at h; simp at h
    · have hidx' := hidx j hj
      cases b with
      | true =>
        rw [tt0] at hk1
        simp only [Prog.first, if_true, d0] at he ⊢
        have : (fourModel sz pts0 pt K r3).first true = sizesDealt sz false := f0
        simp only [Prog.first, if_true] at this
        rw [d0] at this
        omega
      | false =>
        have := hf7.taken false
        simp only [Prog.first, Bool.false_eq_true, if_false] at he
        rw [hd7] at this
        omega
  · rw [hlists, hwire j hj]
    have hidx' := hidx j hj
    show _ ≠ m7.first b + k
    have hb : m.taken b = m7.taken b := rfl
    have hdb : m.dealt b = m7.dealt b := rfl
    rw [hb] at hk; rw [hdb, hd7] at hk'
    cases b with
    | true =>
      have := htk true
      rw [tt0] at this
      simp only [Prog.first, if_true, hd7]
      omega
    | false =>
      simp only [Prog.first]
      simp at hk' ⊢
      omega
  · rw [hlists, hwire j hj, hwire j' hj'] at e
    have a : 2816 * candidateOf t r3 (j / 2816) + j % 2816 = 2816 * candidateOf t r3 (j' / 2816) + j' % 2816 := by omega
    have m1 : j % 2816 = j' % 2816 := by omega
    have m2 : candidateOf t r3 (j / 2816) = candidateOf t r3 (j' / 2816) := by omega
    have q : j / 2816 = j' / 2816 := by
      rcases lt_trichotomy (j / 2816) (j' / 2816) with h | h | h
      · have := hlive.2 _ _ h (by rw [hK]; omega); omega
      · exact h
      · have := hlive.2 _ _ h (by rw [hK]; omega); omega
    omega
theorem batching_first_claims (r : Row) (kept e : ℕ → Fp) {K : ℕ} (hK : 0 < K / 4) (live : ℕ → ℕ) :
    ∀ c ∈ (batchingC r kept e K live).first, c.pairs.length = 1 ∧ c.mask = some false := by
  have tflies : ∀ n (x y : ℕ → Fp), (mulShared n x y : Program Fp (ℕ → Fp)).Flies := by
    intro n x y; unfold mulShared maskedOpen openRelations; exact trivial
  have tfirst : ∀ n (x y : ℕ → Fp), ∀ c ∈ (mulShared n x y : Program Fp (ℕ → Fp)).first, c.pairs.length = 1 ∧ c.mask = some false := by
    intro n x y c hc
    unfold mulShared maskedOpen at hc
    rw [Program.first_map] at hc
    unfold openRelations at hc
    simp only [Program.first, List.mem_map, List.mem_range] at hc
    obtain ⟨a, -, rfl⟩ := hc
    simp
  rw [(batching_first r kept e hK live).2]
  intro c hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨q, ⟨b, -, rfl⟩, hq⟩ | ⟨q, ⟨i, -, rfl⟩, hq⟩
  · unfold nonceBlock at hq
    rw [((tflies _ _ _).bind _).2.1] at hq
    exact tfirst _ _ _ c hq
  · unfold MoulinMajority.paired at hq
    exact tfirst _ _ _ c hq

theorem masksAt_plain (pts : Bool → ℕ → Fp) : ∀ (c : List (Relation Fp)) (n : Bool → ℕ), (∀ x ∈ c, x.mask = some false) →
    (masksAt pts c n).2 = fun b => if b then n true else n false + c.length
  | [], n, _ => by funext b; cases b <;> simp [masksAt]
  | x :: c, n, h => by
    have hx := h x (by simp)
    rw [masksAt]
    simp only [hx]
    rw [masksAt_plain pts c _ fun y hy => h y (by simp [hy])]
    funext b; cases b <;> simp; omega
theorem run_room {sz : dealt.Sizes} {pts0 : dealt.Points} {pt : Bool → ℕ → Fp} {K : ℕ} {t : MoulinMajority.Task G} {S₀ : Finset (Party G)}
    {kr : KeyInfo} (htb : t = .batch S₀ kr K) (hK : K % 4 = 0 ∧ 0 < K ∧ K ≤ 32) (hsz : SizesIs sz t.plan) {r3 : Broadcast G}
    {c5 c7 : program.Program} {m7 : Prog} {ys : Ys} {row : Row} {kept : ℕ → Fp} {lv : ℕ → ℕ} {q : Program Fp (Outputs Fp)}
    (hw : Went pt c5 (fourModel sz pts0 pt K r3) c7 m7 (2816 * K + newRoom K))
    (hst : Steps pt ys (fourModel sz pts0 pt K r3) m7
      [batchingC row kept ((fourModel sz pts0 pt K r3).sign pt) K lv] [q]) (s : List Fp) :
    let m := m7.land s
    m.count = 65852 * K ∧ m.products = 65852 * K ∧ m.taken false = 65852 * K ∧ m.taken true = 5632 * K + 2816 ∧
      RunRoom m K := by
  intro m
  have hsg : sz.signs.val = 62716 * K := by rw [hsz.1, htb]; rfl
  have hms : sz.masks.val = 3981 * K := by rw [hsz.2.1, htb]; rfl
  have hkp : sz.kept.val = 6130 * K + 2816 := by rw [hsz.2.2.1, htb]; rfl
  obtain ⟨-, hcl, hld, hct, htf, htt, -⟩ := fourModel_facts sz pts0 pt K r3
  obtain ⟨u0, d0, l0, w0, p0, f0, o0⟩ := fourModel_more sz pts0 pt K r3
  obtain ⟨hlive, hb, -⟩ := steps_one.1 hst
  have hK4 : 0 < K / 4 := by omega
  have hfc := first_count row kept ((fourModel sz pts0 pt K r3).sign pt) hK.1 hK.2.1 lv
  have hcl1 := batching_first_claims row kept ((fourModel sz pts0 pt K r3).sign pt) hK4 lv
  have hcount : m7.count = 65852 * K := by rw [hb.count, hfc, hct, hsg]; ring
  have hprod : m7.products = 65852 * K := by
    rw [products_boards hb, p0, hsg]
    have : ((batchingC row kept ((fourModel sz pts0 pt K r3).sign pt) K lv).first.map (·.pairs.length)) =
        List.replicate (3136 * K) 1 := by
      rw [List.eq_replicate_iff]; exact ⟨by rw [List.length_map, hfc], fun a ha => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact (hcl1 c hc).1⟩
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]; ring
  have htk := hb.2
  rw [masksAt_plain pt _ _ fun c hc => (hcl1 c hc).2] at htk
  have htf7 : m7.taken false = 65852 * K := by rw [htk]; simp [htf, hfc, hsg]; ring
  have htt7 : m7.taken true = 5632 * K + 2816 := by rw [htk]; simp [htt]
  have hd7 : m7.dealt = sizesDealt sz := hw.grows.same.2.2.1.trans d0
  have hwires : m7.wires ≤ sizesDealt sz false + sizesDealt sz true + 1 + (2816 * K + newRoom K) := by
    have := hw.grows.wires.2; rw [w0] at this; exact this
  have hlists : m7.lists.length ≤ 2816 * K + newRoom K := by
    have := hw.grows.lists.2; rw [l0] at this; simpa using this
  have hnr : newRoom K ≤ 21000 * K := by unfold newRoom; omega
  have sdf : sizesDealt sz false = 66697 * K := by simp [sizesDealt, hsg, hms]; ring
  have sdt : sizesDealt sz true = 6130 * K + 2816 := by simp [sizesDealt, hkp]
  refine ⟨hcount, hprod, htf7, htt7, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, fun j hj hu => ?_⟩⟩
  · show m7.wires + _ < _; rw [sdf, sdt] at hwires; omega
  · show m7.lists.length + _ < _; omega
  · show m7.count + _ < _; rw [hcount]; omega
  · show m7.products + _ < _; rw [hprod]; omega
  · show m7.taken false + _ ≤ m7.dealt false; rw [htf7, hd7, sdf]; omega
  · show m7.taken true + _ ≤ m7.dealt true; rw [htt7, hd7, sdt]; omega
  · change _ ∈ m7.used at hu
    rcases hw.grows.used _ hu with h | ⟨b, k, hk1, hk2, he⟩
    · rw [u0] at h; simp at h
    · cases b with
      | true => rw [htt, ← htt7] at hk1; omega
      | false =>
        simp only [Prog.first, Bool.false_eq_true, if_false, if_true] at he
        have e1 : m.dealt false = 66697 * K := by show m7.dealt false = _; rw [hd7, sdf]
        have e2 : m.taken true = 5632 * K + 2816 := htt7
        have : m7.taken false ≤ m7.dealt false := hw.fine.taken false
        rw [hd7, sdf] at this
        omega
theorem endOf_m {pts : Bool → ℕ → Fp} {K : ℕ} {live : ℕ → ℕ} {c5 a6 c6 c10 a11 c11 : ℕ} {ys : Ys} {o' : Outputs Fp}
    (h : endOf pts K live c5 a6 c6 c10 a11 c11 ys = .done o') : ∀ k < 2816, o'.shared .keyMask k = pts true (5632 * K + k) := by
  unfold endOf stageEnd at h
  split_ifs at h
  injection h with h
  subst h
  intro k hk
  simp [outsOf, below, after, hk]
end Refine.MoulinMajorityFull.Batch
