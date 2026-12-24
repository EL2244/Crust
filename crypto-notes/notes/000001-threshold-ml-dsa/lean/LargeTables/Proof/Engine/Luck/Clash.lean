import LargeTables.Proof.Engine.Luck.Mean

/-! The chance of a clash. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}

theorem encard_biUnion_le_mul {ι β : Type} {D : Set ι} (hD : D.Finite) (f : ι → Set β) {w : ℕ∞} (hf : ∀ i, (f i).encard ≤ w) :
    (⋃ i ∈ D, f i).encard ≤ D.encard * w := by
  induction D, hD using Set.Finite.induction_on with
  | empty => simp
  | @insert a D ha _ ih =>
    rw [Set.biUnion_insert, Set.encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (Set.encard_union_le _ _).trans (add_le_add (hf a) ih)
theorem encard_holds (hM : 1 ≤ Fintype.card G.H) (z : G.Hash) : (holds X z).encard ≤ Fintype.card G.H := by
  have one : (1 : ℕ∞) ≤ Fintype.card G.H := by exact_mod_cast hM
  cases z with
  | name x =>
    rcases h : X x with _ | y
    · simp [holds, h]
    · have e : holds X (.name x) = y.salt '' Set.univ := by ext g; simp [holds, h]
      rw [e]; exact (Set.encard_image_le _ _).trans (by simp)
  | chain r g e => exact (Set.encard_singleton g).le.trans one
  | form g => exact (Set.encard_singleton g).le.trans one
/-- The digests that the calls of a table hold or give. -/
def met (X : G.Profile) (T : Tab (Hash.Ans G)) : Set G.Dg := ⋃ z ∈ Tab.dom T, holds X z ∪ {g | ∃ a, T z = some a ∧ gives z a = some g}
theorem encard_met (hM : 1 ≤ Fintype.card G.H) {T : Tab (Hash.Ans G)} {n : ℕ} (h : Tab.size T ≤ n) :
    (met X T).encard ≤ (n * (1 + Fintype.card G.H) : ℕ) := by
  refine (encard_biUnion_le_mul (Set.finite_of_encard_le_coe h) _ (w := (1 + Fintype.card G.H : ℕ)) fun z => ?_).trans ?_
  · refine (Set.encard_union_le _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    refine add_le_add (Set.encard_le_one_iff.2 ?_) (encard_holds hM z)
    rintro g g' ⟨a, e, i⟩ ⟨a', e', i'⟩
    rw [e, Option.some.injEq] at e'
    subst e'
    exact Option.some.inj (i.symm.trans i')
  · rw [Nat.cast_mul]
    exact mul_le_mul_left h _
theorem mean_gives (z : G.Hash) (S : Set G.Dg) (k : ℕ) (h : S.encard ≤ k) :
    mean (Hash.law G z) (fun a => ind (∃ g, gives z a = some g ∧ g ∈ S)) ≤ k / Fintype.card G.Dg := by
  cases z with
  | name x => simpa [gives, Hash.law] using mean_unif_set S k h
  | chain r g e =>
    show mean (unif (G.Dg × G.Coins)) _ ≤ _
    rw [mean_unif_prod]
    simpa [gives] using mean_unif_set S k h
  | form g => simp [gives]
theorem mean_clash_step (hM : 1 ≤ Fintype.card G.H) {T : Tab (Hash.Ans G)} {n : ℕ} (h : Tab.size T ≤ n) (z : G.Hash) :
    mean (ro (Hash.law G) z T) (fun r => ind (Clash X T z r.1)) ≤ ((n + 1) * (1 + Fintype.card G.H) : ℕ) / Fintype.card G.Dg := by
  rcases o : T z with _ | a
  · rw [ro_none _ o, mean_map]
    refine le_trans (mean_ind_mono _ fun a _ c => ?_) (mean_gives z (met X T ∪ holds X z) _ ?_)
    · obtain ⟨-, g, e, c⟩ := c
      refine ⟨g, e, ?_⟩
      rcases c with ⟨z', a', e', i⟩ | ⟨z', c | rfl, i⟩
      · exact .inl (Set.mem_biUnion (show z' ∈ Tab.dom T by simp [Tab.dom, e']) (.inr ⟨a', e', i⟩))
      · exact .inl (Set.mem_biUnion (show z' ∈ Tab.dom T from c) (.inl i))
      · exact .inr i
    · refine (Set.encard_union_le _ _).trans ((add_le_add (encard_met hM h) (encard_holds hM z)).trans ?_)
      rw [← Nat.cast_add, Nat.cast_le]
      nlinarith
  · rw [ro_some _ o, mean_pure, ind_neg fun c => by simp [Clash, o] at c]
    exact zero_le

/-- Sizes of the table and of the set of salts, within the budgets. -/
def Within (Q N m n : ℕ) (s : Pub G) : Prop := ∃ a b : ℕ, Tab.size s.tab ≤ a ∧ s.drawn.encard ≤ b ∧ a + m ≤ Q ∧ b + n ≤ N
theorem mean_or {β : Type} (l : PMF β) (b : Prop) (E : β → Prop) (x δ : ℝ≥0∞) (h : mean l (fun a => ind (E a)) ≤ δ) :
    mean l (fun a => ind (b ∨ E a) + x) ≤ ind b + (δ + x) := by
  rw [mean_add_const, ← add_assoc]
  exact add_le_add ((mean_ind_or_le _ _ _).trans (by rw [mean_const]; exact add_le_add le_rfl h)) le_rfl

theorem stepClash : StepClash := by
  intro G C C' X η g α A N hN
  have hM : 1 ≤ Fintype.card G.H := by have := g.ok.holders; omega
  set Q := N.calls
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0∞, δ = (N.all G : ℕ) / Fintype.card G.Dg := ⟨_, rfl⟩
  have all : N.all G = (1 + Fintype.card G.H) * Q + N.salts := rfl
  refine avg_le C C' X A (fun _ z => ind z.clash) fun ω => ?_
  refine (budget (fun m n (s : Pub G × Log G) => if Reach C C' X s.1 s.2 ∧ Within Q N.salts m n s.1 then ind s.1.clash + (m + n : ℕ) * δ else ⊤)
    (fun s => ind s.1.clash) (fun c s m n hm hn => ?_) (fun m n s => ?_) (calls_hashes hN) (calls_salts hN) ({}, [])).trans ?_
  · split_ifs with hs
    swap; · exact le_top
    obtain ⟨hs, a, b, ha, hb, am, bn⟩ := hs
    set m' := m - (hashes c).toNat
    set n' := n - (salts c).toNat
    let Φ : Draw G → ℝ≥0∞ := fun
      | .hash z r => if hashes c then ind (s.1.clash ∨ Clash X s.1.tab z r) + (m' + n' : ℕ) * δ else ⊤
      | .salt r => if salts c then ind (s.1.clash ∨ r ∈ s.1.drawn ∨ ∃ z, s.1.tab z ≠ none ∧ r ∈ holds X z) + (m' + n' : ℕ) * δ else ⊤
      | _ => ind s.1.clash + (m' + n' : ℕ) * δ
    have less : ind s.1.clash + (m' + n' : ℕ) * δ ≤ ind s.1.clash + (m + n : ℕ) * δ := by gcongr <;> omega
    have one (h : m' + n' + 1 ≤ m + n) : ind s.1.clash + (δ + (m' + n' : ℕ) * δ) ≤ ind s.1.clash + (m + n : ℕ) * δ := by
      rw [← one_add_mul]; gcongr; exact_mod_cast (by omega : 1 + (m' + n') ≤ m + n)
    refine mean_host ω c hs (Φ := Φ) (Ψ := fun s => if Reach C C' X s.1 s.2 ∧ Within Q N.salts m' n' s.1 then ind s.1.clash + (m' + n' : ℕ) * δ else ⊤)
      (fun d s' τ' r st => ?_) ⟨less, fun hc z => ?_, fun hc => ?_, fun _ _ _ => (mean_const _ _).le.trans less⟩
    · have quiet (l : s'.tab = s.1.tab ∧ s'.drawn = s.1.drawn ∧ (s'.clash ↔ s.1.clash)) :
          (if Reach C C' X s' τ' ∧ Within Q N.salts m' n' s' then ind s'.clash + (m' + n' : ℕ) * δ else ⊤) ≤ ind s.1.clash + (m' + n' : ℕ) * δ := by
        rw [if_pos ⟨r, a, b, l.1 ▸ ha, l.2.1 ▸ hb, by omega, by omega⟩, ind_congr l.2.2]
      cases d with
      | quiet => exact quiet st.1
      | note => exact quiet st.1
      | hash z v =>
        simp only [Φ]
        by_cases hc : hashes c
        · obtain ⟨l₁, -, l₂, l₃⟩ := st.1
          have : (hashes c).toNat = 1 := by simp [hc]
          rw [if_pos hc, if_pos ⟨r, a + 1, b, by rw [l₁]; exact (Tab.size_update_le ..).trans (by push_cast; gcongr), l₂ ▸ hb, by omega, by omega⟩,
            ind_congr l₃]
        · rw [if_neg hc]; exact le_top
      | salt v =>
        simp only [Φ]
        by_cases hc : salts c
        · obtain ⟨l₁, l₂, l₃⟩ := st.1
          have : (salts c).toNat = 1 := by simp [hc]
          rw [if_pos hc, if_pos ⟨r, a, b + 1, l₁ ▸ ha, by rw [l₂]; exact (Set.encard_insert_le ..).trans (by push_cast; gcongr), by omega, by omega⟩,
            ind_congr l₃]
        · rw [if_neg hc]; exact le_top
    · have : (hashes c).toNat = 1 := by simp [hc]
      simp only [Φ, if_pos hc]
      refine (mean_or _ _ _ _ δ ((mean_clash_step hM ha z).trans ?_)).trans (one (by omega))
      rw [hδ, all]; gcongr; nlinarith
    · have : (salts c).toNat = 1 := by simp [hc]
      simp only [Φ, if_pos hc]
      refine (mean_or _ _ _ _ δ ?_).trans (one (by omega))
      rw [hδ]
      refine le_trans (mean_ind_mono _ fun g _ c => ?_) (mean_unif_set (s.1.drawn ∪ met X s.1.tab) _ ?_)
      · rcases c with c | ⟨z, c, i⟩
        exacts [.inl c, .inr (Set.mem_biUnion (show z ∈ Tab.dom s.1.tab from c) (.inl i))]
      · refine (Set.encard_union_le _ _).trans ((add_le_add hb (encard_met hM ha)).trans ?_)
        rw [← Nat.cast_add, Nat.cast_le, all]
        nlinarith
  · split_ifs; exacts [le_self_add, le_top]
  · rw [if_pos ⟨.start, 0, 0, by simp [Tab.size, Tab.dom], by simp, by omega, by omega⟩, ind_neg id, zero_add, hδ, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    exact_mod_cast (by rw [all]; nlinarith [Nat.zero_le (Fintype.card G.H * Q), Nat.zero_le ((1 + Fintype.card G.H) * Q + N.salts)] :
      (Q + N.salts) * N.all G ≤ 3 * N.all G ^ 2)

end LargeTables.Engine.Luck
