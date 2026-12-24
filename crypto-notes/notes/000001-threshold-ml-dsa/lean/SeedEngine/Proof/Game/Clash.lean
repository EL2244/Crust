import SeedEngine.Proof.Game.ClashTools
/-! The chance of a clash. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

theorem encard_biUnion_le_mul {ι β : Type} {D : Set ι} (hD : D.Finite) (f : ι → Set β) {w : ℕ∞} (hf : ∀ i, (f i).encard ≤ w) :
    (⋃ i ∈ D, f i).encard ≤ D.encard * w := by
  induction D, hD using Set.Finite.induction_on with
  | empty => simp
  | @insert a D ha _ ih =>
    rw [Set.biUnion_insert, Set.encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (Set.encard_union_le _ _).trans (add_le_add (hf a) ih)

theorem encard_holds (hX : X.Ok M) (z : G.Hash) : (holds X z).encard ≤ X.width := by
  have two : (2 : ℕ∞) ≤ X.width := by exact_mod_cast hX.two
  cases z with
  | name x =>
    rcases h : X.parse x with _ | y
    · simp [holds, h]
    · have e : holds X (.name x) = ↑y.fields := by ext g; simp [holds, h]
      rw [e, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (hX.good x y h).2
  | chain r g e => exact (Set.encard_singleton g).le.trans (one_le_two.trans two)
  | coin rid b o => exact (Set.encard_singleton rid).le.trans (one_le_two.trans two)
  | link g j i h a =>
    exact ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; exact one_add_one_eq_two.le)).trans two

/-- The digests that the calls of a table hold or give. -/
def met (X : G.Profile) (T : Tb G) : Set G.Dg :=
  ⋃ z ∈ Tab.dom T, holds X z ∪ {g | ∃ a, T z = some a ∧ gives z a = some g}

theorem encard_met (hX : X.Ok M) {T : Tb G} {n : ℕ} (h : Tab.size T ≤ n) : (met X T).encard ≤ (n * (1 + X.width) : ℕ) := by
  refine (encard_biUnion_le_mul (Set.finite_of_encard_le_coe h) _ (w := (1 + X.width : ℕ)) fun z => ?_).trans ?_
  · refine (Set.encard_union_le _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    refine add_le_add (Set.encard_le_one_iff.2 ?_) (encard_holds hX z)
    rintro g g' ⟨a, e, i⟩ ⟨a', e', i'⟩
    rw [e, Option.some.injEq] at e'
    subst e'
    exact Option.some.inj (i.symm.trans i')
  · rw [Nat.cast_mul]
    exact mul_le_mul_left h _

/-- A new answer gives a digest in a set of `k` digests with chance at most `k / |Dg|`. -/
theorem mean_gives (z : G.Hash) (S : Set G.Dg) (k : ℕ) (h : S.encard ≤ k) :
    mean (Hash.law G z) (fun a => ind (∃ g, gives z a = some g ∧ g ∈ S)) ≤ k / Fintype.card G.Dg := by
  cases z with
  | name x => simpa [gives, Hash.law] using mean_unif_set S k h
  | chain r g e =>
    show mean (unif (G.Dg × G.Coins × G.Tail)) _ ≤ _
    rw [mean_unif_prod]
    simpa [gives] using mean_unif_set S k h
  | coin rid b o => simp [gives]
  | link g j i d a =>
    show mean (unif (G.Dg × G.K.Λ)) _ ≤ _
    rw [mean_unif_prod]
    simpa [gives] using mean_unif_set S k h

theorem mean_clash_step (hX : X.Ok M) {T : Tb G} {n : ℕ} (h : Tab.size T ≤ n) (z : G.Hash) :
    mean (ro (Hash.law G) z T) (fun r => ind (Clash X T z r.1)) ≤ ((n + 1) * (1 + X.width) : ℕ) / Fintype.card G.Dg := by
  rcases o : T z with _ | a
  · rw [ro_none _ o, mean_map]
    refine le_trans (mean_ind_mono _ fun a _ c => ?_) (mean_gives z (met X T ∪ holds X z) _ ?_)
    · obtain ⟨-, g, e, c⟩ := c
      refine ⟨g, e, ?_⟩
      rcases c with ⟨z', a', e', i⟩ | ⟨z', c | rfl, i⟩
      · exact .inl (Set.mem_biUnion (show z' ∈ Tab.dom T by simp [Tab.dom, e']) (.inr ⟨a', e', i⟩))
      · exact .inl (Set.mem_biUnion (show z' ∈ Tab.dom T from c) (.inl i))
      · exact .inr i
    · refine (Set.encard_union_le _ _).trans ((add_le_add (encard_met hX h) (encard_holds hX z)).trans ?_)
      rw [← Nat.cast_add, Nat.cast_le]
      nlinarith
  · rw [ro_some _ o, mean_pure, ind_neg fun c => by simp [Clash, o] at c]
    exact zero_le

/-- The flag, and a share `δ` for each step that is left. -/
def clashLeft (δ : ℝ≥0∞) (Q N : ℕ) (bad : Prop) (calls drawn : ℕ) : ℝ≥0∞ :=
  if calls ≤ Q ∧ drawn ≤ N then ind bad + (Q - calls + (N - drawn) : ℕ) * δ else 0

theorem clashLeft_mean {β : Type} (l : PMF β) {δ : ℝ≥0∞} {Q N c d c' d' : ℕ} {b : Prop} {E : β → Prop} (hc : c ≤ c') (hd : d ≤ d')
    (h : c' + d' = c + d + 1) (hE : c' ≤ Q ∧ d' ≤ N → mean l (fun a => ind (E a)) ≤ δ) :
    mean l (fun a => clashLeft δ Q N (b ∨ E a) c' d') ≤ clashLeft δ Q N b c d := by
  unfold clashLeft
  by_cases k : c' ≤ Q ∧ d' ≤ N
  · simp only [if_pos k, if_pos (⟨by omega, by omega⟩ : c ≤ Q ∧ d ≤ N)]
    rw [mean_add_const, show Q - c + (N - d) = 1 + (Q - c' + (N - d')) by omega, Nat.cast_add 1, add_mul, ← add_assoc,
      Nat.cast_one, one_mul]
    refine add_le_add ((mean_ind_or_le _ _ _).trans ?_) le_rfl
    rw [mean_const]
    exact add_le_add le_rfl (hE k)
  · simp only [if_neg k, mean_const]
    exact zero_le

theorem clashLeft_step (hX : X.Ok M) (Q N : ℕ) {δ : ℝ≥0∞} (hδ : δ = ((1 + X.width) * Q + N : ℕ) / Fintype.card G.Dg) (c : Low G)
    (s : Tape G) (hs : s.Fit X) : mean (tape X c s) (fun r => clashLeft δ Q N r.2.bad r.2.calls r.2.drawn) ≤
      clashLeft δ Q N s.bad s.calls s.drawn := by
  cases c with
  | hash z =>
    refine le_trans (le_of_eq ?_) (clashLeft_mean (ro (Hash.law G) z s.tab) (E := fun r => Clash X s.tab z r.1)
      (c' := s.calls + 1) (d' := s.drawn) (by omega) le_rfl (by omega) fun k => (mean_clash_step hX hs.size z).trans ?_)
    · rw [← s.tick_calls z, ← s.tick_drawn z]
      exact mean_map _ _ _
    · rw [hδ]
      gcongr
      nlinarith [k.1]
  | salt =>
    refine le_trans (le_of_eq (mean_map _ _ _)) (clashLeft_mean (unif G.Dg)
      (E := fun g => g ∈ s.salts ∨ ∃ z, s.tab z ≠ none ∧ g ∈ holds X z)
      (c' := s.calls) (d' := s.drawn + 1) le_rfl (by omega) (by omega) fun k => ?_)
    rw [hδ]
    refine le_trans (mean_ind_mono _ fun g _ c => ?_) (mean_unif_set (s.salts ∪ met X s.tab) _ ?_)
    · rcases c with c | ⟨z, c, i⟩
      exacts [.inl c, .inr (Set.mem_biUnion (show z ∈ Tab.dom s.tab from c) (.inl i))]
    · refine (Set.encard_union_le _ _).trans ((add_le_add hs.salts (encard_met hX hs.size)).trans ?_)
      rw [← Nat.cast_add, Nat.cast_le]
      nlinarith [k.1, k.2]
  | mark t =>
    refine mean_le _ fun r hr => ?_
    rw [mem_tape_mark hr]
    split_ifs
    exacts [le_rfl, le_rfl]
  | seen z => exact mean_le _ fun r hr => by rw [mem_tape_seen hr]

theorem clash (hX : X.Ok M) {α : Type} (p : Prog (Low G) Low.Ans α) (Q N : ℕ) :
    mean (lawWith (tape X) p Tape.first) (fun r => ind (r.2.bad ∧
      r.2.names + r.2.chains + r.2.links + r.2.coins ≤ Q ∧ r.2.drawn ≤ N)) ≤
      3 * ((1 + X.width) * Q + N : ℕ) ^ 2 / Fintype.card G.Dg := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0∞, δ = ((1 + X.width) * Q + N : ℕ) / Fintype.card G.Dg := ⟨_, rfl⟩
  have key := mean_lawWith_le_potential (h := tape X)
    (Ψ := fun s => if s.Fit X then clashLeft δ Q N s.bad s.calls s.drawn else ⊤) (fun c s => by
      by_cases hs : s.Fit X
      · rw [if_pos hs]
        exact (mean_mono _ fun r hr => (if_pos (tape_fit c s hs r hr)).le).trans (clashLeft_step hX Q N hδ c s hs)
      · rw [if_neg hs]; exact le_top) p Tape.first
  rw [if_pos Tape.fit_first] at key
  refine le_trans (mean_mono _ fun r hr => ?_) (key.trans ?_)
  · rw [if_pos (run_fit p Tape.fit_first r hr)]
    by_cases h : r.2.bad ∧ r.2.names + r.2.chains + r.2.links + r.2.coins ≤ Q ∧ r.2.drawn ≤ N
    · rw [clashLeft, if_pos (show r.2.calls ≤ Q ∧ r.2.drawn ≤ N from h.2), ind_pos h, ind_pos h.1]; exact le_self_add
    · rw [ind_neg h]; exact zero_le
  · have e : clashLeft δ Q N (Tape.first : Tape G).bad (Tape.first : Tape G).calls (Tape.first : Tape G).drawn =
        (Q + N : ℕ) * δ := by simp [clashLeft, Tape.first, Tape.calls]
    rw [e, hδ, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    exact_mod_cast (by nlinarith [Nat.zero_le (X.width * Q), Nat.zero_le ((1 + X.width) * Q + N)] :
      (Q + N) * ((1 + X.width) * Q + N) ≤ 3 * ((1 + X.width) * Q + N) ^ 2)

end SeedEngine.Proof.Game
