import Faest.Proof.ProbWP
import Faest.Proof.ProbAtMost
/-! One-sided simulation (identical until bad) and potential arguments. -/
namespace Faest
open Prog
variable {m : Nat} {α β α' β' σ τ ι : Type} {S : Sig}

/-- `p₁` is dominated by `p₂` along `R`, except where `p₂` ends in `bad`. -/
def SimLe (R : α → β → Prop) (bad : β → Prop) (p₁ : Prog Sig.empty α) (p₂ : Prog Sig.empty β) : Prop :=
  ∀ (f₁ : α → Rat) (f₂ : β → Rat), (∀ a, 0 ≤ f₁ a ∧ f₁ a ≤ 1) → (∀ b, 0 ≤ f₂ b ∧ f₂ b ≤ 1) →
    (∀ a b, R a b → f₁ a ≤ f₂ b) → (∀ b, bad b → f₂ b = 1) → p₁.expect f₁ ≤ p₂.expect f₂

theorem SimLe.pure {R : α → β → Prop} {bad} {a b} (h : R a b) : SimLe R bad (.pure a) (.pure b) := fun _ _ _ _ hR _ => hR a b h
theorem SimLe.of_bad {R : α → β → Prop} {bad} (p₁ : Prog Sig.empty α) {p₂} (h : All bad p₂) :
    SimLe R bad p₁ p₂ := by
  intro f₁ f₂ h1 _ _ hb
  exact Rat.le_trans (expect_le p₁ fun a => (h1 a).2)
    (le_expect_on h fun b hbad => by rw [hb b hbad]; exact Rat.le_refl)
theorem SimLe.mono {R R' : α → β → Prop} {bad bad' : β → Prop} {p₁ p₂} (h : SimLe R bad p₁ p₂)
    (hR : ∀ a b, R a b → R' a b ∨ bad' b) (hb : ∀ b, bad b → bad' b) : SimLe R' bad' p₁ p₂ := by
  intro f₁ f₂ h1 h2 hr hbad
  refine h f₁ f₂ h1 h2 (fun a b hab => ?_) fun b hb' => hbad b (hb b hb')
  rcases hR a b hab with h' | h'
  · exact hr a b h'
  · rw [hbad b h']; exact (h1 a).2
/-- Supports may be added to the relation. -/
theorem SimLe.and_all {R : α → β → Prop} {bad : β → Prop} {p₁ p₂} (h : SimLe R bad p₁ p₂) {P Q}
    (hP : All P p₁) (hQ : All Q p₂) : SimLe (fun a b => R a b ∧ P a ∧ Q b) bad p₁ p₂ := by
  classical
  intro f₁ f₂ h1 h2 hr hbad
  have e1 : p₁.expect f₁ = p₁.expect fun a => if P a then f₁ a else 0 :=
    expect_congr_on hP fun a ha => by simp [ha]
  have e2 : p₂.expect f₂ = p₂.expect fun b => if Q b then f₂ b else 1 :=
    expect_congr_on hQ fun a ha => by simp [ha]
  rw [e1, e2]
  apply h
  · intro a; have := h1 a; split <;> grind
  · intro b; have := h2 b; split <;> grind
  · intro a b hab
    have := h1 a; have := h2 b; have := hr a b
    split <;> split <;> grind
  · intro b hb; have := hbad b hb; split <;> grind
theorem SimLe.bind {R : α → β → Prop} {bad} {R' : α' → β' → Prop} {bad'} {p₁ p₂}
    {g₁ : α → Prog Sig.empty α'} {g₂ : β → Prog Sig.empty β'} (h : SimLe R bad p₁ p₂)
    (hg : ∀ a b, R a b → SimLe R' bad' (g₁ a) (g₂ b)) (hb : ∀ b, bad b → All bad' (g₂ b)) :
    SimLe R' bad' (p₁.bind g₁) (p₂.bind g₂) := by
  intro f₁ f₂ h1 h2 hr hbad
  rw [expect_bind, expect_bind]
  apply h
  · exact fun a => ⟨expect_nonneg _ fun x => (h1 x).1, expect_le _ fun x => (h1 x).2⟩
  · exact fun a => ⟨expect_nonneg _ fun x => (h2 x).1, expect_le _ fun x => (h2 x).2⟩
  · exact fun a b hab => hg a b hab f₁ f₂ h1 h2 hr hbad
  · intro b hb'
    rw [expect_congr_on (g := fun _ => 1) (hb b hb') hbad, expect_const]
theorem SimLe.trans_eq {R : α → β → Prop} {bad} {p₁ p₁' : Prog Sig.empty α} {p₂ p₂' : Prog Sig.empty β}
    (h : SimLe R bad p₁ p₂) (h₁ : ∀ f, p₁'.expect f = p₁.expect f) (h₂ : ∀ f, p₂'.expect f = p₂.expect f) :
    SimLe R bad p₁' p₂' := by
  intro f₁ f₂ h1 h2 hr hbad
  rw [h₁, h₂]; exact h f₁ f₂ h1 h2 hr hbad
/-- The fundamental lemma for two handlers. -/
theorem SimLe.simulate {h₁ : Handler S Sig.empty σ} {h₂ : Handler S Sig.empty τ} {R : σ → τ → Prop}
    {bad : τ → Prop} (hbad : ∀ q t, bad t → All (fun r => bad r.2) (h₂ q t))
    (hstep : ∀ q s t, R s t → ¬bad t →
      SimLe (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fun y => bad y.2) (h₁ q s) (h₂ q t))
    (A : Prog S α) {s t} (hst : R s t) :
    SimLe (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fun y => bad y.2) (A.simulate h₁ s) (A.simulate h₂ t) := by
  have habs : ∀ (B : Prog S α) t, bad t → All (fun y => bad y.2) (B.simulate h₂ t) :=
    fun B t ht => all_simulate hbad B ht
  induction A generalizing s t with
  | pure a => exact SimLe.pure ⟨rfl, hst⟩
  | unif n k ih =>
    intro f₁ f₂ h1 h2 hr hb
    simp only [simulate_unif, expect_unif]
    exact avg_mono fun i => ih i hst f₁ f₂ h1 h2 hr hb
  | query q k ih =>
    by_cases ht : bad t
    · exact SimLe.of_bad _ (habs _ t ht)
    · simp only [simulate_query]
      refine (hstep q s t hst ht).bind (fun x y hxy => ?_) fun y hy => habs _ _ hy
      rw [hxy.1]; exact ih y.1 hxy.2
theorem SimLe.ind_le {R : α → β → Prop} {bad} {p₁ p₂} (h : SimLe R bad p₁ p₂) {P : α → Prop} {Q : β → Prop}
    (hR : ∀ a b, R a b → P a → Q b) (hb : ∀ b, bad b → Q b) :
    p₁.expect (fun a => ind (P a)) ≤ p₂.expect fun b => ind (Q b) := h _ _ (fun _ => ⟨ind_nonneg _, ind_le_one _⟩) (fun _ => ⟨ind_nonneg _, ind_le_one _⟩)
    (fun a b hab => ind_mono (hR a b hab)) fun b hb' => ind_true (hb b hb')
/-- Handlers with equal distributions (on states satisfying an invariant) give equal runs. -/
theorem expect_simulate_congr {h₁ h₂ : Handler S Sig.empty σ} {I : σ → Prop}
    (hI : ∀ q s, I s → All (fun r => I r.2) (h₁ q s))
    (he : ∀ q s f, I s → (h₁ q s).expect f = (h₂ q s).expect f) (A : Prog S α) {s} (hs : I s) (f) :
    (A.simulate h₁ s).expect f = (A.simulate h₂ s).expect f := by
  induction A generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif]; exact avg_congr fun i => ih i hs
  | query q k ih =>
    simp only [simulate_query, expect_bind]
    rw [← he q s _ hs]
    exact expect_congr_on (hI q s hs) fun r hr => ih r.1 hr

/-! ### Potentials -/
/-- Remaining budgets after query `q`. -/
def decBudget (cls : ι → S.Q → Bool) (q : S.Q) (n : ι → Nat) : ι → Nat := fun i => if cls i q then n i - 1 else n i

theorem potential_simulate {h : Handler S Sig.empty σ} (L : List ι) (cls : ι → S.Q → Bool) (ε : ι → Rat)
    (hε : ∀ i, 0 ≤ ε i) (I : σ → (ι → Nat) → Prop) (Φ : σ → Rat)
    (hI : ∀ q s n, I s n → (∀ i, cls i q → 1 ≤ n i) → All (fun r => I r.2 (decBudget cls q n)) (h q s))
    (hΦ : ∀ q s n, I s n → (∀ i, cls i q → 1 ≤ n i) →
      (h q s).expect (fun r => Φ r.2) ≤ Φ s + lsum L fun i => if cls i q then ε i else 0)
    {A : Prog S α} {n : ι → Nat} (hA : ∀ i, AtMost (cls i) A (n i)) {s} (hs : I s n) :
    (A.simulate h s).expect (fun r => Φ r.2) ≤ Φ s + lsum L fun i => n i * ε i := by
  induction A generalizing s n with
  | pure a =>
    have : 0 ≤ lsum L fun i => (n i : Rat) * ε i :=
      lsum_nonneg fun i _ => Rat.mul_nonneg Rat.natCast_nonneg (hε i)
    simp only [simulate_pure, expect_pure]; grind
  | unif j k ih =>
    simp only [simulate_unif, expect_unif]; exact avg_le fun i => ih i (fun x => hA x i) hs
  | query q k ih =>
    have hA' := fun i => atMost_query.1 (hA i)
    have h1 : ∀ i, cls i q → 1 ≤ n i := fun i => (hA' i).1
    simp only [simulate_query, expect_bind]
    have h2 := expect_mono_on (hI q s n hs h1)
      (g := fun r => Φ r.2 + lsum L fun i => (decBudget cls q n i : Nat) * ε i)
      fun r hr => ih r.1 (n := decBudget cls q n) (fun i => (hA' i).2 r.1) hr
    refine Rat.le_trans h2 ?_
    rw [expect_add, expect_const]
    have h3 := hΦ q s n hs h1
    have h4 : (lsum L fun i => if cls i q then ε i else 0) +
        (lsum L fun i => (decBudget cls q n i : Nat) * ε i) = lsum L fun i => n i * ε i := by
      rw [← lsum_add]
      apply lsum_congr; intro i _
      by_cases hq : cls i q
      · have := h1 i hq
        obtain ⟨t, ht⟩ : ∃ t, n i = t + 1 := ⟨n i - 1, by omega⟩
        simp only [decBudget, hq, ht, ite_true, Nat.add_sub_cancel]; push_cast; grind
      · simp [decBudget, hq]
    grind
theorem budget_simulate {S' : Sig} {h : Handler S S' σ} (cls : ι → S.Q → Bool) (I : σ → (ι → Nat) → Prop)
    (hI : ∀ q s n, I s n → (∀ i, cls i q → 1 ≤ n i) → All (fun r => I r.2 (decBudget cls q n)) (h q s))
    {A : Prog S α} {n : ι → Nat} (hA : ∀ i, AtMost (cls i) A (n i)) {s} (hs : I s n) :
    All (fun r => ∃ n', I r.2 n') (A.simulate h s) := by
  induction A generalizing s n with
  | pure a => exact ⟨n, hs⟩
  | unif j k ih => exact fun i => ih i (fun x => hA x i) hs
  | query q k ih =>
    have hA' := fun i => atMost_query.1 (hA i)
    exact (hI q s n hs fun i => (hA' i).1).bind fun r hr =>
      ih r.1 (n := decBudget cls q n) (fun i => (hA' i).2 r.1) hr
/-- The same for a handler into the random oracle; the state includes the cache. -/
theorem potential_wp {h : Handler S (RO m) σ} (L : List ι) (cls : ι → S.Q → Bool) (ε : ι → Rat)
    (hε : ∀ i, 0 ≤ ε i) (I : σ → Cache m → (ι → Nat) → Prop) (Φ : σ → Cache m → Rat)
    (hI : ∀ q s c n, I s c n → (∀ i, cls i q → 1 ≤ n i) →
      All (fun r => I r.1.2 r.2 (decBudget cls q n)) (run (h q s) c))
    (hΦ : ∀ q s c n, I s c n → (∀ i, cls i q → 1 ≤ n i) →
      wp (h q s) c (fun r => Φ r.1.2 r.2) ≤ Φ s c + lsum L fun i => if cls i q then ε i else 0)
    {A : Prog S α} {n : ι → Nat} (hA : ∀ i, AtMost (cls i) A (n i)) {s c} (hs : I s c n) :
    wp (A.simulate h s) c (fun r => Φ r.1.2 r.2) ≤ Φ s c + lsum L fun i => n i * ε i := by
  rw [wp_simulate]
  exact potential_simulate (h := comp h lazyRO) L cls ε hε (fun st n => I st.1 st.2 n)
    (fun st => Φ st.1 st.2)
    (fun q st n hi h1 => (all_comp h q st.1 st.2 _).2 (hI q st.1 st.2 n hi h1))
    (fun q st n hi h1 => by
      have := expect_comp h q st.1 st.2 (fun r => Φ r.2.1 r.2.2)
      exact this ▸ hΦ q st.1 st.2 n hi h1) hA (s := (s, c)) hs

def allTags : List Tag := [.H0, .H1, .H20, .H21, .H22, .H23, .H3, .H4, .H5, .H7, .Hlbl]
theorem atMost_false (p : Prog S α) (n : Nat) : AtMost (fun _ => false) p n := by
  induction p with
  | pure a => trivial
  | unif j k ih => exact ih
  | query q k ih => exact atMost_query.2 ⟨by simp, by simpa using ih⟩

theorem lsum_ite_eq [DecidableEq ι] {L : List ι} (hL : L.Nodup) (v : ι) (ε : ι → Rat) :
    (lsum L fun i => if v = i then ε i else 0) = if v ∈ L then ε v else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hL
    rw [lsum_cons, ih h2]
    by_cases h : v = i
    · subst h; simp [h1]
    · simp [h]

theorem count_cons (t : Tag) (q : Query) (a : BitVec m) (c : Cache m) :
    count t ((q, a) :: c) = count t c + if q.tag = t then 1 else 0 := by
  simp [count, List.countP_cons]

/-- Variant: only the tags in `L` need budgets; other fresh queries do not raise the potential. -/
theorem potential_ro' (L : List Tag) (hL : L.Nodup) (Φ : Cache m → Rat) (Q : Tag → Nat) (ε : Tag → Rat)
    (hε : ∀ t, 0 ≤ ε t)
    (hΦ : ∀ c q, KeysNodup c → c.lookup q = none → (∀ t ∈ L, count t c ≤ Q t) →
      (q.tag ∈ L → count q.tag c < Q q.tag) →
      avg (fun a => Φ ((q, a) :: c)) ≤ Φ c + if q.tag ∈ L then ε q.tag else 0)
    {p : Prog (RO m) α} {n : Tag → Nat} (hp : ∀ t ∈ L, AtMost (fun q : Query => q.tag = t) p (n t))
    {c} (hc : KeysNodup c) (hQ : ∀ t ∈ L, count t c + n t ≤ Q t) :
    wp p c (fun r => Φ r.2) ≤ Φ c + lsum L fun t => n t * ε t := by
  refine potential_simulate (S := RO m) (h := lazyRO) L (fun t q => decide (t ∈ L) && decide (q.tag = t)) ε hε
    (fun c n => KeysNodup c ∧ ∀ t ∈ L, count t c + n t ≤ Q t) Φ ?_ ?_ ?_ ⟨hc, hQ⟩
  · intro q c n ⟨hk, hn⟩ h1
    unfold lazyRO
    split
    · refine ⟨hk, fun t ht => ?_⟩
      have := hn t ht; simp only [decBudget]; split <;> omega
    · rename_i hq
      intro i
      refine ⟨hk.cons hq _, fun t ht => ?_⟩
      have h2 := hn t ht
      simp only [decBudget, count_cons]
      by_cases hqt : q.tag = t
      · have := h1 t (by simp [ht, hqt])
        simp only [ht, hqt, decide_true, Bool.and_self, ite_true]; omega
      · simpa [hqt] using h2
  · intro q c n ⟨hk, hn⟩ h1
    have e : (lsum L fun t => if (decide (t ∈ L) && decide (q.tag = t)) = true then ε t else 0) =
        if q.tag ∈ L then ε q.tag else 0 := by
      rw [← lsum_ite_eq hL]; exact lsum_congr fun t ht => by simp [ht]
    rw [e]
    unfold lazyRO
    split
    · have := hε q.tag
      simp only [expect_pure]; split <;> grind
    · rename_i hq
      simp only [expect_bind, expect_pure, expect_bits]
      refine hΦ c q hk hq (fun t ht => by have := hn t ht; omega) fun ht => ?_
      have := hn _ ht; have := h1 q.tag (by simp [ht]); omega
  · intro t
    by_cases ht : t ∈ L
    · simpa [ht] using hp t ht
    · simpa [ht] using atMost_false p (n t)

/-- Union bound over fresh oracle answers. `Q` bounds the number of cache entries per tag. -/
theorem potential_ro (Φ : Cache m → Rat) (Q : Tag → Nat) (ε : Tag → Rat) (hε : ∀ t, 0 ≤ ε t)
    (hΦ : ∀ c q, KeysNodup c → c.lookup q = none → (∀ t, count t c ≤ Q t) → count q.tag c < Q q.tag →
      avg (fun a => Φ ((q, a) :: c)) ≤ Φ c + ε q.tag)
    {p : Prog (RO m) α} {n : Tag → Nat} (hp : ∀ t, AtMost (fun q : Query => q.tag = t) p (n t))
    {c} (hc : KeysNodup c) (hQ : ∀ t, count t c + n t ≤ Q t) :
    wp p c (fun r => Φ r.2) ≤ Φ c + lsum allTags fun t => n t * ε t := by
  have hall : ∀ t : Tag, t ∈ allTags := fun t => by cases t <;> simp [allTags]
  exact potential_ro' allTags (by decide) Φ Q ε hε
    (fun c q hk hq h1 h2 => by
      simpa [hall] using hΦ c q hk hq (fun t => h1 t (hall t)) (h2 (hall _)))
    (fun t _ => hp t) hc fun t _ => hQ t

end Faest
