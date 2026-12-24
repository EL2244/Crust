import Faest.Proof.ProbBasic
/-! Query bounds. -/
namespace Faest
namespace Prog
variable {S S' : Sig} {α β σ ι : Type} {p : S.Q → Bool}

theorem atMost_query {q : S.Q} {k : S.R q → Prog S α} {n : Nat} :
    AtMost p (query q k) n ↔ (p q → 1 ≤ n) ∧ ∀ r, AtMost p (k r) (if p q then n - 1 else n) := by
  by_cases h : p q <;> simp [AtMost, h]
theorem atMost_unif {j : Nat} {k : Fin (j + 1) → Prog S α} {n : Nat} :
    AtMost p (unif j k) n ↔ ∀ i, AtMost p (k i) n := Iff.rfl

theorem AtMost.mono {a : Prog S α} {n n' : Nat} (h : AtMost p a n) (hn : n ≤ n') : AtMost p a n' := by
  induction a generalizing n n' with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i) hn
  | query q k ih =>
    rw [atMost_query] at h ⊢
    refine ⟨fun hq => Nat.le_trans (h.1 hq) hn, fun r => ih r (h.2 r) ?_⟩
    split <;> omega
@[simp] theorem atMost_pure (a : α) (n : Nat) : AtMost p (.pure a : Prog S α) n := trivial
theorem atMost_bits (k n : Nat) : AtMost p (bits k : Prog S _) n := fun _ => trivial
theorem atMost_ask (q : S.Q) : AtMost p (ask q) (if p q then 1 else 0) := by
  rw [ask, atMost_query]
  exact ⟨fun h => by simp [h], fun _ => trivial⟩
theorem AtMost.bind_on {P : α → Prop} {a : Prog S α} {f : α → Prog S β} {n m : Nat} (h : AtMost p a n)
    (hP : All P a) (hf : ∀ x, P x → AtMost p (f x) m) : AtMost p (a.bind f) (n + m) := by
  induction a generalizing n with
  | pure a => exact (hf a hP).mono (by omega)
  | unif j k ih => exact fun i => ih i (h i) (hP i)
  | query q k ih =>
    rw [query_bind, atMost_query]
    rw [atMost_query] at h
    refine ⟨fun hq => by have := h.1 hq; omega, fun r => (ih r (h.2 r) (hP r)).mono ?_⟩
    by_cases hq : p q
    · have := h.1 hq; simp [hq]; omega
    · simp [hq]
theorem AtMost.bind {a : Prog S α} {f : α → Prog S β} {n m : Nat} (h : AtMost p a n)
    (hf : ∀ x, AtMost p (f x) m) : AtMost p (a.bind f) (n + m) :=
  h.bind_on (P := fun _ => True) (all_of_forall (fun _ => trivial) _) fun x _ => hf x
theorem AtMost.map {a : Prog S α} {n : Nat} (h : AtMost p a n) (f : α → β) :
    AtMost p (a.bind fun x => .pure (f x)) n := h.bind (m := 0) fun _ => trivial
theorem atMost_mapList {f : α → Prog S β} {l : List α} {n : Nat} (h : ∀ x ∈ l, AtMost p (f x) n) :
    AtMost p (mapList f l) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine ((h a (by simp)).bind fun b => (ih fun x hx => h x (by simp [hx])).map _).mono ?_
    simp [Nat.succ_mul]; omega
theorem atMost_vec {a : Prog S α} {n : Nat} (h : AtMost p a n) (m : Nat) : AtMost p (vec a m) (m * n) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine (ih.bind fun v => h.map _).mono ?_
    simp [Nat.succ_mul]
/-- Sum of `c i` over the classes `i ∈ L`. -/
def nsum (L : List ι) (c : ι → Nat) : Nat := (L.map c).sum

theorem nsum_add_le {L : List ι} {a b c : ι → Nat} (h : ∀ i ∈ L, a i + b i ≤ c i) :
    nsum L a + nsum L b ≤ nsum L c := by
  induction L with
  | nil => simp [nsum]
  | cons i L ih =>
    have h1 := h i (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [nsum, List.map_cons, List.sum_cons] at h2 ⊢; omega

/-- A query in class `i` costs the handler at most `c i` queries (costs of several classes add up). -/
theorem atMost_simulate {p' : S'.Q → Bool} {h : Handler S S' σ} (L : List ι) (cls : ι → S.Q → Bool)
    (c n : ι → Nat) (hh : ∀ q s, AtMost p' (h q s) (nsum L fun i => if cls i q then c i else 0))
    {a : Prog S α} (ha : ∀ i ∈ L, AtMost (cls i) a (n i)) (s : σ) :
    AtMost p' (a.simulate h s) (nsum L fun i => c i * n i) := by
  induction a generalizing s n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i n (fun x hx => ha x hx i) s
  | query q k ih =>
    rw [simulate_query]
    have ha' := fun i hi => atMost_query.1 (ha i hi)
    refine ((hh q s).bind fun rs => ih rs.1 (fun i => if cls i q then n i - 1 else n i)
      (fun i hi => (ha' i hi).2 rs.1) rs.2).mono (nsum_add_le fun i hi => ?_)
    by_cases hq : cls i q
    · have := (ha' i hi).1 hq
      obtain ⟨t, ht⟩ : ∃ t, n i = t + 1 := ⟨n i - 1, by omega⟩
      simp [hq, ht, Nat.mul_succ]; omega
    · simp [hq]
theorem atMost_simulate₂ {p' : S'.Q → Bool} {h : Handler S S' σ} {p₁ p₂ : S.Q → Bool} {c₁ c₂ n₁ n₂ : Nat}
    (hh : ∀ q s, AtMost p' (h q s) ((if p₁ q then c₁ else 0) + (if p₂ q then c₂ else 0)))
    {a : Prog S α} (h₁ : AtMost p₁ a n₁) (h₂ : AtMost p₂ a n₂) (s : σ) :
    AtMost p' (a.simulate h s) (c₁ * n₁ + c₂ * n₂) := by
  have := atMost_simulate (h := h) (p' := p') [false, true] (fun b => if b then p₂ else p₁)
    (fun b => if b then c₂ else c₁) (fun b => if b then n₂ else n₁)
    (fun q s => by simpa [nsum] using hh q s) (a := a) (by simp [h₁, h₂]) s
  simpa [nsum] using this
theorem AtMost.lift {p' : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)}
    (hg : ∀ q, AtMost p' (g q) (if p q then 1 else 0)) {a : Prog S α} {n : Nat} (h : AtMost p a n) :
    AtMost p' (a.lift g) n := by
  induction a generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [lift_query]
    rw [atMost_query] at h
    refine ((hg q).bind fun r => ih r (h.2 r)).mono ?_
    by_cases hq : p q
    · have := h.1 hq; simp [hq]; omega
    · simp [hq]
theorem atMost_lift_zero {p' : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)}
    (hg : ∀ q, AtMost p' (g q) 0) (a : Prog S α) : AtMost p' (a.lift g) 0 := by
  induction a with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i
  | query q k ih => exact (hg q).bind (m := 0) ih

end Prog
end Faest
