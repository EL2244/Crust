import Mathlib
set_option linter.unusedSectionVars false
/-! Merges with explicit defects (Proposition 5(e)). A record (d1,d2;d) is accepted exactly when
d1 + d2 - d ∈ Df. It serves as a union or as a quotient, and double-and-add moves the name of a
singleton by any combination ∑ c j • (e j - e0). -/
open Pointwise
namespace Slack

variable {ι A : Type*} [AddCommGroup A]

/-- Derivations: the first index counts accepted records, the list holds the named multisets. -/
inductive Der (D : Multiset ι → A) (Df : Set A) (n : ℕ) : ℕ → List (Multiset ι × A) → Prop
  | start : Der D Df n 0 []
  | single {m L} (i : ι) : Der D Df n m L → Der D Df n m (({i}, D {i}) :: L)
  | union {m L S1 S2 d1 d2 d} : Der D Df n m L → (S1, d1) ∈ L → (S2, d2) ∈ L →
      Multiset.card (S1 + S2) ≤ n → d1 + d2 - d ∈ Df → Der D Df n (m + 1) ((S1 + S2, d) :: L)
  | quot {m L S1 S2 d1 d2 d} : Der D Df n m L → (S1 + S2, d) ∈ L → (S2, d2) ∈ L →
      d1 + d2 - d ∈ Df → Der D Df n (m + 1) ((S1, d1) :: L)

variable {D : Multiset ι → A} {Df : Set A} {n : ℕ}

/-- Two records double the offset of a singleton name. -/
theorem double {m : ℕ} {L : List (Multiset ι × A)} {i : ι} {δ e0 : A} (hn : 2 ≤ n)
    (he0 : e0 ∈ Df) (hL : Der D Df n m L) (h1 : ({i}, D {i} + δ) ∈ L) (h0 : ({i}, D {i}) ∈ L) :
    ∃ L', Der D Df n (m + 2) L' ∧ L ⊆ L' ∧ ({i}, D {i} + 2 • δ) ∈ L' := by
  have hc : Multiset.card ({i} + {i} : Multiset ι) ≤ n := by
    rw [Multiset.card_add, Multiset.card_singleton]; omega
  have a := Der.union (d := D {i} + δ + (D {i} + δ) - e0) hL h1 h1 hc
    (by convert he0 using 1; abel)
  have b := Der.quot (d1 := D {i} + 2 • δ) a List.mem_cons_self (List.mem_cons_of_mem _ h0)
    (by convert he0 using 1; abel)
  exact ⟨_, b, fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), List.mem_cons_self⟩

/-- Two records add e - e0 to the offset of a singleton name. -/
theorem addStep {m : ℕ} {L : List (Multiset ι × A)} {i : ι} {δ e0 e : A} (hn : 2 ≤ n)
    (he0 : e0 ∈ Df) (he : e ∈ Df) (hL : Der D Df n m L) (h1 : ({i}, D {i} + δ) ∈ L)
    (h0 : ({i}, D {i}) ∈ L) :
    ∃ L', Der D Df n (m + 2) L' ∧ L ⊆ L' ∧ ({i}, D {i} + (δ + (e - e0))) ∈ L' := by
  have hc : Multiset.card ({i} + {i} : Multiset ι) ≤ n := by
    rw [Multiset.card_add, Multiset.card_singleton]; omega
  have a := Der.union (d := D {i} + δ + D {i} - e0) hL h1 h0 hc
    (by convert he0 using 1; abel)
  have b := Der.quot (d1 := D {i} + (δ + (e - e0))) a List.mem_cons_self
    (List.mem_cons_of_mem _ h0) (by convert he using 1; abel)
  exact ⟨_, b, fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), List.mem_cons_self⟩

/-- Repeated add steps along a list of defects. -/
theorem addList {i : ι} {e0 : A} (hn : 2 ≤ n) (he0 : e0 ∈ Df) (es : List A)
    (hes : ∀ e ∈ es, e ∈ Df) {m : ℕ} {L : List (Multiset ι × A)} {δ : A}
    (hL : Der D Df n m L) (h1 : ({i}, D {i} + δ) ∈ L) (h0 : ({i}, D {i}) ∈ L) :
    ∃ m' L', m' ≤ m + 2 * es.length ∧ Der D Df n m' L' ∧ ({i}, D {i}) ∈ L' ∧
      ({i}, D {i} + (δ + (es.map (· - e0)).sum)) ∈ L' := by
  induction es generalizing m L δ with
  | nil => exact ⟨m, L, by simp, hL, h0, by simpa using h1⟩
  | cons e es ih =>
    obtain ⟨L1, hL1, hsub, h2⟩ := addStep hn he0 (hes e List.mem_cons_self) hL h1 h0
    obtain ⟨m', L', hm, hL', h0', h3⟩ :=
      ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) hL1 h2 (hsub h0)
    refine ⟨m', L', by simp only [List.length_cons]; omega, hL', h0', ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [add_assoc δ] at h3
    exact h3

/-- Shift with the honest singleton name kept in the list. -/
theorem shiftAux {e0 : A} {r : ℕ} (hn : 2 ≤ n) (he0 : e0 ∈ Df) (i : ι) (e : Fin r → A)
    (he : ∀ j, e j ∈ Df) (k : ℕ) : ∀ c : Fin r → ℕ, (∀ j, c j < 2 ^ k) →
    ∃ m L, m ≤ 2 * (r + 1) * k ∧ Der D Df n m L ∧ ({i}, D {i}) ∈ L ∧
      ({i}, D {i} + ∑ j, c j • (e j - e0)) ∈ L := by
  induction k with
  | zero =>
    intro c hc
    have h : ∀ j, c j = 0 := fun j => by have := hc j; rw [pow_zero] at this; omega
    refine ⟨0, _, le_refl _, Der.single i Der.start, List.mem_cons_self, ?_⟩
    simp [h]
  | succ k ih =>
    intro c hc
    obtain ⟨m, L, hm, hL, h0, h1⟩ := ih (fun j => c j / 2)
      (fun j => by have := hc j; rw [pow_succ] at this; omega)
    obtain ⟨L2, hL2, hsub, h2⟩ := double hn he0 hL h1 h0
    obtain ⟨es, hes_def⟩ : ∃ es, es = List.ofFn (fun j => if c j % 2 = 1 then e j else e0) :=
      ⟨_, rfl⟩
    have hes : ∀ x ∈ es, x ∈ Df := by
      intro x hx
      rw [hes_def, List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      split_ifs
      exacts [he j, he0]
    obtain ⟨m', L', hm', hL', h0', h3⟩ := addList hn he0 es hes hL2 h2 (hsub h0)
    refine ⟨m', L', ?_, hL', h0', ?_⟩
    · have hlen : es.length = r := by simp [hes_def]
      rw [hlen] at hm'
      nlinarith
    · have key : ∑ j, c j • (e j - e0) =
          2 • ∑ j, (c j / 2) • (e j - e0) + (es.map (· - e0)).sum := by
        rw [hes_def, List.map_ofFn, List.sum_ofFn, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← Nat.div_add_mod (c j) 2]
        rw [add_smul, smul_smul]
        congr 1
        simp only [Function.comp_apply]
        rcases Nat.mod_two_eq_zero_or_one (c j) with h | h <;> simp [h]
      rw [key]
      exact h3

/-- Proposition 5(e): at most 2(r+1)k records give a singleton the offset ∑ c j • (e j - e0). -/
theorem shift {e0 : A} {r k : ℕ} (hn : 2 ≤ n) (he0 : e0 ∈ Df) (i : ι) (e : Fin r → A)
    (he : ∀ j, e j ∈ Df) (c : Fin r → ℕ) (hc : ∀ j, c j < 2 ^ k) :
    ∃ m L, m ≤ 2 * (r + 1) * k ∧ Der D Df n m L ∧ ({i}, D {i} + ∑ j, c j • (e j - e0)) ∈ L := by
  obtain ⟨m, L, hm, hL, -, h⟩ := shiftAux hn he0 i e he k c hc
  exact ⟨m, L, hm, hL, h⟩

/-- The defect of an honest union of two nonempty multisets of total size at most n is allowed. -/
def Complete (D : Multiset ι → A) (Df : Set A) (n : ℕ) : Prop :=
  ∀ S1 S2 : Multiset ι, S1 ≠ 0 → S2 ≠ 0 → Multiset.card (S1 + S2) ≤ n →
    D S1 + D S2 - D (S1 + S2) ∈ Df

/-- The additive digest y(S) = ∑ S_i (D {i} - e0). -/
def y (D : Multiset ι → A) (e0 : A) (S : Multiset ι) : A := (S.map fun i => D {i} - e0).sum

/-- The digest y as a sum of singleton names minus a multiple of e0. -/
theorem y_eq (D : Multiset ι → A) (e0 : A) (s : Multiset ι) :
    y D e0 s = (s.map fun x => D {x}).sum - Multiset.card s • e0 := by
  refine Multiset.induction_on s ?_ fun a s ih => ?_
  · simp [y]
  · simp only [y] at ih ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, succ_nsmul]
    abel

/-- Uniting singletons one at a time with honest defects keeps track of the name offset. -/
theorem extend (hD : Complete D Df n) (l : List ι) : ∀ (l' : List ι) {m : ℕ}
    {L : List (Multiset ι × A)} {T T' : Multiset ι} {d : A},
    l.length = l'.length → Der D Df n m L → (T, d) ∈ L → T ≠ 0 → T' ≠ 0 →
    Multiset.card T = Multiset.card T' → Multiset.card T + l.length ≤ n →
    ∃ L' d', Der D Df n (m + l.length) L' ∧ (T + (l : Multiset ι), d') ∈ L' ∧
      d' - D (T' + (l' : Multiset ι)) =
        d - D T' + (l.map fun x => D {x}).sum - (l'.map fun x => D {x}).sum := by
  induction l with
  | nil =>
    intro l' m L T T' d hlen hL hT _ _ _ _
    cases l' with
    | nil => exact ⟨L, d, hL, by simpa using hT, by simp⟩
    | cons _ _ => simp at hlen
  | cons x l ih =>
    intro l' m L T T' d hlen hL hT hT0 hT'0 hc hcn
    cases l' with
    | nil => simp at hlen
    | cons x' l' =>
      have hcn' : Multiset.card T + 1 ≤ n := by simp only [List.length_cons] at hcn; omega
      have hf : D T' + D {x'} - D (T' + {x'}) ∈ Df := hD T' {x'} hT'0
        (Multiset.singleton_ne_zero x')
        (by rw [Multiset.card_add, Multiset.card_singleton, ← hc]; exact hcn')
      have hcard : Multiset.card (T + {x}) ≤ n := by
        rw [Multiset.card_add, Multiset.card_singleton]; exact hcn'
      have a := Der.union (d := d + D {x} - (D T' + D {x'} - D (T' + {x'})))
        (Der.single x hL) (List.mem_cons_of_mem _ hT) List.mem_cons_self hcard
        (by convert hf using 1; abel)
      obtain ⟨L', d', hL', hmem, heq⟩ := ih l' (T := T + {x}) (T' := T' + {x'})
        (by simpa using hlen) a List.mem_cons_self
        (Multiset.card_pos.mp (by rw [Multiset.card_add, Multiset.card_singleton]; omega))
        (Multiset.card_pos.mp (by rw [Multiset.card_add, Multiset.card_singleton]; omega))
        (by simp only [Multiset.card_add, Multiset.card_singleton, hc])
        (by simp only [List.length_cons] at hcn
            rw [Multiset.card_add, Multiset.card_singleton]; omega)
      have e1 : ((x :: l : List ι) : Multiset ι) = {x} + (l : Multiset ι) := by
        rfl
      have e2 : ((x' :: l' : List ι) : Multiset ι) = {x'} + (l' : Multiset ι) := by
        rfl
      refine ⟨L', d', ?_, ?_, ?_⟩
      · rw [List.length_cons, show m + (l.length + 1) = m + 1 + l.length by omega]; exact hL'
      · rw [e1, ← add_assoc]; exact hmem
      · rw [e2, ← add_assoc, heq]
        simp only [List.map_cons, List.sum_cons]
        abel

/-- Proposition 5(e): n + 2(r+1)k accepted records give S the name D S'. -/
theorem rename {e0 : A} {r k : ℕ} {S S' : Multiset ι} (hn : 2 ≤ n) (hD : Complete D Df n)
    (he0 : e0 ∈ Df) (e : Fin r → A) (he : ∀ j, e j ∈ Df) (c : Fin r → ℕ)
    (hc : ∀ j, c j < 2 ^ k) (hcard : Multiset.card S = Multiset.card S')
    (hpos : 0 < Multiset.card S) (hSn : Multiset.card S ≤ n)
    (hy : y D e0 S' - y D e0 S = ∑ j, c j • (e j - e0)) :
    ∃ m L, m ≤ n + 2 * (r + 1) * k ∧ Der D Df n m L ∧ (S, D S') ∈ L := by
  classical
  obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨i', hi'⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [← hcard]; exact hpos)
  obtain ⟨m, L, hm, hL, h1⟩ := shift (D := D) hn he0 i e he c hc
  obtain ⟨l, hl⟩ : ∃ l : List ι, (l : Multiset ι) = S.erase i := ⟨_, Multiset.coe_toList _⟩
  obtain ⟨l', hl'⟩ : ∃ l : List ι, (l : Multiset ι) = S'.erase i' := ⟨_, Multiset.coe_toList _⟩
  have hS : {i} + (l : Multiset ι) = S := by
    rw [hl, Multiset.singleton_add, Multiset.cons_erase hi]
  have hS' : {i'} + (l' : Multiset ι) = S' := by
    rw [hl', Multiset.singleton_add, Multiset.cons_erase hi']
  have hQ : (S.map fun x => D {x}).sum = D {i} + (l.map fun x => D {x}).sum := by
    rw [← hS]; simp
  have hQ' : (S'.map fun x => D {x}).sum = D {i'} + (l'.map fun x => D {x}).sum := by
    rw [← hS']; simp
  have hcS : Multiset.card S = l.length + 1 := by
    rw [← hS, Multiset.card_add, Multiset.card_singleton, Multiset.coe_card]; omega
  have hcS' : Multiset.card S' = l'.length + 1 := by
    rw [← hS', Multiset.card_add, Multiset.card_singleton, Multiset.coe_card]; omega
  obtain ⟨L', d', hL', hmem, heq⟩ := extend hD l l' (T := {i}) (T' := {i'})
    (by omega) hL h1 (Multiset.singleton_ne_zero i) (Multiset.singleton_ne_zero i')
    (by simp) (by rw [Multiset.card_singleton]; omega)
  rw [hS] at hmem
  rw [hS'] at heq
  rw [y_eq, y_eq, hQ, hQ', hcard] at hy
  have hd : d' - D S' = 0 := by rw [heq, ← hy]; abel
  rw [sub_eq_zero] at hd
  rw [hd] at hmem
  exact ⟨_, L', by linarith, hL', hmem⟩

/-- With additive D and Df = {0}, every derived record (S, d) carries the honest name d = D S. -/
theorem der_exact (hadd : ∀ S1 S2, D (S1 + S2) = D S1 + D S2) (hDf : Df = {0}) {m : ℕ}
    {L : List (Multiset ι × A)} (hL : Der D Df n m L) : ∀ S d, (S, d) ∈ L → d = D S := by
  subst hDf
  induction hL with
  | start => intro T e h; simp at h
  | @single m L i hL ih =>
    intro T e h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · exact ih _ _ h
  | @union m L S1 S2 d1 d2 d hL h1 h2 hc hd ih =>
    intro T e h
    rw [Set.mem_singleton_iff, sub_eq_zero] at hd
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hadd, ← hd, ih _ _ h1, ih _ _ h2]
    · exact ih _ _ h
  | @quot m L S1 S2 d1 d2 d hL h1 h2 hd ih =>
    intro T e h
    rw [Set.mem_singleton_iff, sub_eq_zero] at hd
    have ha := ih _ _ h1
    have hb := ih _ _ h2
    rw [hadd] at ha
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ha, hb] at hd
      exact add_right_cancel hd
    · exact ih _ _ h

/-- A name modulo 5 that records whether `false` is present. It is not additive. -/
def seen (s : Multiset Bool) : ZMod 5 := if false ∈ s then 1 else 0

/-- The hypotheses of `rename` hold with the defects 0 and 1, both of which occur in honest unions. -/
theorem rename_instance :
    Complete seen ({0, 1} : Set (ZMod 5)) 2 ∧
      seen {true} + seen {true} - seen ({true} + {true}) = 0 ∧
      seen {false} + seen {false} - seen ({false} + {false}) = 1 ∧
      seen {true} ≠ seen {false} ∧
      y seen 0 {false} - y seen 0 {true} = ∑ _j : Fin 1, (1 : ℕ) • ((1 : ZMod 5) - 0) ∧
      ∃ m L, m ≤ 2 + 2 * (1 + 1) * 1 ∧ Der seen ({0, 1} : Set (ZMod 5)) 2 m L ∧
        (({true} : Multiset Bool), seen {false}) ∈ L := by
  have hC : Complete seen ({0, 1} : Set (ZMod 5)) 2 := by
    intro S1 S2 _ _ _
    by_cases h1 : false ∈ S1 <;> by_cases h2 : false ∈ S2 <;> simp [seen, h1, h2, Multiset.mem_add]
  have hy : y seen 0 {false} - y seen 0 {true} = ∑ _j : Fin 1, (1 : ℕ) • ((1 : ZMod 5) - 0) := by
    simp [y, seen]
  refine ⟨hC, by simp [seen, Multiset.mem_add], by simp [seen, Multiset.mem_add], ?_, hy, ?_⟩
  · unfold seen
    simp only [Multiset.mem_singleton]
    decide
  exact rename (e0 := 0) (k := 1) (S := {true}) (S' := {false}) (le_refl 2) hC (by simp)
    (fun _ => 1) (fun _ => by simp) (fun _ => 1) (fun _ => by norm_num) (by simp) (by simp)
    (by simp) hy

end Slack
#print axioms Slack.y_eq
#print axioms Slack.extend
#print axioms Slack.rename
#print axioms Slack.rename_instance
#print axioms Slack.double
#print axioms Slack.addStep
#print axioms Slack.addList
#print axioms Slack.shiftAux
#print axioms Slack.shift
#print axioms Slack.der_exact
