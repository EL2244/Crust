import Mathlib
/-! Lemma A1, once the PRF outputs are uniform and the edge is replaced by its simulator. -/
open Finset
namespace EdgesGiveSums

/-- summing r_ij + r_ji over the pairs i < j sums every share once -/
theorem pair_sum {G ι : Type*} [AddCommMonoid G] [LinearOrder ι] (s : Finset ι) (r : ι → ι → G) :
    ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), (r i j + r j i) = ∑ i ∈ s, ∑ j ∈ s.erase i, r i j := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), r j i = ∑ i ∈ s, ∑ j ∈ s.filter (· < i), r i j := by
    simp only [sum_filter]; rw [sum_comm]
  simp only [sum_add_distrib]
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_ne', sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne, not_lt.2 h.le]

/-- Correctness: the outputs r_ij + r_ji of the edges add up to Σ x. -/
theorem correct {G ι : Type*} [AddCommMonoid G] [Fintype ι] [LinearOrder ι] (x : ι → G) (r : ι → ι → G)
    (h : ∀ i, ∑ j ∈ univ.erase i, r i j = x i) :
    ∑ i, ∑ j ∈ univ.filter (i < ·), (r i j + r j i) = ∑ i, x i := by
  rw [pair_sum]; exact sum_congr rfl fun i _ => h i

/-! ## The two games
ι names the keys, H is the set of honest ones, and `mem c` lists the members of context c. -/
variable {G ι C : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι] [DecidableEq C]

/-- the vectors that vanish outside P, with the given total if there is one -/
def vecs (P : Finset ι) (tot : Option G) : Finset (ι → G) :=
  univ.filter fun a => (∀ j ∉ P, a j = 0) ∧ ∀ t ∈ tot, ∑ j, a j = t

/-- a uniform element of `vecs P tot`, which is nonempty whenever P is -/
noncomputable def uniformOn (P : Finset ι) (tot : Option G) : PMF (ι → G) :=
  if h : (vecs P tot).Nonempty then PMF.uniformOfFinset _ h else PMF.pure 0

/-- a query (i, ctx, x_i) -/
abbrev Query (ι C G : Type) := ι × C × G
/-- the adversary's view: its queries, each with the values exposed in reply -/
abbrev View (ι C G : Type) := List (Query ι C G × (ι → G))

variable (H : Finset ι) (mem : C → Finset ι)

/-- the partners of i whose edge exposes a value, when the members in D have answered -/
def exposed (c : C) (D : Finset ι) (i : ι) : Finset ι := ((mem c).erase i).filter fun j => j ∉ H ∨ j ∈ D

/-- The real game. D c holds the members that have answered in context c, and r c j the shares of j. Party i draws
uniform shares ρ of its input. The reply is ρ_j for a corrupt j, and ρ_j + r_ji for an honest j that has answered.
A query for a key that is not an honest member, or has answered, gets no reply. -/
noncomputable def real (A : View ι C G → PMF (Query ι C G)) :
    ℕ → View ι C G → (C → Finset ι) → (C → ι → ι → G) → PMF (View ι C G)
  | 0, v, _, _ => PMF.pure v
  | n + 1, v, D, r => (A v).bind fun (i, c, x) =>
    if i ∈ (mem c ∩ H) \ D c then
      (uniformOn ((mem c).erase i) (some x)).bind fun ρ =>
        real A n (((i, c, x), fun j => if j ∈ exposed H mem c (D c) i then
            ρ j + (if j ∈ D c then r c j i else 0) else 0) :: v)
          (Function.update D c (insert i (D c))) (Function.update r c (Function.update (r c) i ρ))
    else real A n (((i, c, x), 0) :: v) D r

/-- The simulator. It knows who has answered and what it exposed then (e), and it may be given the honest sum. -/
noncomputable def sim (c : C) (D : Finset ι) (e : ι → ι → G) (i : ι) (sum : Option G) : PMF (ι → G) :=
  uniformOn (exposed H mem c D i) (sum.map fun s => s - ∑ j ∈ D, ∑ l, e j l)

/-- The ideal game. It keeps the inputs xs, and passes on only the honest sum, at the last honest answer. -/
noncomputable def ideal (S : C → Finset ι → (ι → ι → G) → ι → Option G → PMF (ι → G))
    (A : View ι C G → PMF (Query ι C G)) :
    ℕ → View ι C G → (C → Finset ι) → (C → ι → G) → (C → ι → ι → G) → PMF (View ι C G)
  | 0, v, _, _, _ => PMF.pure v
  | n + 1, v, D, xs, e => (A v).bind fun (i, c, x) =>
    if i ∈ (mem c ∩ H) \ D c then
      (S c (D c) (e c) i (if insert i (D c) = mem c ∩ H then some (x + ∑ j ∈ D c, xs c j) else none)).bind fun a =>
        ideal S A n (((i, c, x), a) :: v) (Function.update D c (insert i (D c)))
          (Function.update xs c (Function.update (xs c) i x)) (Function.update e c (Function.update (e c) i a))
    else ideal S A n (((i, c, x), 0) :: v) D xs e

/-! ## The proof -/
theorem map_uniform {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (hc : ∀ y ∈ t, ∀ y' ∈ t, #{a ∈ s | f a = y} ≤ #{a ∈ s | f a = y'}) :
    (PMF.uniformOfFinset s hs).map f = PMF.uniformOfFinset t ht := by
  classical
  ext y
  have e : (PMF.uniformOfFinset s hs).map f y = #{a ∈ s | f a = y} / (#s : ENNReal) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFinset_apply]
    congr!
  rw [e, PMF.uniformOfFinset_apply]
  split_ifs with hy
  · have h1 : #s = #t * #{a ∈ s | f a = y} := by
      rw [card_eq_sum_card_fiberwise (t := t) hf, sum_congr rfl fun y' hy' => le_antisymm (hc _ hy' _ hy) (hc _ hy _ hy')]
      simp
    have h0 : (#{a ∈ s | f a = y} : ENNReal) ≠ 0 := by
      intro h0; have := hs.card_pos; rw [h1, Nat.cast_eq_zero.1 h0] at this; simp at this
    rw [h1, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel h0 (by simp), mul_one]
  · rw [filter_eq_empty_iff.2 fun a ha (e : f a = y) => hy (e ▸ hf a ha)]; simp

theorem vecs_nonempty {P : Finset ι} (h : P.Nonempty) (tot : Option G) : (vecs P tot).Nonempty := by
  obtain ⟨m, hm⟩ := h
  refine ⟨Pi.single m (tot.getD 0), mem_filter.2 ⟨mem_univ _, fun j hj => ?_, fun t ht => ?_⟩⟩
  · exact Pi.single_eq_of_ne (fun e : j = m => hj (e ▸ hm)) _
  · simp [Option.mem_def.1 ht]

/-- One answer. Uniform shares on Q with total x, shifted by a and cut down to P ⊆ Q, are uniform on P if P ≠ Q,
and are uniform subject to their total if P = Q. -/
theorem step {P Q : Finset ι} (hQ : Q.Nonempty) (hP : P ⊆ Q) (x : G) (a : ι → G) :
    (uniformOn Q (some x)).map (fun ρ j => if j ∈ P then ρ j + a j else 0)
      = uniformOn P (if P = Q then some (x + ∑ j ∈ P, a j) else none) := by
  have hs := vecs_nonempty hQ (some x)
  have hf : ∀ ρ ∈ vecs Q (some x), (fun j => if j ∈ P then ρ j + a j else 0)
      ∈ vecs P (if P = Q then some (x + ∑ j ∈ P, a j) else none) := by
    intro ρ hρ
    simp only [vecs, mem_filter, mem_univ, true_and, Option.mem_def, Option.some.injEq, forall_eq'] at hρ ⊢
    refine ⟨fun j hj => if_neg hj, fun t ht => ?_⟩
    split_ifs at ht with e
    subst e
    rw [← Option.some.inj ht, ← hρ.2, sum_ite_mem, univ_inter, sum_add_distrib,
      sum_subset (subset_univ P) fun j _ hj => hρ.1 j hj]
  rw [uniformOn, uniformOn, dif_pos hs, dif_pos ⟨_, hf _ hs.choose_spec⟩]
  refine map_uniform _ _ _ hf fun y hy y' hy' => ?_
  simp only [vecs, mem_filter, mem_univ, true_and, Option.mem_def] at hy hy'
  obtain ⟨δ, d1, d2, d3⟩ : ∃ δ : ι → G, (∀ j ∉ Q, δ j = 0) ∧ ∑ j, δ j = 0 ∧ ∀ j ∈ P, δ j = y' j - y j := by
    by_cases e : P = Q
    · subst e
      refine ⟨y' - y, fun j hj => by simp [hy.1 j hj, hy'.1 j hj], ?_, fun _ _ => rfl⟩
      simp [hy.2 _ (if_pos rfl), hy'.2 _ (if_pos rfl)]
    · obtain ⟨m, m1, m2⟩ := exists_of_ssubset (lt_of_le_of_ne hP e)
      refine ⟨y' - y - Pi.single m (∑ j, (y' j - y j)), fun j hj => ?_, by simp, fun j hj => ?_⟩
      · simp [hy.1 j fun h => hj (hP h), hy'.1 j fun h => hj (hP h), Pi.single_eq_of_ne fun e : j = m => hj (e ▸ m1)]
      · simp [Pi.single_eq_of_ne fun e : j = m => m2 (e ▸ hj)]
  refine card_le_card_of_injOn (· + δ) (fun ρ hρ => ?_) fun _ _ _ _ e => add_right_cancel e
  simp only [vecs, coe_filter, mem_filter, mem_univ, true_and, Option.mem_def, Option.some.injEq, forall_eq',
    Set.mem_ofPred_eq, Pi.add_apply] at hρ ⊢
  obtain ⟨⟨r1, r2⟩, r3⟩ := hρ
  refine ⟨⟨fun j hj => by simp [r1 j hj, d1 j hj], by simp [sum_add_distrib, r2, d2]⟩, funext fun j => ?_⟩
  have := congrFun r3 j
  split_ifs at this ⊢ with h
  · rw [d3 j h, ← this]; abel
  · exact (hy'.1 j h).symm

/-- the inputs so far add up to the values exposed so far and the shares for members that are still silent -/
def Inv (D : C → Finset ι) (r : C → ι → ι → G) (xs : C → ι → G) (e : C → ι → ι → G) : Prop :=
  ∀ c, D c ⊆ mem c ∩ H ∧
    ∑ j ∈ D c, xs c j = ∑ j ∈ D c, ∑ l, e c j l + ∑ l ∈ (mem c ∩ H) \ D c, ∑ j ∈ D c, r c j l

theorem bind_congr {α β : Type} (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [not_not.1 ((p.mem_support_iff a).not.1 ha)]

theorem real_eq_ideal_of_inv (hk : ∀ c, 2 ≤ #(mem c)) (A : View ι C G → PMF (Query ι C G)) (n : ℕ) :
    ∀ v D r xs e, Inv H mem D r xs e → real H mem A n v D r = ideal H mem (sim H mem) A n v D xs e := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v D r xs e inv
    simp only [real, ideal]
    congr 1; funext ⟨i, c, x⟩
    dsimp only
    by_cases hi : i ∈ (mem c ∩ H) \ D c
    swap
    · rw [if_neg hi, if_neg hi]; exact ih _ _ _ _ _ inv
    rw [if_pos hi, if_pos hi]
    obtain ⟨hD, hsum⟩ := inv c
    obtain ⟨hiS, hiD⟩ := mem_sdiff.1 hi
    have hQ : ((mem c).erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_inter.1 hiS).1]; have := hk c; omega
    have hPQ : exposed H mem c (D c) i ⊆ (mem c).erase i := filter_subset _ _
    have hDP : D c ⊆ exposed H mem c (D c) i := fun j hj => mem_filter.2
      ⟨mem_erase.2 ⟨fun e => hiD (e ▸ hj), (mem_inter.1 (hD hj)).1⟩, Or.inr hj⟩
    have hrest : (mem c).erase i \ exposed H mem c (D c) i = (mem c ∩ H) \ insert i (D c) := by
      ext j; simp only [exposed, mem_sdiff, mem_erase, mem_filter, mem_inter, mem_insert]; tauto
    have hins : insert i (D c) ⊆ mem c ∩ H := insert_subset hiS hD
    have hlast : exposed H mem c (D c) i = (mem c).erase i ↔ insert i (D c) = mem c ∩ H := by
      rw [Subset.antisymm_iff, Subset.antisymm_iff, and_iff_right hPQ, and_iff_right hins, ← sdiff_eq_empty_iff_subset,
        hrest, sdiff_eq_empty_iff_subset]
    have ha : ∑ j ∈ exposed H mem c (D c) i, (if j ∈ D c then r c j i else 0) = ∑ j ∈ D c, r c j i := by
      rw [sum_ite_mem, inter_eq_right.2 hDP]
    have hsplit : ∑ l ∈ (mem c ∩ H) \ D c, ∑ j ∈ D c, r c j l
        = ∑ j ∈ D c, r c j i + ∑ l ∈ (mem c ∩ H) \ insert i (D c), ∑ j ∈ D c, r c j l := by
      rw [sdiff_insert, add_sum_erase _ (fun l => ∑ j ∈ D c, r c j l) hi]
    have key := step hQ hPQ x fun j => if j ∈ D c then r c j i else 0
    have hS : sim H mem c (D c) (e c) i (if insert i (D c) = mem c ∩ H then some (x + ∑ j ∈ D c, xs c j) else none)
        = uniformOn (exposed H mem c (D c) i) (if exposed H mem c (D c) i = (mem c).erase i then
          some (x + ∑ j ∈ exposed H mem c (D c) i, if j ∈ D c then r c j i else 0) else none) := by
      rw [sim]; congr 1
      by_cases hl : insert i (D c) = mem c ∩ H
      · rw [if_pos hl, if_pos (hlast.2 hl), ha, hsum, hsplit, hl]; simp; abel
      · rw [if_neg hl, if_neg (hlast.not.2 hl)]; rfl
    rw [hS, ← key, PMF.bind_map]
    refine bind_congr _ fun ρ hρ => ih _ _ _ _ _ fun c' => ?_
    by_cases hc : c' = c
    swap
    · simpa [Function.update_of_ne hc] using inv c'
    subst hc
    rw [uniformOn, dif_pos (vecs_nonempty hQ _), PMF.mem_support_uniformOfFinset_iff] at hρ
    simp only [vecs, mem_filter, mem_univ, true_and, Option.mem_def, Option.some.injEq, forall_eq'] at hρ
    have hx : x = ∑ l ∈ (mem c' ∩ H) \ insert i (D c'), ρ l + ∑ l ∈ exposed H mem c' (D c') i, ρ l := by
      rw [← hrest, sum_sdiff hPQ, ← hρ.2, sum_subset (subset_univ _) fun j _ hj => hρ.1 j hj]
    have up : ∀ {β : Type} (f : ι → β) (b : β) (φ : β → G), ∑ j ∈ D c', φ (Function.update f i b j) = ∑ j ∈ D c', φ (f j) :=
      fun f b φ => sum_congr rfl fun j hj => by rw [Function.update_of_ne fun e : j = i => hiD (e ▸ hj)]
    simp only [Function.update_self, sum_insert hiD]
    refine ⟨hins, ?_⟩
    rw [up (xs c') x fun t => t, up (e c') _ fun t => ∑ l, t l]
    simp only [fun l => up (r c') ρ fun t => t l]
    rw [sum_ite_mem, univ_inter, sum_add_distrib, sum_add_distrib, ha, hsum, hsplit]
    conv_lhs => rw [hx]
    abel

/-- Lemma A1: for every adversary and every number of queries, the real and the simulated view have one distribution. -/
theorem real_eq_ideal (hk : ∀ c, 2 ≤ #(mem c)) (A : View ι C G → PMF (Query ι C G)) (n : ℕ) :
    real H mem A n [] (fun _ => ∅) 0 = ideal H mem (sim H mem) A n [] (fun _ => ∅) 0 0 :=
  real_eq_ideal_of_inv H mem hk A n _ _ _ _ _ fun c => by simp

/-! ## What the real game hides and shows -/
/-- the view without the inputs -/
def replies (v : View ι C G) : List ((ι × C) × (ι → G)) := v.map fun a => ((a.1.1, a.1.2.1), a.2)

/-- B chooses who answers next from the replies alone, and the inputs come from the table x -/
noncomputable def withInputs (B : List ((ι × C) × (ι → G)) → PMF (ι × C)) (x : C → ι → G) (v : View ι C G) :
    PMF (Query ι C G) := (B (replies v)).map fun a => (a.1, a.2, x a.2 a.1)

theorem ideal_replies (S) (B) {x x' : C → ι → G}
    (h : ∀ c D e i, S c D e i (some (∑ j ∈ mem c ∩ H, x c j)) = S c D e i (some (∑ j ∈ mem c ∩ H, x' c j))) (n : ℕ) :
    ∀ v v' D xs xs' e, replies v = replies v' → (∀ c, ∀ j ∈ D c, xs c j = x c j ∧ xs' c j = x' c j) →
      (ideal H mem S (withInputs B x) n v D xs e).map replies
        = (ideal H mem S (withInputs B x') n v' D xs' e).map replies := by
  induction n with
  | zero => intro v v' _ _ _ _ hv _; simp [ideal, PMF.pure_map, hv]
  | succ n ih =>
    intro v v' D xs xs' e hv hx
    simp only [ideal, withInputs, hv, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨i, c⟩
    simp only [Function.comp]
    by_cases hi : i ∈ (mem c ∩ H) \ D c
    swap
    · rw [if_neg hi, if_neg hi]; exact ih _ _ _ _ _ _ (by simpa [replies] using hv) hx
    rw [if_pos hi, if_pos hi, PMF.map_bind, PMF.map_bind]
    congr 1
    · split_ifs with hl
      · rw [sum_congr rfl fun j hj => (hx c j hj).1, sum_congr rfl fun j hj => (hx c j hj).2,
          ← sum_insert (mem_sdiff.1 hi).2, ← sum_insert (mem_sdiff.1 hi).2, hl, h]
      · rfl
    · funext a
      refine ih _ _ _ _ _ _ (by simpa [replies] using hv) fun c' j hj => ?_
      by_cases hc : c' = c
      · subst hc
        by_cases e : j = i
        · simp [e]
        · simpa [e] using hx c' j (by simpa [e] using hj)
      · simpa [hc] using hx c' j (by simpa [hc] using hj)

/-- The left-or-right form, in the real game alone: two tables of inputs with the same honest sums give the replies
one distribution. -/
theorem left_right (hk : ∀ c, 2 ≤ #(mem c)) (B) {x x' : C → ι → G}
    (h : ∀ c, ∑ j ∈ mem c ∩ H, x c j = ∑ j ∈ mem c ∩ H, x' c j) (n : ℕ) :
    (real H mem (withInputs B x) n [] (fun _ => ∅) 0).map replies
      = (real H mem (withInputs B x') n [] (fun _ => ∅) 0).map replies := by
  rw [real_eq_ideal H mem hk, real_eq_ideal H mem hk]
  exact ideal_replies H mem _ B (fun c _ _ _ => by rw [h c]) n _ _ _ _ _ _ rfl (by simp)

/-- asks the members of L in turn, in the context c -/
noncomputable def inTurn (c : C) (L : List ι) (i₀ : ι) (w : List ((ι × C) × (ι → G))) : PMF (ι × C) :=
  PMF.pure (L.getD w.length i₀, c)

/-- the total of all exposed values -/
def total (w : List ((ι × C) × (ι → G))) : G := (w.map fun a => ∑ l, a.2 l).sum

theorem reveals_aux (c : C) (hk : 2 ≤ #(mem c)) (L : List ι) (hL : L.Nodup) (hS : L.toFinset = mem c ∩ H) (i₀) (x : C → ι → G)
    (l : List ι) : ∀ pre v D xs e, L = pre ++ l → l ≠ [] → v.length = pre.length → D c = pre.toFinset →
      (∀ j ∈ D c, xs c j = x c j) → total (replies v) = ∑ j ∈ D c, ∑ l, e c j l →
      ∀ w ∈ (ideal H mem (sim H mem) (withInputs (inTurn c L i₀) x) l.length v D xs e).support,
        total (replies w) = ∑ j ∈ mem c ∩ H, x c j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro pre v D xs e hp _ hv hD hx ht w hw
    have hi : i ∈ (mem c ∩ H) \ D c := by
      rw [hp, List.nodup_append] at hL
      rw [← hS, hD, hp]; simpa using fun m => hL.2.2 i m i (by simp) rfl
    have hiD := (mem_sdiff.1 hi).2
    have hg : L.getD (replies v).length i₀ = i := by simp [replies, hv, hp]
    simp only [List.length_cons, ideal, withInputs, inTurn, hg, PMF.pure_map, PMF.pure_bind, if_pos hi,
      PMF.mem_support_bind_iff] at hw
    obtain ⟨a, ha, hw⟩ := hw
    rcases eq_or_ne l [] with rfl | hl
    · have hin : insert i (D c) = mem c ∩ H := by rw [← hS, hD, hp]; ext; simp [or_comm]
      have hQ : (exposed H mem c (D c) i).Nonempty := by
        obtain ⟨j, hj⟩ : ((mem c).erase i).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_inter.1 (mem_sdiff.1 hi).1).1]; omega
        refine ⟨j, mem_filter.2 ⟨hj, or_iff_not_imp_left.2 fun m => ?_⟩⟩
        have : j ∈ insert i (D c) := hin ▸ mem_inter.2 ⟨mem_of_mem_erase hj, not_not.1 m⟩
        simpa [(mem_erase.1 hj).1] using this
      rw [if_pos hin, sim, uniformOn, dif_pos (vecs_nonempty hQ _), PMF.mem_support_uniformOfFinset_iff] at ha
      simp only [vecs, mem_filter, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq'] at ha
      simp only [List.length_nil, ideal, PMF.mem_support_pure_iff] at hw
      rw [hw, ← hin, sum_insert hiD, ← sum_congr rfl hx]
      simp only [total, replies, List.map_cons, List.sum_cons] at ht ⊢
      rw [ht, ha.2.2]; abel
    · refine ih (pre ++ [i]) _ _ _ _ (by simp [hp]) hl (by simp [hv]) (by ext; simp [hD, or_comm]) (fun j hj => ?_) ?_ w hw
      · by_cases e : j = i
        · simp [e]
        · simpa [e] using hx j (by simpa [e] using hj)
      · simp only [total, replies, List.map_cons, List.sum_cons, Function.update_self, sum_insert hiD] at ht ⊢
        rw [ht]; congr 1
        exact sum_congr rfl fun j hj => by rw [Function.update_of_ne fun e : j = i => hiD (e ▸ hj)]

/-- Once all the honest members of a context have answered in the real game, the replies add up to the honest sum. -/
theorem reveals (hk : ∀ c, 2 ≤ #(mem c)) (c : C) {i : ι} (hi : i ∈ mem c ∩ H) (x : C → ι → G) :
    ∀ w ∈ ((real H mem (withInputs (inTurn c (mem c ∩ H).toList i) x) #(mem c ∩ H) [] (fun _ => ∅) 0).map replies).support,
      total w = ∑ j ∈ mem c ∩ H, x c j := by
  rw [real_eq_ideal H mem hk, PMF.support_map, ← length_toList]
  rintro _ ⟨w, hw, rfl⟩
  exact reveals_aux H mem c (hk c) _ (nodup_toList _) (toList_toFinset _) i x _ [] _ _ _ _ rfl
    (mt toList_eq_nil.1 (ne_empty_of_mem hi)) rfl rfl (by simp) (by simp [total, replies]) w hw

/-- The honest sum is needed: if some context has an honest member, no simulator that ignores it matches the real game. -/
theorem sum_needed [Nontrivial G] (hk : ∀ c, 2 ≤ #(mem c)) {c : C} {i : ι} (hi : i ∈ mem c ∩ H)
    (S : C → Finset ι → (ι → ι → G) → ι → PMF (ι → G)) :
    ¬ ∀ A n, real H mem A n [] (fun _ => ∅) 0 = ideal H mem (fun c D e i _ => S c D e i) A n [] (fun _ => ∅) 0 0 := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have a := reveals H mem hk c hi fun _ => Pi.single i g
  have b := reveals (G := G) H mem hk c hi 0
  rw [h] at a b
  rw [ideal_replies H mem _ _ (x := fun _ => Pi.single i g) (x' := 0) (fun _ _ _ _ => rfl) _ _ [] _ _ 0 _ rfl (by simp)] at a
  exact hg (by simpa [Pi.single_apply, hi] using (a _ (PMF.support_nonempty _).some_mem).symm.trans (b _ (PMF.support_nonempty _).some_mem))
end EdgesGiveSums
#print axioms EdgesGiveSums.correct
#print axioms EdgesGiveSums.real_eq_ideal
#print axioms EdgesGiveSums.left_right
#print axioms EdgesGiveSums.reveals
#print axioms EdgesGiveSums.sum_needed
