import LowDegreePcd.RandomFunctionQueries
/-! Classical binding of names, in the random-function game. -/
open Finset Classical Polynomial
noncomputable section
namespace LowDegreeOracle.Names
/-- chain step (previous digest, item); digest of (input names, own items, bits, salt); the call that draws c -/
inductive Pt (K Aux O : Type) | ch (p s : K) | dg (n1 n2 : K) (a : Aux) | cc (n d : K) | other (o : O)
variable {K Aux O Y : Type} [Field K] (τ : Y → K) (sel : Aux → List K → List K → Multiset K) (lb : ℕ)
def PP (l : Multiset K) : K[X] := (l.map fun s => X + C s).prod
inductive Chain (D : Finset (Pt K Aux O × Y)) : List K → K → Prop
  | nil : Chain D [] 0
  | cons {l p s y} : Chain D l p → (.ch p s, y) ∈ D → Chain D (s :: l) (τ y)
/-- l is chained under n; l' is selected from lists chained under the names that d holds; l ≠ l' -/
def Pair (D : Finset (Pt K Aux O × Y)) (n d : K) (l l' : Multiset K) : Prop :=
  ∃ (l0 l1 l2 : List K) (n1 n2 : K) (a : Aux) (y : Y), l = l0 ∧ Chain τ D l0 n ∧ (.dg n1 n2 a, y) ∈ D ∧ τ y = d ∧
    Chain τ D l1 n1 ∧ Chain τ D l2 n2 ∧ l' = sel a l1 l2 ∧ l.card ≤ lb ∧ l'.card ≤ lb ∧ l ≠ l'
/-- a list valid for a node's message differs from the node's selection, yet their products agree at the challenge c drawn for that node -/
def Win (D : Finset (Pt K Aux O × Y)) : Prop :=
  ∃ n d y l l', (.cc n d, y) ∈ D ∧ Pair τ sel lb D n d l l' ∧ (PP l).eval (τ y) = (PP l').eval (τ y)
def ty : Pt K Aux O → ℕ | .ch .. => 0 | .dg .. => 1 | .cc .. => 2 | .other _ => 3
def Dirty (D : Finset (Pt K Aux O × Y)) : Prop :=
  (∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ ty p.1 = ty q.1 ∧ τ p.2 = τ q.2) ∨ ∃ p ∈ D, τ p.2 = 0
/-- the two targets that p offers to a new point of type t -/
def tg (t : ℕ) (p : Pt K Aux O × Y) : Finset K :=
  match p.1 with
  | .ch a _ => {τ p.2, a}
  | .dg a b _ => if t = 0 then {a, b} else {τ p.2}
  | .cc a b => if t = 2 then {τ p.2} else {a, b}
  | .other _ => {τ p.2}
def own : Pt K Aux O → K | .ch a _ => a | _ => 0

variable {τ sel lb}
lemma PP_roots {l l' : Multiset K} (h : l ≠ l') (a : l.card ≤ lb) (b : l'.card ≤ lb) :
    PP l - PP l' ≠ 0 ∧ (PP l - PP l').natDegree ≤ lb := by
  have e : ∀ l : Multiset K, PP l = ((l.map Neg.neg).map fun s => X - C s).prod := fun l => by simp [PP]
  refine ⟨fun z => h (Multiset.map_injective neg_injective ?_), (natDegree_sub_le _ _).trans (max_le ?_ ?_)⟩
  · have := congrArg roots (sub_eq_zero.1 z)
    rwa [e, e, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  · rw [e, natDegree_multiset_prod_X_sub_C_eq_card]; simpa
  · rw [e, natDegree_multiset_prod_X_sub_C_eq_card]; simpa
variable {D : Finset (Pt K Aux O × Y)}
lemma Chain.uniq (c : ¬ Dirty τ D) {l n} (a : Chain τ D l n) : ∀ {l' n'}, Chain τ D l' n' → n = n' → l = l' := by
  induction a with
  | nil =>
    intro l' n' b e
    cases b with
    | nil => rfl
    | cons _ m => exact absurd (.inr ⟨_, m, e.symm⟩) c
  | cons _ m ih =>
    intro l' n' b e
    cases b with
    | nil => exact absurd (.inr ⟨_, m, e⟩) c
    | cons b m' =>
      have := by_contra fun ne => c (.inl ⟨_, m, _, m', ne, rfl, e⟩)
      cases this
      rw [ih b rfl]
lemma Pair.uniq (c : ¬ Dirty τ D) {n d l l' k k'} (a : Pair τ sel lb D n d l l') (b : Pair τ sel lb D n d k k') :
    l = k ∧ l' = k' := by
  obtain ⟨l0, l1, l2, n1, n2, x, y, rfl, a1, a2, a3, a4, a5, rfl, _⟩ := a
  obtain ⟨k0, k1, k2, m1, m2, x', y', rfl, b1, b2, b3, b4, b5, rfl, _⟩ := b
  have := by_contra fun ne => c (.inl ⟨_, a2, _, b2, ne, rfl, a3.trans b3.symm⟩)
  cases this
  rw [a1.uniq c b1 rfl, a4.uniq c b4 rfl, a5.uniq c b5 rfl]; exact ⟨rfl, rfl⟩
lemma Chain.old {x y} (h : ∀ p ∈ D, τ y ∉ tg τ (ty x) p) {l n} (a : Chain τ (insert (x, y) D) l n)
    (hn : ty x = 0 → n ≠ τ y) : Chain τ D l n := by
  induction a with
  | nil => exact .nil
  | cons _ m ih =>
    rcases mem_insert.1 m with e | m
    · cases e; exact absurd rfl (hn rfl)
    · exact .cons (ih fun _ e => h _ m (by simp [tg, e])) m

/-- **Binding of names (classical).** -/
theorem name_binding [Fintype (Pt K Aux O)] [Fintype Y] [Nonempty Y] (η : ℝ) (h0 : 0 ≤ η)
    (hη : ∀ s, ((univ.filter fun y => τ y = s).card : ℝ) ≤ η * Fintype.card Y)
    (A : List (Pt K Aux O × Y) → Pt K Aux O) (t : ℕ) :
    ((univ.filter fun G : Pt K Aux O → Y => Win τ sel lb (RandomOracle.run A G t).toFinset).card : ℝ)
      ≤ t * (t + lb + 1) * η * Fintype.card (Pt K Aux O → Y) := by
  have := RandomOracle.union_bound A (fun D => Win τ sel lb D ∨ Dirty τ D) (fun j => (2 * j + 2 + lb) * η)
    (fun j => by positivity) (by simp [Win, Dirty]) (fun j D hD _ nP x _ => ?_) t
  · refine le_trans (by exact_mod_cast card_le_card fun G hG => by simp at hG ⊢; exact .inl hG)
      (this.trans (le_of_eq ?_))
    congr 1
    clear this
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [not_or] at nP
  obtain ⟨R, R1, R2⟩ : ∃ R : Finset K, R.card ≤ lb ∧ ∀ n d l l' c, x = .cc n d → Pair τ sel lb D n d l l' →
      (PP l).eval c = (PP l').eval c → c ∈ R := by
    by_cases ex : ∃ n d l l', x = .cc n d ∧ Pair τ sel lb D n d l l'
    · obtain ⟨n, d, l, l', rfl, p⟩ := ex
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, ne⟩ := id p
      obtain ⟨z, dg⟩ := PP_roots ne a b
      refine ⟨(PP l - PP l').roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans dg), ?_⟩
      rintro _ _ k k' c ⟨⟩ q e
      obtain ⟨rfl, rfl⟩ := p.uniq nP.2 q
      simp [z, e]
    · exact ⟨∅, by simp, fun n d l l' _ a b _ => absurd ⟨n, d, l, l', a, b⟩ ex⟩
  let Tg := D.biUnion (tg τ (ty x)) ∪ {0, own x} ∪ R
  have cd : Tg.card ≤ 2 * j + 2 + lb := by
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ 2 fun p _ => ?_).trans (by simp; omega))) card_le_two)) R1)
    unfold tg; split <;> (try split_ifs) <;> first | exact card_le_two | simp
  have sub : ∀ y, Win τ sel lb (insert (x, y) D) ∨ Dirty τ (insert (x, y) D) → τ y ∈ Tg := by
    intro y w
    by_contra n
    simp only [Tg, mem_union, mem_biUnion, not_or, not_exists, not_and, mem_insert] at n
    obtain ⟨⟨n1, n2, _⟩, n3⟩ := n
    have same : ∀ q ∈ D, ty x = ty q.1 → τ y ≠ τ q.2 := fun ⟨q, z⟩ m e c => n1 _ m (by
      rw [e, c]; cases q <;> simp [tg, ty])
    rcases w with ⟨n, d, z, l, l', m, ⟨l0, l1, l2, a1, a2, a, z', e0, c0, m', e', c1, c2, r⟩, ev⟩ |
      ⟨p, mp, q, mq, ne, e1, e2⟩ | ⟨p, mp, e⟩
    · have k1 : ty x = 0 → n ≠ τ y := fun t e => by
        rcases mem_insert.1 m with x1 | x1
        · cases x1; cases t
        · exact n1 _ x1 (by simp [tg, t, e])
      have m2 : (Pt.dg a1 a2 a, z') ∈ D := by
        refine (mem_insert.1 m').resolve_left fun x1 => ?_
        cases x1
        exact n1 _ ((mem_insert.1 m).resolve_left (by simp)) (by simp [tg, ty, e'])
      have p : Pair τ sel lb D n d l l' := ⟨l0, l1, l2, a1, a2, a, z', e0, c0.old n1 k1, m2, e',
        c1.old n1 fun t e => n1 _ m2 (by simp [tg, t, e]), c2.old n1 fun t e => n1 _ m2 (by simp [tg, t, e]), r⟩
      rcases mem_insert.1 m with x1 | x1
      · cases x1; exact n3 (R2 _ _ _ _ _ rfl p ev)
      · exact nP.1 ⟨n, d, z, l, l', x1, p, ev⟩
    · rcases mem_insert.1 mp with rfl | mp <;> rcases mem_insert.1 mq with rfl | mq
      · exact ne rfl
      · exact same q mq e1 e2
      · exact same p mp e1.symm e2.symm
      · exact nP.2 (.inl ⟨p, mp, q, mq, ne, e1, e2⟩)
    · rcases mem_insert.1 mp with rfl | mp
      · exact n2 e
      · exact nP.2 (.inr ⟨p, mp, e⟩)
  calc _ ≤ ((Tg.biUnion fun s => univ.filter fun y => τ y = s).card : ℝ) := by
        exact_mod_cast card_le_card fun y hy => mem_biUnion.2
          ⟨τ y, sub y (by simpa using hy), by simp⟩
    _ ≤ ∑ s ∈ Tg, η * Fintype.card Y :=
        le_trans (by exact_mod_cast card_biUnion_le) (sum_le_sum fun s _ => hη s)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (by positivity)
end LowDegreeOracle.Names
#print axioms LowDegreeOracle.Names.name_binding
