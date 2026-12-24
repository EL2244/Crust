import Chance
/-! Openings (Lemma 2), one query (Lemma 3), and the puzzle with both hashes ideal (Theorem 1(b)). -/
namespace MaskedSum
open Finset BigOperators

/-- How inputs of H parse: a tag, and the marked digest fields with their tags, at most f of them. -/
structure Parse (X Dig Tag : Type*) (f : ℕ) where
  tag : X → Tag
  marked : X → List (Dig × Tag)
  le : ∀ x, (marked x).length ≤ f

/-- A list of finite trees of inputs: a root x over the trees sub, followed by the trees rest. -/
inductive Forest (X : Type*) where
  | nil : Forest X
  | cons (x : X) (sub rest : Forest X) : Forest X

/-- All the inputs in the trees. -/
def Forest.inputs {X : Type*} : Forest X → List X
  | nil => []
  | cons x sub rest => x :: (sub.inputs ++ rest.inputs)

variable {X Dig Tag Γ : Type*} {f : ℕ} (P : Parse X Dig Tag f)

/-- The trees open the listed digests at the listed tags, one tree each. H is partial, so that it can be a database. -/
def Parse.Opens (H : X → Option Dig) : Forest X → List (Dig × Tag) → Prop
  | .nil, [] => True
  | .cons x sub rest, (h, τ) :: l => P.tag x = τ ∧ H x = some h ∧ Opens H sub (P.marked x) ∧ Opens H rest l
  | _, _ => False

/-- Two different inputs, one from each list, with one digest. -/
def Collide (H : X → Option Dig) (a b : List X) : Prop :=
  ∃ x ∈ a, ∃ x' ∈ b, x ≠ x' ∧ ∃ h, H x = some h ∧ H x' = some h

/-- Lemma 2, for a list of digests and at any tags. -/
theorem unique_openings (H : X → Option Dig) : ∀ (T T' : Forest X) (l l' : List (Dig × Tag)),
    l.map (·.1) = l'.map (·.1) → P.Opens H T l → P.Opens H T' l' → T ≠ T' → Collide H T.inputs T'.inputs
  | .nil, .nil, _, _, _, _, _, h => absurd rfl h
  | .nil, .cons .., [], [], _, _, h, _ => h.elim
  | .nil, .cons .., [], _ :: _, h, _, _, _ => by simp at h
  | .nil, .cons .., _ :: _, _, _, h, _, _ => h.elim
  | .cons .., _, [], _, _, h, _, _ => h.elim
  | .cons .., _, _ :: _, [], h, _, _, _ => by simp at h
  | .cons .., .nil, _ :: _, _ :: _, _, _, h, _ => h.elim
  | .cons x s r, .cons x' s' r', (h, τ) :: l, (h', τ') :: l', e, ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩, ne => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    by_cases hx : x = x'
    · subst hx
      by_cases hs : s = s'
      · obtain ⟨y, hy, y', hy', q⟩ := unique_openings H r r' l l' e c c' (by rintro rfl; exact ne (by rw [hs]))
        exact ⟨y, by simp [Forest.inputs, hy], y', by simp [Forest.inputs, hy'], q⟩
      · obtain ⟨y, hy, y', hy', q⟩ := unique_openings H s s' _ _ rfl b b' hs
        exact ⟨y, by simp [Forest.inputs, hy], y', by simp [Forest.inputs, hy'], q⟩
    · exact ⟨x, by simp [Forest.inputs], x', by simp [Forest.inputs], hx, h, a, a'⟩

/-- One branch of a tree that is cut off: from the digest h, the nodes a follow the marked fields at the listed
positions and end at the input x. -/
def Parse.Walk (H : X → Option Dig) : List ℕ → Dig → List X → X → Prop
  | [], h, [], x => H x = some h
  | n :: p, h, y :: a, x => H y = some h ∧ ∃ e, (P.marked y)[n]? = some e ∧ Walk H p e.1 a x
  | _, _, _, _ => False

/-- Lemma 2 for trees that are cut off: two branches to one position end at one input, or they hold a collision. -/
theorem unique_walks (H : X → Option Dig) : ∀ (p : List ℕ) (h : Dig) (a b : List X) (x x' : X),
    P.Walk H p h a x → P.Walk H p h b x' → x ≠ x' → Collide H (x :: a) (x' :: b)
  | [], h, [], [], x, x', c, d, n => ⟨x, by simp, x', by simp, n, h, c, d⟩
  | _ :: p, h, y :: a, y' :: b, x, x', ⟨c, e, i, w⟩, ⟨c', e', i', w'⟩, n => by
    by_cases hy : y = y'
    · subst hy
      obtain rfl : e = e' := Option.some.inj (i.symm.trans i')
      obtain ⟨u, hu, u', hu', q⟩ := unique_walks H p _ a b x x' w w' n
      exact ⟨u, by simp at hu ⊢; tauto, u', by simp at hu' ⊢; tauto, q⟩
    · exact ⟨y, by simp, y', by simp, hy, h, c, c'⟩

theorem Parse.Opens.mono {H H' : X → Option Dig} : ∀ {T : Forest X} {l}, P.Opens H T l →
    (∀ x ∈ T.inputs, ∀ h, H x = some h → H' x = some h) → P.Opens H' T l
  | .nil, [], _, _ => trivial
  | .cons x s r, (h, τ) :: l, ⟨t, a, b, c⟩, m =>
    ⟨t, m x (by simp [Forest.inputs]) h a, b.mono fun y hy => m y (by simp [Forest.inputs, hy]),
      c.mono fun y hy => m y (by simp [Forest.inputs, hy])⟩

/-- The digest of every input is a listed digest or a marked field of another input on which H is defined. -/
theorem Parse.Opens.parent {H : X → Option Dig} : ∀ {T : Forest X} {l}, P.Opens H T l → ∀ x ∈ T.inputs,
    ∃ h, H x = some h ∧ (h ∈ l.map (·.1) ∨ ∃ x', (H x').isSome ∧ h ∈ (P.marked x').map (·.1))
  | .nil, [], _, _, hx => by simp [Forest.inputs] at hx
  | .cons y s r, (h, τ) :: l, ⟨_, a, b, c⟩, x, hx => by
    simp only [Forest.inputs, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨h, a, .inl (by simp)⟩
    · obtain ⟨g, h1, h2 | h2⟩ := b.parent x hx
      · exact ⟨g, h1, .inr ⟨y, by simp [a], h2⟩⟩
      · exact ⟨g, h1, .inr h2⟩
    · obtain ⟨g, h1, h2 | h2⟩ := c.parent x hx
      · exact ⟨g, h1, .inl (List.mem_cons_of_mem _ h2)⟩
      · exact ⟨g, h1, .inr h2⟩

/-! ### The puzzle

The root tag is τ₀. Lucky T γ says that the challenge γ passes the imbalance that the opening T determines; only its
density in γ matters here. Balance.lean defines it for transactions. -/

variable (τ₀ : Tag) (Lucky : Forest X → Γ → Prop)

/-- (y, T) is a solution for H and G. -/
def Solution (H : X → Option Dig) (G : Dig → Option Γ) (y : Dig) (T : Forest X) : Prop :=
  P.Opens H T [(y, τ₀)] ∧ ∃ γ, G y = some γ ∧ Lucky T γ

/-- A database: a partial function from the inputs of H and of G into Y = Dig × Γ. -/
abbrev Database (X Dig Γ : Type*) := X ⊕ Dig → Option (Dig × Γ)

def Database.H (D : Database X Dig Γ) (x : X) : Option Dig := (D (.inl x)).map (·.1)
def Database.G (D : Database X Dig Γ) (y : Dig) : Option Γ := (D (.inr y)).map (·.2)

/-- The set P: databases with a collision of H or all the entries of a solution. -/
def Won (D : Database X Dig Γ) : Prop :=
  (∃ x x' h, x ≠ x' ∧ D.H x = some h ∧ D.H x' = some h) ∨ ∃ y T, Solution P τ₀ Lucky D.H D.G y T

open Classical in
/-- The number of entries. -/
noncomputable def entries {Q R : Type*} [Fintype Q] (D : Q → Option R) : ℕ := (univ.filter fun z => (D z).isSome).card

variable [Fintype X] [Fintype Dig] [Fintype Γ] [Nonempty Dig] [Nonempty Γ] [DecidableEq X] [DecidableEq Dig]

/-- Lemma 3, for an input of G. -/
theorem one_query_G {ε : ℝ} (hε : ∀ T, pr (Lucky T) ≤ ε) (D : Database X Dig Γ) (hD : ¬ Won P τ₀ Lucky D) (y : Dig) :
    pr (fun r => Won P τ₀ Lucky (Function.update D (.inr y) (some r))) ≤ ε := by
  have hH : ∀ r, Database.H (Function.update D (.inr y) (some r)) = D.H := fun r =>
    funext fun x => by simp [Database.H]
  have key : ∀ r, Won P τ₀ Lucky (Function.update D (.inr y) (some r)) →
      ∃ T, P.Opens D.H T [(y, τ₀)] ∧ Lucky T r.2 := by
    rintro r (h | ⟨y', T, h1, γ, h2, h3⟩)
    · exact absurd (.inl (hH r ▸ h)) hD
    · rw [hH] at h1
      by_cases e : y' = y
      · subst e
        obtain rfl : r.2 = γ := by simpa [Database.G] using h2
        exact ⟨T, h1, h3⟩
      · exact absurd (.inr ⟨y', T, h1, γ, by simpa [Database.G, e] using h2, h3⟩) hD
  by_cases ex : ∃ T, P.Opens D.H T [(y, τ₀)]
  · obtain ⟨T, hT⟩ := ex
    refine (pr_mono (q := fun r => Lucky T r.2) fun r hr => ?_).trans ?_
    · obtain ⟨T', h1, h2⟩ := key r hr
      by_cases e : T' = T
      · exact e ▸ h2
      · obtain ⟨x, _, x', _, n, h, c⟩ := unique_openings P _ _ _ _ _ rfl h1 hT e
        exact absurd (.inl ⟨x, x', h, n, c⟩) hD
    · rw [pr_eq, ex_prod]
      exact ex_le fun _ => (pr_eq _).symm.trans_le (hε T)
  · exact (pr_mono (q := fun r => False) fun r hr => ex ((key r hr).imp fun _ h => h.1)).trans
      ((le_of_eq (by simp [pr])).trans ((pr_nonneg _).trans (hε .nil)))

/-- Lemma 3, for an input of H. -/
theorem one_query_H (s : ℕ) (D : Database X Dig Γ) (hs : entries D + 1 ≤ s) (hD : ¬ Won P τ₀ Lucky D) (x : X) :
    pr (fun r => Won P τ₀ Lucky (Function.update D (.inl x) (some r))) ≤ (f + 1) * s / Fintype.card Dig := by
  classical
  let near : X ⊕ Dig → Finset Dig
    | .inl x' => (D.H x').toFinset ∪ ((P.marked x').map (·.1)).toFinset
    | .inr y => {y}
  let S := (insert (.inl x) (univ.filter fun z => (D z).isSome)).biUnion near
  have hS : S.card ≤ s * (f + 1) := by
    refine (card_biUnion_le_card_mul _ _ (f + 1) ?_).trans
      (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by unfold entries at hs; convert hs)))
    rintro (x' | y) _
    · refine (card_union_le _ _).trans ?_
      have h1 := (List.toFinset_card_le ((P.marked x').map (·.1))).trans ((List.length_map _).le.trans (P.le x'))
      have h2 : (D.H x').toFinset.card ≤ 1 := by cases D.H x' <;> simp
      omega
    · simp [near]
  have hH : ∀ r x', x' ≠ x → Database.H (Function.update D (.inl x) (some r)) x' = D.H x' := fun r x' h => by
    simp [Database.H, h]
  have hx : ∀ r, Database.H (Function.update D (.inl x) (some r)) x = some r.1 := fun r => by simp [Database.H]
  have rec1 : ∀ x' h, D.H x' = some h → h ∈ S := fun x' h e =>
    mem_biUnion.2 ⟨.inl x', by cases hz : D (.inl x') <;> simp_all [Database.H], by simp [near, e]⟩
  have key : ∀ r, Won P τ₀ Lucky (Function.update D (.inl x) (some r)) → r.1 ∈ S := by
    rintro r (⟨a, b, h, n, ha, hb⟩ | ⟨y, T, h1, γ, h2, h3⟩)
    · by_cases e : a = x
      · subst e; rw [hx] at ha; cases ha; exact rec1 b _ (hH r b n.symm ▸ hb)
      by_cases e' : b = x
      · subst e'; rw [hx] at hb; cases hb; exact rec1 a _ (hH r a e ▸ ha)
      exact absurd (.inl ⟨a, b, h, n, hH r a e ▸ ha, hH r b e' ▸ hb⟩) hD
    · have h2' : D.G y = some γ := by simpa [Database.G] using h2
      by_cases m : x ∈ T.inputs
      · obtain ⟨h, e, q⟩ := h1.parent P x m
        rw [hx] at e; cases e
        rcases q with q | ⟨x', q1, q2⟩
        · obtain rfl : r.1 = y := by simpa using q
          exact mem_biUnion.2 ⟨.inr r.1, by cases hz : D (.inr r.1) <;> simp_all [Database.G], by simp [near]⟩
        · refine mem_biUnion.2 ⟨.inl x', ?_, mem_union_right _ (List.mem_toFinset.2 q2)⟩
          by_cases e : x' = x
          · simp [e]
          · rw [hH r x' e] at q1
            cases hz : D (.inl x') <;> simp_all [Database.H]
      · exact absurd (.inr ⟨y, T, h1.mono P fun x' m' h e => hH r x' (by rintro rfl; exact m m') ▸ e, γ, h2', h3⟩) hD
  refine (pr_mono (q := fun r => r.1 ∈ S) key).trans ?_
  rw [pr_eq, ex_prod]
  simp only [ex_const]
  rw [← pr_eq]
  exact pr_le_of_card S (fun _ h => h) (by rw [mul_comm]; exact_mod_cast hS)

/-- Lemma 3. -/
theorem one_query {ε : ℝ} (hε : ∀ T, pr (Lucky T) ≤ ε) (s : ℕ) (D : Database X Dig Γ) (hs : entries D + 1 ≤ s)
    (hD : ¬ Won P τ₀ Lucky D) (z : X ⊕ Dig) :
    pr (fun r => Won P τ₀ Lucky (Function.update D z (some r))) ≤ max ε ((f + 1) * s / Fintype.card Dig) := by
  cases z with
  | inl x => exact le_max_of_le_right (one_query_H P τ₀ Lucky s D hs hD x)
  | inr y => exact le_max_of_le_left (one_query_G P τ₀ Lucky hε D hD y)

/-! ### Lazy sampling -/
section
variable {Q R Out : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [Nonempty R]

/-- The oracle that answers from D where it can, and from O elsewhere. -/
def layer (D : Q → Option R) (O : Q → R) : Q → R := fun z => (D z).getD (O z)

/-- D with the entries of O at the listed points added. -/
def record (O : Q → R) (l : List Q) (D : Q → Option R) : Q → Option R :=
  fun z => if z ∈ l then some (O z) else D z

omit [Fintype Q] [Fintype R] [Nonempty R] in
theorem layer_update (D : Q → Option R) (O : Q → R) (z : Q) (r : R) (h : D z = none) :
    layer D (Function.update O z r) = layer (Function.update D z (some r)) O := by
  funext w; by_cases e : w = z
  · subst e; simp [layer, h]
  · simp [layer, e]

omit [Fintype Q] [Fintype R] [Nonempty R] in
theorem record_cons (O : Q → R) (z : Q) (l : List Q) (D : Q → Option R) :
    record O (z :: l) D = record O l (Function.update D z (some (O z))) := by
  funext w; by_cases e : w = z
  · subst e; simp [record]
  · simp [record, e]

omit [Fintype R] [Nonempty R] in
theorem entries_update (D : Q → Option R) (z : Q) (r : R) :
    entries (Function.update D z (some r)) ≤ entries D + 1 := by
  classical
  refine le_trans (card_le_card fun w hw => ?_) (card_insert_le z _)
  by_cases e : w = z
  · simp [e]
  · simpa [e] using hw

theorem lazy (W : (Q → Option R) → Prop) (δ : ℝ) (hδ : 0 ≤ δ) (q : ℕ)
    (step : ∀ D z, entries D + 1 ≤ q → ¬ W D → pr (fun r => W (Function.update D z (some r))) ≤ δ)
    (t : Alg Q R Out) : ∀ n D, t.AtMost n → entries D + n ≤ q → ¬ W D →
      𝔼 O, ind (W (record (layer D O) (t.asked (layer D O)) D)) ≤ n * δ := by
  induction t with
  | out o =>
    intro n D _ _ hW
    refine ex_le fun O => (ind_neg (by convert hW; funext z; simp [record, Alg.asked])).trans_le (by positivity)
  | ask z k ih =>
    intro n D hn hq hW
    cases n with
    | zero => exact hn.elim
    | succ n =>
      simp only [Alg.asked, record_cons]
      cases hz : D z with
      | some r =>
        have : ∀ O, layer D O z = r := fun O => by simp [layer, hz]
        simp only [this, ← hz, Function.update_eq_self]
        exact (ih r n D (hn r) (by omega) hW).trans (by push_cast; linarith)
      | none =>
        rw [ex_resample z]
        simp only [layer_update _ _ _ _ hz]
        have : ∀ r O, layer (Function.update D z (some r)) O z = r := fun r O => by simp [layer]
        simp only [this]
        calc _ ≤ 𝔼 r, (ind (W (Function.update D z (some r))) + n * δ) := ex_mono fun r => ?_
          _ ≤ _ := by
            rw [expect_add_distrib, ← pr_eq, ex_const]
            have := step D z (by omega) hW
            push_cast; linarith
        by_cases h : W (Function.update D z (some r))
        · rw [ind_pos h]; exact ex_le fun O => (ind_le_one _).trans (le_add_of_nonneg_right (by positivity))
        · rw [ind_neg h, zero_add]
          exact ih r n _ (hn r) (by have := entries_update D z r; omega) h
end

/-- Theorem 1(b). One uniform oracle O gives H (first component) and G (second). A solver with coins ω makes at most q
queries, among them one to each oracle input of its solution. -/
theorem puzzle_ideal {Ω : Type*} [Fintype Ω] [Nonempty Ω] {ε : ℝ} (hε : ∀ T, pr (Lucky T) ≤ ε) (q : ℕ)
    (S : Ω → Alg (X ⊕ Dig) (Dig × Γ) (Dig × Forest X)) (hq : ∀ ω, (S ω).AtMost q)
    (hask : ∀ ω O, .inr ((S ω).run O).1 ∈ (S ω).asked O ∧ ∀ x ∈ ((S ω).run O).2.inputs, .inl x ∈ (S ω).asked O) :
    pr (fun ((ω, O) : Ω × (X ⊕ Dig → Dig × Γ)) =>
      Solution P τ₀ Lucky (fun x => some (O (.inl x)).1) (fun y => some (O (.inr y)).2)
        ((S ω).run O).1 ((S ω).run O).2)
      ≤ q * ε + (f + 1) * q ^ 2 / Fintype.card Dig := by
  have h0 : 0 ≤ ε := (pr_nonneg _).trans (hε .nil)
  rw [pr_eq, ex_prod]
  refine ex_le fun ω => ?_
  have hW : ¬ Won P τ₀ Lucky (fun _ => none : Database X Dig Γ) := by simp [Won, Solution, Database.H, Database.G]
  have := lazy (Won P τ₀ Lucky) _ (le_max_of_le_left h0) q
    (fun D z h1 h2 => one_query P τ₀ Lucky hε q D h1 h2 z) (S ω) q (fun _ => none) (hq ω) (by simp [entries]) hW
  refine (ex_mono fun O => ind_mono ?_).trans (this.trans ?_)
  · rintro ⟨h1, γ, h2, h3⟩
    have e : layer (fun _ => none) O = O := rfl
    rw [e]
    refine .inr ⟨_, _, h1.mono P fun x m h e => ?_, γ, ?_, h3⟩
    · simpa [Database.H, record, (hask ω O).2 x m] using e
    · simpa [Database.G, record, (hask ω O).1] using h2
  · refine (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg h0 (by positivity)) (by positivity)).trans (le_of_eq ?_)
    ring

#print axioms unique_openings
#print axioms unique_walks
#print axioms one_query
#print axioms puzzle_ideal
end MaskedSum
