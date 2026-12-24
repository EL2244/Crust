import DepthBound.Across
import DepthBound.Short
/-! Lemmas 5 and 6: how much one batch moves into a collision, a lucky challenge or the failure of a record. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y : Type} {h R : ℕ} [Fintype X] [Fintype Y] [Nonempty Y]
  {F : Format Pos X Sym Dg Y h R} {B : ∀ r, F.Pre r → Finset Y}
  {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {p ε : ℝ} {N : X → Pos → Dg → Prop} {Φ : (X → Prop) → Prop}

theorem eps_nonneg (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (few 0 (F.pre 0 (fun _ => F.blank) fun _ => Classical.arbitrary Y)))
    (by exact_mod_cast Fintype.card_pos)
omit [Fintype X] in
theorem e_inj {r r' : Fin (R + 1)} (e : F.cls (F.e r) = F.cls (F.e r')) : r = r' := by
  rcases lt_trichotomy r r' with l | l | l
  exacts [absurd e (e_cls_lt l).ne, l, absurd e (e_cls_lt l).ne']
theorem half_pairs (A : Finset X) (f : X → ℕ) :
    2 * (A.offDiag.filter fun q => f q.1 < f q.2).card ≤ A.card * (A.card - 1) := by
  have e : (A.offDiag.filter fun q => f q.1 < f q.2).card ≤ (A.offDiag.filter fun q => ¬ f q.1 < f q.2).card :=
    card_le_card_of_injOn Prod.swap (fun q hq => by
      have := mem_filter.1 hq
      have o := mem_offDiag.1 this.1
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨o.2.1, o.1, o.2.2.symm⟩, this.2.not_gt⟩) Prod.swap_injective.injOn
  have := card_filter_add_card_filter_not (s := A.offDiag) fun q => f q.1 < f q.2
  rw [offDiag_card] at this
  rw [Nat.mul_sub_one]; omega

variable (g : ∀ x ∈ A, Good (u x))
include g
/-- With the other registers fixed, P says that register x lies in a set of density q. -/
theorem lk_thin {x : X} (hx : x ∈ A) {J : Y → Prop} {q : ℝ} (t : Thin J q) {P Q : DB X Y → Prop} {Γ0 : DB X Y}
    (hP : ∀ Γ, Off A Γ0 Γ → P Γ → In J (Γ x)) (hQ : ∀ Γ, Off A Γ0 Γ → Q Γ → ¬ In J (Γ x)) :
    Lk P (bat A u) (fun Γ => Q Γ ∧ Off A Γ0 Γ) √(6 * q) :=
  (lk_bat_one (fun x hx => (g x hx).con) hx (Real.sqrt_nonneg _) ((g x hx).enter J q t)).mono
    (fun Γ _ ne k => hP Γ fun x hx => (bat_off ne x hx).trans (k.2 x hx)) fun Γ k => hQ Γ k.2 k.1

variable (fl : F.Flat p)
include fl
theorem lk_pair {x x' : X} (hx : x ∈ A) (hx' : x' ∈ A) (ne : x ≠ x') :
    Lk (fun Γ => ∃ y y', Γ x = some y ∧ Γ x' = some y' ∧ F.dig y = F.dig y') (bat A u)
      (fun Γ => ¬ ∃ y y', Γ x = some y ∧ Γ x' = some y' ∧ F.dig y = F.dig y') √(24 * p) := by
  have p0 := fl.nonneg
  have one : ∀ x ∈ A, ∀ x', x ≠ x' → Lk (fun Γ => ∃ y y', Γ x = some y ∧ Γ x' = some y' ∧ F.dig y = F.dig y') (bat {x} u)
      (fun Γ => ¬ ∃ y y', Γ x = some y ∧ Γ x' = some y' ∧ F.dig y = F.dig y') √(6 * p) := fun x hx x' ne =>
    lk_off (Real.sqrt_nonneg _) fun Γ0 => by
      have n : x' ∉ ({x} : Finset X) := fun m => ne (mem_singleton.1 m).symm
      refine lk_thin (fun w hw => mem_singleton.1 hw ▸ g x hx) (mem_singleton_self x)
        (J := fun y => ∃ y', Γ0 x' = some y' ∧ F.dig y = F.dig y') ?_
        (fun Γ o ⟨y, y', a, b, c⟩ => ⟨y, a, y', o x' n ▸ b, c⟩) fun Γ o k ⟨y, a, y', b, c⟩ => k ⟨y, y', a, o x' n ▸ b, c⟩
      unfold Thin
      cases Γ0 x' with
      | none => simp only [reduceCtorEq, false_and, exists_false, filter_false, card_empty, Nat.cast_zero]; positivity
      | some y0 => simpa using fl (F.dig y0)
  refine lk_bat_sub (A' := {x} ∪ {x'}) (by simp [insert_subset_iff, hx, hx']) (fun x hx => (g x hx).con)
    (fun Γ Γ' a => by rw [a x (by simp), a x' (by simp)]; exact id) ?_
  rw [bat_union (by simpa using ne)]
  refine (Lk.mul (K := fun _ => True) (con_bat fun w hw => mem_singleton.1 hw ▸ (g x hx).con)
    (con_bat fun w hw => mem_singleton.1 hw ▸ (g x' hx').con) (Real.sqrt_nonneg _) (fun _ _ _ _ => trivial)
    ((one x hx x' ne).mono (fun _ _ _ _ a => a) fun _ q => q.1)
    ((one x' hx' x ne.symm).mono (fun _ _ _ _ ⟨y, y', a, b, c⟩ => ⟨y', y, b, a, c.symm⟩)
      fun _ q ⟨y, y', a, b, c⟩ => q ⟨y', y, b, a, c.symm⟩)).le (Real.le_sqrt_of_sq_le ?_)
  have := Real.sq_sqrt (show 0 ≤ 6 * p by positivity)
  nlinarith

/-- Lemma 5(a). -/
theorem grow_cl (Γ0 : DB X Y) : Lk (CL F) (bat A u) (fun Γ => ¬ CL F Γ ∧ Off A Γ0 Γ)
    √(A.card * p * (6 * ent A Γ0 + 12 * (A.card - 1 : ℕ))) := by
  have p0 := fl.nonneg
  let f : X → ℕ := fun x => Fintype.equivFin X x
  let J : X → Y → Prop := fun x y => ∃ x' ∉ A, ∃ y', F.pos x = F.pos x' ∧ Γ0 x' = some y' ∧ F.dig y = F.dig y'
  have th : ∀ x, Thin (J x) (ent A Γ0 * p) := fun x => by
    have s : univ.filter (J x) ⊆ (univ.filter fun x => x ∉ A ∧ Γ0 x ≠ none).biUnion
        fun x' => univ.filter fun y => F.dig y = F.dig ((Γ0 x').getD (Classical.arbitrary Y)) := fun y hy => by
      obtain ⟨x', n, y', -, a, b⟩ := (mem_filter.1 hy).2
      exact mem_biUnion.2 ⟨x', by simp [n, a], by simp [a, b]⟩
    unfold Thin
    refine le_trans (le_of_eq (by congr)) (((Nat.cast_le (α := ℝ)).2 ((card_le_card s).trans card_biUnion_le)).trans ?_)
    rw [Nat.cast_sum, mul_assoc, ent, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x' _ => fl _
  refine (Lk.union (A.disjSum (A.offDiag.filter fun q => f q.1 < f q.2))
    (Pi := Sum.elim (fun x Γ => In (J x) (Γ x)) fun q Γ => F.pos q.1 = F.pos q.2 ∧
      ∃ y y', Γ q.1 = some y ∧ Γ q.2 = some y' ∧ F.dig y = F.dig y')
    (a := Sum.elim (fun _ => 6 * (ent A Γ0 * p)) fun _ => 24 * p) ?_ ?_ ?_).le (Real.sqrt_le_sqrt ?_)
  · rintro (_ | _) - <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  · rintro Γ Γ' ne q ⟨x, x', y, y', n, e, a, a', d⟩
    have o : Off A Γ0 Γ := fun x hx => (bat_off ne x hx).trans (q.2 x hx)
    by_cases m : x ∈ A <;> by_cases m' : x' ∈ A
    · rcases lt_trichotomy (f x) (f x') with l | l | l
      · exact ⟨.inr (x, x'), by simp [m, m', n, l], e, y, y', a, a', d⟩
      · exact absurd ((Fintype.equivFin X).injective (Fin.ext l)) n
      · exact ⟨.inr (x', x), by simp [m, m', n.symm, l], e.symm, y', y, a', a, d.symm⟩
    · exact ⟨.inl x, by simp [m], y, a, x', m', y', e, o x' m' ▸ a', d⟩
    · exact ⟨.inl x', by simp [m'], y', a', x, m, y, e.symm, o x m ▸ a, d.symm⟩
    · exact absurd ⟨x, x', y, y', n, e, bat_off ne x m ▸ a, bat_off ne x' m' ▸ a', d⟩ q.1
  · rintro (x | q) hx
    · have m : x ∈ A := by simpa using hx
      exact lk_thin g m (th x) (fun _ _ a => a) fun Γ o n ⟨y, a, x', m', y', e, a', d⟩ =>
        n ⟨x, x', y, y', fun c => m' (c ▸ m), e, a, o x' m' ▸ a', d⟩
    · have m := mem_offDiag.1 (mem_filter.1 (inr_mem_disjSum.1 hx)).1
      by_cases e : F.pos q.1 = F.pos q.2
      · exact (lk_pair g fl m.1 m.2.1 m.2.2).mono (fun _ _ _ _ a => a.2)
          fun Γ n ⟨y, y', a, a', d⟩ => n.1 ⟨_, _, y, y', m.2.2, e, a, a', d⟩
      · exact (lk_zero fun _ _ _ _ a => e a.1).le (Real.sqrt_nonneg _)
  · have c : (2 * (A.offDiag.filter fun q => f q.1 < f q.2).card : ℝ) ≤ A.card * (A.card - 1 : ℕ) := by
      exact_mod_cast half_pairs A f
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul]
    nlinarith

section one
omit fl
variable (lk : Links F N) {j : Fin h} (hj : ∀ x ∈ A, F.cls (F.pos x) = j) {r : Fin (R + 1)} {z : X} {Γ0 : DB X Y}
include lk hj
/-- A queried input at a challenge position is a fresh guess. -/
theorem lucky_in (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y) (m : z ∈ A) :
    Lk (lucky F B N Φ r z) (bat A u) (fun Γ => ¬ lucky F B N Φ r z Γ ∧ Off A Γ0 Γ) √(6 * ε) := by
  have s : ∀ Γ, Off A Γ0 Γ → Same F N z Γ Γ0 := fun Γ o => same_of_lt lk fun x l => o x fun c => l.ne ((hj x c).trans (hj z m).symm)
  refine lk_thin g m (J := fun y => F.pos z = F.e r ∧ F.Complete N Γ0 z ∧ Φ (F.Reach N Γ0 z) ∧
    y ∈ B r (F.pre r (F.syms N Γ0 z) (F.chals N Γ0 z (Classical.arbitrary Y)))) (le_trans (Nat.cast_le.2 (card_le_card
      fun y hy => by simp only [mem_filter] at hy; exact hy.2.2.2.2)) (few r _))
    (fun Γ o ⟨a, b, f, y, c, d⟩ => ⟨y, c, a, (s Γ o).complete b, (s Γ o).reach ▸ f,
      by rwa [← (s Γ o).syms, ← (s Γ o).chals]⟩)
    fun Γ o n ⟨y, c, a, b, f, d⟩ => n ⟨a, (s Γ o).symm.complete b, (s Γ o).reach ▸ f, y, c,
      by rwa [(s Γ o).syms, (s Γ o).chals]⟩
omit g in
theorem lucky_fixed (m : z ∉ A) (k : ¬ (j < F.cls (F.pos z) ∧ Γ0 z ≠ none)) :
    Lk (lucky F B N Φ r z) (bat A u) (fun Γ => ¬ lucky F B N Φ r z Γ ∧ Off A Γ0 Γ) 0 := lk_zero fun Γ Γ' ne q a => by
  have e := bat_off ne z m
  by_cases l : j < F.cls (F.pos z)
  · obtain ⟨y, c, -⟩ := a.2.2.2
    exact k ⟨l, by rw [← q.2 z m, ← e, c]; simp⟩
  · exact q.1 ((same_of_lt lk fun x l' => bat_off ne x fun c => l (hj x c ▸ l')).lucky e a)
end one

/-- Extraction fails although the record is in the database, whose values are cut by tr. -/
def FF {Last Wit : Type} (P : Iop F Last Wit) (N : X → Pos → Dg → Prop) (tr : Pos → Y → Y) (π : Record Pos X Y Last)
    (Γ : DB X Y) : Prop := P.Fail N π (F.shortDB tr Γ) ∧ ∀ a ∈ π.I, F.shortDB tr Γ (π.x a) = some (π.y a)
variable {tr : Pos → Y → Y} (ht : ∀ a y, F.dig (tr a y) = F.dig y)
omit g [Fintype X] [Nonempty Y] in
include ht in
theorem short_thin (a : Pos) (y : Y) : Thin (fun y' => tr a y' = y) p :=
  le_trans (Nat.cast_le.2 (card_le_card fun y' k => mem_filter.2 ⟨mem_univ _, by
    rw [← (mem_filter.1 k).2, ht]⟩)) (fl (F.dig y))
include ht in
theorem lk_match {Last : Type} (π : Record Pos X Y Last) :
    Lk (fun Γ => ¬ ∀ a ∈ π.I, F.shortDB tr Γ (π.x a) = some (π.y a)) (bat A u)
      (fun Γ => ∀ a ∈ π.I, F.shortDB tr Γ (π.x a) = some (π.y a)) √(6 * A.card * p) := by
  have p0 := fl.nonneg
  refine (Lk.union A (Pi := fun x Γ => ∃ a ∈ π.I, π.x a = x ∧ F.shortDB tr Γ x ≠ some (π.y a)) (a := fun _ => 6 * p)
    (fun _ _ => by positivity) (fun Γ Γ' ne q n => ?_) fun x hx => ?_).le (le_of_eq (by simp; ring_nf))
  · simp only [not_forall] at n
    obtain ⟨a, ha, n⟩ := n
    exact ⟨_, by_contra fun m => n ((congrArg _ (bat_off ne _ m)).trans (q a ha)), a, ha, rfl, n⟩
  · by_cases e : ∃ a ∈ π.I, π.x a = x
    · obtain ⟨a, ha, rfl⟩ := e
      exact (lk_bat_one (fun x hx => (g x hx).con) hx (Real.sqrt_nonneg _)
        ((g _ hx).leave _ p (short_thin fl ht (F.pos (π.x a)) (π.y a)))).mono
        (fun Γ Γ' _ q ⟨b, hb, e, n⟩ ⟨y, c, d⟩ => n (by
          rw [← q b hb, e, q a ha, Format.shortDB, c, Option.map_some, d]))
        fun Γ q => Option.map_eq_some_iff.1 (q a ha)
    · exact (lk_zero fun _ _ _ _ ⟨a, ha, k, _⟩ => e ⟨a, ha, k⟩).le (Real.sqrt_nonneg _)

variable (lk : Links F N)
include lk
include ht in
/-- Lemma 6. -/
theorem grow_fail [Fintype Pos] {Last Wit : Type} (P : Iop F Last Wit) (π : Record Pos X Y Last) {j : Fin h}
    (hj : ∀ x ∈ A, F.cls (F.pos x) = j) (small : A.card * p ≤ 1 / 2 ^ 20) :
    Lk (FF P N tr π) (bat A u) (fun Γ => ¬ FF P N tr π Γ) √((6.03 * Ncls F j + 27) * A.card * p) := by
  have p0 := fl.nonneg
  have sm : ∀ Γ Γ', Same F N (π.x F.root) Γ Γ' → P.Fail N π (F.shortDB tr Γ) → P.Fail N π (F.shortDB tr Γ') :=
    fun Γ Γ' s0 f => have s := same_short ht s0; f.imp (fun n c => n (s.symm.complete c)) fun n => by rwa [Iop.extract, ← s.syms, ← s.chals]
  have a : Lk (fun Γ => P.Fail N π (F.shortDB tr Γ)) (bat A u) (fun Γ => ¬ P.Fail N π (F.shortDB tr Γ)) √((6.03 * Ncls F j + 21) * A.card * p) := by
    by_cases hz : j < F.cls (F.pos (π.x F.root))
    · have om : ∀ Γ, ¬ P.Fail N π (F.shortDB tr Γ) → Om F N j (π.x F.root) Γ := fun Γ n =>
        walk_omega_complete (by_contra fun c => n (Or.inl (by simpa only [Format.Complete, reach_short ht] using c)))
      have c : ((A.image F.pos).card : ℝ) ≤ Ncls F j := Nat.cast_le.2 (card_le_card fun b hb => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        exact mem_filter.2 ⟨mem_univ _, hj x hx⟩)
      refine (Lk.union (univ : Finset Bool) (Pi := fun b Γ => if b then ¬ Om F N j (π.x F.root) Γ else
        P.Fail N π (F.shortDB tr Γ) ∧ Om F N j (π.x F.root) Γ) (a := fun b => if b then 21 * A.card * p else
        6.03 * (A.image F.pos).card * A.card * p) (fun _ _ => by split_ifs <;> positivity) (fun Γ _ _ _ f => ?_)
        ?_).le (Real.sqrt_le_sqrt ?_)
      · by_cases o : Om F N j (π.x F.root) Γ
        exacts [⟨false, mem_univ _, by simp [f, o]⟩, ⟨true, mem_univ _, by simp [o]⟩]
      · rintro (_ | _) -
        · exact (walk_omega_inside lk g fl hj hz (fun Γ Γ' s _ => sm Γ Γ' s) small).mono
            (fun _ _ _ _ a => by simpa using a) fun Γ q => ⟨q, om Γ q⟩
        · exact (walk_omega_leave lk g fl hj hz).mono (fun _ _ _ _ a => by simpa using a) om
      · have : (0 : ℝ) ≤ A.card * p := by positivity
        simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
        nlinarith
    · exact (lk_zero fun Γ Γ' ne q f => q (sm _ _ (same_of_lt lk fun x l => bat_off ne x fun c =>
        hz (hj x c ▸ l)) f)).le (Real.sqrt_nonneg _)
  have b := (lk_match (fun x hx => (g x hx).adj) fl ht π).adj (Real.sqrt_nonneg _)
  simp only [bat_adj, conjTranspose_conjTranspose] at b
  exact (Lk.split (P := FF P N tr π) (Q := fun Γ => ¬ FF P N tr π Γ) (Q' := fun Γ => P.Fail N π (F.shortDB tr Γ)) (by positivity) (by positivity)
    (b.mono (fun _ _ _ _ f => f.2) fun _ q m => q.1 ⟨q.2, m⟩)
    (a.mono (fun _ _ _ _ f => f.1) fun _ q => q.2)).le (le_of_eq (by congr 1; ring))

variable (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y)
include few
/-- Lemma 5(b). -/
theorem grow_g [Fintype Pos] {j : Fin h} (hj : ∀ x ∈ A, F.cls (F.pos x) = j) (small : A.card * p ≤ 1 / 2 ^ 20)
    (r : Fin (R + 1)) (Γ0 : DB X Y) : Lk (G F B N Φ r) (bat A u) (fun Γ => ¬ G F B N Φ r Γ ∧ Off A Γ0 Γ)
      √(A.card * ((if j = F.cls (F.e r) then 6 * ε else 0) +
        if j < F.cls (F.e r) then (6.03 * Ncls F j + 21) * entAt F (F.e r) A Γ0 * p else 0)) := by
  have p0 := fl.nonneg
  have e0 := eps_nonneg few
  refine (Lk.union univ (Pi := lucky F B N Φ r) (a := fun z => (if z ∈ A then (if j = F.cls (F.e r) then 6 * ε else 0) else 0) +
    if z ∉ A ∧ Γ0 z ≠ none ∧ F.pos z = F.e r then
      (if j < F.cls (F.e r) then (6.03 * Ncls F j + 21) * A.card * p else 0) else 0)
    (fun _ _ => by positivity) (fun _ _ _ _ ⟨z, a⟩ => ⟨z, mem_univ _, a⟩) fun z _ => ?_).le
      (Real.sqrt_le_sqrt (le_of_eq ?_))
  · have nq : ∀ Γ, ¬ G F B N Φ r Γ ∧ Off A Γ0 Γ → ¬ lucky F B N Φ r z Γ ∧ Off A Γ0 Γ := fun Γ q => ⟨fun a => q.1 ⟨z, a⟩, q.2⟩
    by_cases e : F.pos z = F.e r
    swap
    · exact (lk_zero fun _ _ _ _ a => e a.1).le (Real.sqrt_nonneg _)
    by_cases m : z ∈ A
    · have : j = F.cls (F.e r) := by rw [← e, hj z m]
      simp only [m, this, if_true, not_true, false_and, if_false, add_zero]
      exact (lucky_in g lk hj few m).mono (fun _ _ _ _ a => a) nq
    by_cases k : j < F.cls (F.pos z) ∧ Γ0 z ≠ none
    · rw [if_neg m, if_pos ⟨m, k.2, e⟩, if_pos (e ▸ k.1), zero_add]
      exact (walk_across lk g fl hj k.1 (fun _ _ s => s.lucky) small fun _ a => walk_omega_complete a.2.1).mono
        (fun _ _ _ _ a => a) fun Γ q => (nq Γ q).1
    · exact ((lucky_fixed lk hj m k).mono (fun _ _ _ _ a => a) nq).le (Real.sqrt_nonneg _)
  · generalize (if j = F.cls (F.e r) then 6 * ε else 0) = c
    by_cases l : j < F.cls (F.e r)
    · simp only [if_pos l]
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, filter_mem_eq_inter, univ_inter,
        nsmul_eq_mul, nsmul_eq_mul, entAt]
      ring
    · simp [if_neg l]

/-- Lemma 5(c). -/
theorem grow_bad (one : A.card ≤ 1) (small : A.card * p ≤ 1 / 2 ^ 20) (Γ0 : DB X Y) :
    Lk (Bad F B N Φ) (bat A u) (fun Γ => ¬ Bad F B N Φ Γ ∧ Off A Γ0 Γ) √(6 * ε + 12.03 * ent A Γ0 * p) := by
  have p0 := fl.nonneg
  have e0 := eps_nonneg few
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (lk_zero fun Γ Γ' ne q a => q.1 ((funext fun x => bat_off ne x (notMem_empty x) : Γ = Γ') ▸ a)).le
      (Real.sqrt_nonneg _)
  obtain rfl : A = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun w hw => card_le_one.1 one w hw x hx⟩
  have hj : ∀ w ∈ ({x} : Finset X), F.cls (F.pos w) = F.cls (F.pos x) := fun w hw => by rw [mem_singleton.1 hw]
  refine (Lk.union (univ : Finset (Option X)) (Pi := fun o => o.elim (CL F) fun z Γ => ∃ r, lucky F B N Φ r z Γ)
    (a := fun o => o.elim (6 * ent {x} Γ0 * p) fun z => (if z ∈ ({x} : Finset X) then 6 * ε else 0) +
      if z ∉ ({x} : Finset X) ∧ Γ0 z ≠ none then 6.03 * p else 0) ?_ ?_ ?_).le (Real.sqrt_le_sqrt (le_of_eq ?_))
  · rintro (_ | _) - <;> simp only [Option.elim] <;> positivity
  · rintro Γ - - - (c | ⟨r, z, a⟩)
    exacts [⟨none, mem_univ _, c⟩, ⟨some z, mem_univ _, r, a⟩]
  · rintro (_ | z) -
    · exact ((grow_cl g fl Γ0).mono (fun _ _ _ _ a => a) fun _ q => ⟨fun c => q.1 (Or.inl c), q.2⟩).le
        (Real.sqrt_le_sqrt (le_of_eq (by simp only [card_singleton, Option.elim]; push_cast; ring)))
    by_cases e : ∃ r, F.pos z = F.e r
    swap
    · exact (lk_zero fun _ _ _ _ ⟨r, a⟩ => e ⟨r, a.1⟩).le (Real.sqrt_nonneg _)
    obtain ⟨r, e⟩ := e
    have pq : ∀ Γ Γ', bat {x} u Γ Γ' ≠ 0 → ¬ Bad F B N Φ Γ' ∧ Off {x} Γ0 Γ' → (∃ r, lucky F B N Φ r z Γ) → lucky F B N Φ r z Γ :=
      fun _ _ _ _ ⟨r', a⟩ => e_inj (F := F) (r := r') (r' := r) (by rw [← a.1, e]) ▸ a
    have nq : ∀ Γ, ¬ Bad F B N Φ Γ ∧ Off {x} Γ0 Γ → ¬ lucky F B N Φ r z Γ ∧ Off {x} Γ0 Γ :=
      fun Γ q => ⟨fun a => q.1 (Or.inr ⟨r, z, a⟩), q.2⟩
    simp only [Option.elim]
    by_cases m : z ∈ ({x} : Finset X)
    · rw [if_pos m, if_neg fun c => c.1 m, add_zero]
      exact (lucky_in g lk hj few m).mono pq nq
    by_cases k : F.cls (F.pos x) < F.cls (F.pos z) ∧ Γ0 z ≠ none
    · rw [if_neg m, if_pos ⟨m, k.2⟩, zero_add]
      exact ((walk_omega_inside lk g fl hj k.1 (G := lucky F B N Φ r z) (fun _ _ s => s.lucky) small).mono
        (fun Γ Γ' a b c => ⟨pq Γ Γ' a b c, walk_omega_complete (pq Γ Γ' a b c).2.1⟩)
        fun Γ q => ⟨(nq Γ q).1, walk_omega_cl lk fun c => q.1 (Or.inl c)⟩).le (le_of_eq (by simp))
    · exact ((lucky_fixed lk hj m k).mono pq nq).le (Real.sqrt_nonneg _)
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul,
      nsmul_eq_mul, ent, card_singleton]
    push_cast; ring

end DepthBound
