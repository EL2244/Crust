import LatticeCommitment.Distance
import LatticeCommitment.Leftover

/-! The hedged tape (Lemma 7). Strings under XOR are replaced by arbitrary finite abelian groups. -/
open Finset BigOperators FiniteLaw

namespace LatticeCommitment
variable {Ky W T S : Type*} [AddCommGroup T] [AddCommGroup S] [Fintype T] [Fintype S]

/-- A request: a key, a view, and a tape (t, ϱ). -/
abbrev Request (Ky W T S : Type*) := Ky × W × T × S

/-- The point at which a request evaluates F. -/
def point (U : Ky × T → S) (x : Request Ky W T S) : Ky × W × S := (x.1, x.2.1, x.2.2.2 + U (x.1, x.2.2.1))

/-- rand = t + F_k(view, ϱ + U_k(t)). -/
def rand (U : Ky × T → S) (F : Ky × W × S → T) (x : Request Ky W T S) : T := x.2.2.1 + F (point U x)

/-- **Lemma 7(a).** A uniform tape gives uniform randomness, for any functions F and U. -/
theorem hedge_uniform (U : Ky × T → S) (F : Ky × W × S → T) (k : Ky) (w : W) :
    IsUnif fun p : T × S => rand U F (k, w, p) :=
  (IsUnif.of_bijective (f := fun p : T × S => (rand U F (k, w, p), p.2 + U (k, p.1)))
    (Finite.injective_iff_bijective.1 fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [rand, point, h2, add_left_inj] at h1
      rw [h1, add_left_inj] at h2
      exact Prod.ext h1 h2)).comp isUnif_fst

/-- The answers, newest first, to n requests that are each chosen from the earlier answers. -/
def answers {Q : Type*} (next : List T → Q) (O : Q → T) : ℕ → List T
  | 0 => []
  | n + 1 => O (next (answers next O n)) :: answers next O n

omit [AddCommGroup T] [Fintype T] in
/-- The second request is chosen from the first answer. -/
theorem answers_two {Q : Type*} (next : List T → Q) (O : Q → T) :
    answers next O 2 = [O (next [O (next [])]), O (next [])] := rfl

/-- The requests and answers that a list of answers determines. -/
def trace {Q : Type*} (next : List T → Q) : List T → List (Q × T)
  | [] => []
  | a :: l => (next l, a) :: trace next l

omit [AddCommGroup T] [Fintype T] in
theorem answers_eq {Q : Type*} (next : List T → Q) (O : Q → T) (n : ℕ) (l : List T) :
    answers next O n = l ↔ l.length = n ∧ ∀ p ∈ trace next l, O p.1 = p.2 := by
  induction n generalizing l with
  | zero => cases l <;> simp [answers, trace]
  | succ n ih =>
    cases l with
    | nil => simp [answers]
    | cons a l =>
      simp only [answers, trace, List.cons.injEq, List.length_cons, add_left_inj, List.forall_mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨((ih l).1 h2).1, h2 ▸ h1, ((ih l).1 h2).2⟩,
        fun ⟨h1, h2, h3⟩ => ⟨(ih l).2 ⟨h1, h3⟩ ▸ h2, (ih l).2 ⟨h1, h3⟩⟩⟩

omit [AddCommGroup T] [Fintype T] in
theorem trace_length {Q : Type*} (next : List T → Q) (l : List T) : (trace next l).length = l.length := by
  induction l <;> simp [trace, *]

variable [Fintype Ky] [Fintype W] [DecidableEq Ky] [DecidableEq W] [DecidableEq T] [DecidableEq S]

theorem restrict_unif {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {φ : A → B}
    (h : Function.Injective φ) (c : A → T) : IsUnif fun (F : B → T) a => c a + F (φ a) :=
  (IsUnif.of_surjective_hom (AddMonoidHom.mk' (fun (F : B → T) => F ∘ φ) fun _ _ => rfl) h.surjective_comp_right).comp
    (IsUnif.of_bijective (Equiv.addLeft c).bijective)

theorem collide_le {x y : Request Ky W T S} (h : x ≠ y) :
    prob (fun U : Ky × T → S => point U x = point U y) ≤ 1 / Fintype.card S := by
  obtain ⟨k, w, t, s⟩ := x
  obtain ⟨k', w', t', s'⟩ := y
  by_cases e : (k, t) = (k', t')
  · refine (prob_mono (Q := fun _ => False) fun U hU => h ?_).trans (by simp [prob])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simpa [point] using hU
  · have u := (IsUnif.of_surjective_hom (AddMonoidHom.mk' (fun U : Ky × T → S => U (k, t) - U (k', t'))
      fun a b => by simp only [Pi.add_apply]; abel) fun v => ⟨Pi.single (k, t) v, by simp [Ne.symm e]⟩).comp
      (IsUnif.of_bijective (Equiv.addLeft (s - s')).bijective)
    refine (prob_mono fun U hU => ?_).trans (IsUnif.prob_zero u).le
    have := congrArg (·.2.2) hU
    simp only [point] at this
    show s - s' + (U (k, t) - U (k', t')) = 0
    rw [sub_add_sub_comm, this, sub_self]

theorem fixed_requests (tr : List (Request Ky W T S × T)) :
    (1 - (tr.length : ℝ) ^ 2 / (2 * Fintype.card S)) * prob (fun G : Request Ky W T S → T => ∀ p ∈ tr, G p.1 = p.2)
      ≤ prob fun f : (Ky × T → S) × (Ky × W × S → T) => ∀ p ∈ tr, rand f.1 f.2 p.1 = p.2 := by
  classical
  let A := {x // ∃ p ∈ tr, p.1 = x}
  let ev (g : A → T) : ℝ := if ∀ p (m : p ∈ tr), g ⟨p.1, p, m, rfl⟩ = p.2 then 1 else 0
  let bad (U : Ky × T → S) := ∃ ij ∈ (univ ×ˢ univ : Finset (Fin tr.length × Fin tr.length)).filter (fun x => x.1 < x.2),
    tr[ij.1].1 ≠ tr[ij.2].1 ∧ point U tr[ij.1].1 = point U tr[ij.2].1
  have hbad : prob bad ≤ (tr.length : ℝ) ^ 2 / (2 * Fintype.card S) := by
    refine (prob_exists_le _ _).trans ((sum_le_card_nsmul _ _ (1 / (Fintype.card S : ℝ)) fun ij _ => ?_).trans ?_)
    · by_cases e : tr[ij.1].1 = tr[ij.2].1
      · exact (prob_mono (Q := fun _ => False) fun U hU => hU.1 e).trans (by simp [prob])
      · exact (prob_mono fun U hU => hU.2).trans (collide_le e)
    · rw [card_product_filter_lt, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_choose_two, mul_one_div, div_div]
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) tr.length]
  have ideal : prob (fun G : Request Ky W T S → T => ∀ p ∈ tr, G p.1 = p.2) = 𝔼 g, ev g := by
    rw [← restrict_unif (φ := (Subtype.val : A → _)) Subtype.val_injective 0 ev]
    simp [prob, ev]
  have good : ∀ U, ¬ bad U → prob (fun F => ∀ p ∈ tr, rand U F p.1 = p.2) = 𝔼 g, ev g := fun U hU => by
    have inj : Function.Injective fun x : A => point U x.1 := by
      rintro ⟨_, p, m, rfl⟩ ⟨_, p', m', rfl⟩ e
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 m
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 m'
      by_contra ne
      have ne' : tr[i].1 ≠ tr[j].1 := fun h => ne (Subtype.ext h)
      rcases lt_trichotomy i j with c | c | c
      exacts [hU ⟨(i, j), by simp [c], ne', e⟩, ne' (by rw [c]), hU ⟨(j, i), by simp [c], ne'.symm, e.symm⟩]
    rw [← restrict_unif inj (fun x => x.1.2.2.1) ev]
    simp [prob, ev, rand]
  have e0 : 0 ≤ 𝔼 g, ev g := expect_nonneg fun g _ => by simp only [ev]; split_ifs <;> norm_num
  rw [ideal]
  calc _ ≤ (1 - prob bad) * 𝔼 g, ev g := by gcongr
    _ = 𝔼 U, (1 - @ite _ (bad U) (Classical.propDecidable _) 1 0) * 𝔼 g, ev g := by
        rw [← expect_mul, expect_sub_distrib, Fintype.expect_const, prob]
    _ ≤ 𝔼 U, prob fun F => ∀ p ∈ tr, rand U F p.1 = p.2 := expect_le_expect fun U _ => by
        split_ifs with c
        · rw [sub_self, zero_mul]; exact expect_nonneg fun _ _ => by split_ifs <;> norm_num
        · rw [good U c]; simp
    _ = _ := by rw [prob, ← univ_product_univ, expect_product]; rfl

theorem map_uniform_apply {A B : Type*} [Fintype A] [Nonempty A] (f : A → B) (b : B) :
    (PMF.uniformOfFintype A).map f b = .ofReal (prob fun a => f a = b) := by
  classical
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ b), congrFun (toReal_map_uniform f) b, prob, expect_eq, law, sum_div]
  congr 1
  exact sum_congr rfl fun a _ => by split_ifs <;> simp [unif]

/-- **Lemma 7(b).** With independent random functions for each key, the answers to n adaptive requests are within n² / (2 |S|) of those of a random function of the whole request. -/
theorem hedge_fresh (next : List T → Request Ky W T S) (n : ℕ) :
    Near (n ^ 2 / (2 * Fintype.card S))
      ((PMF.uniformOfFintype ((Ky × T → S) × (Ky × W × S → T))).map fun f => answers next (rand f.1 f.2) n)
      ((PMF.uniformOfFintype (Request Ky W T S → T)).map fun G => answers next G n) := by
  refine Near.symm (.of_dominated fun g => ?_)
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← mul_assoc, map_uniform_apply, map_uniform_apply]
  refine mul_le_mul_left ?_ _
  simp only [answers_eq]
  by_cases e : l.length = n
  · rw [← ENNReal.ofReal_mul' (q := prob _) (expect_nonneg fun _ _ => by split_ifs <;> norm_num)]
    have := fixed_requests (trace next l)
    rw [trace_length, e] at this
    simpa only [e, true_and] using ENNReal.ofReal_le_ofReal this
  · simp [e, prob]

omit [Fintype T] [Fintype S] [Fintype Ky] [Fintype W] [DecidableEq Ky] [DecidableEq W] [DecidableEq T] [DecidableEq S] in
/-- The function U is needed. Without it, two tapes that differ only in t give answers with a known difference. -/
theorem no_salt_mixing (F : Ky × W × S → T) (k : Ky) (w : W) (t t' : T) (s : S) :
    rand 0 F (k, w, t, s) - rand 0 F (k, w, t', s) = t - t' := by simp [rand, point]

#print axioms hedge_uniform
#print axioms hedge_fresh
#print axioms no_salt_mixing
end LatticeCommitment
