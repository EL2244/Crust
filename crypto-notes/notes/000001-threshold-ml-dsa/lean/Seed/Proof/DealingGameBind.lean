import Seed.Statement.DealingGame
import Seed.Proof.Dealing.Bind
import Seed.Proof.Tree
/-! # A corrupt dealer: binding in the random-oracle model

Points that lie on no polynomial of degree d hold d + 2 points that lie on none. For one header, the weights that let a
response pass on such a set are few, and the weights of a header are uniform at the first call that names it. -/
noncomputable section
namespace Seed.DealingGame.Corrupt
open Classical Finset Polynomial Common Seed.Dealing
open scoped ENNReal
variable {F K : Type} [Field F] {U k : ℕ}

/-- At most d + 1 points lie on a polynomial of degree at most d. -/
theorem onPoly_of_card {d : ℕ} {A : Finset F} (hA : #A ≤ d + 1) (y : F → F) : OnPoly d A y := by
  refine ⟨Lagrange.interpolate A id y, ?_, fun j hj => Lagrange.eval_interpolate_at_node y (Set.injOn_id _) hj⟩
  have h := Lagrange.degree_interpolate_lt y (s := A) (v := id) (Set.injOn_id _)
  by_cases h0 : Lagrange.interpolate A id y = 0
  · simp [h0]
  · have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 h
    omega

/-- Points that lie on no polynomial of degree at most d hold d + 2 points that lie on none. -/
theorem exists_loose_subset {d : ℕ} {A : Finset F} {y : F → F} (h : ¬ OnPoly d A y) :
    ∃ G ⊆ A, #G = d + 2 ∧ ¬ OnPoly d G y := by
  have hc : d + 1 ≤ #A := by
    by_contra hc
    exact h (onPoly_of_card (by omega) y)
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨P, hP, hPB⟩ := onPoly_of_card hBc.le y
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ A, P.eval j ≠ y j := by
    by_contra hn
    exact h ⟨P, hP, fun j hj => by_contra fun e => hn ⟨j, hj, e⟩⟩
  have hjB : j ∉ B := fun e => hne (hPB j e)
  refine ⟨insert j B, insert_subset hj hB, by rw [card_insert_of_notMem hjB, hBc], ?_⟩
  rintro ⟨Q, hQ, hQB⟩
  have : Q = P := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq B ?_ fun x hx => ?_
    · calc (Q - P).degree ≤ d := (Polynomial.degree_sub_le _ _).trans
            (max_le (Polynomial.degree_le_of_natDegree_le hQ) (Polynomial.degree_le_of_natDegree_le hP))
        _ < #B := by rw [hBc]; exact_mod_cast Nat.lt_succ_self d
    · rw [hQB x (mem_insert_of_mem hx), hPB x hx]
  exact hne (this ▸ hQB j (mem_insert_self _ _))

variable [Fintype F]
/-- The weights that let a response pass on the set G, on which the points y are loose. -/
def badOn (d : ℕ) (y : F → Point F U k) (G : Finset F) : Finset (Weights F U k) :=
  {g | (∃ i, ¬ OnPoly d G fun j => (y j).1 i) ∧ ∃ Z : Fin k → F[X], (∀ c, (Z c).natDegree ≤ d) ∧
    ∀ j ∈ G, Accepts g Z j (y j)}
/-- The weights that do so on some set of d + 2 members. -/
def bad (M : Finset F) (d : ℕ) (y : F → Point F U k) : Finset (Weights F U k) :=
  (M.powersetCard (d + 2)).biUnion (badOn d y)

theorem card_badOn (d : ℕ) (y : F → Point F U k) (G : Finset F) :
    #(badOn d y G) ≤ Fintype.card (Weights F U k) / Fintype.card F ^ k := by
  by_cases hi : ∃ i, ¬ OnPoly d G fun j => (y j).1 i
  · obtain ⟨i, hi⟩ := hi
    have hb := binding d k U G (fun j => (y j).1) (fun j => (y j).2) i.pos ⟨i, hi⟩
    have hF : (0 : ℝ) < Fintype.card F ^ k := by positivity
    have hW : (0 : ℝ) < Fintype.card (Weights F U k) := by exact_mod_cast Fintype.card_pos
    rw [Nat.le_div_iff_mul_le (by positivity)]
    unfold share at hb
    rw [div_le_div_iff₀ (by convert hW) hF, one_mul] at hb
    have hs : (#(badOn d y G) : ℝ) * Fintype.card F ^ k ≤ Fintype.card (Weights F U k) := by
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun g hg => ?_)) hF.le)
        (hb.trans (le_of_eq (by congr!)))
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩
    exact_mod_cast hs
  · rw [show badOn d y G = ∅ from filter_eq_empty_iff.2 fun g _ h => hi h.1]
    exact Nat.zero_le _

theorem card_bad (M : Finset F) (d : ℕ) (y : F → Point F U k) :
    #(bad M d y) ≤ (#M).choose (d + 2) * (Fintype.card (Weights F U k) / Fintype.card F ^ k) := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun G _ => card_badOn d y G).trans ?_)
  rw [card_powersetCard, smul_eq_mul]

theorem mem_bad {ω : Draws F K U k} {M : Finset F} {d : ℕ} {h : Header F K U k} {Z : Fin k → F[X]} {A : Finset F}
    (hl : Loose ω M d h Z A) : ω.2 h ∈ bad M d (point ω h) := by
  obtain ⟨hA, hZ, hacc, i, hi⟩ := hl
  obtain ⟨G, hG, hc, hG'⟩ := exists_loose_subset hi
  exact mem_biUnion.2 ⟨G, mem_powersetCard.2 ⟨hG.trans hA, hc⟩,
    mem_filter.2 ⟨mem_univ _, ⟨i, hG'⟩, Z, hZ, fun j hj => hacc j (hG hj)⟩⟩

/-- The header that a call names. -/
def Call.header : Call F K U k → Option (Header F K U k) | .stream .. => none | .weigh h => some h | .post h .. => some h

omit [Fintype F] in
theorem first_named {h : Header F K U k} {xs : List (Call F K U k)} (hx : ∃ x ∈ xs, x.header = some h) :
    ∃ x ys, x :: ys <:+ xs ∧ x.header = some h ∧ Call.weigh h ∉ ys := by
  induction xs with
  | nil => simp at hx
  | cons y zs ih =>
    by_cases hz : ∃ x ∈ zs, x.header = some h
    · obtain ⟨x, ys, hs, hh⟩ := ih hz
      exact ⟨x, ys, hs.trans (List.suffix_cons y zs), hh⟩
    · obtain ⟨x, hx, hh⟩ := hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, zs, List.suffix_rfl, hh, fun e => hz ⟨_, e, rfl⟩⟩
      · exact absurd ⟨x, hx, hh⟩ hz

variable [Fintype K]
/-- The weights of a header that no call of H(weigh; ·) has read are bad on a small share of the draws. -/
theorem fresh_le (τ : (F → Point F U k) → F → Point F U k) (M : Finset F) (d : ℕ) (h : Header F K U k) (xs : List (Call F K U k)) (hn : Call.weigh h ∉ xs)
    (A : Finset (Draws F K U k)) (hA : Tree.Whole (fun ω _ x => reply ω x) xs A) :
    (#{ω ∈ A | ω.2 h ∈ bad M d (τ (point ω h))} : ℝ≥0∞) ≤
      ((#M).choose (d + 2) / Fintype.card F ^ k : ℝ≥0∞) * #A := by
  have hm := Tree.card_meets_le (Ω := Draws F K U k) (fun ω => ω.2 h) (fun ω g => (ω.1, Function.update ω.2 h g))
    (fun ω g => by simp) (fun ω => by simp) (fun ω g g' => by simp) A
    (fun ω hω g => hA ω hω _ fun x ys hs => by
      cases x with
      | weigh h' =>
        have : h' ≠ h := fun e => hn (e ▸ hs.subset List.mem_cons_self)
        simp [reply, Function.update_of_ne this]
      | _ => rfl)
    (fun ω => bad M d (τ (point ω h))) (fun _ _ _ => rfl) _ fun ω _ => card_bad M d (τ (point ω h))
  have hW : (Fintype.card (Weights F U k) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hF : (Fintype.card F ^ k : ℝ≥0∞) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  rw [← ENNReal.mul_le_mul_iff_left hW (ENNReal.natCast_ne_top _)]
  refine le_trans (le_of_eq (by congr!)) (hm.trans ?_)
  have hd : ((Fintype.card (Weights F U k) / Fintype.card F ^ k : ℕ) : ℝ≥0∞) ≤
      Fintype.card (Weights F U k) / Fintype.card F ^ k := by
    rw [ENNReal.le_div_iff_mul_le (.inl hF) (.inl (by finiteness))]
    exact_mod_cast Nat.div_mul_le_self _ _
  rw [Nat.cast_mul]
  calc _ ≤ ((#M).choose (d + 2) * (Fintype.card (Weights F U k) / Fintype.card F ^ k) : ℝ≥0∞) * #A := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- An event on posts that makes the weights bad for the points, read through τ, is rare. -/
theorem binds_of (τ : (F → Point F U k) → F → Point F U k) (M : Finset F) (d : ℕ)
    (L : Draws F K U k → Header F K U k → (Fin k → F[X]) → Finset F → Prop)
    (hL : ∀ ω h Z A, L ω h Z A → ω.2 h ∈ bad M d (τ (point ω h)))
    (𝒜 : Prog (Call F K U k) Call.Reply Unit) (n : ℕ) (hn : 𝒜.Calls (· matches .weigh _ | .post ..) n) :
    chance (fun (ω : Draws F K U k) x xs => (reply ω x, x :: xs)) [] 𝒜
      (fun _ ω xs => ∃ h Z A, Call.post h Z A ∈ xs ∧ L ω h Z A) ≤ n * (#M).choose (d + 2) / Fintype.card F ^ k := by
  have e := Tree.chance_eq (Ω := Draws F K U k) (fun x xs => x :: xs) [] (fun ω _ x => reply ω x) 𝒜
    fun _ ω xs => ∃ h Z A, Call.post h Z A ∈ xs ∧ L ω h Z A
  have ha : ∀ xs : List (Call F K U k), Tree.after (fun x xs => x :: xs) [] xs = xs := fun xs => List.foldr_cons_nil
  simp only [ha] at e
  rw [e]
  have hb := Tree.hits_le (Ω := Draws F K U k) (fun ω _ x => reply ω x)
    (fun ω xs x => ∃ h, x.header = some h ∧ Call.weigh h ∉ xs ∧ ω.2 h ∈ bad M d (τ (point ω h))) (fun _ _ => False)
    (fun _ => 0) (· matches .weigh _ | .post ..) ((#M).choose (d + 2) / Fintype.card F ^ k)
    (fun xs x A hA => by
      simp only [zero_mul, add_zero, zero_add]
      have key : ∀ h, x.header = some h → (#{ω ∈ A | ∃ h, x.header = some h ∧ Call.weigh h ∉ xs ∧
          ω.2 h ∈ bad M d (τ (point ω h))} : ℝ≥0∞) ≤ ((#M).choose (d + 2) / Fintype.card F ^ k : ℝ≥0∞) * #A := by
        intro h hh
        by_cases hw : Call.weigh h ∈ xs
        · rw [filter_eq_empty_iff.2 fun ω _ ⟨h', e1, e2, _⟩ => e2 (by rw [hh] at e1; cases e1; exact hw)]
          simp
        · refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) (fresh_le τ M d h xs hw A hA)
          obtain ⟨hω, h', e1, -, e3⟩ := mem_filter.1 hω
          rw [hh] at e1; cases e1
          exact mem_filter.2 ⟨hω, e3⟩
      cases x with
      | stream j κ => simp [Call.header]
      | weigh h => refine le_trans (le_of_eq (by congr!)) ((key h rfl).trans (le_of_eq (by simp)))
      | post h Z B => refine le_trans (le_of_eq (by congr!)) ((key h rfl).trans (le_of_eq (by simp))))
    (fun xs A _ => by simp) 𝒜 n hn
  have hle := (Tree.prob_mono (Ω := Draws F K U k) (fun ω _ x => reply ω x) 𝒜
    (E := fun _ ω xs => ∃ h Z A, Call.post h Z A ∈ xs ∧ L ω h Z A) fun _ ω xs ⟨h, Z, A, hx, hl⟩ => by
      obtain ⟨x, ys, hs, hh, hw⟩ := first_named (h := h) ⟨_, hx, rfl⟩
      exact .inr ⟨x, ys, hs, h, hh, hw, hL ω h Z A hl⟩).trans hb
  have hF : (Fintype.card F ^ k : ℝ≥0∞) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  refine (ENNReal.toReal_mono (by finiteness) hle).trans (le_of_eq ?_)
  simp [ENNReal.toReal_div, mul_div_assoc]

theorem binds : Binds F K := fun _ _ d M 𝒜 n hn => binds_of id M d _ (fun _ _ _ _ hl => mem_bad hl) 𝒜 n hn

theorem bindsZero : BindsZero F K := fun U k d M 𝒜 n h0 hn => by
  rw [← card_insert_of_notMem h0]
  refine binds_of (fun y => Function.update y 0 0) (insert 0 M) d _ (fun ω h Z A ⟨hA, hZ, hacc, i, hi⟩ => ?_) 𝒜 n hn
  have hne : ∀ j ∈ A, j ≠ 0 := fun j hj e => h0 (e ▸ hA hj)
  obtain ⟨G, hG, hc, hG'⟩ := exists_loose_subset (d := d) (A := insert 0 A)
    (y := fun j => (Function.update (point ω h) 0 0 j).1 i) fun ⟨P, hP, hP'⟩ => hi ⟨P, hP,
      by simpa using hP' 0 (mem_insert_self _ _),
      fun j hj => by simpa [Function.update_of_ne (hne j hj)] using hP' j (mem_insert_of_mem hj)⟩
  refine mem_biUnion.2 ⟨G, mem_powersetCard.2 ⟨hG.trans (insert_subset_insert _ hA), hc⟩,
    mem_filter.2 ⟨mem_univ _, ⟨i, hG'⟩, Z, fun c => (hZ c).1, fun j hj => ?_⟩⟩
  rcases mem_insert.1 (hG hj) with rfl | hj
  · intro c
    simp [(hZ c).2]
  · rw [Function.update_of_ne (hne j hj)]
    exact hacc j hj
end Seed.DealingGame.Corrupt
