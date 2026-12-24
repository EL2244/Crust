import Refine.SeedEngineFirm.Proof.Honest.Fit.View
/-! # A fit keeps the points of honest holders -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Fit
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
variable {t : keys.Terms} {ring : program.Ring} {c H A S S' : ℕ} {y y' : ℕ → Vec}

/-! ## Sets as numbers -/
theorem word_of (h : Valid t) (hH : H < 2 ^ t.n.val) : H < 2 ^ 32 := (small_set h hH (Nat.and_self H)).2
theorem bit_iff (h : Valid t) {l : ℕ} (hl : l < t.n.val) : l ∈ members H ↔ H.testBit l := by
  have := (sizes h).1
  simp [mem_members, show l < 32 by omega]
theorem testBit_less (e : S &&& H = S) (l : ℕ) : (H - S).testBit l = (H.testBit l && !S.testBit l) := by
  induction l generalizing H S with
  | zero => ?_
  | succ l ih => ?_
  all_goals
    have le : S ≤ H := e ▸ Nat.and_le_right
    have b : S % 2 = 1 → H % 2 = 1 := by
      have := congrArg (·.testBit 0) e
      simp only [Nat.testBit_zero] at this
      intro c
      simpa [c] using this
  · simp only [Nat.testBit_zero, ← decide_not, ← Bool.decide_and]
    exact decide_eq_decide.2 (by omega)
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (H - S) / 2 = H / 2 - S / 2 by omega]
    exact ih (by rw [← Nat.and_div_two, e])
theorem members_less' (e : S &&& H = S) : members (H - S) = members H \ members S := by
  ext l
  simp only [mem_members, testBit_less e, mem_sdiff]
  cases H.testBit l <;> cases S.testBit l <;> simp

/-! ## Points that fit -/
theorem lie_mono (h : Lie t ring c S y) (s : members S' ⊆ members S) : Lie t ring c S' y := by
  cases ring <;> exact fun i hi => let ⟨g, a, b⟩ := h i hi; ⟨g, a, fun l hl => b l (s hl)⟩
theorem lie_congr (h : Lie t ring c S y) (e : ∀ l ∈ members S, y l = y' l) : Lie t ring c S y' := by
  cases ring <;> exact fun i hi => let ⟨g, a, b⟩ := h i hi; ⟨g, a, fun l hl => by simp only [← e l hl]; exact b l hl⟩
theorem lie_none (S y) : Lie t ring 0 S y := by cases ring <;> exact fun i hi => absurd hi (by omega)
theorem agreed_spec (h : S ∈ agreed t ring c H y) : Quorum t ring c H y S ∧ ∀ S', Quorum t ring c H y S' → S' &&& S = S' := by
  unfold agreed at h
  split at h
  · rename_i ex
    obtain rfl : ex.choose = S := Option.some.inj h
    exact ex.choose_spec
  · cases h
/-- Two lists of points that fit and agree at f + 1 holders lie on the same polynomials. -/
theorem View.common {R : Type} [CommRing R] (V : View t ring R) {T : Finset ℕ} (hT : T ⊆ range t.n.val) (a : Lie t ring c S y) (b : Lie t ring c S' y')
    (s : T ⊆ members S ∩ members S') (k : t.f.val < #T) (e : ∀ l ∈ T, y l = y' l) : ∀ i < c, ∃ g : R[X], g.natDegree ≤ t.f.val ∧
      (∀ l ∈ members S, g.eval (V.x l) = (V.val (y l)).getD i 0) ∧ ∀ l ∈ members S', g.eval (V.x l) = (V.val (y' l)).getD i 0 := fun i hi => by
  obtain ⟨g, g1, g2⟩ := (V.lie' ..).1 a i hi
  obtain ⟨g', g1', g2'⟩ := (V.lie' ..).1 b i hi
  obtain rfl := SeedEngine.Interp.ext V.x T (V.apart.mono hT) g g' (by omega) (by omega) fun l hl => by
    simp only [g2 l (mem_inter.1 (s hl)).1, g2' l (mem_inter.1 (s hl)).2, e l hl]
  exact ⟨g, g1, g2, g2'⟩
/-- The first f + 1 points give the value of the polynomial. -/
theorem View.read {R : Type} [CommRing R] (V : View t ring R) (hS : S < 2 ^ t.n.val) (k : t.f.val < #(members S)) {g : R[X]} {u : ℕ → R}
    (g1 : g.natDegree ≤ t.f.val) (g2 : ∀ l ∈ members S, g.eval (V.x l) = u l) (z : R) : lagr V.x (panelOf t S) z u = g.eval z := by
  obtain ⟨p1, p2, p3⟩ := first_panel S t.f.val
  refine lagr_eval ((V.apart.mono (members_range hS)).mono p1) ?_ (fun l hl => g2 l (p1 hl)) z
  rcases p3 with e | e <;> rw [e] <;> omega
theorem through_same (h : Valid t) (hr : Viewed ring) (hS : S < 2 ^ t.n.val) (hS' : S' < 2 ^ t.n.val) {T : Finset ℕ}
    (a : Lie t ring c S y) (b : Lie t ring c S' y') (s : T ⊆ members S ∩ members S') (k : t.f.val < #T) (e : ∀ l ∈ T, y l = y' l) (z) :
    through t ring c S y z = through t ring c S' y' z := by
  obtain ⟨R, _, ⟨V⟩⟩ := exists_view h hr
  rw [V.through_eq, V.through_eq]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  obtain ⟨g, g1, g2, g3⟩ := V.common ((s.trans inter_subset_left).trans (members_range hS)) a b s k e i (List.mem_range.1 hi)
  rw [V.read hS (k.trans_le (card_le_card (s.trans inter_subset_left))) g1 g2, V.read hS' (k.trans_le (card_le_card (s.trans inter_subset_right))) g1 g3]
/-- Such lists fit together, on the second list. -/
theorem lie_join (h : Valid t) (hr : Viewed ring) {T : Finset ℕ} (hT : T ⊆ range t.n.val) (a : Lie t ring c S y) (b : Lie t ring c S' y')
    (s : T ⊆ members S ∩ members S') (k : t.f.val < #T) (e : ∀ l ∈ T, y l = y' l) {U : ℕ}
    (hU : ∀ l ∈ members U, l ∈ members S' ∨ l ∈ members S ∧ y l = y' l) : Lie t ring c U y' := by
  obtain ⟨R, _, ⟨V⟩⟩ := exists_view h hr
  refine (V.lie' ..).2 fun i hi => ?_
  obtain ⟨g, g1, g2, g3⟩ := V.common hT a b s k e i hi
  exact ⟨g, g1, fun l hl => (hU l hl).elim (g3 l) fun m => by rw [g2 l m.1, m.2]⟩

/-- A quorum holds f + 1 members of A. -/
theorem quorum_meets (h : Valid t) (hH : H < 2 ^ t.n.val) (m : Most t H A) (q : Quorum t ring c H y S) :
    members S ⊆ members H ∧ t.f.val < #(members S ∩ members A) := by
  have s := (inside_iff (small_set h hH q.1).2).1 q.1
  have c1 := card_le_card (sdiff_subset_sdiff s (subset_refl (members A)))
  have c2 := card_sdiff_add_card_inter (members S) (members A)
  have := q.2.1
  unfold Most at m
  exact ⟨s, by omega⟩
/-- The greatest set that fits holds all members of A among H, where these send the points y' that fit. -/
theorem keeps (h : Valid t) (hr : Viewed ring) (hH : H < 2 ^ t.n.val) (hA : A < 2 ^ t.n.val) (m : Most t H A) (a : Lie t ring c A y')
    (e : ∀ l ∈ members H ∩ members A, y l = y' l) (hS : S ∈ agreed t ring c H y) :
    Holds S H A ∧ ∀ z, through t ring c S y z = through t ring c A y' z := by
  obtain ⟨q, top⟩ := agreed_spec hS
  obtain ⟨s, k⟩ := quorum_meets h hH m q
  have lt := small_set h hH q.1
  have e' (l) (hl : l ∈ members S ∩ members A) : y l = y' l := e l (inter_subset_inter_right s hl)
  refine ⟨?_, through_same h hr lt.1 hA q.2.2 a subset_rfl k e'⟩
  have w : S ||| (H &&& A) < 2 ^ 32 := Nat.or_lt_two_pow lt.2 (Nat.and_le_left.trans_lt (word_of h hH))
  have := (inside_iff w).1 (top _ ⟨(inside_iff w).2 ?_, ?_, ?_⟩)
  · rw [members_or, members_and] at this
    exact subset_union_right.trans this
  · rw [members_or, members_and]
    exact union_subset s inter_subset_left
  · rw [members_or]
    exact q.2.1.trans_le (card_le_card subset_union_left)
  · refine lie_join h hr (T := members S ∩ members A) (inter_subset_left.trans (members_range lt.1)) a q.2.2 (by rw [inter_comm]) k
      (fun l hl => (e' l hl).symm) fun l hl => ?_
    rw [members_or, members_and, mem_union] at hl
    exact hl.imp id fun o => ⟨(mem_inter.1 o).2, (e l o).symm⟩
/-- It exists if 2f + 1 members of A are among 3f + 1 holders or fewer. -/
theorem exists_agreed (F : Fitting t ring c H) (a : Lie t ring c A y') (e : ∀ l ∈ members H ∩ members A, y l = y' l)
    (few : #(members H) ≤ 3 * t.f.val + 1) (many : 2 * t.f.val < #(members H ∩ members A)) : (agreed t ring c H y).isSome := by
  have w : H &&& A < 2 ^ 32 := Nat.and_le_left.trans_lt (word_of F.terms F.holders)
  obtain ⟨G, hG, -⟩ := agreedAll.1 t ring c H y F few (H &&& A) ⟨(inside_iff w).2 (by rw [members_and]; exact inter_subset_left),
    by rwa [members_and], lie_congr (lie_mono a (by rw [members_and]; exact inter_subset_right)) fun l hl => (e l (by rwa [members_and] at hl)).symm⟩
  rw [hG]; rfl

theorem fitKeeps : FitKeeps := fun _ _ _ _ _ _ F hA m a =>
  ⟨fun _ hS => keeps F.terms (viewed_ok F.ring.1 F.ring.2) F.holders hA m a (fun _ _ => rfl) hS, exists_agreed F a fun _ _ => rfl⟩

end Refine.SeedEngineFirm.Honest.Fit
