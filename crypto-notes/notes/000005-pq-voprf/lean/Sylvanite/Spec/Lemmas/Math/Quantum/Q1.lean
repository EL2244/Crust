import Sylvanite.Spec.Lemmas.Math.Quantum.Hybrid
import Sylvanite.Spec.Lemmas.Math.Quantum.Dephase
import Sylvanite.Spec.Lemmas.Math.Quantum.Den
import Sylvanite.Spec.Lemmas.Math.Quantum.Block
/-!
After one superposition query, the weight on bad views is at most `8 * m` times the squared norm, and after a
classical read at most `2 * m`, given `Cap`, `Supp` and `OnGood`.
-/
open ENNReal
namespace Sylvanite.Quantum
open Privacy (Pr_eq_tsum Pr_le_one)
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
/-- `p` has at most `s` entries in `rel`. -/
def Small (rel : Q → Prop) (s : ℕ) (p : Part R) : Prop :=
  ∃ F : Finset Q, F.card ≤ s ∧ ∀ q, rel q → p q ≠ none → q ∈ F

/-- In a table that is `Small`, a new entry at `c` changes `Good` with probability at most `m`. -/
def Cap (Good : Part R → Prop) (rel : Q → Prop) (s : ℕ) (c : Q) (m : ℝ≥0∞) : Prop :=
  ∀ p : Part R, Small rel s p → p c = none →
    Pr (unif R c) (fun u => ¬ (Good (Function.update p c (some u)) ↔ Good p)) ≤ m

/-- `Good` depends only on the entries in `rel`. -/
def Dep (Good : Part R → Prop) (rel : Q → Prop) : Prop :=
  ∀ c, ¬ rel c → ∀ p o, Good (Function.update p c o) ↔ Good p

/-- Every basis state of `ψ` has a good view. -/
def OnGood (Good : Part R → Prop) (L : Log Q R) (ψ : Vec (Bas R M)) : Prop :=
  ∀ b, ψ b ≠ 0 → Good (view L b.2)

/-- The weight of the bad views. -/
noncomputable def badW (Good : Part R → Prop) (L : Log Q R) (ψ : Vec (Bas R M)) : ℝ≥0∞ :=
  nsq (proj (fun b => ¬ Good (view L b.2)) ψ)

set_option linter.unusedSectionVars false
variable {Good : Part R → Prop} {rel : Q → Prop} {s : ℕ} {m : ℝ≥0∞}

theorem Cap.mono {c : Q} {m' : ℝ≥0∞} (h : Cap Good rel s c m) (hm : m ≤ m') :
    Cap Good rel s c m' := fun p h1 h2 => (h p h1 h2).trans hm

theorem Small.mono {p : Part R} {s' : ℕ} (h : Small rel s p) (hs : s ≤ s') : Small rel s' p :=
  let ⟨F, h1, h2⟩ := h; ⟨F, h1.trans hs, h2⟩

theorem small_view (L : Log Q R) (db : Db R M) : Small rel (size rel L db) (view L db) := by
  classical
  refine ⟨((L.filter fun e => rel e.1).map Sigma.fst).toFinset ∪
    (Finset.univ.filter fun x : M.D => rel x ∧ L.get x = none ∧ db x ≠ none).image Subtype.val,
    ?_, fun q hq hv => ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (List.toFinset_card_le _).trans (le_of_eq ?_)
      rw [List.length_map]
    · refine Finset.card_image_le.trans (le_of_eq ?_); congr
  · cases e : L.get q with
    | some r =>
      refine Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨⟨q, r⟩, ?_, rfl⟩))
      exact List.mem_filter.2 ⟨Log.mem_of_get e, by simpa using hq⟩
    | none =>
      by_cases h : q ∈ M.D
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨q, h⟩, ?_, rfl⟩)
        simpa [view, e, h, hq] using hv
      · simp [view, e, h] at hv

theorem Small.erase {p : Part R} (h : Small rel s p) (c : Q) :
    Small rel s (Function.update p c none) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨F, h1, fun q hq hv => h2 q hq ?_⟩
  by_cases e : q = c
  · subst e; simp at hv
  · rwa [Function.update_of_ne e] at hv

theorem enorm_sum_sq_le {ι : Type} [Fintype ι] (a z : ι → ℂ) :
    ‖∑ i, a i * z i‖ₑ ^ 2 ≤ (∑ i, ‖a i‖ₑ ^ 2) * ∑ i, ‖z i‖ₑ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖₊) fun i => ‖z i‖₊
  have h' : ‖∑ i, a i * z i‖₊ ≤ ∑ i, ‖a i‖₊ * ‖z i‖₊ :=
    (nnnorm_sum_le _ _).trans (le_of_eq (by simp))
  simp only [enorm_eq_nnnorm]
  exact_mod_cast (pow_le_pow_left' h' 2).trans h

theorem pr_fin {γ : Type} [Fintype γ] (p : PMF γ) (E : γ → Prop) [DecidablePred E] :
    Pr p E = ∑ a, if E a then p a else 0 := by
  rw [Pr_eq_tsum, tsum_fintype]; exact Finset.sum_congr rfl fun _ _ => by congr

theorem vec_mass (q : Q) (A : Option (R q) → Prop) [DecidablePred A] :
    ∑ o, (if A o then ‖vec q o‖ₑ ^ 2 else 0) =
      (if A none then 1 else 0) + Pr (unif R q) fun u => A (some u) := by
  rw [Fintype.sum_option, pr_fin]
  simp only [enorm_vec_some]
  simp [vec]

open Classical in
theorem vec_mass_mul (q : Q) (A : Option (R q) → Prop)
    (h : Pr (unif R q) (fun u => ¬ (A (some u) ↔ A none)) ≤ m) :
    (∑ o, if ¬ A o then ‖vec q o‖ₑ ^ 2 else 0) * (∑ o, if A o then ‖vec q o‖ₑ ^ 2 else 0)
      ≤ 2 * m := by
  rw [vec_mass q A, vec_mass q fun o => ¬ A o]
  have two : ∀ E, 1 + Pr (unif R q) E ≤ 2 := fun E => by
    rw [← one_add_one_eq_two]; gcongr; exact Pr_le_one _ _
  by_cases hA : A none
  · simp only [hA, iff_true, not_true, if_false, if_true, zero_add] at h ⊢
    rw [mul_comm]; gcongr; exact two _
  · simp only [hA, iff_false, not_not, not_false_iff, if_false, if_true, zero_add] at h ⊢
    gcongr; exact two _

open Classical in
theorem fibre_le (q : Q) (A : Option (R q) → Prop)
    (h : Pr (unif R q) (fun u => ¬ (A (some u) ↔ A none)) ≤ m) (f : Option (R q) → ℂ)
    (hf : ∀ o, f o ≠ 0 → A o) :
    ∑ o, (if ¬ A o then ‖f o - vec q o * ∑ o', vec q o' * f o'‖ₑ ^ 2 else 0)
      ≤ 2 * m * ∑ o, ‖f o‖ₑ ^ 2 := by
  have h1 : ∑ o', vec q o' * f o' = ∑ o', (if A o' then vec q o' else 0) * f o' :=
    Finset.sum_congr rfl fun o _ => by
      by_cases e : A o
      · simp [e]
      · simp [e, not_not.1 (mt (hf o) e)]
  have h2 := enorm_sum_sq_le (fun o => if A o then vec q o else 0) f
  rw [← h1] at h2
  refine le_trans ?_ (mul_le_mul_left (vec_mass_mul q A h) _)
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases e : A o
  · simp [e]
  · simp only [e, not_false_iff, if_true, not_not.1 (mt (hf o) e), zero_sub, enorm_neg, enorm_mul,
      mul_pow]
    refine mul_le_mul_right (h2.trans (le_of_eq ?_)) _
    congr 1
    exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

/-- One reflection moves little weight out of `A`. -/
theorem nsq_proj_swap (x : M.D) (A : Bas R M → Prop) {φ : Vec (Bas R M)}
    (h : ∀ b, φ b ≠ 0 → A b ∧
      Pr (unif R x) (fun u => ¬ (A (put b x (some u)) ↔ A (put b x none))) ≤ m) :
    nsq (proj (fun b => ¬ A b) (swap x φ)) ≤ 2 * m * nsq φ := by
  classical
  rw [nsq, nsq, sum_fibre x, sum_fibre x fun b => ‖φ b‖ₑ ^ 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs
  swap; · simp
  by_cases hz : ∀ o, φ (put b x o) = 0
  · simp [proj_apply, swap_put, hz]
  obtain ⟨o₀, h₀⟩ := not_forall.1 hz
  have := fibre_le x.1 (fun o => A (put b x o)) (by simpa [put] using (h _ h₀).2)
    (fun o => φ (put b x o)) fun o ho => (h _ ho).1
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [proj_apply, swap_put]; split_ifs <;> simp

theorem nsq_proj_swapAt {L : Log Q R} {q : Query R M} (A : Bas R M → Prop) {φ : Vec (Bas R M)}
    (h : ∀ b, φ b ≠ 0 → A b ∧ ∀ x, target L q b.1 = some x →
      Pr (unif R x) (fun u => ¬ (A (put b x (some u)) ↔ A (put b x none))) ≤ m) :
    nsq (proj (fun b => ¬ A b) (swapAt L q φ)) ≤ 2 * m * nsq φ := by
  classical
  rw [← sum_nsq_proj Prod.fst, ← sum_nsq_proj Prod.fst φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  cases e : target L q w with
  | none =>
    refine le_trans (le_of_eq ?_) (zero_le (a := _))
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.1 = w
    · by_cases hA : A b
      · simp [proj_apply, hA]
      · have : φ b = 0 := not_not.1 fun h' => hA (h b h').1
        simp [proj_apply, swapAt_of_none (b := b) (by rw [hb, e]), this]
    · simp [proj_apply, hb]
  | some x =>
    refine le_of_eq_of_le (congrArg nsq ?_)
      (nsq_proj_swap (m := m) x A (φ := proj (fun b : Bas R M => b.1 = w) φ) fun b hb => ?_)
    · funext b
      rw [swap_proj x (p := fun b : Bas R M => b.1 = w) fun _ _ => Iff.rfl]
      by_cases hb : b.1 = w
      · simp [proj_apply, hb, swapAt_of_some (b := b) (x := x) (by rw [hb, e])]
      · simp [proj_apply, hb]
    · by_cases hw : b.1 = w
      · rw [proj_apply, if_pos hw] at hb
        exact ⟨(h b hb).1, (h b hb).2 x (by rw [hw, e])⟩
      · simp [proj_apply, hw] at hb

theorem Cap.fibre {L : Log Q R} {x : M.D} (hc : Cap Good rel s x m) (hx : L.get x.1 = none)
    {b : Bas R M} (hb : Small rel s (view L (put b x none).2)) :
    Pr (unif R x) (fun u => ¬ (Good (view L (put b x (some u)).2) ↔
      Good (view L (put b x none).2))) ≤ m := by
  have := hc _ hb (by simp [view_update x hx])
  simpa [put, view_update x hx] using this

/-- For a superposition query: the weight that turns bad is at most `8 m`. -/
theorem q1_query (L : Log Q R) (q : Query R M) (hc : ∀ w c, q.at' w = some c → Cap Good rel s c m)
    {ψ : Vec (Bas R M)} (hs : Supp rel s L ψ) (hg : OnGood Good L ψ) :
    badW Good L (cquery L q ψ) ≤ 8 * m * nsq ψ := by
  classical
  set A : Bas R M → Prop := fun b => Good (view L b.2) with hA
  let Blk : Bas R M → Prop := fun b =>
    ∀ x, target L q b.1 = some x → Small rel s (view L (put b x none).2)
  have cap : ∀ b, Blk b → ∀ x, target L q b.1 = some x →
      Pr (unif R x) (fun u => ¬ (A (put b x (some u)) ↔ A (put b x none))) ≤ m := fun b hb x hx =>
    (hc _ _ (target_eq_some.1 hx).1).fibre (target_eq_some.1 hx).2 (hb x hx)
  have b0 : ∀ b, ψ b ≠ 0 → Blk b := fun b hb x hx => by
    simpa [put, view_update x (target_eq_some.1 hx).2] using
      ((small_view L b.2).mono (hs b hb)).erase x.1
  have b1 : ∀ b, swapAt L q ψ b ≠ 0 → Blk b := fun b hb x hx => by
    by_contra hn
    refine hb ?_
    rw [swapAt_of_some hx, ← put_of_eq (b := b) (x := x) rfl, swap_put]
    have : ∀ o, ψ (put b x o) = 0 := fun o => not_not.1 fun h =>
      hn (by simpa [put] using b0 _ h x hx)
    simp only [this, mul_zero, Finset.sum_const_zero, sub_zero]
  have b2 : ∀ b, ctrl L q (swapAt L q ψ) b ≠ 0 → Blk b := fun b hb x hx => by
    rw [ctrl_apply] at hb
    exact b1 _ hb x ((target_src b).trans hx)
  set χ := ctrl L q (swapAt L q ψ) with hχ
  have hn : nsq χ = nsq ψ := by rw [hχ, nsq_ctrl, nsq_swapAt]
  have e1 : nsq (proj (fun b => ¬ A b) χ) ≤ 2 * m * nsq ψ := by
    refine le_of_eq_of_le ?_ (nsq_proj_swapAt (L := L) (q := q) A fun b hb =>
      ⟨hg b hb, cap b (b0 b hb)⟩)
    rw [nsq_proj, nsq_proj, hχ, wsq_ctrl fun _ _ _ _ => rfl]
  have e2 : nsq (proj (fun b => ¬ A b) (swapAt L q (proj A χ))) ≤ 2 * m * nsq ψ := by
    refine (nsq_proj_swapAt A fun b hb => ?_).trans (by gcongr; exact hn ▸ nsq_proj_le _ _)
    rw [proj_apply] at hb
    split_ifs at hb with h
    · exact ⟨h, cap b (b2 b hb)⟩
    · exact absurd rfl hb
  have e3 : nsq (proj (fun b => ¬ A b) (swapAt L q (proj (fun b => ¬ A b) χ))) ≤ 2 * m * nsq ψ :=
    (nsq_proj_le _ _).trans (by rwa [nsq_swapAt])
  have : rt (badW Good L (cquery L q ψ)) ≤ 2 * rt (2 * m * nsq ψ) := by
    rw [badW, cquery_eq, ← hχ, ← proj_add_not A χ, map_add, map_add, two_mul]
    exact (rt_nsq_add _ _).trans (add_le_add (rt_mono e2) (rt_mono e3))
  refine (le_sq_of_rt_le this).trans (le_of_eq ?_)
  rw [mul_pow, rt_sq]; ring

/-- For a classical read: at most `2 m`. -/
theorem q1_read (L : Log Q R) (q : Q) (hc : Cap Good rel s q m)
    {ψ : Vec (Bas R M)} (hs : Supp rel s L ψ) (hg : OnGood Good L ψ) :
    wp (cread q L) (fun o => badW Good o.2) ψ ≤ 2 * m * nsq ψ := by
  classical
  unfold cread
  cases e : L.get q with
  | some r =>
    refine le_of_eq_of_le (Finset.sum_eq_zero fun b _ => ?_) zero_le
    by_cases h : ψ b = 0
    · simp [proj_apply, h]
    · simp [proj_apply, hg b h]
  | none =>
    simp only [wp_map]
    split_ifs with h
    · rw [wp_measure]
      refine le_trans ?_ (nsq_proj_swap ⟨q, h⟩ (fun b => Good (view L b.2)) (φ := ψ) fun b hb =>
        ⟨hg b hb, Cap.fibre (x := ⟨q, h⟩) hc e (by
          simpa [put, view_update ⟨q, h⟩ e] using ((small_view L b.2).mono (hs b hb)).erase q)⟩)
      simp only [badW, nsq]
      rw [Finset.sum_comm, sum_fibre ⟨q, h⟩ fun b => ‖proj _ _ b‖ₑ ^ 2]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs with hb
      · rw [Fintype.sum_option]
        refine le_add_left (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
        simp [proj_apply, take_apply, hb, view_cons, put, view_update ⟨q, h⟩ e]
      · simp [proj_apply, take_apply, hb]
    · rw [wp_coin]
      simp only [badW, nsq, Ex, Finset.mul_sum]
      rw [tsum_fintype, Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : ψ b = 0
      · simp [proj_apply, hb]
      have := hc _ ((small_view L b.2).mono (hs b hb)) (by simp [view, e, h])
      simp only [hg b hb, iff_true] at this
      rw [pr_fin] at this
      calc _ = (∑ r, if ¬ Good (Function.update (view L b.2) q (some r)) then unif R q r else 0) *
            ‖ψ b‖ₑ ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by
              rw [proj_apply, view_cons]; split_ifs <;> simp
        _ ≤ _ := by
            gcongr
            exact le_trans this (le_mul_of_one_le_left' (by norm_num))

end Sylvanite.Quantum
