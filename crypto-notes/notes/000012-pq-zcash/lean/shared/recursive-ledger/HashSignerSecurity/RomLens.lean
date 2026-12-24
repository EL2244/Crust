import HashSignerSecurity.Base
/-! Generic tools: chances, lenses, the hidden-cell lemma, overwriting, the injection lemma. -/
open Finset BigOperators Classical
namespace HashSigs
section
variable {Ω : Type} [Fintype Ω]
theorem pr_nonneg (E : Ω → Prop) : 0 ≤ pr E :=
  expect_nonneg fun _ _ => by split_ifs <;> norm_num
theorem pr_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : pr E ≤ pr F :=
  expect_le_expect fun ω _ => by
    by_cases hE : E ω
    · simp [hE, h ω hE]
    · simp only [hE, if_false]; split_ifs <;> norm_num
theorem pr_false {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : pr E = 0 := by simp [pr, h]
theorem pr_or (E F : Ω → Prop) : pr (fun ω => E ω ∨ F ω) ≤ pr E + pr F := by
  unfold pr; rw [← expect_add_distrib]
  exact expect_le_expect fun ω _ => by
    by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]
theorem pr_exists_mem {ι : Type} (s : Finset ι) (E : ι → Ω → Prop) :
    pr (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, pr (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [pr]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (pr_mono fun ω h => ?_) ((pr_or (E a) _).trans (add_le_add le_rfl ih))
    simpa using h
theorem pr_exists {ι : Type} [Fintype ι] (E : ι → Ω → Prop) :
    pr (fun ω => ∃ i, E i ω) ≤ ∑ i, pr (E i) :=
  le_trans (pr_mono fun ω h => by simpa using h) (pr_exists_mem univ E)
theorem pr_eq (x : Ω) : pr (fun ω => ω = x) = 1 / crd Ω := by
  unfold pr; rw [expect_eq_sum_div_card]; simp
theorem pr_card (E : Ω → Prop) : pr E = (univ.filter E).card / crd Ω := by
  unfold pr; rw [expect_eq_sum_div_card]; simp
/-- An injection from the complement of F into the complement of E. -/
theorem pr_le_of_inj {E F : Ω → Prop} (Ψ : Ω → Ω) (h1 : ∀ ω, ¬ F ω → ¬ E (Ψ ω))
    (h2 : ∀ ω ω', ¬ F ω → ¬ F ω' → Ψ ω = Ψ ω' → ω = ω') : pr E ≤ pr F := by
  rw [pr_card, pr_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ¬ F ω).card ≤ (univ.filter fun ω => ¬ E ω).card :=
    card_le_card_of_injOn Ψ (fun ω h => by simpa using h1 ω (by simpa using h))
      (fun a ha b hb => h2 a b (by simpa using ha) (by simpa using hb))
  have a := card_filter_add_card_filter_not (s := (univ : Finset Ω)) E
  have b := card_filter_add_card_filter_not (s := (univ : Finset Ω)) F
  exact_mod_cast (by omega : (univ.filter E).card ≤ (univ.filter F).card)
end

structure Lens (Ω W : Type) where
  get : Ω → W
  set : Ω → W → Ω
  gs : ∀ ω v, get (set ω v) = v
  sg : ∀ ω v, set (set ω v) (get ω) = ω

theorem Lens.expect {Ω W : Type} [Fintype Ω] [Fintype W] [Nonempty W] (l : Lens Ω W) (f : Ω → ℝ) :
    𝔼 ω, f ω = 𝔼 ω, 𝔼 v, f (l.set ω v) := by
  have inv : Function.Involutive (fun x : Ω × W => (l.set x.1 x.2, l.get x.1)) := by
    rintro ⟨ω, v⟩; simp [l.gs, l.sg]
  have h1 : 𝔼 ω, f ω = 𝔼 x : Ω × W, f x.1 := by
    rw [← univ_product_univ, expect_product]; simp
  have h2 : 𝔼 ω, 𝔼 v, f (l.set ω v) = 𝔼 x : Ω × W, f (l.set x.1 x.2) := by
    rw [← univ_product_univ, expect_product]
  rw [h1, h2]
  exact (Fintype.expect_bijective _ inv.bijective _ _ (fun _ => rfl)).symm

theorem Lens.expect_get {Ω W : Type} [Fintype Ω] [Fintype W] [Nonempty Ω] (l : Lens Ω W)
    (f : W → ℝ) : 𝔼 ω, f (l.get ω) = 𝔼 v, f v := by
  haveI : Nonempty W := ⟨l.get (Classical.arbitrary Ω)⟩
  rw [l.expect]; simp [l.gs]

theorem run_congr {Q A : Type} (adv : List (Q × A) → Q) (a b : List (Q × A) → Q → A) (n : ℕ)
    (h : ∀ j < n, b (run adv a j) (adv (run adv a j)) = a (run adv a j) (adv (run adv a j))) :
    run adv b n = run adv a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih fun j hj => h j (by omega), h n (by omega), run]

/-- Hidden cells: a run that does not read a cell while it is hidden meets a target for that cell
with the chance of a fresh value. -/
theorem hidden {Ω W ι Q A : Type} [Fintype Ω] [Fintype W] [Nonempty W] [Fintype ι]
    (adv : List (Q × A) → Q) (ans : Ω → List (Q × A) → Q → A) (l : ι → Lens Ω W)
    (hid : Ω → List (Q × A) → ι → Prop) (tgt : Ω → Q → ι → W → Prop) (wt : Ω → Q → ℝ)
    (ha : ∀ ω e θ i, hid ω (e :: θ) i → hid ω θ i)
    (hb : ∀ ω q a θ i v, hid ω ((q, a) :: θ) i → ans ((l i).set ω v) θ q = ans ω θ q)
    (hc : ∀ ω θ i v, hid ω θ i → hid ((l i).set ω v) θ i)
    (hd : ∀ ω q i v x, tgt ω q i x → tgt ((l i).set ω v) q i x)
    (hw : ∀ ω θ q, ∑ i, pr (fun v => hid ω θ i ∧ tgt ω q i v) ≤ wt ω q) (j : ℕ) :
    pr (fun ω => ∃ i, hid ω (run adv (ans ω) j) i ∧
        tgt ω (adv (run adv (ans ω) j)) i ((l i).get ω)) ≤ 𝔼 ω, wt ω (adv (run adv (ans ω) j)) := by
  have key : ∀ ω i v j, hid ω (run adv (ans ω) j) i →
      run adv (ans ((l i).set ω v)) j = run adv (ans ω) j := by
    intro ω i v j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      rw [run] at h
      rw [run, ih (ha _ _ _ _ h), hb _ _ _ _ _ v h, run]
  refine (pr_exists _).trans (le_trans ?_ (expect_le_expect fun ω _ => hw ω (run adv (ans ω) j) _))
  rw [expect_sum_comm]
  refine sum_le_sum fun i _ => ?_
  unfold pr
  rw [(l i).expect]
  refine expect_le_expect fun ω _ => pr_mono fun v h => ?_
  obtain ⟨h1, h2⟩ := h
  have k := key _ i ((l i).get ω) j h1
  have c := hc _ _ i ((l i).get ω) h1
  have d := hd _ _ i ((l i).get ω) _ h2
  rw [(l i).sg] at k c d
  rw [(l i).gs] at d
  rw [k]; exact ⟨c, d⟩

/-- A background function overwritten at the points named by Rel. -/
noncomputable def ovr {ι X Y : Type} (Rel : ι → X → Prop) (val : ι → Y) (bg : X → Y) (x : X) : Y :=
  if h : ∃ i, Rel i x then val h.choose else bg x
section
variable {ι X Y : Type} {Rel Rel' : ι → X → Prop} {val val' : ι → Y} {bg bg' : X → Y} {x : X}
theorem ovr_congr (h1 : ∀ i, Rel' i x ↔ Rel i x) (h2 : ∀ i, Rel i x → val' i = val i)
    (h3 : bg' x = bg x) : ovr Rel' val' bg' x = ovr Rel val bg x := by
  have aux : ∀ P P' : ι → Prop, P' = P → (∀ i, P i → val' i = val i) →
      (if h : ∃ i, P' i then val' h.choose else bg' x) = if h : ∃ i, P i then val h.choose else bg x := by
    intro P P' e h; subst e
    split_ifs with hh
    · exact h _ hh.choose_spec
    · exact h3
  exact aux _ _ (funext fun i => propext (h1 i)) h2
theorem ovr_at {i : ι} (h : Rel i x) (hu : ∀ i', Rel i' x → i' = i) : ovr Rel val bg x = val i := by
  have e : ∃ i, Rel i x := ⟨i, h⟩
  rw [ovr, dif_pos e, hu _ e.choose_spec]
theorem ovr_off (h : ∀ i, ¬ Rel i x) : ovr Rel val bg x = bg x := by
  rw [ovr, dif_neg (not_exists.2 h)]
theorem ovr_bg (h : ovr Rel val bg = ovr Rel val' bg') (h2 : ∀ i x, Rel i x → bg x = bg' x) :
    bg = bg' := by
  funext x
  by_cases e : ∃ i, Rel i x
  · exact h2 _ _ e.choose_spec
  · have := congrFun h x
    rwa [ovr_off (not_exists.1 e), ovr_off (not_exists.1 e)] at this
end

@[simp] theorem asked_nil {Q A : Type} (q : Q) : ¬ asked ([] : List (Q × A)) q := by simp [asked]
theorem asked_cons {Q A : Type} (e : Q × A) (θ : List (Q × A)) (q : Q) :
    asked (e :: θ) q ↔ e.1 = q ∨ asked θ q := by
  obtain ⟨q', a⟩ := e
  constructor
  · rintro ⟨b, h⟩
    rcases List.mem_cons.1 h with h | h
    · left; exact (Prod.mk.inj h).1.symm
    · right; exact ⟨b, h⟩
  · rintro (h | ⟨b, h⟩)
    · exact ⟨a, by simp [← h]⟩
    · exact ⟨b, List.mem_cons_of_mem _ h⟩
theorem asked_mono {Q A : Type} {adv : List (Q × A) → Q} {ans} {j n : ℕ} (h : j ≤ n) {q : Q}
    (hq : asked (run adv ans j) q) : asked (run adv ans n) q := by
  induction n, h using Nat.le_induction with
  | base => exact hq
  | succ n _ ih => rw [run, asked_cons]; exact Or.inr ih
theorem asked_first {Q A : Type} {adv : List (Q × A) → Q} {ans} {n : ℕ} {q : Q}
    (hq : asked (run adv ans n) q) :
    ∃ j < n, adv (run adv ans j) = q ∧ ¬ asked (run adv ans j) q := by
  induction n with
  | zero => exact absurd hq (asked_nil _)
  | succ n ih =>
    by_cases h : asked (run adv ans n) q
    · obtain ⟨j, h1, h2⟩ := ih h; exact ⟨j, by omega, h2⟩
    · rw [run, asked_cons] at hq
      exact ⟨n, by omega, hq.resolve_right h, h⟩
end HashSigs
