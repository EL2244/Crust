import Indifferentiability.Cells
/-! The isometry to the ideal world. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt)

section general
variable {B B₁ B' B'' : Type} [Fintype B] [Fintype B₁] [Fintype B'] [Fintype B'']
/-- The inner product of two columns. -/
def cip (M : Matrix B' B ℂ) (N : Matrix B' B₁ ℂ) (b : B) (b₁ : B₁) : ℂ := ∑ i, star (M i b) * N i b₁
theorem cip_mv (M : Matrix B' B ℂ) (N : Matrix B' B₁ ℂ) (v : B → ℂ) (u : B₁ → ℂ) :
    ∑ i, star ((M *ᵥ v) i) * (N *ᵥ u) i = ∑ b, ∑ b₁, star (v b) * u b₁ * cip M N b b₁ := by
  simp only [mulVec, dotProduct, star_sum, sum_mul_sum, cip]
  simp only [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b₁ _ => sum_congr rfl fun i _ => ?_
  rw [star_mul']; ring
theorem cip_swap (M : Matrix B' B ℂ) (N : Matrix B' B₁ ℂ) (b : B) (b₁ : B₁) : cip N M b₁ b = star (cip M N b b₁) := by
  simp [cip, mul_comm]
theorem nm_cip (v : B → ℂ) : ((nm v ^ 2 : ℝ) : ℂ) = ∑ i, star (v i) * v i := by
  rw [nm_sq]; push_cast; exact sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
theorem nm_of_cip {S : B → Prop} {M : Matrix B' B ℂ} {N : Matrix B'' B ℂ} (h : ∀ b b', S b → S b' → cip M M b b' = cip N N b b')
    {v : B → ℂ} (o : On S v) : nm (M *ᵥ v) = nm (N *ᵥ v) := by
  rw [← sq_eq_sq₀ (nm0 _) (nm0 _), ← Complex.ofReal_inj, nm_cip, nm_cip, cip_mv, cip_mv]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  by_cases a : v b = 0
  · simp [a]
  by_cases c : v b' = 0
  · simp [c]
  rw [h b b' (o b a) (o b' c)]
theorem site_sum {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] (w : ι) (g : ι → V) (p : (ι → V) → Prop) [DecidablePred p]
    (h : ∀ g', p g' ↔ ∀ u, u ≠ w → g u = g' u) (f : (ι → V) → ℂ) :
    ∑ g', (if p g' then f g' else 0) = ∑ c, f (Function.update g w c) := by
  rw [← sum_filter]
  refine sum_nbij' (· w) (Function.update g w) (by simp) (fun c _ => ?_) (fun g' a => ?_) (by simp) fun g' a => congrArg f ?_
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h _).2 fun u n => by rw [Function.update_of_ne n]⟩)
  · exact Function.update_eq_iff.2 ⟨rfl, fun u n => (h g').1 (by simpa using a) u n⟩
  · exact (Function.update_eq_iff.2 ⟨rfl, fun u n => (h g').1 (by simpa using a) u n⟩).symm
theorem prod_at {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι) (f : ι → ℂ) : ∏ u, f u = f w * ∏ u ∈ univ.erase w, f u :=
  (mul_prod_erase _ _ (mem_univ w)).symm
end general

section forest
variable {ι Y V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype V] (up : ι → ι → Prop)
/-- Some length strictly drops from each string to its parent (up w v says that v is the parent of w). -/
def Ranked : Prop := ∃ len : ι → ℕ, ∀ w v, up w v → len v < len w
def GPC (g : ι → Option Y) : Prop := ∀ w v, up w v → g w ≠ none → g v ≠ none
def GInt (g : ι → Option Y) (v : ι) : Prop := ∃ w, up w v ∧ g w ≠ none
/-- A product of maps that may depend on whether the string is internal. -/
def tn (M : ι → Prop → Matrix V (Option Y) ℂ) : Matrix (ι → V) (ι → Option Y) ℂ := of fun i g => ∏ w, M w (GInt up g w) (i w) (g w)
variable {up} {w : ι} {g g' : ι → Option Y} {M M' : ι → Prop → Matrix V (Option Y) ℂ}
theorem tn_cip (g g' : (ι → Option Y)) : cip (tn up M) (tn up M') g g' = ∏ w, cip (M w (GInt up g w)) (M' w (GInt up g' w)) (g w) (g' w) := by
  simp only [cip, tn, of_apply, prod_univ_sum, Fintype.piFinset_univ, star_prod, ← prod_mul_distrib]
theorem internal_upd (k : Ranked up) (c : Option Y) : GInt up (Function.update g w c) w ↔ GInt up g w :=
  exists_congr fun u => and_congr_right fun h => by
    rw [Function.update_of_ne fun e => by have := k.choose_spec _ _ h; rw [e] at this; omega]
theorem internal_upd' {u : ι} (n : ¬ up w u) (c : Option Y) : GInt up (Function.update g w c) u ↔ GInt up g u :=
  exists_congr fun v => and_congr_right fun h => by rw [Function.update_of_ne fun e : v = w => n (e ▸ h)]
theorem internal_dom (h : ∀ u, g u = none ↔ g' u = none) (u : ι) : GInt up g u = GInt up g' u :=
  propext (exists_congr fun v => and_congr_right fun _ => not_congr (h v))
/-- A longest string in just one of two trees. -/
theorem longest (r : Ranked up) (a : GPC up g) (b : GPC up g') (h : ¬ ∀ u, g u = none ↔ g' u = none) :
    ∃ u, ¬ (g u = none ↔ g' u = none) ∧ GInt up g u = False ∧ GInt up g' u = False := by
  obtain ⟨u, h1, h2⟩ := exists_max_image (univ.filter fun u => ¬ (g u = none ↔ g' u = none)) r.choose
    ((not_forall.1 h).imp fun u k => mem_filter.2 ⟨mem_univ _, k⟩)
  have k : ∀ v, up v u → g v = none ∧ g' v = none := fun v e => by
    have c : g v = none ↔ g' v = none := by_contra fun n => by
      have := h2 v (mem_filter.2 ⟨mem_univ _, n⟩); have := r.choose_spec _ _ e; omega
    have : g v = none := by_contra fun n => (mem_filter.1 h1).2 (iff_of_false (a v u e n) (b v u e (mt c.2 n)))
    exact ⟨this, c.1 this⟩
  exact ⟨u, (mem_filter.1 h1).2, eq_false fun ⟨v, e, n⟩ => n (k v e).1, eq_false fun ⟨v, e, n⟩ => n (k v e).2⟩
/-- Images of different trees are orthogonal. -/
theorem tn_orth (r : Ranked up) (a : GPC up g) (b : GPC up g') (h : ¬ ∀ u, g u = none ↔ g' u = none)
    (o : ∀ u y, cip (M u False) (M' u False) (some y) none = 0 ∧ cip (M u False) (M' u False) none (some y) = 0) :
    cip (tn up M) (tn up M') g g' = 0 := by
  obtain ⟨u, h1, h2, h3⟩ := longest r a b h
  rw [tn_cip]
  refine prod_eq_zero (mem_univ u) ?_
  rw [h2, h3]
  rcases e : g u with _ | y <;> rcases e' : g' u with _ | y' <;> simp [e, e'] at h1
  exacts [(o u y').2, (o u y).1]
/-- Isometries at all strings but w, and a bound at w. -/
theorem tn_bound (rk : Ranked up) {P : Option Y → Prop} {c : ℝ} (c0 : 0 ≤ c) (a : ∀ u p, u ≠ w → Gram (fun _ => True) (M u p))
    (o : ∀ y, cip (M w False) (M w False) none (some y) = 0) (b : ∀ p x, On P x → nm (M w p *ᵥ x) ≤ c * nm x)
    {v : (ι → Option Y) → ℂ} (s : On (fun g => GPC up g ∧ P (g w)) v) : nm (tn up M *ᵥ v) ≤ c * nm v := by
  let f : (ι → Option Y) → (ι → Option Y) × Option Y := fun g => (Function.update g w none, g w)
  have fg : Gram (fun _ => True) (pk fun g => some (f g)) := pk_gram fun g g' _ _ e => by
    funext u
    by_cases c : u = w
    exacts [c ▸ congrArg Prod.snd e, by simpa [f, c] using congrFun (congrArg Prod.fst e) u]
  rw [nm_of_cip (N := bk (fun r => M w (GInt up r w)) * pk fun g => some (f g)) (fun g g' h h' => ?_) s, ← mulVec_mulVec,
    ← fg.nm (v := v) fun _ _ => trivial]
  · have := bk_near (T := fun x => P x.2) (M := fun r : (ι → Option Y) => M w (GInt up r w)) (N := fun _ => 0) c0
      (fun r x k => by simpa using b _ x k) (pk (fun g => some (f g)) *ᵥ v) fun x z => by
        obtain ⟨g, z1, z2⟩ := mv_nz z
        rw [← Option.some.inj (pk_nz z1)]; exact (s g z2).2
    rwa [show bk (fun _ : (ι → Option Y) => (0 : Matrix (V) (Option Y) ℂ)) = 0 by ext; simp [bk], zero_mulVec, sub_zero] at this
  have e : cip (bk (fun r => M w (GInt up r w)) * pk fun g => some (f g)) (bk (fun r => M w (GInt up r w)) * pk fun g => some (f g)) g g'
      = if Function.update g w none = Function.update g' w none then cip (M w (GInt up g w)) (M w (GInt up g' w)) (g w) (g' w) else 0 := by
    simp only [cip, mul_pk, Option.elim, bk, of_apply, Fintype.sum_prod_type, f, internal_upd rk]
    rw [sum_eq_single (Function.update g w none) (fun r _ n => by simp [n]) (by simp)]
    by_cases k : Function.update g w none = Function.update g' w none <;> simp [k]
  rw [e]
  split_ifs with k
  · have k' : ∀ u, u ≠ w → g u = g' u := fun u n => by simpa [n] using congrFun k u
    have i : GInt up g w = GInt up g' w := propext ((internal_upd rk none).symm.trans (k ▸ internal_upd rk none))
    by_cases d : ∀ u, g u = none ↔ g' u = none
    · rw [tn_cip, prod_at w, prod_eq_one fun u hu => ?_, mul_one]
      rw [internal_dom d, k' u (mem_erase.1 hu).1]; exact (a u _ (mem_erase.1 hu).1 _ _ trivial trivial).trans (if_pos rfl)
    obtain ⟨u, h1, h2, h3⟩ := longest rk h.1 h'.1 d
    obtain rfl : u = w := by_contra fun n => h1 (by rw [k' u n])
    have z : cip (M u (GInt up g u)) (M u (GInt up g' u)) (g u) (g' u) = 0 := by
      rw [h2, h3]
      rcases e : g u with _ | y <;> rcases e' : g' u with _ | y' <;> simp [e, e'] at h1
      exacts [o _, by rw [cip_swap, o, star_zero]]
    rw [z, tn_cip]; exact prod_eq_zero (mem_univ u) z
  by_cases d : ∀ u, g u = none ↔ g' u = none
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 k
    have n : u ≠ w := fun e => hu (by simp [e])
    rw [tn_cip]
    refine prod_eq_zero (mem_univ u) ?_
    rw [internal_dom d]; exact (a u _ n _ _ trivial trivial).trans (if_neg (by simpa [n] using hu))
  refine tn_orth rk h.1 h'.1 d fun u y => ?_
  by_cases n : u = w
  · subst n; exact ⟨by rw [cip_swap, o, star_zero], o y⟩
  · exact ⟨(a u _ n _ _ trivial trivial).trans (if_neg (by simp)), (a u _ n _ _ trivial trivial).trans (if_neg (by simp))⟩

/-- Isometries at all strings give an isometry on trees. -/
theorem tn_gram (r : Ranked up) (m : ∀ u p, Gram (fun _ => True) (M u p)) : Gram (GPC up) (tn up M) := fun g g' a b => by
  show cip (tn up M) (tn up M) g g' = _
  by_cases d : ∀ u, g u = none ↔ g' u = none
  · simp only [tn_cip, internal_dom d]
    split_ifs with c
    · exact prod_eq_one fun u _ => (m u _ _ _ trivial trivial).trans (if_pos (c ▸ rfl))
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 c
      exact prod_eq_zero (mem_univ u) ((m u _ _ _ trivial trivial).trans (if_neg hu))
  · rw [tn_orth r a b d fun u y => ⟨(m u _ _ _ trivial trivial).trans (if_neg (by simp)),
      (m u _ _ _ trivial trivial).trans (if_neg (by simp))⟩, if_neg fun c => d (by simp [c])]
end forest

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
/-- The map at each string: as ov says (true for ι, false for U), else U at internal strings and U' at the others. -/
def ty (ov : Str R ℓ → Option Bool) (g : GTab R C ℓ) (w : Str R ℓ) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  (ov w).elim (if Internal g w then U₀ else U₁) fun b => if b then ι₀ else U₀
def TT (ov : Str R ℓ → Option Bool) : Matrix (Str R ℓ → Cell R C) (GTab R C ℓ) ℂ := of fun i g => ∏ w, ty ov g w (i w) (g w)
def TG (ov : Str R ℓ → Option Bool) : Matrix (Ideal R C ℓ) (OTab R C × GTab R C ℓ) ℂ := bk fun _ => TT ov
def T (ov : Str R ℓ → Option Bool) : Matrix (Ideal R C ℓ) (Rc (R × C)) ℂ := TG ov * pk fun D => some (unf ℓ D)
def parK (w : Str R ℓ) (κ : Option C) (i : Str R ℓ → Cell R C) : Option (Str R ℓ → Cell R C) := (parC κ (i w)).map (Function.update i w)
abbrev upS (w v : Str R ℓ) : Prop := w.up = some v
def ty' (ov : Str R ℓ → Option Bool) (w : Str R ℓ) (p : Prop) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  (ov w).elim (if p then U₀ else U₁) fun b => if b then ι₀ else U₀
variable {ov : Str R ℓ → Option Bool} {w : Str R ℓ} {t : ℕ} {g g' : GTab R C ℓ}
theorem TT_tn (ov : Str R ℓ → Option Bool) : (TT ov : Matrix _ (GTab R C ℓ) ℂ) = tn upS (ty' ov) := rfl
theorem ty'_gram (w : Str R ℓ) (p : Prop) : Gram (fun _ => True) (ty' ov w p : Matrix (Cell R C) _ ℂ) := by
  unfold ty'
  rcases ov w with _ | _ | _
  · simp only [Option.elim]; split_ifs; exacts [U₀_gram, U₁_gram]
  exacts [U₀_gram, ι_gram]
theorem up_length {w v : Str R ℓ} (h : w.up = some v) : w.1.length = v.1.length + 1 := by
  rw [w.eq_cons, List.length_cons, up_iff.1 h]
theorem upS_rank : Ranked (upS : Str R ℓ → _) := ⟨(·.1.length), fun _ _ h => (Nat.lt_succ_self _).trans_eq (up_length h).symm⟩
theorem parK_wf (w : Str R ℓ) (κ : Option C) : WF (parK w κ : (Str R ℓ → Cell R C) → _) := fun b e h => by
  obtain ⟨c, k, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [parK, parC_wf κ _ _ k]
/-- Lemma 17. -/
theorem TT_gram (ov : Str R ℓ → Option Bool) : Gram PC (TT ov : Matrix (Str R ℓ → Cell R C) _ ℂ) := by
  rw [TT_tn]; exact tn_gram (M := ty' ov) upS_rank ty'_gram
theorem T_gram (ov : Str R ℓ → Option Bool) : Gram (Mt univ univ) (T ov : Matrix (Ideal R C ℓ) _ ℂ) :=
  (bk_gram (T := fun x => PC x.2) fun _ => TT_gram ov).mul (fun D _ _ z => Option.some.inj (pk_nz z) ▸ unf_pc D)
    (pk_gram fun _ _ => unf_inj)
theorem T_ap (ov : Str R ℓ → Option Bool) (i : Ideal R C ℓ) (D : Rc (R × C)) :
    T ov i D = if i.1 = (unf ℓ D).1 then TT ov i.2 (unf ℓ D).2 else 0 := by
  rw [T, mul_pk]; simp only [Option.elim, TG, bk, of_apply]
theorem T_empty (i : Ideal R C ℓ) : T (fun _ => none) i ∅ = if i.1 = (fun _ => none) ∧ ∀ w, ∃ ρ, i.2 w = some (ρ, fun _ => none)
    then (((√(Fintype.card (Str R ℓ → R)))⁻¹ : ℝ) : ℂ) else 0 := by
  have n : ∀ w : Str R ℓ, ¬ Internal (fun _ => none : GTab R C ℓ) w := fun w ⟨_, _, h⟩ => h rfl
  have s : ∀ a n : ℕ, √((a ^ n : ℕ) : ℝ) = √a ^ n := fun a n => by
    rw [Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (by positivity), ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_pow]
  rw [T_ap, unf_empty, ite_and]
  simp only [TT, ty, of_apply, Option.elim, n, if_false, U₁_none]
  refine if_congr Iff.rfl ?_ rfl
  split_ifs with c
  · simp only [c, if_true, prod_const, card_univ, Fintype.card_fun, s]; push_cast; rw [inv_pow]
  · obtain ⟨w, c⟩ := not_forall.1 c
    exact prod_eq_zero (mem_univ w) (if_neg c)
theorem TT_at {i : Str R ℓ → Cell R C} (z : TT ov i g ≠ 0) (w : Str R ℓ) : ty ov g w (i w) (g w) ≠ 0 :=
  prod_ne_zero_iff.1 z w (mem_univ w)
/-- What the cell holds where ov names ι or U. -/
theorem TT_iota (h : ov w = some true) {i : Str R ℓ → Cell R C} {g : GTab R C ℓ} (z : TT ov i g ≠ 0) : i w = io (g w) := by
  have := TT_at z w
  rw [ty, h] at this
  exact (Option.some.inj (pk_nz this)).symm
theorem TT_U (h : ov w = some false) {i : Str R ℓ → Cell R C} {g : GTab R C ℓ} (z : TT ov i g ≠ 0) :
    (i w).map (·.1) = (g w).map (·.1) := by
  have := TT_at z w
  rw [ty, h] at this
  exact (U₀_nz this).1
theorem TT_sing {i : Str R ℓ → Cell R C} (z : TT ov i g ≠ 0) (w : Str R ℓ) : Sing (i w) := by
  rcases h : ov w with _ | _ | _
  · have := TT_at z w
    simp only [ty, h, Option.elim] at this
    split_ifs at this; exacts [(U₀_nz this).2, U₁_nz this]
  · have := TT_at z w
    rw [ty, h] at this; exact (U₀_nz this).2
  · exact TT_iota h z ▸ io_sing
theorem TT_int (h : ov w = none) (i : Str R ℓ → Cell R C) {g : GTab R C ℓ} (n : Internal g w) :
    TT (Function.update ov w (some false)) i g = TT ov i g := prod_congr rfl fun u _ => by
  by_cases c : u = w
  · subst c; simp [ty, h, n]
  · simp [ty, c]
theorem parK_ap (κ : Option C) (i' i : Str R ℓ → Cell R C) :
    swp (parK w κ) i' i = if ∀ u, u ≠ w → i' u = i u then swp (parC κ) (i' w) (i w) else 0 := by
  convert swp_site w (fun _ => parC κ) (fun _ _ => rfl) i' i
  rfl
/-- Lemma 18, in two halves. -/
theorem K_TT (h : ov w = some false) :
    swp (parK w (none : Option C)) * TT ov = TT (Function.update ov w (some true)) := by
  ext i g
  simp only [mul_apply, parK_ap, ite_mul, zero_mul]
  rw [site_sum w i _ fun _ => Iff.rfl]
  simp only [TT, of_apply, prod_at w, Function.update_self, ← mul_assoc]
  rw [sum_congr rfl fun c _ => congrArg _ (prod_congr rfl (g := fun u => ty (Function.update ov w (some true)) g u (i u) (g u))
    fun u hu => by simp [ty, (mem_erase.1 hu).1]), ← sum_mul, ← mul_apply]
  simp [ty, h, U₀, swp_swp_mul (parC_wf _)]
theorem TT_G (h : ov w = none) (p : ∀ v, w.up = some v → ov v ≠ none) :
    (TT (Function.update ov w (some false)) : Matrix (Str R ℓ → Cell R C) _ ℂ) * swp (parG w) = TT ov := by
  ext i g
  have s := fun g' => swp_site w (fun g (x : Option (R × C)) => if Internal g w then none else x.map fun _ => none)
    (fun g x => by simp only [int_upd]) g' g
  simp only [mul_apply, show ∀ g', swp (parG w) g' g = _ from s, mul_ite, mul_zero]
  rw [site_sum w g _ fun _ => forall₂_congr fun _ _ => eq_comm]
  simp only [TT, of_apply, prod_at w, Function.update_self, mul_right_comm _ (∏ u ∈ _, _)]
  rw [sum_congr rfl fun c _ => congrArg _ (prod_congr rfl (g := fun u => ty ov g u (i u) (g u)) fun u hu => by
    have n := (mem_erase.1 hu).1
    by_cases e : w.up = some u
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (p u e)
      simp [ty, n, hb]
    · simp [ty, n, show Internal _ u ↔ Internal g u from internal_upd' (up := upS) e c]), ← sum_mul]
  congr 1
  by_cases c : Internal g w
  · simp only [ty, h, c, Function.update_self, Option.elim, if_true, fun x => swp_fix (par := fun _ : Option (R × C) => none) rfl
      (fun _ => by simp) x (e := g w)]
    simp
  · simp [ty, h, c, U₁, mul_apply]
theorem parK_kids (κ : Option C) (e : Str R ℓ → Cell R C) : (kids (parK w κ) e).card = (kids (parC κ) (e w)).card := by
  refine card_nbij' (· w) (Function.update e w) (fun b h => ?_) (fun c h => ?_) (fun b h => ?_) fun c _ => by simp
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
    simpa [mem_kids] using a
  · simp only [mem_coe, mem_kids] at h ⊢; simp [parK, h]
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
    simp
theorem K_near (c : 2 ≤ Fintype.card C) (w : Str R ℓ) (κ : C) :
    Near (fun _ => True) (swp (parK w (some κ) : (Str R ℓ → Cell R C) → _)) (swp (parK w none)) (1.5 * (√(Fintype.card C))⁻¹) := by
  have c2 : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast c
  intro v o
  have := swp_near (S := fun _ => True) (ζ := 1 / Fintype.card C) (fun b => b) (parK_wf w (some κ)) (parK_wf (R := R) w none)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ h => h) (fun b e _ h => by
      obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨ρ, k, κ', a1, a2, -, rfl⟩ := parC_iff.1 a
      rw [parK, parC_iff.2 ⟨ρ, k, κ', a1, a2, by simp, rfl⟩]; rfl)
    (fun b e _ _ ⟨b', h⟩ => ⟨e, trivial, rfl, by
      obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
      obtain ⟨ρ, k, κ', -, -, -, rfl⟩ := parC_iff.1 a
      rw [parK_kids, parK_kids, Function.update_self, parC_card (by simp), parC_card (by simp)]
      simp only [ne_eq, reduceCtorEq, not_false_iff, filter_true, Option.some.injEq, filter_ne', card_univ, card_erase_of_mem (mem_univ _)]
      rw [Nat.cast_sub (by omega), sub_mul, one_div_mul_cancel (by linarith)]; simp⟩)
    (by positivity) (one_div_le_one_div_of_le two_pos c2) v o
  rwa [← mulVec_mulVec, ← mulVec_mulVec, pk_one, pk_one, sqrt_one_div] at this

end SpongeIndiff
