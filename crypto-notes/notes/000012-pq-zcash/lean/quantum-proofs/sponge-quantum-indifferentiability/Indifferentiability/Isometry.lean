import Indifferentiability.Tensor
/-! The search for a node: Steps 1 and 2 of Proposition 20. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt)

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
/-- The table K, in the ideal world and in G. -/
def Kof (i : Str R ℓ → Cell R C) : KTab R C ℓ := fun e => (i e.1).bind fun c => c.2 e.2
def hitD (q : Addr R C) (D : Rc (R × C)) : Option (Str R ℓ × R) := hit (Kof fun w => io ((unf ℓ D).2 w)) q
/-- ι at the string of α. -/
def ovA (α : Option (Str R ℓ × R)) : Str R ℓ → Option Bool := fun w => if α.map (·.1) = some w then some true else none
/-- Σ_α Π_α T_α, where T_α has the maps ov α. -/
def Tt (ov : Option (Str R ℓ × R) → Str R ℓ → Option Bool) (q : Addr R C) : Matrix (Ideal R C ℓ) (Rc (R × C)) ℂ :=
  of fun i D => if hit (Kof i.2) q = hitD q D then T (ov (hitD q D)) i D else 0
variable {ov : Str R ℓ → Option Bool} {w u : Str R ℓ} {t : ℕ} {κ : C} {g : GTab R C ℓ} {v : GTab R C ℓ → ℂ}
theorem kof_io {e : Str R ℓ × R} : Kof (fun w => io (g w)) e = some κ ↔ g e.1 = some (e.2, κ) := by
  have := has_io (El := (· = e.2)) (κ := κ) (g := g e.1)
  simpa [Has, Kof] using this
/-- The maps of T − T_w on the values with inner part κ. -/
def XM (κ : C) (w u : Str R ℓ) (p : Prop) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  if u = w then of fun c x => if Val κ x then ty' (fun _ => none) u p c x - ι₀ c x else 0 else ty' (fun _ => none) u p
theorem XM_orth (w w' u : Str R ℓ) (y : R × C) : cip (XM κ w u False) (XM κ w' u False) (some y) none = 0 := by
  have a : ∑ c, star (U₁ c (some y)) * U₁ c none = 0 := (U₁_gram _ _ trivial trivial).trans (if_neg (by simp))
  have n : ¬ Val κ (none : Option (R × C)) := fun ⟨_, h⟩ => nomatch h
  simp only [cip, XM, ty', Option.elim, if_false]
  by_cases c : u = w'
  · simp only [c, if_true, of_apply, n, if_false, mul_zero, sum_const_zero]
  rw [if_neg c]
  split_ifs
  · by_cases d : Val κ (some y)
    · simp only [of_apply, d, if_true, Matrix.sub_apply, star_sub, sub_mul, sum_sub_distrib, a, ι_U₁, sub_zero]
    · simp only [of_apply, d, if_false, star_zero, zero_mul, sum_const_zero]
  · exact a
theorem XM_bound (o : On PC v) : nm (tn upS (XM κ w) *ᵥ v) ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * nm v := by
  refine tn_bound upS_rank (w := w) (P := fun _ => True) (by positivity) (fun u p n => by rw [XM, if_neg n]; exact ty'_gram _ _)
    (fun y => by rw [cip_swap, XM_orth, star_zero]) (fun p x _ => ?_) (o.mono fun _ h => ⟨h, trivial⟩)
  have s : On (Val κ) (cut (Val κ) x) := fun b z => by_contra fun n => z (if_neg n)
  rw [show XM κ w w p *ᵥ x = (if p then U₀ else U₁) *ᵥ cut (Val κ) x - ι₀ *ᵥ cut (Val κ) x by
    rw [← sub_mulVec]; ext c
    exact sum_congr rfl fun b _ => by simp only [XM, ty', cut, Option.elim, if_true, of_apply]; split_ifs <;> simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nm_cut (Val κ) x) (by positivity))
  split_ifs
  · have := mul_nonneg (show 0 ≤ √2 * (√(Fintype.card C))⁻¹ by positivity) (nm0 (cut (Val κ) x))
    linarith [U₀_ι s]
  · exact U₁_ι s
theorem TT_leak {El : R → Prop} (h : ov u = none) (o : On (fun g => PC g ∧ ¬ Has El κ (io (g u))) v) :
    nm (cut (fun i => Has El κ (i u)) (TT ov *ᵥ v)) ≤ (√(Fintype.card C))⁻¹ * nm (cut (· u ≠ none) v) := by
  have z : ∀ p c, Has El κ c → ty' ov u p c none = 0 := fun p c k => by
    simp only [ty', h, Option.elim]; split_ifs; exacts [(has_none k).1, (has_none k).2]
  let M : Str R ℓ → Prop → Matrix (Cell R C) (Option (R × C)) ℂ := fun w p =>
    if w = u then of fun c x => if Has El κ c then ty' ov u p c x else 0 else ty' ov w p
  rw [show cut (fun i => Has El κ (i u)) (TT ov *ᵥ v) = tn upS M *ᵥ cut (· u ≠ none) v by
    ext i
    have e : ∀ g : GTab R C ℓ, tn upS M i g = if Has El κ (i u) then TT ov i g else 0 := fun g => by
      simp only [TT_tn, tn, of_apply, prod_at u, M, if_true]
      rw [prod_congr rfl fun w hw => by rw [if_neg (mem_erase.1 hw).1]]
      split_ifs <;> simp
    simp only [cut, mulVec, dotProduct, e]
    split_ifs with k
    · refine sum_congr rfl fun g _ => ?_
      split_ifs with n
      · rfl
      · rw [TT_tn, tn, of_apply, prod_at u, not_not.1 n, z _ _ k]; simp
    · simp]
  refine tn_bound upS_rank (w := u) (P := fun x => x ≠ none ∧ ¬ Has El κ (io x)) (by positivity)
    (fun w p n => by simp only [M, if_neg n]; exact ty'_gram _ _) (fun y => sum_eq_zero fun c _ => ?_) (fun p x s => ?_)
    ((o.cut _).mono fun g k => ⟨k.1.1, k.2, k.1.2⟩)
  · simp only [M, if_true, of_apply]
    split_ifs with k
    · rw [z _ _ k]; simp
    · simp
  rw [show M u p *ᵥ x = cut (Has El κ) (ty' ov u p *ᵥ x) by
    ext c; simp only [M, if_true, cut, mulVec, dotProduct, of_apply]; split_ifs <;> simp]
  simp only [ty', h, Option.elim]
  split_ifs; exacts [U₀_leak s, U₁_leak s]

section search
variable {El : Str R ℓ × R → Prop} {h : KTab R C ℓ → Option (Str R ℓ × R)} (hs : ∀ K e, h K = some e → El e ∧ K e = some κ)
  (hn : ∀ K e, h K = none → El e → K e ≠ some κ)
include hs
theorem search_one (o : On (fun g => PC g ∧ (univ.filter fun w => g w ≠ none).card ≤ t) v) :
    nm (TT (fun _ => none) *ᵥ v - (of fun i g => TT (ovA (h (Kof fun w => io (g w)))) i g) *ᵥ v)
      ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * √t * nm v := by
  let l : GTab R C ℓ → Finset (Str R ℓ) × Option (Str R ℓ) := fun g =>
    (univ.filter fun w => g w ≠ none, (h (Kof fun w => io (g w))).map (·.1))
  have lv : ∀ g w, (l g).2 = some w → Val κ (g w) := fun g w k => by
    obtain ⟨e, a, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨_, kof_io.1 (hs _ _ a).2⟩
  have oc : ∀ E w, On (fun g => PC g ∧ l g = (E, some w) ∧ E.card ≤ t) (cut (l · = (E, some w)) v) := fun E w =>
    (o.cut _).mono fun g k => ⟨k.1.1, k.2, by rw [← show (l g).1 = E from congrArg Prod.fst k.2]; exact k.1.2⟩
  have e : TT (fun _ => none) *ᵥ v - (of fun i g => TT (ovA (h (Kof fun w => io (g w)))) i g) *ᵥ v
      = ∑ E, ∑ w, tn upS (XM κ w) *ᵥ cut (l · = (E, some w)) v := by
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul, of_apply, cut]
    rw [sum_congr rfl fun E _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_eq_single (l g).1 (fun E _ n => sum_eq_zero fun w _ => by rw [if_neg fun k => n (by rw [k]), mul_zero]) (by simp)]
    rcases k : (l g).2 with _ | w
    · rw [sum_eq_zero fun w _ => by rw [if_neg fun a => (by rw [a] at k; cases k), mul_zero],
        show ovA (h (Kof fun w => io (g w))) = fun _ => none from funext fun w => if_neg (by rw [show Option.map _ _ = _ from k]; simp)]
      simp
    rw [sum_eq_single w (fun w' _ n => by rw [if_neg fun a => by rw [a] at k; exact n (Option.some.inj k), mul_zero]) (by simp),
      if_pos (show l g = ((l g).1, some w) from Prod.ext rfl k)]
    have k' : (h (Kof fun w => io (g w))).map (·.1) = some w := k
    simp only [TT_tn, tn, of_apply, prod_at w, XM, if_true, lv g w k, Matrix.sub_apply, sub_mul]
    rw [prod_congr rfl (f := fun u => (if u = w then _ else _ : Matrix _ _ ℂ) (i u) (g u)) fun u hu => by rw [if_neg (mem_erase.1 hu).1],
      prod_congr rfl (f := fun u => ty' (ovA _) u _ (i u) (g u)) (g := fun u => ty' (fun _ => none) u (GInt upS g u) (i u) (g u)) fun u hu => by
        simp only [ty', ovA, k', Option.some.injEq, if_neg (mem_erase.1 hu).1.symm]]
    simp only [ty', ovA, k', if_true, Option.elim]
  rw [e, ← sq_le_sq₀ (nm0 _) (by have := nm0 v; positivity)]
  refine (nm_groups (t := t) _ (fun E E' w w' n => ?_) fun E => ?_).trans ?_
  · rw [cip_mv]
    refine sum_eq_zero fun g _ => sum_eq_zero fun g' _ => by_contra fun z => ?_
    have a := oc _ _ _ (star_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul z)))
    have b := oc _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul z))
    refine right_ne_zero_of_mul z (tn_orth upS_rank a.1 b.1 (fun d => n ?_) fun u y => ⟨XM_orth _ _ _ _, by rw [cip_swap, XM_orth, star_zero]⟩)
    rw [← show (l g).1 = E from congrArg Prod.fst a.2.1, ← show (l g').1 = E' from congrArg Prod.fst b.2.1]
    exact filter_congr fun u _ => not_congr (d u)
  · have k : ∀ w, tn upS (XM κ w) *ᵥ cut (l · = (E, some w)) v ≠ 0 → w ∈ E ∧ E.card ≤ t := fun w z => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 z
      obtain ⟨g, -, z⟩ := mv_nz z
      obtain ⟨-, a, b⟩ := oc _ _ _ z
      obtain ⟨ρ, c⟩ := lv g w (congrArg Prod.snd a)
      exact ⟨by rw [← show (l g).1 = E from congrArg Prod.fst a]; exact mem_filter.2 ⟨mem_univ _, by simp [c]⟩, b⟩
    by_cases c : E.card ≤ t
    · exact (card_le_card fun w z => (k w (mem_filter.1 z).2).1).trans c
    · rw [filter_false_of_mem fun w _ z => c (k w z).2]; simp
  rw [mul_right_comm _ √t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, mul_pow, ← nm_parts l v, Fintype.sum_prod_type, mul_sum]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun E _ => ?_) (Nat.cast_nonneg _)
  rw [Fintype.sum_option, mul_add, mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun w _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (nm0 _) (XM_bound ((oc E w).mono fun _ k => k.1)) 2
include hn
theorem search_point (i : Str R ℓ → Cell R C) (y : Option (Str R ℓ × R) → ℂ)
    (s : ∀ α, y α ≠ 0 → (∀ w, Sing (i w)) ∧ ∀ e, α = some e → El e ∧ Kof i e = some κ) :
    ‖∑ α, if h (Kof i) = α then 0 else y α‖ ^ 2
      ≤ 2 * ∑ α, ∑ u, if α.map (·.1) ≠ some u ∧ Has (fun ρ => El (u, ρ)) κ (i u) then ‖y α‖ ^ 2 else 0 := by
  set J := univ.filter fun α => h (Kof i) ≠ α ∧ y α ≠ 0
  set N := univ.filter fun u => Has (fun ρ => El (u, ρ)) κ (i u)
  rw [show (∑ α, if h (Kof i) = α then 0 else y α) = ∑ α ∈ J, y α by
    rw [sum_filter]; exact sum_congr rfl fun α _ => by by_cases a : h (Kof i) = α <;> by_cases b : y α = 0 <;> simp [a, b]]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [mul_sum, mul_sum]
  refine (sum_le_sum fun α hα => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => by positivity)
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨-, a, b⟩ := mem_filter.1 hα
  have sg := (s α b).1
  have inj : ∀ e e' : Str R ℓ × R, Kof i e = some κ → Kof i e' = some κ → e.1 = e'.1 → e = e' := fun e e' p p' c => by
    refine Prod.ext c ?_
    rw [Kof, ← c] at p'
    obtain ⟨⟨ρ, k⟩, d, p⟩ := Option.bind_eq_some_iff.1 p
    rw [d] at p'
    have f : ∀ ρ', k ρ' = some κ → ρ' = ρ := fun ρ' z => by_contra fun n => by rw [sg _ _ _ d ρ' n] at z; cases z
    exact (f _ p).trans (f _ p').symm
  have m : ∀ β ∈ insert (h (Kof i)) J, ∀ e, β = some e → El e ∧ Kof i e = some κ := fun β hβ e c => by
    rcases mem_insert.1 hβ with rfl | d
    exacts [hs _ _ c, (s β (mem_filter.1 d).2.2).2 e c]
  have c1 : J.card ≤ N.card := by
    have := card_le_card_of_injOn (s := insert (h (Kof i)) J) (t := insert none (N.image some)) (Option.map (·.1))
      (fun β hβ => by
        rcases β with _ | e
        · simp
        · exact mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, e.2, m _ hβ e rfl⟩))))
      (fun β hβ β' hβ' c => by
        rcases β with _ | e <;> rcases β' with _ | e' <;> simp at c
        exacts [rfl, congrArg _ (inj _ _ (m _ hβ _ rfl).2 (m _ hβ' _ rfl).2 c)])
    rw [card_insert_of_notMem (by simp [J]), card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)] at this
    omega
  obtain ⟨e, he⟩ : ∃ e, h (Kof i) = some e := Option.ne_none_iff_exists'.1 fun z => by
    rcases α with _ | e
    exacts [a z, hn _ e z ((s _ b).2 e rfl).1 ((s _ b).2 e rfl).2]
  have c2 : 0 < (univ.filter fun u => α.map (·.1) ≠ some u ∧ Has (fun ρ => El (u, ρ)) κ (i u)).card := card_pos.2 ⟨e.1,
    mem_filter.2 ⟨mem_univ _, fun z => by
      obtain ⟨e', rfl, z'⟩ := Option.map_eq_some_iff.1 z
      exact a (he.trans (congrArg _ (inj _ _ (hs _ _ he).2 ((s _ b).2 _ rfl).2 z'.symm))), e.2, hs _ _ he⟩⟩
  have c3 : N.card ≤ (univ.filter fun u => α.map (·.1) ≠ some u ∧ Has (fun ρ => El (u, ρ)) κ (i u)).card + 1 :=
    (card_le_card (t := insert ((α.map (·.1)).getD e.1) _) fun u hu => by
      by_cases z : α.map (·.1) = some u
      exacts [by simp [z], mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, z, (mem_filter.1 hu).2⟩)]).trans (card_insert_le _ _)
  generalize (univ.filter fun u => α.map (·.1) ≠ some u ∧ Has (fun ρ => El (u, ρ)) κ (i u)).card = n at c2 c3 ⊢
  exact_mod_cast (by omega)
theorem search_two (o : On (fun g => PC g ∧ (univ.filter fun w => g w ≠ none).card ≤ t ∧
      ∀ w w' y y', g w = some y → g w' = some y' → y.2 = y'.2 → w = w') v) :
    nm ((of fun i g => TT (ovA (h (Kof fun w => io (g w)))) i g) *ᵥ v - (of fun i g =>
      if h (Kof i) = h (Kof fun w => io (g w)) then TT (ovA (h (Kof fun w => io (g w)))) i g else 0) *ᵥ v)
      ≤ √2 * (√(Fintype.card C))⁻¹ * √t * nm v := by
  let l : GTab R C ℓ → Option (Str R ℓ × R) := fun g => h (Kof fun w => io (g w))
  refine nm_le (by have := nm0 v; positivity) ((sum_le_sum fun i _ => le_trans (le_of_eq ?_)
    (search_point hs hn i (fun α => (TT (ovA α) *ᵥ cut (l · = α) v) i) fun α z => ?_)).trans ?_)
  · congr 2
    simp only [Pi.sub_apply, mulVec, dotProduct, ← sum_sub_distrib, of_apply, cut]
    rw [sum_congr rfl (g := fun α => ∑ g, if l g = α then (if h (Kof i) = α then 0 else TT (ovA α) i g * v g) else 0) fun α _ => by
      split_ifs <;> simp, Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _)]
    simp only [l]; split_ifs <;> simp
  · obtain ⟨g, a, b⟩ := mv_nz z
    refine ⟨TT_sing a, ?_⟩
    rintro e rfl
    have := hs _ _ (o.cut _ g b).2
    exact ⟨this.1, by rw [Kof, TT_iota (if_pos rfl) a]; exact this.2⟩
  rw [← mul_sum, Finset.sum_comm, mul_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (Nat.cast_nonneg t), mul_assoc,
    mul_assoc, ← nm_parts l v]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun α _ => ?_
  rw [Finset.sum_comm]
  refine (sum_le_sum (g := fun u => (√(Fintype.card C))⁻¹ ^ 2 * nm (cut (· u ≠ none) (cut (l · = α) v)) ^ 2) fun u _ => ?_).trans ?_
  · by_cases c : α.map (·.1) = some u
    · simp only [c, ne_eq, not_true, false_and, if_false, sum_const_zero]; positivity
    have := TT_leak (ov := ovA α) (El := fun ρ => El (u, ρ)) (κ := κ) (if_neg c) ((o.cut (l · = α)).mono fun g k => ⟨k.1.1, fun z => by
      obtain ⟨ρ, z1, z2⟩ := has_io.1 z
      rcases α with _ | e
      · exact hn _ (u, ρ) k.2 z1 (kof_io.2 z2)
      · exact c (congrArg _ (k.1.2.2 _ _ _ _ (kof_io.1 (hs _ _ k.2).2) z2 rfl))⟩)
    rw [← mul_pow]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (nm0 _) this 2)
    rw [nm_sq]
    exact sum_congr rfl fun i _ => by simp only [cut, ne_eq, c, not_false_iff, true_and]; split_ifs <;> simp
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [nm_sq]
  rw [Finset.sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases z : cut (l · = α) v g = 0
  · rw [z, sum_eq_zero fun u _ => by rw [cut, z]; simp]; simp
  · rw [sum_congr rfl (g := fun u => if g u ≠ none then ‖cut (l · = α) v g‖ ^ 2 else 0) fun u _ => by
      rw [cut]; split_ifs <;> simp, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (o.cut _ g z).1.2.1) (sq_nonneg _)
end search
/-- The entries that a query may match, and the inner part that it looks for. -/
def elig : Addr R C → Str R ℓ × R → Prop
  | none, _ => False
  | some (false, x), e => x.2 ≠ 0 ∧ e.1.1.length < ℓ
  | some (true, y), e => e.2 = y.1
def wanted (q : Addr R C) : C := (q.map (·.2.2)).getD 0
theorem hit_some {q : Addr R C} {K : KTab R C ℓ} {e : Str R ℓ × R} (h : hit K q = some e) : elig q e ∧ K e = some (wanted q) := by
  rcases q with _ | ⟨_ | _, x⟩
  · cases h
  · rw [hit] at h; split_ifs at h with c
    exact ⟨⟨c, (least_some h).1⟩, (least_some h).2⟩
  · obtain ⟨w, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, (least_some a :)⟩
theorem hit_none {q : Addr R C} {K : KTab R C ℓ} {e : Str R ℓ × R} (h : hit K q = none) (a : elig q e) : K e ≠ some (wanted q) := by
  rcases q with _ | ⟨_ | _, x⟩
  · cases a
  · rw [hit, if_neg a.1] at h
    exact fun c => least_none.1 h e ⟨a.2, c⟩
  · obtain ⟨w, ρ⟩ := e
    obtain rfl : ρ = x.1 := a
    exact least_none.1 (Option.map_eq_none_iff.1 h) w
/-- Steps 1 and 2 of Proposition 20. -/
theorem find_node (q : Addr R C) : Near (fun D => CF ℓ D ∧ D.card ≤ t) (T (fun _ => none) : Matrix (Ideal R C ℓ) _ ℂ) (Tt ovA q)
    (3 * √2 * (√(Fintype.card C))⁻¹ * √t) := by
  rw [show (Tt ovA q : Matrix (Ideal R C ℓ) _ ℂ) = bk (fun _ => of fun i g => if hit (Kof i) q = hit (Kof fun w => io (g w)) q then
      TT (ovA (hit (Kof fun w => io (g w)) q)) i g else 0) * pk fun D => some (unf ℓ D) by
    ext i D
    rw [mul_pk]; simp only [Tt, hitD, T_ap, Option.elim, bk, of_apply]
    split_ifs <;> rfl]
  refine Near.right (S' := fun x => PC x.2 ∧ (univ.filter fun w => x.2 w ≠ none).card ≤ t ∧
      ∀ w w' y y', x.2 w = some y → x.2 w' = some y' → y.2 = y'.2 → w = w') (bk_near (by positivity) fun _ v o => ?_) (by positivity)
    (keeps_of fun D x c z => ?_) (pk_gram fun _ _ a b => unf_inj a.1.1 b.1.1).con
  · have a := search_one (h := (hit · q)) (fun _ _ => hit_some) (o.mono fun _ k => ⟨k.1, k.2.1⟩)
    have b := search_two (h := (hit · q)) (fun _ _ => hit_some) (fun _ _ => hit_none) o
    exact (nm_tri _ _ _).trans ((add_le_add a b).trans_eq (by ring))
  · rw [← Option.some.inj (pk_nz z)]
    exact ⟨unf_pc D, (tree_card c.1).trans c.2, fun w w' y y' a b e => Subtype.ext (c.1.2 _ _ _ _ w.2.2 w'.2.2 a b e)⟩

end SpongeIndiff
