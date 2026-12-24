import CompressedOracle.Program
import CompressedOracle.Measure
/-! The second locator of Theorem 14, and the projectors F^Q. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' : Type} [Fintype M] [Fintype M']
/-- A locator that is blind to the called points Q. s Q c w is the character of the offset of c at w. -/
structure Second (π : Pic F Cu Y C Pt) where
  van0 : ∀ g, g ∈ π.van ∅
  T0 : ℕ
  R : Finset Pt → Finset Cu
  R_mono : ∀ Q Q', Q ⊆ Q' → R Q ⊆ R Q'
  R_card : ∀ Q, #Q ≤ T0 → #(R Q) ≤ #Q
  B : Finset Pt → C → Finset Cu
  s : Finset Pt → C → Cu → AddChar Y ℂ
  start : ∀ Q, B Q π.c0 = ∅ ∧ ∀ w y, s Q π.c0 w y = 1
  Bp : Finset Pt → Finset Pt → C → Finset Cu
  sub : ∀ Q J c, B Q c ⊆ Bp Q J c
  Bp_eq : ∀ Q J c c', π.Near J c c' → Bp Q J c = Bp Q J c'
  Bp_call : ∀ Q J c, J ⊆ Q → Bp Q J c = B Q c
  few : ∀ Q J j c c', π.uses j c → j + #J ≤ π.n0 → π.Near J c c' → #(Bp Q J c' \ B Q c') ≤ π.iota * #J
  loc : ∀ Q J c c', π.Near J c c' → ∀ w ∉ R Q, w ∉ Bp Q J c → ∀ y,
    ∃ p ∈ π.van J, π.r p = Pi.single w y ∧ π.ch c p = s Q c w y ∧ π.ch c' p = s Q c' w y
  far : ∀ Q J c c', π.Near J c c' → ∀ w ∉ R Q, w ∉ π.R' J → w ∉ B Q c → w ∉ B Q c' → ∀ y,
    ∃ p ∈ π.van J, π.r p = Pi.single w y ∧ π.ch c p = s Q c w y ∧ π.ch c' p = s Q c' w y
  anti : ∀ Q Q' c, Q ⊆ Q' → B Q' c ⊆ B Q c
  s_eq : ∀ Q Q' c w, Q ⊆ Q' → w ∉ R Q' → w ∉ B Q c → s Q' c w = s Q c w
/-- where E holds, the projector of cell ξ on the conjugate of the character z -/
def proj (ξ : ι) (E : C → M → Prop) (z : C → M → AddChar (Val cl Y ξ) ℂ) (v : Ix C cl Y M → ℂ) : Ix C cl Y M → ℂ := fun x =>
  if E x.1 x.2.2 then (x.2.1 ξ).elim 0 fun a => star (z x.1 x.2.2 a) *
    ((Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, z x.1 x.2.2 b * v (upd x ξ (some b))) else 0
section proj
variable {ξ : ι} {E E' : C → M → Prop} {z z' : C → M → AddChar (Val cl Y ξ) ℂ} {u v : Ix C cl Y M → ℂ}
lemma zz {V : Type} [AddCommGroup V] [Fintype V] (z : AddChar V ℂ) (a) : star (z a) * z a = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', AddChar.norm_apply]; simp
lemma proj_add : proj ξ E z (u + v) = proj ξ E z u + proj ξ E z v := by
  funext x; simp only [proj, Pi.add_apply]; split_ifs
  · cases x.2.1 ξ <;> simp [mul_add, sum_add_distrib]
  · simp
lemma proj_sub : proj ξ E z (u - v) = proj ξ E z u - proj ξ E z v := by
  funext x; simp only [proj, Pi.sub_apply]; split_ifs
  · cases x.2.1 ξ <;> simp [mul_sub, sum_sub_distrib]
  · simp
lemma proj_zero : proj ξ E z (0 : Ix C cl Y M → ℂ) = 0 := by simpa using proj_sub (ξ := ξ) (E := E) (z := z) (u := 0) (v := 0)
lemma proj_cut {P : Ix C cl Y M → Prop} (h : ∀ x o, P (upd x ξ o) ↔ P x) : proj ξ E z (cut P v) = cut P (proj ξ E z v) := by
  funext x; simp only [proj, cut, h]; by_cases P x <;> simp [*]; intro; cases x.2.1 ξ <;> rfl
lemma cut_proj : cut (fun x => E' x.1 x.2.2) (proj ξ E z v) = proj ξ (fun c m => E' c m ∧ E c m) z v := by
  funext x; simp only [proj, cut]; by_cases E' x.1 x.2.2 <;> simp [*]
lemma proj_congr (h : ∀ c m, (∃ D, v (c, D, m) ≠ 0) → (E c m ↔ E' c m) ∧ (E c m → z c m = z' c m)) : proj ξ E z v = proj ξ E' z' v := by
  funext ⟨c, D, m⟩
  by_cases k : ∃ D, v (c, D, m) ≠ 0
  · simp only [proj, ← (h c m k).1]; split_ifs with a
    · rw [(h c m k).2 a]
    · rfl
  · push Not at k
    simp only [proj, upd, k]; cases D ξ <;> simp
lemma proj_ne {x} (h : proj ξ E z v x ≠ 0) : E x.1 x.2.2 ∧ x.2.1 ξ ≠ none ∧ ∃ o, v (upd x ξ o) ≠ 0 := by
  unfold proj at h; split_ifs at h with a
  · refine ⟨a, fun e => h (by rw [e]; rfl), by_contra fun k => h ?_⟩
    push Not at k; cases x.2.1 ξ <;> simp [k]
  · exact absurd rfl h
lemma proj_upd (c D m a) : proj ξ E z v (c, Function.update D ξ (some a), m) = if E c m then star (z c m a) *
    ((Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, z c m b * v (c, Function.update D ξ (some b), m)) else 0 := by simp [proj, upd]
lemma proj_proj : proj ξ E z (proj ξ E' z' v) = proj ξ (fun c m => E c m ∧ E' c m ∧ z c m = z' c m) z v := by
  funext ⟨c, D, m⟩
  have n : (Fintype.card (Val cl Y ξ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have o : ∑ b, z c m b * star (z' c m b) = if z c m = z' c m then (Fintype.card (Val cl Y ξ) : ℂ) else 0 := by
    have := AddChar.sum_eq_ite (z c m - z' c m)
    simp only [sub_eq_zero, AddChar.sub_apply, AddChar.map_neg_eq_conj] at this
    exact this
  conv_lhs => rw [proj]
  simp only [upd, proj_upd]
  simp only [proj, upd]
  by_cases a : E c m <;> by_cases b : E' c m <;> cases D ξ <;> simp only [a, b, if_true, if_false, true_and, false_and, Option.elim,
    ite_self, mul_zero, sum_const_zero]
  simp only [← mul_assoc (z c m _), ← sum_mul, o]
  split_ifs with e
  · rw [inv_mul_cancel_left₀ n, e]
  · simp
lemma proj_comm : proj ξ E z (proj ξ E' z' v) = proj ξ E' z' (proj ξ E z v) := by
  rw [proj_proj, proj_proj]
  exact proj_congr fun c m _ => ⟨by constructor <;> exact fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => h.2.2⟩
lemma proj_orth (w u : Ix C cl Y M → ℂ) : nn (w - proj ξ E z w + proj ξ E z u) = nn (w - proj ξ E z w) + nn (proj ξ E z u) := by
  have n : (Fintype.card (Val cl Y ξ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have o : star (proj ξ E z u) ⬝ᵥ (w - proj ξ E z w) = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type]
    refine sum_eq_zero fun c _ => sum_comm.trans (sum_eq_zero fun m _ => ?_)
    rw [sum_fibre ξ]
    refine sum_eq_zero fun D _ => ?_
    simp only [Fintype.sum_option, Pi.star_apply, Pi.sub_apply, proj_upd]
    rw [show proj ξ E z u (c, Function.update D ξ none, m) = 0 by simp [proj], star_zero, zero_mul, zero_add]
    split_ifs
    · generalize (Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, z c m b * u (c, Function.update D ξ (some b), m) = K
      rw [sum_congr rfl (g := fun a => star K * (z c m a * w (c, Function.update D ξ (some a), m) -
        (Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, z c m b * w (c, Function.update D ξ (some b), m))) fun a _ => by
          rw [star_mul', star_star]
          linear_combination (-(star K * ((Fintype.card (Val cl Y ξ) : ℂ)⁻¹ *
            ∑ b, z c m b * w (c, Function.update D ξ (some b), m)))) * zz (z c m) a,
        ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ n, sub_self, mul_zero]
    · simp
  have o' : star (w - proj ξ E z w) ⬝ᵥ proj ξ E z u = 0 := by rw [star_dotProduct, o, star_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, nn_dot, nn_dot, nn_dot, star_add, add_dotProduct, dotProduct_add, dotProduct_add, o, o', add_zero, zero_add]
lemma proj_le : nn (proj ξ E z v) ≤ nn (cut (fun x => E x.1 x.2.2) v) := by
  have := proj_orth (ξ := ξ) (E := E) (z := z) (cut (fun x => E x.1 x.2.2) v) (cut (fun x => E x.1 x.2.2) v)
  rw [sub_add_cancel, proj_cut fun _ _ => Iff.rfl, cut_proj] at this
  simp only [and_self] at this
  linarith [nn0 (cut (fun x => E x.1 x.2.2) v - proj ξ E z v)]
lemma swS_upd {S : Finset ι} (h : ξ ∉ S) (D D' : DB cl Y) (o o') :
    swS S (Function.update D ξ o) (Function.update D' ξ o') = if o = o' then swS S (Function.update D ξ none) (Function.update D' ξ none) else 0 := by
  unfold swS
  rw [← mul_prod_erase _ _ (mem_univ ξ), ← mul_prod_erase _ _ (mem_univ ξ)]
  simp only [h, if_false, Function.update_self, if_true, one_mul]
  rw [prod_congr rfl (g := fun i => if i ∈ S then sw _ (Function.update D ξ none i) (Function.update D' ξ none i) else
    if Function.update D ξ none i = Function.update D' ξ none i then 1 else 0) fun i hi => by
      simp only [Function.update_of_ne (ne_of_mem_erase hi)]]
  split_ifs <;> simp
lemma proj_ctl {S : C → M → Finset ι} (h : ∀ c m, ξ ∉ S c m) : proj ξ E z (ctl S *ᵥ v) = ctl S *ᵥ proj ξ E z v := by
  funext ⟨c, D, m⟩
  have k : ∀ (w : DB cl Y → ℂ) o, (swS (S c m) *ᵥ w) (Function.update D ξ o) = ∑ D' ∈ univ.filter (fun D : DB cl Y => D ξ = none),
      swS (S c m) (Function.update D ξ none) (Function.update D' ξ none) * w (Function.update D' ξ o) := fun w o => by
    simp only [mulVec, dotProduct]
    rw [sum_fibre ξ]
    simp only [swS_upd (h c m) D _ o, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [ctl_apply, ← Function.update_eq_self ξ D, k]
  cases D ξ with
  | none => simp [proj]
  | some a =>
    simp only [proj_upd, ctl_apply, k, Function.update_idem]
    split_ifs
    · simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp
/-- an event of the database, in the plain picture -/
def til (π : Pic F Cu Y C Pt) (out : M → Finset ι) (P : Ix C cl Y M → Prop) (v : Ix C cl Y M → ℂ) := π.comp out *ᵥ cut P (π.comp out *ᵥ v)
lemma proj_til (out : M → Finset ι) {P : Ix C cl Y M → Prop} (h : ∀ x o, P (upd x ξ o) ↔ P x) :
    proj ξ E z (til π out P v) = til π out P (proj ξ E z v) := by
  have e : ∀ v : Ix C cl Y M → ℂ, til π out P v = ctl (fun c m => (π.free cl (out m) c).erase ξ) *ᵥ
      cut P (ctl (fun c m => (π.free cl (out m) c).erase ξ) *ᵥ v) := fun v => by
    rw [til, Pic.comp, (ctl_erase _ ξ v).2, (ctl_erase _ ξ _).1, cut_mulVec (E := P) fun x y a _ => ?_, ctl_self]
    obtain ⟨e1, e2, e3⟩ := ctl_ne a
    rw [← h y (x.2.1 ξ)]
    refine iff_of_eq (congrArg P (Prod.ext e1 (Prod.ext (funext fun j => ?_) e2)))
    by_cases e : j = ξ
    · subst e; simp [upd]
    · simp [upd, e, e3 j (by simp [e])]
  rw [e, e, proj_ctl fun _ _ => notMem_erase _ _, proj_cut h, proj_ctl fun _ _ => notMem_erase _ _]
lemma til_empty (out : M → Finset ι) : til π out (fun x => ξ ∈ π.free cl (out x.2.2) x.1 ∧ x.2.1 ξ = none) v =
    proj ξ (fun c m => ξ ∈ π.free cl (out m) c) (fun _ _ => 0) v := by
  rw [til, Pic.comp, (ctl_erase _ ξ v).1, (ctl_erase _ ξ _).2, cut_mulVec
    (E := fun x => ξ ∈ π.free cl (out x.2.2) x.1 ∧ x.2.1 ξ = none) fun x y a _ => by
      obtain ⟨e1, e2, e3⟩ := ctl_ne a
      rw [e3 ξ (notMem_erase _ _), e1, e2], ctl_self]
  funext ⟨c, D, m⟩
  rw [ctl_apply, ← Function.update_eq_self ξ D]
  by_cases f : ξ ∈ π.free cl (out m) c
  · simp only [cut, ctl_apply, inter_singleton_of_mem f, swS_one, f, true_and, Function.update_self]
    rw [sw_none _ (by simp)]
    cases D ξ with
    | none => simp [proj]
    | some a =>
      have := Pic.sq_sqrt (C := Val cl Y ξ)
      simp only [proj_upd, f, if_true, Option.elim, AddChar.zero_apply, star_one, one_mul, ← this, mul_assoc]
      simp [mulVec, dotProduct, Fintype.sum_option, sw, chi0, mul_sum]
  · simp [cut, f, proj, mulVec, dotProduct]
end proj
namespace Second
variable (Λ : Second π)
def z (Q : Finset Pt) (c : C) (ξ : ι) : AddChar (Val cl Y ξ) ℂ where
  toFun a := ∏ p, Λ.s Q c p.1 (a p)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddChar.map_add_eq_mul, prod_mul_distrib]
def Z (Q : Finset Pt) (c : C) (H : Cu → Y) : ℂ := ∏ w, Λ.s Q c w (H w)
lemma Z_add (Q c H H') : Λ.Z Q c (H + H') = Λ.Z Q c H * Λ.Z Q c H' := by simp [Z, AddChar.map_add_eq_mul, prod_mul_distrib]
lemma Z_single (Q c w y) : Λ.Z Q c (Pi.single w y) = Λ.s Q c w y := by
  rw [Z, prod_eq_single w (fun v _ n => by simp [n]) (by simp)]; simp
lemma Z_norm (Q c H) : star (Λ.Z Q c H) * Λ.Z Q c H = 1 := by
  simp only [Z, star_prod, ← prod_mul_distrib, zz, prod_const_one]
def ext {ξ : ι} (a : Val cl Y ξ) : Cu → Y := fun w => if h : cl w = ξ then a ⟨w, h⟩ else 0
lemma Z_ext (Q c) {ξ : ι} (a : Val cl Y ξ) : Λ.Z Q c (ext a) = Λ.z Q c ξ a := by
  rw [Z, ← Fintype.prod_subtype_mul_prod_subtype (cl · = ξ), prod_eq_one (s := (univ : Finset {w // ¬ cl w = ξ}))
    fun w _ => by simp [ext, w.2], mul_one]
  exact prod_congr (by congr) fun p _ => by simp [ext, p.2]
lemma tab_ext (D : DB cl Y) (ξ a) : tab (Function.update D ξ (some a)) = tab (Function.update D ξ none) + ext a := funext fun w => by
  by_cases e : cl w = ξ
  · subst e; simp [tab, ext]
  · simp [tab, ext, e]
/-- the labels, counted from their offsets for Q -/
def pic (Q : Finset Pt) : Pic F Cu Y C Pt :=
  { π with
    ch := fun c => ⟨fun f => π.ch c f * star (Λ.Z Q c (π.r f)), by simp [Z], fun f g => by
      simp only [AddChar.map_add_eq_mul, map_add, Z_add, star_mul']; ring⟩
    orth := fun c c' h => π.orth c c' fun g e => by simpa [e, Z] using h g e
    compl := fun g a e => by simpa [e, Z] using π.compl g a e
    ch0 := fun f => by simp [π.ch0, Z, (Λ.start Q).2]
    B := Λ.B Q
    B0 := (Λ.start Q).1
    Bp := fun J c => if J = ∅ then Λ.B Q c else univ
    R' := fun J => π.R' J ∪ Λ.R Q
    sub := fun J c => by split_ifs <;> simp
    Bp_eq := fun J c c' h => by
      split_ifs with e
      · rw [π.orth c c' fun g r => by simpa [r, Z] using h g (e ▸ Λ.van0 g) r]
      · rfl
    loc := fun J c c' h w hw y => by
      split_ifs at hw with e
      · obtain ⟨p, hp⟩ := π.onto (Pi.single w y)
        exact ⟨p, e ▸ Λ.van0 p, hp, by rw [π.orth c c' fun g r => by simpa [r, Z] using h g (e ▸ Λ.van0 g) r]⟩
      · simp at hw
    far := fun J c c' h w hw a b y => by
      obtain ⟨p, p1, p2, p3, p4⟩ := Λ.far Q J c c' (fun g x r => by simpa [r, Z] using h g x r) w
        (fun m => hw (mem_union_right _ m)) (fun m => hw (mem_union_left _ m)) a b y
      refine ⟨p, p1, p2, ?_⟩
      simp only [AddChar.coe_mk, p2, p3, p4, Z_single, mul_comm (Λ.s _ _ _ _), zz]
    n0 := 0
    uses := fun _ _ => True
    uses0 := trivial
    uses_mono := fun _ _ _ _ _ => trivial
    uses_step := fun _ _ _ _ _ _ => trivial
    few := fun J j c c' _ h _ => by simp [card_eq_zero.1 (show #J = 0 by omega)] }
/-- Lemma 12(iv) for F^Q -/
lemma fresh (Q : M → Finset Pt) (ξ : ι) (J : Finset Pt) (Bad : F → Val cl Y ξ → Prop) {ε : ℝ}
    (inv : ∀ f g v, g ∈ π.van J → Bad f v → Bad (f + g) v) (far : ∀ f v, Bad f v → ∀ p, cl p = ξ → p ∉ π.R' J)
    (den : ∀ f, LowDegreeOracle.P (Bad f) ≤ ε) {E : C → M → Prop}
    (hE : ∀ c m, E c m → ∀ p, cl p = ξ → p ∉ Λ.R (Q m) ∧ p ∉ Λ.B (Q m) c) (u : Ix C cl Y M → ℂ) :
    nn (π.hat (Pic.dg fun _ f => Bad f (cellOf cl (π.r f) ξ)) *ᵥ proj ξ E (fun c m => Λ.z (Q m) c ξ) u) ≤
      ε * nn (proj ξ E (fun c m => Λ.z (Q m) c ξ) u) := by
  set v := proj ξ E (fun c m => Λ.z (Q m) c ξ) u with hv
  have sp : ∀ w : Ix C cl Y M → ℂ, nn w = ∑ m, nn fun x : Ix C cl Y Unit => Λ.Z (Q m) x.1 (tab x.2.1) * w (x.1, x.2.1, m) := fun w => by
    have : ∀ Q c H, ‖Λ.Z Q c H‖ = 1 := fun Q c H => by simp [Z, AddChar.norm_apply]
    simp only [nn, norm_mul, this, one_mul, Fintype.sum_prod_type, Fintype.sum_unique]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  rw [sp, sp v, mul_sum]
  refine sum_le_sum fun m _ => ?_
  by_cases k : ∃ c, E c m
  swap
  · push Not at k
    simp [hat_scalar, hv, proj, k, nn]
  obtain ⟨c1, k⟩ := k
  refine le_trans (le_of_eq ?_) ((Λ.pic (Q m)).fresh ξ J Bad inv (fun f v b p e x => (mem_union.1 x).elim (far f v b p e)
    (hE c1 m k p e).1) den _ (fun x n => ?_) fun c D _ a b => ?_)
  · congr 1; funext ⟨c', D, _⟩
    simp only [Pic.hat_mulVec, Fintype.sum_unique]
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    have e : π.r f = tab D := (mem_filter.1 hf).2
    rw [sum_eq_single m (fun m' _ n => by simp [Pic.dg, diagonal_apply_ne _ n.symm]) (by simp)]
    simp only [pic, AddChar.coe_mk, e, star_mul', star_star, Pic.dg, diagonal_apply_eq, mul_assoc,
      ← mul_assoc (star (Λ.Z _ _ _)), Z_norm, one_mul]
    rw [mul_left_comm]
  · have := proj_ne (mul_ne_zero_iff.1 n).2
    exact ⟨this.2.1, fun p hp e => (hE _ _ this.1 p e).2 hp⟩
  · simp only [hv, proj_upd, tab_ext, Z_add, Z_ext]
    split_ifs
    · simp only [mul_assoc, ← mul_assoc (Λ.z _ _ _ _) (star _), mul_comm (Λ.z _ _ _ _) (star _), zz, one_mul]
    · simp
/-- a step commutes with the projector of a cell that avoids what it reads -/
lemma proj_hat {G : F → Matrix M' M ℂ} {J S J' S'} (rd : π.Reads G J S J' S') (Q : M → Finset Pt) (Q' : M' → Finset Pt) (ξ : ι)
    {E : C → M → Prop} {E' : C → M' → Prop}
    (k : ∀ f m' m c c', G f m' m ≠ 0 → π.Near (J m) c c' → Q' m' = Q m ∧ (E' c' m' ↔ E c m))
    (hE : ∀ c m, E c m → ∀ p, cl p = ξ → p ∉ Λ.R (Q m) ∧ p ∉ Λ.Bp (Q m) (J m) c ∧ p ∉ S m) (v : Ix C cl Y M → ℂ) :
    proj ξ E' (fun c m => Λ.z (Q' m) c ξ) (π.hat G *ᵥ v) = π.hat G *ᵥ proj ξ E (fun c m => Λ.z (Q m) c ξ) v := by
  funext ⟨c', D, m'⟩
  have ap : ∀ (w : Ix C cl Y M → ℂ) D, (π.hat G *ᵥ w) (c', D, m') = ∑ y : C × M, π.hat G (c', D, m') (y.1, D, y.2) * w (y.1, D, y.2) :=
    fun w D => by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type]
      exact sum_congr rfl fun c _ => sum_eq_single D (fun D' _ n => by simp [Pic.hat, n.symm]) (by simp)
  rw [← Function.update_eq_self ξ D, ap]
  cases D ξ with
  | none => simp [proj]
  | some a =>
    have t : ∀ y : C × M, (if E' c' m' then star (Λ.z (Q' m') c' ξ a) * ((Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, Λ.z (Q' m') c' ξ b *
        (π.hat G (c', Function.update D ξ (some b), m') (y.1, Function.update D ξ (some b), y.2) *
          v (y.1, Function.update D ξ (some b), y.2))) else 0) =
        π.hat G (c', Function.update D ξ (some a), m') (y.1, Function.update D ξ (some a), y.2) *
          proj ξ E (fun c m => Λ.z (Q m) c ξ) v (y.1, Function.update D ξ (some a), y.2) := by
      rintro ⟨c, m⟩
      by_cases x : ∀ D : DB cl Y, π.hat G (c', D, m') (c, D, m) = 0
      · simp [x]
      push Not at x
      obtain ⟨D0, x⟩ := x
      obtain ⟨-, nr, f, gf⟩ := π.hat_ne rd x
      obtain ⟨k1, k2⟩ := k f m' m c c' gf nr
      simp only [proj_upd, k1, k2]
      split_ifs with e
      swap; · simp
      have tw : ∀ b, π.hat G (c', Function.update D ξ (some b), m') (c, Function.update D ξ (some b), m) =
          star (Λ.z (Q m) c' ξ b) * Λ.z (Q m) c ξ b * π.hat G (c', Function.update D ξ none, m') (c, Function.update D ξ none, m) := fun b => by
        have : ∀ w, ∃ p ∈ π.van (J m), π.r p = Pi.single w (ext b w) ∧ π.ch c p = Λ.s (Q m) c w (ext b w) ∧
            π.ch c' p = Λ.s (Q m) c' w (ext b w) := fun w => by
          by_cases h : cl w = ξ
          · exact Λ.loc _ _ _ _ nr w (hE c m e w h).1 (hE c m e w h).2.1 _
          · exact ⟨0, zero_mem _, by simp [ext, h], by simp [ext, h], by simp [ext, h]⟩
        choose p p1 p2 p3 p4 using this
        have r : π.r (∑ w, p w) = ext b := by rw [map_sum]; simp only [p2]; exact univ_sum_single _
        have cs : ∀ c, π.ch c (∑ w, p w) = ∏ w, π.ch c (p w) := fun c => by
          induction (univ : Finset Cu) using Finset.induction_on with
          | empty => simp
          | insert _ _ h ih => rw [sum_insert h, prod_insert h, AddChar.map_add_eq_mul, ih]
        simp only [Pic.hat, if_true]
        rw [tab_ext, ← r, π.shift, mul_left_comm]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [rd.inv f (∑ w, p w) m' m (sum_mem fun w _ => p1 w) fun q hq => by
          rw [r]; exact dif_neg fun h => (hE c m e q h).2.2 hq]
        simp only [AddChar.map_add_eq_mul, star_mul', cs, p3, p4, ← Z_ext, Z]; ring
      simp only [tw]
      rw [sum_congr rfl (g := fun b => π.hat G (c', Function.update D ξ none, m') (c, Function.update D ξ none, m) *
        (Λ.z (Q m) c ξ b * v (c, Function.update D ξ (some b), m))) fun b _ => by
          linear_combination (Λ.z (Q m) c ξ b * π.hat G (c', Function.update D ξ none, m') (c, Function.update D ξ none, m) *
            v (c, Function.update D ξ (some b), m)) * zz (Λ.z (Q m) c' ξ) b, ← mul_sum]
      linear_combination (-(star (Λ.z (Q m) c' ξ a) * π.hat G (c', Function.update D ξ none, m') (c, Function.update D ξ none, m) *
        ((Fintype.card (Val cl Y ξ) : ℂ)⁻¹ * ∑ b, Λ.z (Q m) c ξ b * v (c, Function.update D ξ (some b), m)))) * zz (Λ.z (Q m) c ξ) a
    rw [← sum_congr rfl fun y _ => t y]
    simp only [proj_upd, ap]
    split_ifs
    · simp only [mul_sum]; exact sum_comm
    · simp
end Second
end QueryPcd
