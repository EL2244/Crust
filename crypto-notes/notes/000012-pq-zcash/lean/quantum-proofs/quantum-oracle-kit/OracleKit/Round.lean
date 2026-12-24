import OracleKit.Tree
import OracleKit.Blocks
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
/-! Steps on the compressed state. In the Fourier basis of the response registers a round is a direct sum of blocks. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

abbrev CSt (X Y M : Type) (n T : ℕ) := St Y M n T × DB X Y

section lift
variable {W : Type} [Fintype W]
/-- S on every cell. -/
def allS : (W × DB X Y → ℂ) →+ (W × DB X Y → ℂ) := onSnd fun _ => tens fun _ => swap
/-- A linear map of the registers. -/
def lift {Δ : Type} (L : (W → ℂ) →ₗ[ℂ] (W → ℂ)) (v : W × Δ → ℂ) (b : W × Δ) : ℂ := L (fun w => v (w, b.2)) b.1
omit [AddCommGroup Y] [Fintype W] in
theorem onSnd_onSnd (U V : W → Matrix (DB X Y) (DB X Y) ℂ) (v : W × DB X Y → ℂ) :
    onSnd U (onSnd V v) = onSnd (fun w => U w * V w) v := funext fun b => by
  show (U b.1 *ᵥ V b.1 *ᵥ fun Γ => v (b.1, Γ)) b.2 = _
  rw [mulVec_mulVec]; rfl
omit [Fintype W] in
theorem allS_sq (v : W × DB X Y → ℂ) : allS (allS v) = v := by
  have e := tens_one (X := X) (V := Option Y)
  rw [allS, onSnd_onSnd]
  funext b
  show ((tens (fun _ : X => swap) * tens fun _ => swap) *ᵥ fun Γ => v (b.1, Γ)) b.2 = _
  rw [tens_mul]; simp only [swap_sq]
  rw [show (tens fun _ : X => (1 : Matrix (Option Y) (Option Y) ℂ)) = 1 by convert e, one_mulVec]
theorem nm_allS (v : W × DB X Y → ℂ) : nm (allS v) = nm v := by
  have c : ∀ v : W × DB X Y → ℂ, nm (allS v) ≤ nm v := onSnd_con fun _ => con_tens fun _ => swap_con
  exact le_antisymm (c v) ((congrArg nm (allS_sq v)).symm.trans_le (c _))
omit [AddCommGroup Y] [Fintype W] in
theorem allS_lift (L : (W → ℂ) →ₗ[ℂ] (W → ℂ)) (v : W × DB X Y → ℂ) : allS (lift L v) = lift L (allS v) := funext fun b => by
  have e : (fun w => allS v (w, b.2)) = ∑ Γ, (tens (fun _ => swap) b.2 Γ : ℂ) • fun w => v (w, Γ) := funext fun w => by
    rw [Finset.sum_apply]; rfl
  rw [lift, e, map_sum, Finset.sum_apply]
  simp only [map_smul]; rfl
omit [Fintype W] in
theorem lift_cut {Δ : Type} (L : (W → ℂ) →ₗ[ℂ] (W → ℂ)) (B : Δ → Prop) (v : W × Δ → ℂ) :
    lift L (cut (fun b => B b.2) v) = cut (fun b => B b.2) (lift L v) := funext fun b => by
  by_cases k : B b.2
  · simp [lift, cut, k]
  · simp only [lift, cut, k, if_false]
    exact congrFun (map_zero L) b.1
omit [Fintype W] in
theorem lift_add {Δ : Type} (L : (W → ℂ) →ₗ[ℂ] (W → ℂ)) (u v : W × Δ → ℂ) : lift L (u + v) = lift L u + lift L v :=
  funext fun b => congrFun (map_add L (fun w => u (w, b.2)) fun w => v (w, b.2)) b.1
end lift

section cstep
variable (c : Cfg X Y M C n T) (H' : X → Y) (o : Op X Y M C n T)
/-- The step with the oracle read from the cells. -/
def Cfg.ostep (e : o.Out) (v : CSt X Y M n T → ℂ) (b : CSt X Y M n T) : ℂ :=
  o.kraus (merge c.rel H' fun x => (b.2 x).getD 0) H' e (fun w => v (w, b.2)) b.1
theorem cstep_eq (e : o.Out) (v : CSt X Y M n T → ℂ) : c.cstep H' o e v = allS (c.ostep H' o e (allS v)) := rfl
theorem kraus_zero (O : X → Y) (e : o.Out) : o.kraus O H' e 0 = 0 := map_zero (o.lin O H' e)

/-- The compressed step is the step. -/
theorem camp_next (e : o.Out) : (c.next o e).camp H' = c.cstep H' o e (c.camp H') := by
  have a : ∀ c : Cfg X Y M C n T, c.camp H' = allS fun b => emb (fun H => c.ψ H H' b.1) b.2 := fun c =>
    funext fun b => congrFun (amp_eq (c.ψ · H') b.1) b.2
  rw [cstep_eq, a, a, allS_sq]
  congr 1
  funext ⟨w, Γ⟩
  by_cases k : ∃ H : X → Y, Γ = fun x => some (H x)
  · obtain ⟨H, rfl⟩ := k
    simp only [Cfg.ostep, emb_some, Option.getD_some, div_eq_inv_mul]
    exact (congrFun (kraus_smul (merge c.rel H' H) H' o e _ (c.ψ H H')) w).symm
  · have z : ∀ f : (X → Y) → ℂ, emb f Γ = 0 := fun f => by_contra fun h => k ((emb_ne h).imp fun _ h => h.1)
    simp only [Cfg.ostep, z]
    exact (congrFun (kraus_zero H' o _ e) w).symm

theorem cstep_add (e : o.Out) (u v : CSt X Y M n T → ℂ) : c.cstep H' o e (u + v) = c.cstep H' o e u + c.cstep H' o e v := by
  have : ∀ u v, c.ostep H' o e (u + v) = c.ostep H' o e u + c.ostep H' o e v := fun u v =>
    funext fun b => congrFun (kraus_add _ H' o e (fun w => u (w, b.2)) fun w => v (w, b.2)) b.1
  rw [cstep_eq, cstep_eq, cstep_eq, map_add, this, map_add]
theorem cstep_iso (v : CSt X Y M n T → ℂ) : ∑ e, nm (c.cstep H' o e v) ^ 2 = nm v ^ 2 := by
  simp only [cstep_eq, nm_allS]
  rw [← nm_allS v]
  generalize allS v = u
  rw [nm_snd u, sum_congr rfl fun e _ => nm_snd (c.ostep H' o e u), sum_comm]
  exact sum_congr rfl fun Γ _ => kraus_iso (merge c.rel H' fun x => (Γ x).getD 0) H' o fun w => u (w, Γ)
theorem on_allS {P : St Y M n T → Prop} {v : CSt X Y M n T → ℂ} (h : On (fun b => P b.1) v) : On (fun b => P b.1) (allS v) :=
  fun b k => (onSnd_ne k).elim fun Γ a => h (b.1, Γ) a.2
theorem cstep_cnt (e : o.Out) {v : CSt X Y M n T → ℂ} {k : ℕ} (h : On (fun b => k ≤ b.1.1) v) :
    On (fun b => k ≤ b.1.1) (c.cstep H' o e v) :=
  on_allS (P := fun w => k ≤ w.1) fun b ne => kraus_cnt _ H' o e (v := fun w => allS v (w, b.2))
    (fun w a => on_allS (P := fun w => k ≤ w.1) h (w, b.2) a) b.1 ne
/-- A branch that does not read the oracle leaves the database alone. -/
theorem cstep_free (e : o.Out) (h : ∀ O, o.kraus O H' e = o.kraus 0 H' e) (v : CSt X Y M n T → ℂ) :
    c.cstep H' o e v = lift (o.lin 0 H' e) v := by
  have : c.ostep H' o e (allS v) = lift (o.lin 0 H' e) (allS v) := funext fun b => by rw [Cfg.ostep, h]; rfl
  rw [cstep_eq, this, allS_lift, allS_sq]
omit [Fintype X] in
theorem free_of_not_round (h : ¬ o.IsRound) (e : o.Out) (O : X → Y) : o.kraus O H' e = o.kraus 0 H' e := by
  cases o <;> first | rfl | exact absurd trivial h
theorem cstep_refused (inp : M → Fin n → Option X) (v : CSt X Y M n T → ℂ) :
    c.cstep H' (.round inp) false v = cut (fun b => ¬ Fits inp b.1) v := by
  rw [cstep_free c H' (.round inp) false fun _ => rfl]; rfl
end cstep

section four
/-- The characters of the response registers, indexed by the registers' own values. -/
def chr : (Fin n → Y) ≃ AddChar (Fin n → Y) ℂ := Fintype.equivOfCardEq (by convert AddChar.card_eq.symm)
def four : Matrix (Fin n → Y) (Fin n → Y) ℂ := fun κ η => chr κ η / (√(Fintype.card (Fin n → Y)) : ℝ)
theorem four_iso : (four : Matrix (Fin n → Y) (Fin n → Y) ℂ)ᴴ * four = 1 := by
  ext η η'
  have c : (0 : ℝ) < Fintype.card (Fin n → Y) := by exact_mod_cast Fintype.card_pos
  have s : ((√(Fintype.card (Fin n → Y)) : ℝ) : ℂ) * (√(Fintype.card (Fin n → Y)) : ℝ) = Fintype.card (Fin n → Y) := by
    exact_mod_cast Real.mul_self_sqrt c.le
  have e : ∀ κ : Fin n → Y, star (chr κ η / ((√(Fintype.card (Fin n → Y)) : ℝ) : ℂ)) *
      (chr κ η' / (√(Fintype.card (Fin n → Y)) : ℝ)) = chr κ (η' - η) / Fintype.card (Fin n → Y) := fun κ => by
    rw [← s, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [mul_apply, conjTranspose_apply, four, e, ← Finset.sum_div]
  rw [chr.sum_comp (fun ψ : AddChar (Fin n → Y) ℂ => ψ (η' - η)), AddChar.sum_apply_eq_ite, one_apply]
  have c' : (Fintype.card (Fin n → Y) : ℂ) ≠ 0 := by exact_mod_cast c.ne'
  by_cases k : η = η'
  · subst k; simp only [sub_self, if_true]; convert div_self c'
  · rw [if_neg (fun a => k (sub_eq_zero.1 a).symm), if_neg k, zero_div]
theorem nm_four (v : (Fin n → Y) → ℂ) : nm (four *ᵥ v) ^ 2 = nm v ^ 2 := by
  have : star (four *ᵥ v) ⬝ᵥ (four *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, four_iso, vecMul_one]
  rwa [dot_self, dot_self, Complex.ofReal_inj] at this
theorem chr_sum {G ι : Type} [AddCommMonoid G] (ψ : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s k ih => rw [sum_insert k, prod_insert k, AddChar.map_add_eq_mul, ih]

/-- A matrix on the response registers. -/
def onResp (A : Matrix (Fin n → Y) (Fin n → Y) ℂ) : (St Y M n T → ℂ) →ₗ[ℂ] (St Y M n T → ℂ) where
  toFun v w := (A *ᵥ fun η => v (w.1, w.2.1, η)) w.2.2
  map_add' u v := funext fun w => congrFun (mulVec_add A (fun η => u (w.1, w.2.1, η)) fun η => v (w.1, w.2.1, η)) w.2.2
  map_smul' a v := funext fun w => congrFun (mulVec_smul A a fun η => v (w.1, w.2.1, η)) w.2.2
/-- The Fourier transform of the response registers. -/
def hat (v : CSt X Y M n T → ℂ) : CSt X Y M n T → ℂ := lift (onResp four) v
def unhat (v : CSt X Y M n T → ℂ) : CSt X Y M n T → ℂ := lift (onResp fourᴴ) v
omit [Fintype X] [Fintype M] in
theorem unhat_hat (v : CSt X Y M n T → ℂ) : unhat (hat v) = v := funext fun b => by
  show (fourᴴ *ᵥ four *ᵥ fun η => v ((b.1.1, b.1.2.1, η), b.2)) b.1.2.2 = _
  rw [mulVec_mulVec, four_iso, one_mulVec]
omit [Fintype X] [Fintype M] in
theorem hat_unhat (v : CSt X Y M n T → ℂ) : hat (unhat v) = v := funext fun b => by
  show (four *ᵥ fourᴴ *ᵥ fun η => v ((b.1.1, b.1.2.1, η), b.2)) b.1.2.2 = _
  rw [mulVec_mulVec, mul_eq_one_comm.1 four_iso, one_mulVec]
/-- Weights that do not read the response registers do not see the transform. -/
theorem hat_sq (g : Fin (T + 1) → M → DB X Y → ℝ) (v : CSt X Y M n T → ℂ) :
    ∑ b, g b.1.1 b.1.2.1 b.2 * ‖hat v b‖ ^ 2 = ∑ b : CSt X Y M n T, g b.1.1 b.1.2.1 b.2 * ‖v b‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type, ← mul_sum]
  refine sum_congr rfl fun Γ _ => sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
  rw [← nm_sq, ← nm_sq]
  exact congrArg _ (nm_four fun η => v ((k, m, η), Γ))
omit [Fintype X] [Fintype M] [AddCommGroup Y] in
theorem onResp_ne {A : Matrix (Fin n → Y) (Fin n → Y) ℂ} {v : CSt X Y M n T → ℂ} {b} (h : lift (onResp A) v b ≠ 0) :
    ∃ η, v ((b.1.1, b.1.2.1, η), b.2) ≠ 0 := by
  obtain ⟨η, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨η, right_ne_zero_of_mul k⟩
end four

section round
variable (c : Cfg X Y M C n T) (H' : X → Y) (inp : M → Fin n → Option X)
/-- The value y, in the registers whose input is x. -/
def spread (i : Fin n → Option X) (x : X) : Y →+ (Fin n → Y) :=
  AddMonoidHom.mk' (fun y j => if i j = some x then y else 0) fun y y' => funext fun j => by
    simp only [Pi.add_apply]; split_ifs <;> simp
/-- The character of the cell x in the block of w. -/
def chars (w : St Y M n T) (x : X) : AddChar Y ℂ := (chr w.2.2).compAddMonoidHom (spread (inp w.2.1) x)
/-- The cells of H that the round asks. -/
def Cfg.ask (m : M) : Finset X := {x | x ∉ c.rel ∧ ∃ j, inp m j = some x}
omit [Fintype M] [Fintype Y] [AddCommGroup Y] in
theorem ask_le (m : M) : #(c.ask inp m) ≤ wid (inp m) := by
  have : (c.ask inp m).map ⟨some, Option.some_injective _⟩ ⊆ (univ.filter fun j => inp m j ≠ none).image (inp m) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
    obtain ⟨j, e⟩ := (mem_filter.1 hx).2.2
    exact mem_image.2 ⟨j, by simp [e], e⟩
  exact (card_map _).symm.trans_le ((card_le_card this).trans card_image_le)
/-- The phase from released points, the step of the counter, and the inverse transform. -/
def Cfg.post (v : CSt X Y M n T → ℂ) : CSt X Y M n T → ℂ :=
  unhat (lift ((Op.round inp : Op X Y M C n T).lin 0 H' true) fun b => (∏ x ∈ c.rel, chars inp b.1 x (H' x)) * v b)

theorem cstep_round (v : CSt X Y M n T → ℂ) : c.cstep H' (.round inp) true v
    = c.post H' inp (onSnd (fun w => block (c.ask inp w.2.1) (chars inp w)) (hat v)) := by
  let d : St Y M n T → X → Option Y → ℂ := fun w x a => chars inp w x (if x ∈ c.rel then H' x else a.getD 0)
  have one : ∀ u : CSt X Y M n T → ℂ, hat (c.ostep H' (.round inp) true u)
      = lift ((Op.round inp : Op X Y M C n T).lin 0 H' true) (onSnd (fun w => tens fun x => diagonal (d w x)) (hat u)) := by
    intro u
    funext ⟨⟨k, m, κ⟩, Γ⟩
    set g : Fin n → Y := fun j => (inp m j).elim 0 (merge c.rel H' fun x => (Γ x).getD 0) with hg
    have dg : ∀ (w : St Y M n T) (f : DB X Y → ℂ), (tens (fun x => diagonal (d w x)) *ᵥ f) Γ = (∏ x, d w x (Γ x)) * f Γ := by
      intro w f
      rw [mulVec, dotProduct, sum_eq_single Γ (fun Γ' _ ne => ?_) (by simp)]
      · simp [tens]
      · obtain ⟨x, ne⟩ := Function.ne_iff.1 ne
        exact mul_eq_zero_of_left (prod_eq_zero (f := fun x => diagonal (d w x) (Γ x) (Γ' x)) (mem_univ x)
          (diagonal_apply_ne _ ne.symm)) _
    have e : ∀ k', ∏ x, d (k', m, κ) x (Γ x) = chr κ g := fun k' => by
      have : g = ∑ x, spread (inp m) x (merge c.rel H' (fun x => (Γ x).getD 0) x) := funext fun j => by
        rw [Finset.sum_apply, hg]
        show (inp m j).elim 0 _ = ∑ x, if inp m j = some x then _ else 0
        cases inp m j <;> simp
      rw [this, chr_sum]; rfl
    show ∑ η, four κ η * query (merge c.rel H' fun x => (Γ x).getD 0) inp (fun w => u (w, Γ)) (k, m, η)
      = query 0 inp (fun w => onSnd (fun w => tens fun x => diagonal (d w x)) (hat u) (w, Γ)) (k, m, κ)
    unfold query
    by_cases f : wid (inp m) ≤ k
    · simp only [f, if_true]
      have z : (fun j => κ j - (inp m j).elim 0 (0 : X → Y)) = κ := funext fun j => by cases inp m j <;> simp
      rw [z]
      refine Eq.trans ?_ (dg _ _).symm
      rw [e, ← Equiv.sum_comp (Equiv.addRight g)]
      show _ = chr κ g * ∑ η, four κ η * _
      rw [mul_sum]
      refine sum_congr rfl fun η _ => ?_
      have : (fun j => (η + g) j - g j) = η := funext fun j => by simp
      simp only [Equiv.coe_addRight, four, AddChar.map_add_eq_mul]
      rw [show (fun j => (η + g) j - (inp m j).elim 0 (merge c.rel H' fun x => (Γ x).getD 0)) = η from this]
      ring
    · simp [f]
  have blk : ∀ w, tens (fun _ => swap) * tens (fun x => diagonal (d w x)) * tens (fun _ => swap)
      = (∏ x ∈ c.rel, chars inp w x (H' x)) • block (c.ask inp w.2.1) (chars inp w) := fun w => by
    rw [tens_mul, tens_mul]
    ext Γ Γ'
    rw [Matrix.smul_apply, smul_eq_mul, block, bat, tens, tens, ← prod_ite_mem_eq c.rel, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    by_cases r : x ∈ c.rel
    · have : diagonal (d w x) = chars inp w x (H' x) • (1 : Matrix (Option Y) (Option Y) ℂ) := by
        ext a a'; by_cases k : a = a' <;> simp [d, r, k]
      rw [this, if_pos r, if_neg (by simp [Cfg.ask, r]), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, swap_sq]
      simp [one_apply]
    · have : swap * diagonal (d w x) * swap = cellU (chars inp w x) := by
        rw [cellU]; congr 3; funext a; cases a <;> simp [d, r]
      rw [this, if_neg r, one_mul]
      split_ifs with a
      · rfl
      · have : chars inp w x = 1 := by
          ext y
          have : spread (inp w.2.1) x y = 0 := funext fun j => if_neg fun e => a (by simpa [Cfg.ask, r] using ⟨j, e⟩)
          simp [chars, this]
        rw [this, cellU_one]; simp [one_apply]
  have hs : ∀ u : CSt X Y M n T → ℂ, hat (allS u) = allS (hat u) := fun u => (allS_lift _ u).symm
  rw [cstep_eq, ← unhat_hat (allS _), Cfg.post, hs, one, allS_lift, hs, allS, onSnd_onSnd, onSnd_onSnd]
  simp only [blk]
  congr 2
  funext b
  exact congrFun (smul_mulVec _ _ _) b.2

theorem post_add (u v : CSt X Y M n T → ℂ) : c.post H' inp (u + v) = c.post H' inp u + c.post H' inp v := by
  simp only [Cfg.post, unhat, ← lift_add, Pi.add_apply, mul_add]; rfl
theorem post_cut (B : DB X Y → Prop) (v : CSt X Y M n T → ℂ) :
    c.post H' inp (cut (fun b => B b.2) v) = cut (fun b => B b.2) (c.post H' inp v) := by
  simp only [Cfg.post, unhat, ← lift_cut]
  congr 2; funext b; simp only [cut]; split_ifs <;> simp
theorem post_sq (g : ℕ → ℝ) (v : CSt X Y M n T → ℂ) : ∑ b, g b.1.1 * ‖c.post H' inp v b‖ ^ 2
    = ∑ b : CSt X Y M n T, if Fits inp b.1 then g (b.1.1 + wid (inp b.1.2.1)) * ‖v b‖ ^ 2 else 0 := by
  rw [← hat_sq fun k _ _ => g k, Cfg.post, hat_unhat]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun Γ _ => (query_sq (0 : X → Y) inp (fun w => g w.1) (fun _ _ _ _ => rfl)
    fun w => (∏ x ∈ c.rel, chars inp w x (H' x)) * v (w, Γ)).trans (sum_congr rfl fun w _ => ?_)
  split_ifs
  · simp [norm_prod, chars]
  · rfl
theorem post_ne {v : CSt X Y M n T → ℂ} {b} (h : c.post H' inp v b ≠ 0) :
    ∃ w : St Y M n T, (w.1 : ℕ) + wid (inp w.2.1) = b.1.1 ∧ v (w, b.2) ≠ 0 := by
  obtain ⟨η, k⟩ := onResp_ne h
  change query (0 : X → Y) inp (fun w => (∏ x ∈ c.rel, chars inp w x (H' x)) * v (w, b.2)) (b.1.1, b.1.2.1, η) ≠ 0 at k
  unfold query at k
  split_ifs at k with f
  · exact ⟨_, Nat.sub_add_cancel f, right_ne_zero_of_mul k⟩
  · exact absurd rfl k
end round

omit [AddCommGroup Y] in
theorem entries_bat {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {Γ Γ' : DB X Y} (h : bat A u Γ Γ' ≠ 0) :
    entries Γ ≤ entries Γ' + #A := by
  refine (Finset.card_le_card fun x k => ?_).trans (Finset.card_union_le _ _)
  by_cases m : x ∈ A
  · exact mem_union_right _ m
  · exact mem_union_left _ (by simpa [← bat_off h x m] using k)

/-- The database has no more entries than the counter shows. -/
def Cfg.Small (c : Cfg X Y M C n T) : Prop := ∀ H' b, c.camp H' b ≠ 0 → entries b.2 ≤ b.1.1
theorem small_start [Inhabited M] [Inhabited C] : (Cfg.start : Cfg X Y M C n T).Small := fun H' b h => by
  rw [amp_const (i := fun w => if w = (0, default, 0) then 1 else 0) h]; simp [entries]
theorem Cfg.Small.next {c : Cfg X Y M C n T} (h : c.Small) (o : Op X Y M C n T) (e : o.Out) : (c.next o e).Small := by
  intro H' b ne
  rw [camp_next] at ne
  by_cases f : ∀ O, o.kraus O H' e = o.kraus 0 H' e
  · rw [cstep_free c H' o e f] at ne
    exact kraus_cnt 0 H' o e (v := fun w => c.camp H' (w, b.2)) (fun w a => h H' (w, b.2) a) b.1 ne
  · obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by
      cases o <;> first | exact ⟨_, rfl⟩ | exact absurd (fun _ => rfl) f
    cases e
    · exact absurd (fun _ => rfl) f
    rw [cstep_round] at ne
    obtain ⟨w, e, k⟩ := post_ne c H' inp ne
    obtain ⟨Γ, a, k⟩ := onSnd_ne k
    obtain ⟨η, k⟩ := onResp_ne k
    have := h H' _ k
    have := entries_bat a
    have := ask_le c inp w.2.1
    simp only at *
    omega

end OracleKit
