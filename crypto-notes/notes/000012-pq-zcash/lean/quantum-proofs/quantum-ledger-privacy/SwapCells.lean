import Reprogram
/-! Hop (3) of Proposition V on a purified oracle: swap_all with its hypotheses discharged. -/
open Finset Function
open scoped InnerProductSpace

namespace ReprogramBounds
open Classical
abbrev Sp (B : Type*) := EuclideanSpace ℂ B

section avg
variable {B G : Type*} [Fintype B] [Fintype G] [Nonempty G]

/-- The mean, over g, of the amplitudes at m b g. -/
noncomputable def avg (m : B → G → B) : Sp B →ₗ[ℂ] Sp B where
  toFun v := WithLp.toLp 2 fun b => (Fintype.card G : ℂ)⁻¹ * ∑ g, v (m b g)
  map_add' x y := by ext b; simp [sum_add_distrib, mul_add]
  map_smul' r x := by ext b; simp [mul_sum, mul_left_comm]

omit [Fintype B] [Nonempty G] in
lemma avg_apply (m : B → G → B) (v : Sp B) (b : B) :
    avg m v b = (Fintype.card G : ℂ)⁻¹ * ∑ g, v (m b g) := rfl

omit [Fintype B] in
lemma avg_fix (m : B → G → B) (v : Sp B) (h : ∀ b g, v (m b g) = v b) : avg m v = v := by
  ext b
  have : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg_apply, h, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma avg_proj (m : B → G → B) (m' : B → G → G) (h1 : ∀ b g g', m (m b g) g' = m b g')
    (h2 : ∀ b g, m (m b g) (m' b g) = b) (h3 : ∀ b g, m' (m b g) (m' b g) = g) : IsProj (avg m) where
  idem x := avg_fix m _ fun b g => by simp only [avg_apply, h1]
  symm x y := by
    have inv : Involutive fun p : B × G => (m p.1 p.2, m' p.1 p.2) := fun p => by simp [h2, h3]
    have e := Equiv.sum_comp inv.toPerm fun p : B × G => y (m p.1 p.2) * (starRingEnd ℂ) (x p.1)
    simp only [Involutive.coe_toPerm, h2, Fintype.sum_prod_type] at e
    simp only [PiLp.inner_apply, avg_apply, RCLike.inner_apply, map_mul, map_sum, map_inv₀, map_natCast]
    calc _ = (Fintype.card G : ℂ)⁻¹ * ∑ b, ∑ g, y b * (starRingEnd ℂ) (x (m b g)) := by
          simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [e]; simp only [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end avg

section lift
variable {B F : Type*} [Fintype B] [Fintype F]
/-- The part of v with second register f. -/
def slice (v : Sp (B × F)) (f : F) : Sp B := WithLp.toLp 2 fun b => v (b, f)

/-- A on the first register, the identity on the second. -/
noncomputable def lift (A : Sp B ≃ₗᵢ[ℂ] Sp B) : Sp (B × F) →ₗᵢ[ℂ] Sp (B × F) where
  toFun v := WithLp.toLp 2 fun p => A (slice v p.2) p.1
  map_add' x y := by
    ext p
    have : slice (x + y) p.2 = slice x p.2 + slice y p.2 := rfl
    simp [this]
  map_smul' r x := by
    ext p
    have : slice (r • x) p.2 = r • slice x p.2 := rfl
    simp [this]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h : ∀ f, ∑ b, ‖A (slice v f) b‖ ^ 2 = ∑ b, ‖v (b, f)‖ ^ 2 := fun f => by
      rw [← EuclideanSpace.norm_sq_eq, A.norm_map, EuclideanSpace.norm_sq_eq]; rfl
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun f _ => h f

lemma lift_apply (A : Sp B ≃ₗᵢ[ℂ] Sp B) (v : Sp (B × F)) (b : B) (f : F) : lift A v (b, f) = A (slice v f) b := rfl

lemma lift_congr (A : Sp B ≃ₗᵢ[ℂ] Sp B) {v : Sp (B × F)} {f g : F} (h : ∀ b, v (b, f) = v (b, g)) (b : B) :
    lift A v (b, f) = lift A v (b, g) := by
  have : slice v f = slice v g := by ext b; exact h b
  rw [lift_apply, lift_apply, this]

lemma lift_zero (A : Sp B ≃ₗᵢ[ℂ] Sp B) {v : Sp (B × F)} (h : ∀ b, ∑ f, v (b, f) = 0) (b : B) :
    ∑ f, lift A v (b, f) = 0 := by
  have : ∑ f, slice v f = 0 := by ext b; simpa [slice] using h b
  have e := congrArg (fun u => A u b) this
  simpa [lift_apply] using e
end lift

variable {W X Y J : Type*} [DecidableEq X] [DecidableEq J]

/-- A basis state: the work register, one cell for each oracle input, and the spare cells. -/
abbrev Bs (W X Y J : Type*) := (W × (X → Y)) × (J → Y)

/-- A prover's release. Round j permutes the work register by O j, which may read the cells. Before it, the cell ad j w
(if any) is the one to be programmed. D j w is the set of cells that rounds j, j + 1, .. may program: it holds ad j w, it only
shrinks, and round j reads no cell that stays in it. -/
structure Release (W X Y : Type*) [DecidableEq X] where
  O : ℕ → (X → Y) → Equiv.Perm W
  ad : ℕ → W → Option X
  D : ℕ → W → Set X
  own : ∀ j w x, ad j w = some x → x ∈ D j w
  keep : ∀ j c w x, x ∈ D (j + 1) (O j c w) → x ∈ D j w ∧ ∀ y, O j (update c x y) w = O j c w

/-- One round of the prover. -/
def readCells (O : (X → Y) → Equiv.Perm W) : Equiv.Perm (Bs W X Y J) where
  toFun b := ((O b.1.2 b.1.1, b.1.2), b.2)
  invFun b := (((O b.1.2).symm b.1.1, b.1.2), b.2)
  left_inv b := by simp
  right_inv b := by simp

/-- Exchange the cell ad w with the spare cell i. -/
noncomputable def swapFn (ad : W → Option X) (i : J) (b : Bs W X Y J) : Bs W X Y J :=
  match ad b.1.1 with
  | none => b
  | some x => ((b.1.1, update b.1.2 x (b.2 i)), update b.2 i (b.1.2 x))

lemma swapFn_inv (ad : W → Option X) (i : J) : Involutive (swapFn (Y := Y) ad i) := by
  rintro ⟨⟨w, c⟩, f⟩
  cases h : ad w <;> simp [swapFn, h]

noncomputable def swapCell (ad : W → Option X) (i : J) : Equiv.Perm (Bs W X Y J) := (swapFn_inv ad i).toPerm

variable [Fintype W] [Fintype X] [Fintype Y] [Fintype J] [Nonempty Y]

/-- The first j rounds of a release. If prog holds, round j first swaps its cell for the spare cell ι j. -/
noncomputable def Release.run (p : Release W X Y) (prog : Bool) (ι : ℕ → J) : ℕ → Sp (Bs W X Y J) ≃ₗᵢ[ℂ] Sp (Bs W X Y J)
  | 0 => .refl _ _
  | j + 1 => ((p.run prog ι j).trans (perm (if prog then swapCell (p.ad j) (ι j) else 1))).trans (perm (readCells (p.O j)))

/-- Step t: a release of r rounds, then any unitary A t on the work register and the cells (the attacker and its queries). -/
noncomputable def world (prog : Bool) (p : ℕ → Release W X Y) (r : ℕ) (ι : ℕ → ℕ → J)
    (A : ℕ → Sp (W × (X → Y)) ≃ₗᵢ[ℂ] Sp (W × (X → Y))) (t : ℕ) : Sp (Bs W X Y J) →ₗᵢ[ℂ] Sp (Bs W X Y J) :=
  (lift (A t)).comp ((p t).run prog (ι t) r).toLinearIsometry

/-- The projector on the states in which the cells of D w are in the uniform superposition. -/
noncomputable def uniformOn (D : W → Set X) : Sp (Bs W X Y J) →ₗ[ℂ] Sp (Bs W X Y J) :=
  avg fun b (d : X → Y) => ((b.1.1, (D b.1.1).piecewise d b.1.2), b.2)

noncomputable def spare : Sp (Bs W X Y J) →ₗ[ℂ] Sp (Bs W X Y J) := avg fun b (g : J → Y) => (b.1, g)

lemma uniformOn_proj (D : W → Set X) : IsProj (uniformOn (Y := Y) (J := J) D) :=
  avg_proj _ (fun b d => (D b.1.1).piecewise b.1.2 d)
    (fun b d d' => by ext x <;> try rfl
                      by_cases h : x ∈ D b.1.1 <;> simp [h])
    (fun b d => by ext x <;> try rfl
                   by_cases h : x ∈ D b.1.1 <;> simp [h])
    (fun b d => by ext x; by_cases h : x ∈ D b.1.1 <;> simp [h])

lemma spare_proj : IsProj (spare (W := W) (X := X) (Y := Y) (J := J)) :=
  avg_proj _ (fun b _ => b.2) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def All (v : Sp (Bs W X Y J)) : Prop := ∀ b f g, v (b, f) = v (b, g)
def Ind (v : Sp (Bs W X Y J)) (i : J) : Prop := ∀ b f y, v (b, update f i y) = v (b, f)
def Zero (v : Sp (Bs W X Y J)) : Prop := ∀ b, ∑ f, v (b, f) = 0
def Free (D : W → Set X) (v : Sp (Bs W X Y J)) : Prop :=
  ∀ w c f x y, x ∈ D w → v ((w, update c x y), f) = v ((w, c), f)

section
variable (p : Release W X Y) (prog : Bool) (ι : ℕ → J) (v : Sp (Bs W X Y J))
omit [Nonempty Y]
lemma run_succ (j) (b : Bs W X Y J) : p.run prog ι (j + 1) v b = p.run prog ι j v
    (if prog then swapFn (p.ad j) (ι j) ((((p.O j b.1.2).symm b.1.1, b.1.2), b.2))
     else (((p.O j b.1.2).symm b.1.1, b.1.2), b.2)) := by
  cases prog <;> simp [Release.run, perm_apply, readCells, swapCell] <;> rfl

lemma run_all (h : All v) : ∀ j, All (p.run false ι j v)
  | 0 => h
  | j + 1 => fun b f g => by simpa [run_succ] using run_all h j _ f g

lemma run_free (h : Free (p.D 0) v) : ∀ j, Free (p.D j) (p.run false ι j v)
  | 0 => h
  | j + 1 => fun w c f x y hx => by
      obtain ⟨w, rfl⟩ := (p.O j c).surjective w
      obtain ⟨a, b⟩ := p.keep j c w x hx
      have e : (p.O j (update c x y)).symm (p.O j c w) = w := by rw [← b y, Equiv.symm_apply_apply]
      simpa [run_succ, e] using run_free h j w c f x y a

lemma run_agree (h : All v) (h' : Free (p.D 0) v) : ∀ j, p.run true ι j v = p.run false ι j v
  | 0 => rfl
  | j + 1 => by
      ext b
      simp only [run_succ, run_agree h h' j, if_true, Bool.false_eq_true, if_false, swapFn]
      split
      · rfl
      · rename_i x hx
        exact (run_all p ι v h j _ _ _).trans (run_free p ι v h' j _ _ _ _ _ (p.own j _ x hx))

lemma run_ind {i : J} (h : Ind v i) : ∀ j, (∀ k < j, ι k ≠ i) → Ind (p.run true ι j v) i
  | 0, _ => h
  | j + 1, n => fun b f y => by
      have ih := run_ind h j fun k hk => n k (by omega)
      have ne := n j (by omega)
      simp only [run_succ, if_true, swapFn]
      split
      · exact ih _ _ _
      · rw [update_of_ne ne, update_comm ne.symm]; exact ih _ _ _
end

lemma run_zero (p : Release W X Y) (ι : ℕ → J) (v : Sp (Bs W X Y J)) (h : Zero v) :
    ∀ j, (∀ k < j, Ind v (ι k)) → (∀ k < j, ∀ l < k, ι l ≠ ι k) → Zero (p.run true ι j v)
  | 0, _, _ => h
  | j + 1, a, n => fun b => by
      have ih := run_zero p ι v h j (fun k hk => a k (by omega)) fun k hk => n k (by omega)
      have id := run_ind p ι v (a j (by omega)) j (n j (by omega))
      simp only [run_succ, if_true, swapFn]
      generalize p.run true ι j v = u at ih id
      split
      · exact ih _
      · rename_i x _
        simp only [id _ _ _]
        set w := (p.O j b.2).symm b.1
        have inv : Involutive fun q : Y × (J → Y) => (q.2 (ι j), update q.2 (ι j) q.1) := fun q => by simp
        have e := Equiv.sum_comp inv.toPerm fun q : Y × (J → Y) => u ((w, update b.2 x q.1), q.2)
        simp only [Involutive.coe_toPerm, Fintype.sum_prod_type, id _ _ _, ih _, sum_const, card_univ, smul_zero,
          nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at e
        exact e

/-- Hop (3) on a purified oracle. Both worlds run n steps from a unit vector ψ whose spare cells are uniform, and each round
has a spare cell of its own. World 1 programs, world 0 does not. The output chances differ by at most the root of twice the
summed weight, in both worlds, of the states in which a cell that the coming release may program is no longer uniform. -/
theorem swap_cells (p : ℕ → Release W X Y) (r n : ℕ) (ι : ℕ → ℕ → J)
    (hι : ∀ t < n, ∀ j < r, ∀ t' < n, ∀ j' < r, ι t j = ι t' j' → t = t' ∧ j = j')
    (A : ℕ → Sp (W × (X → Y)) ≃ₗᵢ[ℂ] Sp (W × (X → Y))) (ψ : Sp (Bs W X Y J)) (hψ : ‖ψ‖ = 1)
    (h0 : ∀ b f g, ψ (b, f) = ψ (b, g)) (out : Bs W X Y J → Prop) :
    (‖diag out (runI (world false p r ι A) ψ n)‖ ^ 2 - ‖diag out (runI (world true p r ι A) ψ n)‖ ^ 2) ^ 2 ≤
      2 * ∑ t ∈ range n, ∑ prog : Bool,
        ‖runI (world prog p r ι A) ψ t - uniformOn ((p t).D 0) (runI (world prog p r ι A) ψ t)‖ ^ 2 := by
  have ra : ∀ x : Sp (Bs W X Y J), All (spare x) := fun _ _ _ _ => rfl
  have fx : ∀ x : Sp (Bs W X Y J), All x → spare x = x := fun x h => avg_fix _ _ fun b g => h _ _ _
  have hc : ∀ t (x : Sp (Bs W X Y J)), uniformOn ((p t).D 0) (spare x) = spare (uniformOn ((p t).D 0) x) := by
    intro t x; ext b
    simp only [uniformOn, spare, avg_apply, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have ind : ∀ t ≤ n, ∀ t' < n, t ≤ t' → ∀ j < r, Ind (runI (world true p r ι A) ψ t) (ι t' j) := by
    intro t
    induction t with
    | zero => exact fun _ _ _ _ _ _ b f y => h0 _ _ _
    | succ t ih =>
      intro h t' h1 h2 j hj b f y
      refine lift_congr (A t) (fun b => run_ind (p t) (ι t) _ (ih (by omega) t' h1 (by omega) j hj) r (fun k hk e => ?_) b f y) b
      have := (hι t (by omega) k hk t' h1 j hj e).1; omega
  have := swap_all (world false p r ι A) (world true p r ι A) (fun t => uniformOn ((p t).D 0)) spare
    (fun t => uniformOn_proj _) spare_proj hc
    (fun t x => fx _ fun b f g => lift_congr (A t) (fun b => run_all (p t) (ι t) _ (ra x) r b f g) b)
    (fun t x => congrArg (lift (A t)) (run_agree (p t) (ι t) _ (by rw [hc]; exact ra _) (fun w c f x y hx => ?_) r))
    ψ hψ (fx _ h0) n (fun t ht => ?_) _ (diag_proj out)
  · simpa only [Fintype.sum_bool, add_comm] using this
  · rename_i z
    have e : ∀ d, ((p t).D 0 w).piecewise d (update c x y) = ((p t).D 0 w).piecewise d c := fun d => by
      ext z; by_cases h : z ∈ (p t).D 0 w
      · simp [h]
      · simp [h, update_of_ne (show z ≠ x from fun e => h (e ▸ hx))]
    simp only [uniformOn, avg_apply, e]
  · set u := runI (world true p r ι A) ψ t
    have z : Zero (u - spare u) := fun b => by
      have : (Fintype.card (J → Y) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [PiLp.sub_apply, sum_sub_distrib, spare, avg_apply, sum_const, card_univ, nsmul_eq_mul]
      field_simp; ring
    have z' := run_zero (p t) (ι t) _ z r
      (fun k hk b f y => by rw [PiLp.sub_apply, PiLp.sub_apply, ind t ht.le t ht le_rfl k hk b f y, ra u b _ f])
      (fun k hk l hl e => by have := (hι t ht l (by omega) t ht k hk e).2; omega)
    ext b
    have := lift_zero (A t) z' b.1
    simp only [spare, avg_apply, PiLp.zero_apply, mul_eq_zero]
    exact .inr this

/-- A release of one round that adds the oracle's only cell to the second work bit. -/
def copy : Release (Bool × Bool) Unit Bool where
  O _ c := Equiv.prodCongr (.refl _) (if c () then Equiv.swap false true else .refl _)
  ad j _ := if j = 0 then some () else none
  D j _ := {_x | j = 0}
  own := by simp
  keep := by simp

/-- The attacker has already read the cell into the first work bit. -/
noncomputable def seen : Sp (Bs (Bool × Bool) Unit Bool Unit) :=
  WithLp.toLp 2 fun b => if b.1.1 = (b.1.2 (), false) then 1 / 2 else 0

/-- Programming a cell that was read is noticed: the two bits agree always in world 0, and half the time in world 1. -/
theorem swap_seen : ‖seen‖ = 1 ∧ (∀ b f g, seen (b, f) = seen (b, g)) ∧ ∀ prog,
    ‖diag (fun b => b.1.1.1 = b.1.1.2) (runI (world prog (fun _ => copy) 1 (fun _ _ => ()) fun _ => .refl _ _) seen 1)‖ ^ 2
      = if prog then 1 / 2 else 1 := by
  have s : ∀ [Fintype (Unit → Bool)] (g : (Unit → Bool) → ℝ), ∑ f, g f = g (fun _ => true) + g fun _ => false := by
    intro _ g
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]; rfl
  refine ⟨?_, fun _ _ _ => rfl, fun prog => ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, s, seen]; norm_num
  · have e : ∀ b, runI (world prog (fun _ => copy) 1 (fun _ _ => ()) fun _ => .refl _ _) seen 1 b
        = copy.run prog (fun _ => ()) 1 seen b := fun _ => rfl
    have z : copy.run prog (fun _ => ()) 0 seen = seen := rfl
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, s, diag_apply, e, run_succ, z]
    cases prog <;> simp [seen, copy, swapFn] <;> norm_num

/-- A release of two rounds under the salt s. Round 0 reads the cell (s, none), and round 1 the cell that names its answer. -/
def salted (S Y Z : Type*) [DecidableEq S] [DecidableEq Y] [AddCommGroup Y] : Release (S × Y × Y × Z) (S × Option Y) Y where
  O j c := {
    toFun w := if j = 0 then (w.1, w.2.1 + c (w.1, none), w.2.2) else (w.1, w.2.1, w.2.2.1 + c (w.1, some w.2.1), w.2.2.2)
    invFun w := if j = 0 then (w.1, w.2.1 - c (w.1, none), w.2.2) else (w.1, w.2.1, w.2.2.1 - c (w.1, some w.2.1), w.2.2.2)
    left_inv w := by split_ifs <;> simp
    right_inv w := by split_ifs <;> simp }
  ad j w := if j = 0 then some (w.1, none) else if j = 1 then some (w.1, some w.2.1) else none
  D j w := {x | x.1 = w.1 ∧ (j = 0 ∨ j = 1 ∧ x.2 ≠ none)}
  own j w x h := by split_ifs at h <;> cases h <;> simp [*]
  keep j c w x h := by
    obtain ⟨a, b | ⟨b, n⟩⟩ := h
    · cases b
    obtain rfl : j = 0 := by omega
    exact ⟨⟨a, .inl rfl⟩, fun y => by simp [update_of_ne (show (w.1, none) ≠ x from fun e => n (e ▸ rfl))]⟩

/-- If the salt is uniform and the attacker has read one cell x₀, then the squared difference is at most 4/|S|, whatever follows. -/
theorem swap_salted {S Z : Type*} [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Y] [AddCommGroup Y] (x₀ : S × Option Y)
    (φ : Y × Y × Z → Y → ℂ) (ψ : Sp (Bs (S × Y × Y × Z) (S × Option Y) Y Bool)) (hψ : ‖ψ‖ = 1)
    (h : ∀ b, ψ b = φ b.1.1.2 (b.1.2 x₀)) (A) (out) :
    (‖diag out (runI (world false (fun _ => salted S Y Z) 2 (fun _ j => decide (j = 0)) A) ψ 1)‖ ^ 2
      - ‖diag out (runI (world true (fun _ => salted S Y Z) 2 (fun _ j => decide (j = 0)) A) ψ 1)‖ ^ 2) ^ 2 ≤ 4 / Fintype.card S := by
  refine (swap_cells _ 2 1 _ (fun t _ j _ t' _ j' _ e => ⟨by omega, by
    have := decide_eq_decide.1 e; omega⟩) A ψ hψ (fun _ _ _ => by rw [h, h]) out).trans ?_
  set P := uniformOn (Y := Y) (J := Bool) ((salted S Y Z).D 0)
  set χ := diag (fun b => b.1.1.1 = x₀.1) ψ
  have fx : P (ψ - χ) = ψ - χ := avg_fix _ _ fun b d => by
    by_cases c : b.1.1.1 = x₀.1
    · simp [χ, diag_apply, c]
    · simp [χ, diag_apply, c, h, salted, Set.piecewise, Ne.symm c]
  have e : ψ - P ψ = χ - P χ := by rw [map_sub] at fx; rw [sub_eq_sub_iff_sub_eq_sub, fx]
  have o : (⟪P χ, χ - P χ⟫_ℂ).re = 0 := by
    rw [inner_sub_right, Complex.sub_re, (uniformOn_proj _).inner_self, sub_self]
  have n := nsq_add (P χ) (χ - P χ)
  have k : Fintype.card S * ‖χ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, χ, diag_apply, h, apply_ite]
  have s : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀.1⟩
  rw [o, add_sub_cancel] at n
  simp only [range_one, sum_singleton, Fintype.sum_bool, runI, e, le_div_iff₀ s]
  rw [hψ] at k
  nlinarith [sq_nonneg ‖P χ‖]

end ReprogramBounds
#print axioms ReprogramBounds.swap_salted
#print axioms ReprogramBounds.swap_seen
#print axioms ReprogramBounds.swap_cells
