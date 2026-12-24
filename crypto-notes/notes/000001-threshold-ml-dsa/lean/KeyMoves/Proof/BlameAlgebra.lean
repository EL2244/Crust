import KeyMoves.Proof.BlameRules

/-! # True messages pass the tests -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem poly_rowOf {l : Role} {c : ℕ → List (Cell T) × T.B} (len : ∀ i, (c i).1.length = z.size l) (x : T.A) :
    poly (z.rowOf D y l c) x = (z.ring D).joinCell (#y.S - z.K.f) ((z.ring D).outputs y.S (#y.S - z.K.f) fun i => poly (c i).1 x) := by
  let L := ((z.ring D).joinCell (#y.S - z.K.f)).comp ((z.ring D).outputsL (M := Cell T) y.S (#y.S - z.K.f))
  have : (fun i => poly (c i).1 x) = ∑ h ∈ range (z.size l), x ^ h • fun i => (c i).1.getD h 0 := by
    funext i; rw [poly_eq_sum, len, Finset.sum_apply]; rfl
  rw [poly_range, this]
  show _ = L _
  rw [map_sum]
  exact sum_congr rfl fun h _ => (map_smul L ..).symm
/-- The values of all seeds give one coin polynomial, one polynomial of masks and one symmetric polynomial of rows. -/
theorem clear_true (z : Move T) (y : Talk T) (t : Pos T → Val T) (seed : ℕ → Key T) : ∃ (γ : T.A → T.B) (m : T.A → Cell T) (M : T.A → T.A → Cell T),
    Deg z.K.f γ ∧ Deg z.K.f m ∧ (∀ a b, M a b = M b a) ∧ (∀ a, Deg z.K'.f (M a)) ∧ M 0 0 = m 0 ∧
    (∀ i, z.shareOf D y (z.clear D t seed · (old i)) = γ ((z.ring D).pt i)) ∧ (∀ i, z.rowOf D y (old i) (z.clear D t seed · (old i)) = [m ((z.ring D).pt i)]) ∧
    ∀ j x, poly (z.rowOf D y ⟨true, j⟩ (z.clear D t seed · ⟨true, j⟩)) x = M ((z.ring D).pt j) x := by
  let coef (i a b : ℕ) := (t (some (seed i), D.H (.coef (min a b) (max a b)))).1
  let N (i : ℕ) (u x : T.A) := poly ((List.range (z.K'.f + 1)).map fun b => poly ((List.range (z.K'.f + 1)).map (coef i · b)) u) x
  have sym (i u x) : N i u x = N i x u := by
    simp only [N, poly_range, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [smul_comm]; simp only [coef, min_comm, max_comm]
  refine ⟨fun x => (z.ring D).joinCoin _ ((z.ring D).outputs y.S (#y.S - z.K.f) fun i =>
      poly ((List.range (z.K.f + 1)).map fun a => (t (some (seed i), D.H (.coin a))).1.2) x),
    fun x => (z.ring D).joinCell _ ((z.ring D).outputs y.S (#y.S - z.K.f) fun i =>
      poly (coef i 0 0 :: (List.range z.K.f).map fun a => (t (some (seed i), D.H (.low a))).1) x),
    fun u x => (z.ring D).joinCell _ ((z.ring D).outputs y.S (#y.S - z.K.f) fun i => N i u x),
    Rings.deg_outputs _ _ _ _ fun i _ => .poly (by simp), Rings.deg_outputs _ _ _ _ fun i _ => .poly (by simp), fun a b => by simp only [sym _ a b],
    fun a => Rings.deg_outputs _ _ _ _ fun i _ => .poly (by simp), ?_, fun i => rfl, fun i => rfl,
    fun j x => poly_rowOf (fun i => length_dealtV ..) x⟩
  simp only [N, poly_at_zero, List.range_succ_eq_map, List.map_cons, List.headD_cons]

variable {w : Stage T X} {seed : ℕ → Key T} {shares : ℕ → T.B}
theorem Move.Base.points (h : z.Base D C A S y w) (s : S) : (z.ring D).Points y.S ∧ z.K.f < #y.S ∧ (z.ring D).Points y.S' ∧ z.K'.f < #y.S' := by
  obtain ⟨a, b, c, d, -⟩ := h.sizes s
  have := a.le_threshold; have := b.le_threshold; have := h.many; have := h.many'
  exact ⟨(a.lines c).points, by omega, by rw [Move.ring, (h.ready s).2.2.2.2.2.1]; exact (b.lines d).points, by omega⟩
theorem true_shares (hD : D.Ok e₁ e₂ e₃) (a : z.Base D C A S y w) (s : S) (fails : ∀ c, decode (z.ring D) z.K.f #y.S y.S shares ≠ some c) : ¬ ∀ i ∈ y.S, shares i = z.shareOf D y (z.clear D t seed · (old i)) := fun h => by
  obtain ⟨γ, -, -, deg, -, -, -, -, e, -⟩ := clear_true (D := D) z y t seed
  exact decode_none (hD.rings _) (Option.eq_none_iff_forall_ne_some.2 fails) deg (Subset.refl _) (a.points s).1 (a.points s).2.1 le_rfl fun i hi => (h i hi).trans (e i)
/-- True lists pass the decoder and the row test. -/
theorem true_lists (hD : D.Ok e₁ e₂ e₃) (h : z.Base D C A S y w) (s : S) {γ : T.B} {lists : Role → List T.B}
    (all : ∀ j ∈ y.cast, lists j = (z.rowOf D y j (z.clear D t seed · j)).map ((z.ring D).Comb γ)) :
    (∃ c, decode (z.ring D) z.K.f #y.S y.S (fun i => (lists (old i)).headD 0) = some c) ∧
    ∀ c, decode (z.ring D) z.K.f #y.S y.S (fun i => (lists (old i)).headD 0) = some c →
      (∀ j ∈ y.S', ∀ u ∈ y.S', poly (lists ⟨true, j⟩) ((z.ring D).pt u) = poly (lists ⟨true, u⟩) ((z.ring D).pt j)) ∧
      (z.ring D).through (least (z.K'.f + 1) y.S') (fun j => (lists ⟨true, j⟩).headD 0) 0 = c.headD 0 := by
  obtain ⟨-, m, M, -, low, sym, deg, zero, -, olds, news⟩ := clear_true (D := D) z y t seed
  obtain ⟨p₁, p₂, p₃, p₄⟩ := h.points s
  have hR := hD.rings z.K.setting.profile
  have a (i) (hi : i ∈ y.S) : (lists (old i)).headD 0 = (z.ring D).combL γ (m ((z.ring D).pt i)) := by rw [all _ (mem_S.1 hi), olds]; rfl
  have b (j) (hj : j ∈ y.S') (x) : poly (lists ⟨true, j⟩) x = (z.ring D).combL γ (M ((z.ring D).pt j) x) := by
    rw [all _ (mem_S'.1 hj), ← news]; exact poly_map ((z.ring D).combL γ) ..
  refine ⟨Option.ne_none_iff_exists'.1 fun e => decode_none hR e (low.map _) (Subset.refl _) p₁ p₂ le_rfl a, fun c e => ⟨fun j hj u hu => by rw [b j hj, b u hu, sym], ?_⟩⟩
  obtain ⟨len, fits⟩ := decode_all e
  rw [← poly_at_zero (T := T) c, hR.deg_unique p₁ p₂ (.poly len.le) (low.map ((z.ring D).combL γ)) fun i hi => (fits i hi).symm.trans (a i hi), ← zero,
    ← hR.through_deg (p₃.mono (least_subset _ _)) (by rw [card_least p₄]; omega) ((deg 0).map ((z.ring D).combL γ)) 0]
  exact Rings.through_congr _ (fun j hj => by rw [← poly_at_zero (T := T), b j (least_subset _ _ hj), sym]) _

end KeyMoves
