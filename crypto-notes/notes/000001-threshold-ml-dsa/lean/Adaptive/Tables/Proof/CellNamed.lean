import Adaptive.Tables.Proof.CellNamedTie
/-! # The named form over cells -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells) (γ : C.Γ)
abbrev nameC (j : Fin M.ν) : M.State → M.Call G → Prop := C.Names γ j
def clearC (s : M.State) (c : M.Call G) : ℕ := if tangledC C γ s then 0 else among (nameC C γ) s c
abbrev haltC (s : M.State) (c : M.Call G) : Prop := otherC C γ s c ∨ C.exposes γ s c
variable {C γ}
theorem nameC_string (j) (s : M.State) (c : M.Call G) (h : nameC C γ j s c) : strings c := h.elim fun e u => names_string e j s c u.2
theorem amongC_le (s : M.State) (c : M.Call G) : among (nameC C γ) s c ≤ M.ν := (Finset.card_filter_le _ _).trans (by simp)
theorem amongC_zero (s : M.State) (c : M.Call G) (h : ¬ strings c) : among (nameC C γ) s c = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ u => h (nameC_string j s c u))
theorem clearC_le (s : M.State) (c : M.Call G) : clearC C γ s c ≤ M.ν := by unfold clearC; split_ifs; exacts [zero_le, amongC_le s c]
theorem clearC_zero (s : M.State) (c : M.Call G) (h : ¬ strings c) : clearC C γ s c = 0 := by
  unfold clearC; split_ifs; exacts [rfl, amongC_zero s c h]
theorem tangledC_keeps {s r : M.State} (p : r.pub = s.pub) (k : r.key = s.key) : tangledC C γ r ↔ tangledC C γ s := by
  simp only [tangledC, p, k]
theorem amongC_le_sum (s : M.State) (c : M.Call G) : among (nameC C γ) s c ≤ ∑ i : C.In γ, places i.1 s c := by
  simp only [← among_places, among, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with u; swap; · exact zero_le
  obtain ⟨e, m, u⟩ := u
  exact le_trans (if_pos u).ge (Finset.single_le_sum (f := fun i : C.In γ => if nameAt i.1 j s c then 1 else 0)
    (fun _ _ => zero_le) (Finset.mem_univ ⟨e, m⟩))
theorem amongC_sum {B : ℕ} {s : M.State} (hb : ∀ x j, {e | M.may s.pub x j e}.ncard ≤ B) (c : M.Call G) :
    ∑ γ, among (nameC C γ) s c ≤ B * M.ν := by
  refine (Finset.sum_le_sum fun γ _ => amongC_le_sum s c).trans (le_of_eq_of_le ?_ (places_sum hb c))
  exact (Fintype.sum_fiberwise C.cell fun e => places e s c)
theorem places_cell {B : ℕ} {s : M.State} (hb : ∀ x j, {e | M.may s.pub x j e}.ncard ≤ B) (c : M.Call G) :
    ∑ i : C.In γ, places i.1 s c ≤ B * among (nameC C γ) s c := by
  simp only [← among_places, among, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with u
  · cases c with
    | hash p x =>
      rw [mul_one, ← Finset.card_filter]
      refine le_trans ?_ (hb x j)
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_le_card_of_injOn Subtype.val (fun i hi => ?_) Subtype.val_injective.injOn
      obtain ⟨i', e, -, m⟩ := (Finset.mem_filter.1 hi).2
      simpa [Fin.ext e] using m
    | _ => exact (u.elim fun _ v => v.2.elim)
  · exact (Finset.sum_eq_zero fun i _ => if_neg fun v => u ⟨i.1, i.2, v⟩).le.trans zero_le
variable [Fintype K] [Nonempty K] {B : ℕ} (hB : M.Few B)
include hB
theorem share_clearC (s : M.State) (c : M.Call G) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => holdsC C γ u s c) u ≤
    .ofReal (B / Fintype.card K) * clearC C γ s c := by
  unfold clearC; split_ifs with t
  · simp [Textbook.ind, holdsC, t]
  have one (i : C.In γ) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => HoldsAs (u i) i.1 (C.whole s) c) u ≤
      (Fintype.card K : ℝ≥0∞)⁻¹ * places i.1 s c := by
    refine (funs_at i _).trans_le ((wsum_le fun u _ => ?_).trans_eq (psum_const _ _))
    refine le_trans (le_of_eq (tsum_congr fun v => ?_)) ((holds_share i.1 (C.whole s) c).trans_eq (by cases c <;> rfl))
    simp only [Textbook.ind, update_self]
  calc _ ≤ ∑' u, funs (C.In γ) K u * ∑ i : C.In γ, Textbook.ind (fun u => HoldsAs (u i) i.1 (C.whole s) c) u := wsum_le fun u _ =>
        le_trans (by simp [Textbook.ind, holdsC, t]) (ind_exists (fun (i : C.In γ) (u : C.In γ → K) => HoldsAs (u i) i.1 (C.whole s) c) u)
    _ ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * (∑ i : C.In γ, places i.1 s c : ℕ) := by
        rw [wsum_fin, Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => one i
    _ ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * (B * among (nameC C γ) s c : ℕ) :=
        mul_le_mul_right (Nat.cast_le.2 (places_cell (hB _ (not_not.1 fun u => t (.inr u))) c)) _
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul,
          div_eq_mul_inv]; ring
omit hB
variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} {cl : Bool}
  {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ}
  (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (h0 : 0 ≤ w) (h1 : w ≤ 1)
  (F : ∀ k, Frame (plain (fun s => pt (C.whole s)) RG) (plain pt₀ RG) (InvC C γ k) C.covered (C.exposes γ) (holdsC C γ k)
    (otherC C γ) (withKeys C · γ k) (C.wins γ))
/-- The chance of a clash with the keys of the cell. -/
abbrev kappaC (C : M.Cells) (γ : C.Γ) : ℝ := Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K)
omit [Nonempty K] in
theorem kappaC_nonneg : 0 ≤ kappaC C γ := by
  rcases Nat.eq_zero_or_pos (Fintype.card (C.In γ)) with z | z
  · simp [kappaC, z]
  · obtain ⟨i⟩ := Fintype.card_pos_iff.1 z
    have n1 : (1 : ℝ) ≤ Fintype.card M.E := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i.1⟩ : 0 < Fintype.card M.E)
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (Nat.cast_nonneg _))
theorem clashC_le (s : M.State) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => C.Clashes γ (withKeys C s γ u)) u ≤
    .ofReal (kappaC C γ) := (share_clashC s).trans_eq (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
section
variable {ε : Type} (Eg : (y : G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) → ε → PMF (Two RG (fun _ => M.Y) y × ε))
  (vl : ε → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (Regs.V A.S) → Regs.V A.S) (z : M.Coins) (x₀ : ε)
def seenC (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (γ : C.Γ) (b : Bool) (w : ℝ) (s : M.State) : ℝ≥0∞ :=
  if s.Tangled then 0 else
    tal Eg vl (plain (fun s => pt (C.whole s)) RG) b (among (nameC C γ)) C.covered (stopC C γ) w (A.tree s.pub) A.start s x₀
include hA h0 h1
omit [Fintype K] [Nonempty K] in
theorem seenC_le (b s) : seenC Eg vl x₀ pt γ b w s ≤ M.ν * Tables.many b q n := by
  unfold seenC; split_ifs; · exact zero_le
  refine (tal_le Eg vl _ b amongC_le amongC_zero h0 h1 (hA.2 _) _ _ _).trans_eq ?_
  rw [Textbook.M, hA.1, ENNReal.ofReal_one, mul_one]
include F
theorem talC_blind (b : Bool) {x : ℝ} (hx : 0 < x) :
    tal Eg vl (plain pt₀ RG) b (clearC C γ) (otherC C γ) (haltC C γ) w (A.tree (start z).pub) A.start (start z) x₀ ≤
      2 * ∑' u, funs (C.In γ) K u * seenC Eg vl x₀ pt γ b w (withKeys C (start z) γ u) + .ofReal (M.ν * Tables.many b q n) *
        (.ofReal (8 * (x + d)) * ∑' u, funs (C.In γ) K u *
          Weak.wt2 Eg vl (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub) A.start (start z) x₀ +
        ∑' u, funs (C.In γ) K u *
          Weak.cnt2 Eg vl (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub) A.start (start z) x₀ +
        .ofReal (kappaC C γ)) := by
  have M1 : Textbook.M A.start = 1 := by rw [Textbook.M, hA.1, ENNReal.ofReal_one]
  rw [← Nat.cast_mul, ENNReal.ofReal_natCast, Nat.cast_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (clashC_le (start z))) _))
  rw [← psum_const (funs (C.In γ) K) (tal _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [← wsum_mul, ← wsum_add]
  refine wsum_le fun u _ => ?_
  by_cases tg : tangledC C γ (start z)
  · refine le_trans ?_ zero_le
    simpa using tal_sum Eg vl (plain pt₀ RG) (ι := Unit) (cnt := fun _ => clearC C γ) (C := fun _ => haltC C γ) (I := tangledC C γ)
      (B := 0) b (fun s c t => leaves_mono (host_keeps _ _ _ c s) fun r v => (tangledC_keeps v.1 v.2.1).2 t)
      (fun s c t => by simp [clearC, t]) (fun _ => clearC_zero) h0 h1 (hA.2 _) A.start (start z) x₀ tg
  by_cases cl : C.Clashes γ (withKeys C (start z) γ u)
  · refine (tal_le Eg vl _ b clearC_le clearC_zero h0 h1 (hA.2 _) _ _ _).trans (le_add_left (mul_le_mul_right ?_ _))
    rw [M1, Textbook.ind, if_pos cl]; exact le_add_self
  have hs := invC_start u z cl
  have tg' : ¬ tangledC C γ (withKeys C (start z) γ u) := mt (tangledC_keys _ u).1 tg
  have near := tal_near Eg vl (plain (fun s => pt (C.whole s)) RG) (h₀ := plain pt₀ RG) (W := holdsC C γ u) (T := C.covered)
    (T₂ := otherC C γ) (C := stopC C γ) (C₀ := haltC C γ) (I := fun s => InvC C γ u s ∧ ¬ tangledC C γ s) (cnt := among (nameC C γ))
    (cnt₀ := clearC C γ) b (fun s c i g => leaves_and ((F u).keep s c i.1 fun v => g (.inr v))
      (leaves_mono (host_keeps _ _ _ c s) fun r v => mt (tangledC_keeps v.1 v.2.1).1 i.2))
    (fun s c i g => (F u).ag s c i.1 g) (fun s c i => (F u).hid s c i.1)
    (fun s c i => by simp only [stopC, haltC, (F u).hid s c i.1]; tauto) (fun s c i => if_neg i.2) clearC_le clearC_zero h0 h1 _
    A.start A.start _ x₀ x hx (hA.2 (start z).pub) ⟨hs, tg'⟩
  have hC : ∀ (s : M.State) (c : M.Call G), haltC C γ (withKeys C s γ u) c ↔ haltC C γ s c := fun s c => or_congr ((F u).mO s c) .rfl
  rw [tal_map Eg vl _ b (withKeys C · γ u) (F u).comm (fun s c => by
      unfold clearC; rw [propext (tangledC_keys s u)]; cases c <;> rfl) (F u).mO hC,
    Weak.wt2_map Eg vl _ (withKeys C · γ u) (F u).comm (F u).mW (F u).mO hC,
    Weak.cnt2_map Eg vl _ (withKeys C · γ u) (F u).comm (F u).mW (F u).mO hC, sub_self, mass_zero, mul_zero,
    ENNReal.ofReal_zero, zero_add, ← mul_assoc 2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    show 2 * (4 * (x + d)) = 8 * (x + (d : ℝ)) by ring, ENNReal.ofReal_ofNat] at near
  rw [seenC, if_neg (mt (tangledC_iff hs).1 tg')]
  exact near.trans (add_le_add le_rfl (mul_le_mul_right le_self_add _))
include hB
theorem weightsC {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (ρ : B / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1) :
    let m : ℝ := B / Fintype.card K; let g := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n))
    .ofReal ca * ∑' u, funs (C.In γ) K u *
        Weak.wt2 Eg vl (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub) A.start (start z) x₀ +
      .ofReal cb * ∑' u, funs (C.In γ) K u *
        Weak.cnt2 Eg vl (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub) A.start (start z) x₀ ≤
    .ofReal (2 * m * ca + 16 * m * d * g) * ∑' u, funs (C.In γ) K u * seenC Eg vl x₀ pt γ true w (withKeys C (start z) γ u) +
      .ofReal (2 * m * cb + 2 * m * g) * ∑' u, funs (C.In γ) K u * seenC Eg vl x₀ pt γ false w (withKeys C (start z) γ u) +
      .ofReal g * .ofReal (kappaC C γ) := by
  have t₁ := wt2_tal Eg vl (plain pt₀ RG) (L := otherC C γ) (C := haltC C γ) (w := w) (share_clearC (γ := γ) hB) (A.tree (start z).pub)
    A.start (start z) x₀
  have t₂ := cnt2_tal Eg vl (plain pt₀ RG) (L := otherC C γ) (C := haltC C γ) (w := w) (share_clearC (γ := γ) hB) (A.tree (start z).pub)
    A.start (start z) x₀
  have fin (b) : ENNReal.ofReal (B / Fintype.card K) * tal Eg vl (plain pt₀ RG) b (clearC C γ) (otherC C γ) (haltC C γ) w
      (A.tree (start z).pub) A.start (start z) x₀ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by unfold Textbook.M; finiteness)
    (tal_le Eg vl _ b clearC_le clearC_zero h0 h1 (hA.2 _) _ _ _))
  have fv (b) : ∑' u, funs (C.In γ) K u * seenC Eg vl x₀ pt γ b w (withKeys C (start z) γ u) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    ((wsum_le fun u _ => seenC_le hA h0 h1 Eg vl x₀ b _).trans_eq (psum_const _ _))
  exact solve' (ne_top_of_le_ne_top (fin _) t₁) (ne_top_of_le_ne_top (fin _) t₂) (fv _) (fv _) ENNReal.ofReal_ne_top (by positivity)
    (by positivity) (by positivity) (by positivity) ca0 cb0 ρ
    (fun x hx => t₁.trans (mul_le_mul_right (talC_blind hA h0 h1 F Eg vl z x₀ true hx) _))
    fun x hx => t₂.trans (mul_le_mul_right (talC_blind hA h0 h1 F Eg vl z x₀ false hx) _)
end
end Adaptive.Tables
