import Adaptive.Tables.Proof.NamedTie
/-! # The reductions' chances with uniform keys, where few encapsulations may stand in a place -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K}

/-- The weights a and a' feed back into their own bounds. -/
theorem solve {a a' vT vF κ m cq ch D ca cb : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m) (q0 : 0 ≤ cq) (h0 : 0 ≤ ch) (D0 : 0 ≤ D) (ca0 : 0 ≤ ca)
    (cb0 : 0 ≤ cb) (ρ : m * (8 * D * cq + ch) < 1)
    (h₁ : ∀ x, 0 < x → a ≤ m * (2 * vT + cq * (8 * (x + D) * a + a' + κ)))
    (h₂ : ∀ x, 0 < x → a' ≤ m * (2 * vF + ch * (8 * (x + D) * a + a' + κ))) :
    let γ := m * (ca * cq + cb * ch) / (1 - m * (8 * D * cq + ch))
    ca * a + cb * a' ≤ (2 * m * ca + 16 * m * D * γ) * vT + (2 * m * cb + 2 * m * γ) * vF + γ * κ := by
  intro γ
  have lim {y v c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, 0 < x → y ≤ m * (2 * v + c * (8 * (x + D) * a + a' + κ))) :
      y ≤ m * (2 * v + c * (8 * D * a + a' + κ)) := by
    have := Textbook.limit (x := y) (y := m * (2 * v + c * (a' + κ))) (z := m * c * 8 * a) (d := D) (by positivity)
      fun x hx => (h x hx).trans_eq (by ring)
    exact this.trans_eq (by ring)
  have b₁ := lim q0 h₁
  have b₂ := lim h0 h₂
  set Z := 8 * D * a + a' + κ with hZ
  have p : 0 < 1 - m * (8 * D * cq + ch) := by linarith
  have z : Z ≤ (κ + 16 * m * D * vT + 2 * m * vF) / (1 - m * (8 * D * cq + ch)) := by
    rw [le_div_iff₀ p]
    have := mul_le_mul_of_nonneg_left b₁ (show 0 ≤ 8 * D by positivity)
    nlinarith
  have z' := mul_le_mul_of_nonneg_left z (show 0 ≤ m * (ca * cq + cb * ch) by positivity)
  have e : m * (ca * cq + cb * ch) * ((κ + 16 * m * D * vT + 2 * m * vF) / (1 - m * (8 * D * cq + ch))) =
      γ * (κ + 16 * m * D * vT + 2 * m * vF) := by simp only [γ]; ring
  nlinarith [mul_le_mul_of_nonneg_left b₁ ca0, mul_le_mul_of_nonneg_left b₂ cb0]
theorem solve' {a a' vT vF κ : ℝ≥0∞} {m cq ch D ca cb : ℝ} (fa : a ≠ ⊤) (fa' : a' ≠ ⊤) (fT : vT ≠ ⊤) (fF : vF ≠ ⊤) (fκ : κ ≠ ⊤)
    (m0 : 0 ≤ m) (q0 : 0 ≤ cq) (h0 : 0 ≤ ch) (D0 : 0 ≤ D) (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (ρ : m * (8 * D * cq + ch) < 1)
    (h₁ : ∀ x, 0 < x → a ≤ .ofReal m * (2 * vT + .ofReal cq * (.ofReal (8 * (x + D)) * a + a' + κ)))
    (h₂ : ∀ x, 0 < x → a' ≤ .ofReal m * (2 * vF + .ofReal ch * (.ofReal (8 * (x + D)) * a + a' + κ))) :
    let γ := m * (ca * cq + cb * ch) / (1 - m * (8 * D * cq + ch))
    .ofReal ca * a + .ofReal cb * a' ≤
      .ofReal (2 * m * ca + 16 * m * D * γ) * vT + .ofReal (2 * m * cb + 2 * m * γ) * vF + .ofReal γ * κ := by
  intro γ
  have γ0 : 0 ≤ γ := div_nonneg (by positivity) (by linarith)
  lift a to NNReal using fa; lift a' to NNReal using fa'; lift vT to NNReal using fT; lift vF to NNReal using fF
  lift κ to NNReal using fκ
  have down {y v : NNReal} {c : ℝ} (c0 : 0 ≤ c) (x) (hx : 0 < x)
      (h : (y : ℝ≥0∞) ≤ .ofReal m * (2 * v + .ofReal c * (.ofReal (8 * (x + D)) * a + a' + κ))) :
      (y : ℝ) ≤ m * (2 * v + c * (8 * (x + D) * a + a' + κ)) := by
    have := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal m0, ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal (by positivity)] at this
    simpa using this
  have := solve a.2 m0 q0 h0 D0 ca0 cb0 ρ (fun x hx => down q0 x hx (h₁ x hx)) fun x hx => down h0 x hx (h₂ x hx)
  simp only [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul ca0, ← ENNReal.ofReal_mul cb0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul γ0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal this

/-- The places where e may stand, in a state in which the other secrets are apart. -/
def clear (e : M.E) (s : M.State) (c : M.Call G) : ℕ := if tangledBut e s then 0 else places e s c
abbrev nameAt (e : M.E) (j : Fin M.ν) : M.State → M.Call G → Prop := State.Names e j
theorem among_places (e : M.E) (s : M.State) (c : M.Call G) : among (nameAt e) s c = places e s c := by
  cases c with
  | hash p x => exact congrArg Finset.card (Finset.filter_congr fun j _ => by simp [State.Names, Fin.val_inj])
  | _ => simp [among, State.Names, places]
theorem names_string (e : M.E) (j) (s : M.State) (c : M.Call G) (h : nameAt e j s c) : strings c := by
  cases c with
  | hash p x => obtain ⟨i, -, w, -⟩ := h; exact decide_eq_true ⟨i, w⟩
  | _ => exact h.elim
theorem clear_le (e : M.E) (s : M.State) (c : M.Call G) : clear e s c ≤ M.ν := by
  unfold clear; split_ifs; exacts [zero_le, places_le e s c]
theorem clear_zero (e : M.E) (s : M.State) (c : M.Call G) (h : ¬ strings c) : clear e s c = 0 := by
  unfold clear; split_ifs; exacts [rfl, places_zero e s c h]
theorem tangledBut_keeps {e : M.E} {s r : M.State} (p : r.pub = s.pub) (k : r.key = s.key) : tangledBut e r ↔ tangledBut e s := by
  simp only [tangledBut, p, k]
theorem leaves_and {Q β : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun b => P b ∧ P' b) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)

variable [Fintype K] [Nonempty K]
theorem share_clear (e : M.E) (s : M.State) (c : M.Call G) :
    ∑' u, unif K u * Textbook.ind (fun u => holdsK e u s c) u ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * clear e s c := by
  unfold clear; split_ifs with t
  · simp [Textbook.ind, holdsK, t]
  · refine le_trans (wsum_le fun u _ => ?_) (holds_share e s c)
    simp [Textbook.ind, holdsK, t]
variable {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X}
  {e : M.E} {w : ℝ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (h0 : 0 ≤ w) (h1 : w ≤ 1)
  (hpt0 : ∀ s k, pt₀ (withKey s e k) = pt₀ s)
  (ag : ∀ u s c, Inv e u s → ¬ holdsK e u s c → plain pt RG c s = plain pt₀ RG c s)
section
variable {ε : Type} (Eg : (y : G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) → ε → PMF (Two RG (fun _ => M.Y) y × ε))
  (vl : ε → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (Regs.V A.S) → Regs.V A.S) (z : M.Coins) (x₀ : ε)
/-- The tally of the run with the key u in e's place. -/
def seenAt (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (e : M.E) (b : Bool) (w : ℝ) (s : M.State) : ℝ≥0∞ :=
  if s.Tangled then 0 else tal Eg vl (plain pt RG) b (among (nameAt e)) hiddenCall (stopV e) w (A.tree s.pub) A.start s x₀
include hA h0 h1
omit [Fintype K] [Nonempty K] in
theorem seenAt_le (b s) : seenAt Eg vl x₀ pt e b w s ≤ M.ν * many b q n := by
  unfold seenAt; split_ifs; · exact zero_le
  refine (tal_le Eg vl _ b (fun s c => (among_places e s c).trans_le (places_le e s c))
    (fun s c u => (among_places e s c).trans (places_zero e s c u)) h0 h1 (hA.2 _) _ _ _).trans_eq ?_
  rw [Textbook.M, hA.1, ENNReal.ofReal_one, mul_one]
include hpt0 ag
theorem tal_blind (b : Bool) {x : ℝ} (hx : 0 < x) :
    tal Eg vl (plain pt₀ RG) b (clear e) (holdsOther e) (stop0 e) w (A.tree (start z).pub) A.start (start z) x₀ ≤
      2 * ∑' u, unif K u * seenAt Eg vl x₀ pt e b w (withKey (start z) e u) + .ofReal (M.ν * many b q n) * (.ofReal (8 * (x + d)) *
        ∑' u, unif K u * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub) A.start (start z) x₀ +
        ∑' u, unif K u * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub) A.start (start z) x₀ +
        .ofReal ((Fintype.card M.E - 1) / Fintype.card K)) := by
  have M1 : Textbook.M A.start = 1 := by rw [Textbook.M, hA.1, ENNReal.ofReal_one]
  rw [← Nat.cast_mul, ENNReal.ofReal_natCast, Nat.cast_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (clash_share e z)) _))
  rw [← psum_const (unif K) (tal _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [← wsum_mul, ← wsum_add]
  refine wsum_le fun u _ => ?_
  by_cases tg : tangledBut e (start z)
  · refine le_trans ?_ zero_le
    simpa using tal_sum Eg vl (plain pt₀ RG) (ι := Unit) (cnt := fun _ => clear e) (C := fun _ => stop0 e) (I := tangledBut e) (B := 0) b
      (fun s c t => leaves_mono (host_keeps _ _ _ c s) fun r v => (tangledBut_keeps v.1 v.2.1).2 t)
      (fun s c t => by simp [clear, t]) (fun _ => clear_zero e) h0 h1 (hA.2 _) A.start (start z) x₀ tg
  by_cases cl : ∃ e' ≠ e, (start z).key e' = u
  · refine (tal_le Eg vl _ b (clear_le e) (clear_zero e) h0 h1 (hA.2 _) _ _ _).trans (le_add_left (mul_le_mul_right ?_ _))
    rw [M1, Textbook.ind, if_pos cl]; exact le_add_self
  have hs := inv_start e u z cl
  have tg' : ¬ tangledBut e (withKey (start z) e u) := mt (tangledBut_withKey _ e u).1 tg
  have near := tal_near Eg vl (plain pt RG) (h₀ := plain pt₀ RG) (W := holdsK e u) (T := hiddenCall) (T₂ := holdsOther e) (C := stopV e)
    (C₀ := stop0 e) (I := fun s => Inv e u s ∧ ¬ tangledBut e s) (cnt := among (nameAt e)) (cnt₀ := clear e) b
    (fun s c i g => leaves_and (inv_keeps i.1 c fun v => g (.inr v))
      (leaves_mono (host_keeps _ _ _ c s) fun r v => mt (tangledBut_keeps v.1 v.2.1).1 i.2))
    (fun s c i g => (ag u s c i.1 g).symm) (fun s c i => hidden_iff i.1 c) (fun s c i => stopV_iff i.1 c)
    (fun s c i => by rw [clear, if_neg i.2, among_places]) (clear_le e) (clear_zero e) h0 h1 _ A.start A.start _ x₀ x hx
    (hA.2 (start z).pub) ⟨hs, tg'⟩
  have hh := fun x s => host_withKey (RG := RG) e u (hpt0 · u) x s
  have hC : ∀ (s : M.State) (c : M.Call G), stop0 e (withKey s e u) c ↔ stop0 e s c := fun s c => by
    simp only [stop0, holdsOther_withKey]; rfl
  rw [tal_map Eg vl _ b (withKey · e u) hh (fun s c => by unfold clear; rw [propext (tangledBut_withKey s e u)]; cases c <;> rfl)
      (holdsOther_withKey e u) hC, Weak.wt2_map Eg vl _ (withKey · e u) hh (holdsK_withKey e u u) (holdsOther_withKey e u) hC,
    Weak.cnt2_map Eg vl _ (withKey · e u) hh (holdsK_withKey e u u) (holdsOther_withKey e u) hC, sub_self, mass_zero, mul_zero,
    ENNReal.ofReal_zero, zero_add, ← mul_assoc 2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    show 2 * (4 * (x + d)) = 8 * (x + (d : ℝ)) by ring, ENNReal.ofReal_ofNat] at near
  rw [seenAt, if_neg (mt (tangled_iff hs).1 tg')]
  exact near.trans (add_le_add le_rfl (mul_le_mul_right le_self_add _))
/-- On fixed tables the weights of the comparison run are bounded by the tallies of the runs with uniform keys. -/
theorem weights_blind {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (ρ : 1 / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1) :
    let m : ℝ := 1 / Fintype.card K; let γ := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n))
    .ofReal ca * ∑' u, unif K u * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub) A.start (start z) x₀ +
      .ofReal cb * ∑' u, unif K u * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub) A.start (start z) x₀ ≤
    .ofReal (2 * m * ca + 16 * m * d * γ) * ∑' u, unif K u * seenAt Eg vl x₀ pt e true w (withKey (start z) e u) +
      .ofReal (2 * m * cb + 2 * m * γ) * ∑' u, unif K u * seenAt Eg vl x₀ pt e false w (withKey (start z) e u) +
      .ofReal γ * .ofReal ((Fintype.card M.E - 1) / Fintype.card K) := by
  have t₁ := wt2_tal Eg vl (plain pt₀ RG) (L := holdsOther e) (C := stop0 e) (w := w) (share_clear e) (A.tree (start z).pub) A.start (start z) x₀
  have t₂ := cnt2_tal Eg vl (plain pt₀ RG) (L := holdsOther e) (C := stop0 e) (w := w) (share_clear e) (A.tree (start z).pub) A.start (start z) x₀
  have fin (b) : (Fintype.card K : ℝ≥0∞)⁻¹ * tal Eg vl (plain pt₀ RG) b (clear e) (holdsOther e) (stop0 e) w (A.tree (start z).pub)
      A.start (start z) x₀ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by unfold Textbook.M; finiteness)
    (tal_le Eg vl _ b (clear_le e) (clear_zero e) h0 h1 (hA.2 _) _ _ _))
  have fv (b) : ∑' u, unif K u * seenAt Eg vl x₀ pt e b w (withKey (start z) e u) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    ((wsum_le fun u _ => seenAt_le hA h0 h1 Eg vl x₀ b _).trans_eq (psum_const _ _))
  refine solve' (ne_top_of_le_ne_top (fin _) t₁) (ne_top_of_le_ne_top (fin _) t₂) (fv _) (fv _) ENNReal.ofReal_ne_top (by positivity)
    (by positivity) (by positivity) (by positivity) ca0 cb0 ρ (fun x hx => t₁.trans ?_) fun x hx => t₂.trans ?_
  · rw [inv_card]; exact mul_le_mul_right (tal_blind hA h0 h1 hpt0 ag Eg vl z x₀ true hx) _
  · rw [inv_card]; exact mul_le_mul_right (tal_blind hA h0 h1 hpt0 ag Eg vl z x₀ false hx) _
end
end Adaptive.Tables
