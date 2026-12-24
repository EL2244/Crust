import Quantum.Witness.HideHost
import Quantum.Witness.HideVec
import Common.Prog
import Common.Oracle
/-! # Witnesses and controls for HideOn -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset Matrix
variable {Q α : Type} {R : Q → Type} {S : Regs} {M : ℕ}

theorem fixed_layer (g : (x : Q) → R x) {l} {f : S.X → Prog Q R S.V} {k : Tree S Q R α} {v : S.X → S.V}
    (hf : ∀ x, lawWith (fun y (_ : Unit) => .pure (g y, ())) (f x) () = .pure (v x, ())) (ψ) :
    fixed g ((Tree.layer l f k).shadow ψ) = fixed g (k.shadow (shift l v ψ)) := by
  rw [fixed_eq_lawWith, lawWith_layer hf, ← fixed_eq_lawWith]
/-- The last step tests the vector against u and gives res of the outcome. -/
def last (u : S.Basis → ℂ) (res : Fin 2 → Bool) : Tree S Q R Bool := .act 1 (test u) fun i => .ret (res i)
theorem fixed_last (g : (x : Q) → R x) {u ψ : S.Basis → ℂ} (hu : mass u = 1) (hψ : mass ψ = 1) (res : Fin 2 → Bool) :
    (fixed g ((last u res).shadow ψ) true).toReal =
      (if res 0 then ‖star u ⬝ᵥ ψ‖ ^ 2 else 0) + if res 1 then 1 - ‖star u ⬝ᵥ ψ‖ ^ 2 else 0 := by
  have n : ψ ≠ 0 := mass_pos.1 (by rw [hψ]; exact one_pos)
  have e (i) : (born (test u) ψ i).toReal = mass (test u i *ᵥ ψ) := by
    rw [born_apply (test_keeps hu) n, hψ, div_one, ENNReal.toReal_ofReal (mass_nonneg _)]
  change ((born (test u) ψ).map res true).toReal = _
  rw [map_true, tsum_fintype, Fin.sum_univ_two, e, e, mass_test_zero hu, mass_test_one hu, hψ]
theorem caps_last {o ok q d h} {u : S.Basis → ℂ} (hu : mass u = 1) (res) : (last u res : Tree S Q R Bool).Caps o ok q d h :=
  ⟨test_keeps hu, fun _ => trivial⟩
/-- One layer with the routines f, and the test. -/
def probe (f : Fin M → Prog Q R (ZMod 2)) (res : Fin 2 → Bool) : Attacker Unit Q R Bool :=
  ⟨regs M, vec (flat M), fun _ => .layer {0} f (last (vec (flat M)) res)⟩
variable [NeZero M]
theorem probe_meets {f : Fin M → Prog Q R (ZMod 2)} {res o ok} (h : ∀ x, ok (f x)) : (probe f res).Meets o ok 1 1 0 :=
  ⟨mass_flat, fun _ => ⟨h, le_rfl, le_rfl, caps_last mass_flat res⟩⟩
omit [NeZero M] in
theorem mass_flip (T : Fin M → Bool) (w : Fin M → ℝ) : mass (vec fun x => if T x then -w x else w x) = mass (vec w) := by
  rw [mass_vec, mass_vec]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
/-- The chance where the routines mark the input s if b holds, and no input else. -/
theorem probe_value (g : (x : Q) → R x) {f : Fin M → Prog Q R (ZMod 2)} (b : Bool) (s : Fin M) (res : Fin 2 → Bool)
    (hf : ∀ x, lawWith (fun y (_ : Unit) => .pure (g y, ())) (f x) () = .pure (if b && decide (x = s) then 1 else 0, ())) :
    (fixed g ((probe f res).shadow ()) true).toReal = let c : ℝ := if b then 1 - 2 / M else 1
      (if res 0 then c ^ 2 else 0) + if res 1 then 1 - c ^ 2 else 0 := by
  change (fixed g ((Tree.layer (S := regs M) {0} f _).shadow (vec (flat M))) true).toReal = _
  rw [fixed_layer g hf, shift_vec, fixed_last g mass_flat ((mass_flip _ _).trans mass_flat), dot_vec, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have e : ∑ x, flat M x * (if b && decide (x = s) then -flat M x else flat M x) = if b then 1 - 2 / (M : ℝ) else 1 := by
    cases b
    · simpa [sq] using sum_flat_sq (M := M)
    · have := dot_mix s 1 (-(2 * 1 + 0))
      rw [← flip_mix, ← flat_eq] at this
      simp only [Bool.true_and, if_true, this]; ring
  rw [e]
/-- World true marks the secret point. -/
def spot (M : ℕ) (b : Bool) (s p : Fin M) : Bool := b && decide (p = s)
theorem spot_hidden (Q : Type) : Hide.Hidden (host Q (spot M)) (1 / M) :=
  hidden_one _ (fun _ _ => rfl) fun p s s' h h' => by simp only [spot, Bool.true_and, decide_eq_true_eq] at h h'; rw [← h, ← h']
/-- The chance of a program whose calls are all asks. -/
theorem chance_player {N : ℕ} [NeZero N] (mark : Bool → Fin N → Q → Bool) (b : Bool) (p : Prog Q (fun _ => Bool) Bool) {a : ℝ}
    (h : ∀ s, (fixed (mark b s) p true).toReal = a) :
    Hide.chance (host Q mark) b (Hide.playerLaw (fun _ => true) p) (fun r _ => pure r) = a := by
  have n : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine (chance_host mark b (fun r _ => r) _).trans ?_
  have i (q : PMF Bool) : q.map (fun x => x) = q := PMF.map_id q
  simp only [fixed_player, Bool.true_and, i, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
/-- The routine that calls the point x. -/
def single (x : Q) : Prog Q (fun _ => Bool) (ZMod 2) := .ask x fun r => .ret (if r then 1 else 0)
theorem law_single (g : Q → Bool) (x : Q) :
    lawWith (fun y (_ : Unit) => .pure (g y, ())) (single x) () = .pure (if g x then 1 else 0, ()) := by
  simp only [single, lawWith, PMF.pure_bind]
theorem stems_single (stem : Q → Q) (x : Q) : Stems (fun _ => true) stem (single x) [] 1 := by simp [single, Stems]
theorem case_probe (res : Fin 2 → Bool) {a b : ℝ} (ha : (if res 0 then 9 / 16 else 0) + (if res 1 then 7 / 16 else 0) = a)
    (hb : (if res 0 then 1 else 0) = b) : Case 1 1 1 0 (1 / 8) a b True := by
  refine ⟨Fin 8, fun _ => Bool, probe (M := 8) single res, fun _ => true, id, Unit, _, host _ (spot 8),
    probe_meets (stems_single id), host_ok _, by simpa using spot_hidden (M := 8) (Fin 8), fun _ _ _ => rfl,
    chance_player _ _ _ fun s => ?_, chance_player _ _ _ fun s => ?_⟩
  · rw [probe_value (spot 8 true s) true s res fun x => law_single _ x, ← ha]; norm_num
  · rw [probe_value (spot 8 false s) false s res fun x => law_single _ x, ← hb]; norm_num
theorem not_near {a b x e : ℝ} (hx : 0 ≤ x) (h : (√(b + e) + x) ^ 2 < a) : ¬ Near a b x e := fun n =>
  absurd (Real.lt_sqrt (by positivity) |>.2 h) (not_lt.2 n)
theorem gains : Gains := by
  have e : √(1 / 8 : ℝ) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  refine ⟨case_probe (· = 1) (by norm_num) (by norm_num), ?_, ?_, not_near le_rfl ?_, not_near (by positivity) ?_⟩
  · simp only [Near, add_zero, Real.sqrt_zero, zero_add, one_mul]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, e]; norm_num⟩
  · simp only [one_mul]; rw [mul_pow, e]; norm_num
  · rw [zero_add, add_zero, e]; norm_num
  · rw [add_zero, Real.sqrt_zero, zero_add, mul_pow, e]; norm_num
theorem gainsBack : GainsBack := ⟨case_probe (· = 0) (by norm_num) (by norm_num), not_near le_rfl (by
  rw [add_zero, Real.sq_sqrt (by norm_num)]; norm_num)⟩
end Quantum.Hiding.Wit
