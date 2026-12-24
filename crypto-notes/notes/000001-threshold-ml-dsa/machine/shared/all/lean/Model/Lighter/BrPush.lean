import Model.Lighter.BrCore
/-! Densities on the grid pushed to the outputs. -/
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
attribute [local irreducible] Row.Ex Row.EA
variable {R : Row} {f : Nat} {F p0 : Rat} {s : Nat → Int} {c : Nat → NP Int × NP Int}
abbrev Dens := Vs → Pat → XI → ℝ

noncomputable def push (R : Row) (p0 : Rat) (f N : Nat) (Φ : Dens) (z : Nat → Row.Out) : ℝ :=
  iq ^ 32 * (piP R p0 (vOf z) (bOf z) * R.EA N fun k => TT R f N z k * Φ (vOf z) (bOf z) k)
theorem iP_pos : 0 < iq ^ 32 := Noise.pow_pos' iq_pos 32
theorem Epat_eq (G : Vs → Pat → ℝ) : Epat (R.pv p0) G = AV 32 fun v b => piP R p0 v b * G v b := rfl

theorem push_sum (H : Deg R F f) (hp : PR R p0) (N : Nat) {Φ : Dens} (h0 : ∀ v b k, 0 ≤ Φ v b k) :
    HasSum (Valid R.d 32) (push R p0 f N Φ) (Epat (R.pv p0) fun v b => R.EA N (Φ v b)) := by
  have L := (mean_REA (R := R) N).toLinExp
  have a := swap_REA (R := R) N _ (Valid R.d 32)
    (fun k z => iq ^ 32 * ((piP R p0 (vOf z) (bOf z) * Φ (vOf z) (bOf z) k) * TT R f N z k))
    (fun k => AV 32 (fun v b => piP R p0 v b * Φ v b k))
    (fun k => zsum (B := R.d) (D := TK R f N k) (fun _ _ _ => DG_hasSum (H.tz_pos _) _) 32
      (fun v b => piP R p0 v b * Φ v b k) (fun v b hv => mul_nonneg' (Std.le_of_lt (piP_pos hp hv b)) (h0 v b k)))
  rw [AV_comm (comm_REA N)] at a
  simp only [L.smul] at a
  rw [Epat_eq]
  refine a.congr (fun _ => Iff.rfl) (fun z _ => ?_)
  unfold push
  rw [← L.smul (piP _ _ _ _)]
  congr 2; funext k; grind

theorem pos_TT (H : Deg R F f) (N : Nat) (z : Nat → Row.Out) : Pos (fun G : XI → ℝ => R.EA N fun k => TT R f N z k * G k) :=
  (Pos.of_mean (mean_REA N)).weight (fun k => Std.le_of_lt (H.TT_pos N z k))
variable {z : Nat → Row.Out}
theorem push_mono (H : Deg R F f) (hp : PR R p0) (hz : Valid R.d 32 z) (N : Nat) {Φ Ψ : Dens}
    (h : ∀ k, Φ (vOf z) (bOf z) k ≤ Ψ (vOf z) (bOf z) k) : push R p0 f N Φ z ≤ push R p0 f N Ψ z :=
  mul_le_left (Std.le_of_lt iP_pos) (mul_le_left (Std.le_of_lt (piP_pos hp (range_vOf hz) _)) ((pos_TT H N z).mono _ _ h))
theorem push_nonneg (H : Deg R F f) (hp : PR R p0) (hz : Valid R.d 32 z) (N : Nat) {Φ : Dens}
    (h : ∀ k, 0 ≤ Φ (vOf z) (bOf z) k) : 0 ≤ push R p0 f N Φ z :=
  mul_nonneg' (Std.le_of_lt iP_pos) (mul_nonneg' (Std.le_of_lt (piP_pos hp (range_vOf hz) _)) ((pos_TT H N z).nonneg h))
theorem push_pos (H : Deg R F f) (hp : PR R p0) (hz : Valid R.d 32 z) (N : Nat) {Φ : Dens}
    (h : ∀ k, 0 < Φ (vOf z) (bOf z) k) : 0 < push R p0 f N Φ z :=
  mul_pos' iP_pos (mul_pos' (piP_pos hp (range_vOf hz) _) (REA_pos _ (fun k => mul_pos' (H.TT_pos N z k) (h k))))
theorem push_holder (H : Deg R F f) (hp : PR R p0) (hz : Valid R.d 32 z) (N b : Nat) {Φ Ψ : Dens}
    (h0 : ∀ v b k, 0 ≤ Φ v b k) (hq : ∀ v b k, 0 < Ψ v b k) :
    push R p0 f N Φ z ^ (b + 1) ≤ push R p0 f N (fun v β k => Φ v β k ^ (b + 1) / Ψ v β k ^ b) z * push R p0 f N Ψ z ^ b := by
  have a := (pos_TT H N z).holder b (h0 (vOf z) (bOf z)) (hq (vOf z) (bOf z))
  have w0 := mul_nonneg' (Std.le_of_lt iP_pos) (Std.le_of_lt (piP_pos hp (range_vOf hz) (bOf z)))
  unfold push
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc (iq ^ 32), ← Semiring.mul_assoc (iq ^ 32)]
  generalize iq ^ 32 * piP R p0 (vOf z) (bOf z) = w at *
  have := mul_le_left (pow_nonneg' w0 (b + 1)) a
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, Semiring.pow_succ w b] at *
  generalize w ^ b = W at *
  grind

theorem pi_Lre (hp : PR R p0) (N : Nat) {v : Vs} (hv : ∀ a, a < 32 → In2 (v a)) (b : Pat) (k : XI) :
    piP R p0 v b * R.Lre N (R.nu s c) (R.pv p0) (R.acc s c) v b (R.pt N k) = R.Ex fun x => aP R s c x v b * KK R N b (cc R s c x) k := by
  unfold Row.Lre
  rw [← mean_REx.smul]
  refine congrArg R.Ex (funext fun x => ?_)
  unfold piP aP KK
  rw [← prodTo_mul, ← prodTo_mul]
  refine prodTo_congr (fun a ha => ?_)
  have n1 : wt (R.pv p0) (v a) (b a) ≠ 0 := by have := wt_pos hp (hv a ha) (b a); grind
  generalize b a = o at *
  cases o with
  | none =>
    show _ * (aw (R.acc s c) a (v a) x none / _) = _ * 1
    grind
  | some j =>
    show _ * (aw (R.acc s c) a (v a) x (some j) / _ * R.Kb N a (R.pt N k) (cc R s c x j)) = _ * R.Kb N a (R.pt N k) (cc R s c x j)
    grind
theorem L0_eq (N : Nat) (b : Pat) (k : XI) : R.L0 N b (R.pt N k) = R.Ex fun x => KK R N b (fun _ => R.xh x) k := by
  unfold Row.L0 KK
  congr 1; funext x
  exact prodTo_congr (fun a _ => by cases b a <;> rfl)
theorem L0_pos (h : R.Ok) (N : Nat) (b : Pat) (k : XI) : 0 < R.L0 N b (R.pt N k) := by
  rw [L0_eq]; unfold Row.Ex
  exact Part.Ex_pos _ (fun _ => Part.Ex_pos _ (fun _ => KK_pos h _ _ _ _))
theorem swap_block (N : Nat) (G : XI → XI → ℝ) : R.EA N (fun k => R.Ex fun x => G x k) = R.Ex fun x => R.EA N (G x) :=
  (comm_REx _ _ (mean_REA N).toLinExp G).symm

theorem mix_le (H : Deg R F f) {N : Nat} (hN : Fine R N) (z : Nat → Row.Out) (w : XI → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ce : XI → Bool → XR) (hc : ∀ x, OnGr R N (ce x)) :
    iq ^ 32 * R.EA N (fun k => TT R f N z k * R.Ex fun x => w x * KK R N (bOf z) (ce x) k)
      ≤ F2 R * R.Ex fun x => iq ^ 32 * (w x * prodTo 32 fun a => Dz R.d (DC R f (ce x)) a (z a).2) := by
  have L := (mean_REA (R := R) N).toLinExp
  rw [show (fun k => TT R f N z k * R.Ex fun x => w x * KK R N (bOf z) (ce x) k)
    = fun k => R.Ex (fun x => w x * (KK R N (bOf z) (ce x) k * TT R f N z k)) from funext (fun k => by
      rw [← mean_REx.smul]; congr 1; funext x; grind), swap_block, ← mean_REx.smul, ← mean_REx.smul]
  refine mean_REx.mono _ _ (fun x => ?_)
  have a := mul_le_left (mul_nonneg' (Std.le_of_lt iP_pos) (hw x)) (block_kernel H hN (hc x) z)
  rw [L.smul]
  generalize iq ^ 32 = I at *
  grind
theorem real_le (H : Deg R F f) (hp : PR R p0) {N : Nat} (hN : Fine R N) (hz : Valid R.d 32 z) :
    push R p0 f N (fun v b k => R.Lre N (R.nu s c) (R.pv p0) (R.acc s c) v b (R.pt N k)) z ≤ F2 R * D0 R s c f z := by
  refine Std.le_trans ?_ (mix_le H hN z (fun x => aP R s c x (vOf z) (bOf z)) (fun x => aP_nonneg _ _ _)
    (cc R s c) (fun x j i => ⟨⟨_, Part.ctr_grid H.ok.p1 N _ _ i⟩, ⟨_, Part.ctr_grid H.ok.p2 N _ _ i⟩⟩))
  unfold push
  rw [← (mean_REA N).toLinExp.smul]
  refine Std.le_of_eq ?_
  congr 2; funext k
  rw [← pi_Lre hp N (range_vOf hz)]; grind
theorem sim_le (H : Deg R F f) (hp : PR R p0) {N : Nat} (hN : Fine R N) (hz : Valid R.d 32 z) :
    push R p0 f N (fun _ b k => R.L0 N b (R.pt N k)) z ≤ F2 R * S0 R p0 f z := by
  refine Std.le_trans ?_ (mix_le H hN z (fun _ => piP R p0 (vOf z) (bOf z)) (fun _ => Std.le_of_lt (piP_pos hp (range_vOf hz) _))
    (fun x _ => R.xh x) (fun x j i => ⟨⟨_, Part.xh_grid H.ok.p1 N _ i⟩, ⟨_, Part.xh_grid H.ok.p2 N _ i⟩⟩))
  unfold push
  rw [← (mean_REA N).toLinExp.smul]
  refine Std.le_of_eq ?_
  congr 2; funext k
  rw [mean_REx.smul, ← L0_eq]; grind

theorem real_mass (h : R.Ok) (hp : PR R p0) (N : Nat) {ε : ℝ} (hm : ∀ b x, XB R x → 1 - ε ≤ R.EA N (KK R N b (cc R s c x))) :
    1 - ε ≤ Epat (R.pv p0) fun v b => R.EA N fun k => R.Lre N (R.nu s c) (R.pv p0) (R.acc s c) v b (R.pt N k) := by
  have L := (mean_REA (R := R) N).toLinExp
  have a : AV 32 (fun v b => R.Ex (fun x => (1 - ε) * aP R s c x v b)) = 1 - ε := by
    rw [← AV_comm comm_REx 32 (fun x v b => (1 - ε) * aP R s c x v b)]
    simp only [AV_smul, AV_aP]
    rw [mean_REx.const, Semiring.mul_one]
  rw [← a, Epat_eq]
  refine AV_mono (fun v b hv => ?_)
  rw [← L.smul, funext (pi_Lre hp N hv b), swap_block]
  refine REx_mono h (fun x hx => ?_)
  rw [L.smul, CommSemiring.mul_comm]
  exact mul_le_left (aP_nonneg _ _ _) (hm b x hx)

theorem ev_mass (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    Ev fun N => ∀ b x, XB R x → 1 - ε ≤ R.EA N (KK R N b (cc R s c x)) := by
  refine ((part_mass h.p1 (fun j => (R.nu s c j).1) (R.p1.n * R.p1.zb) (ε := ε / 2) (by grind) (by grind)).and
    (part_mass h.p2 (fun j => (R.nu s c j).2) (R.p2.n * R.p2.zb) (ε := ε / 2) (by grind) (by grind))).mono (fun N hN b x hx => ?_)
  have m := Noise.mul_le_mul4 (show 0 ≤ 1 - ε / 2 by grind) (hN.1 (fun a => (b a).isSome) (fun a => (b a).getD false) _ hx.1)
    (show 0 ≤ 1 - ε / 2 by grind) (hN.2 (fun a => (b a).isSome) (fun a => (b a).getD false) _ hx.2)
  rw [← REA_mul] at m
  have q := sq_nn (ε / 2)
  refine Std.le_trans (by grind) (Std.le_trans m (Std.le_of_eq ?_))
  congr 1; funext k
  unfold KK
  rw [← prodTo_mul]
  refine prodTo_congr (fun a _ => ?_)
  cases b a with
  | none => exact Semiring.mul_one _
  | some j => rfl
end Lighter.Br
