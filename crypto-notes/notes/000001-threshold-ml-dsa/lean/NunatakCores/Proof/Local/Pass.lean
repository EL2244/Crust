import NunatakCores.Proof.Local.Order
import Common.Tools.Verify
/-! # A pass: lifts are true, real and simulated draws agree, and the triple verifies -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly Local
open scoped ENNReal
variable {p : Profile}

namespace Local
/-- By (T2) the lift of the nonce is `ψ - 8 c s₁`. -/
theorem lift_eq (ok : p.Ok) {s : Pair} (hs : Short s) (o : Out) (v : p.Named) (x : Draw p) (i)
    (h : p.above i + 8 * 196 ≤ (x.resp s (sampleInBall o) i).val ∧ (x.resp s (sampleInBall o) i).val + p.below i + 8 * 196 < q) :
    p.lift v x.items.1.xi x.items.1.coins i = (x.resp s (sampleInBall o) i).val - 8 * scale (sampleInBall o) s.1 i := by
  obtain ⟨a, b, c⟩ := ok.range v x.items.1.xi x.items.1.coins i
  have := abs_le.1 (abs_shift o hs.1 i)
  refine own_lift ?_ b c (by omega) (by omega)
  rw [a]; push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, Draw.resp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
  ring
/-- By (T1) the lift of a block is `ψ' + 16 c s₂`. -/
theorem lift'_eq (ok : p.Ok) {s : Pair} (hs : Short s) (o : Out) (σ : Setting p) {ρ : Round p} (hJ : p.OnGrid ρ.J) (x : Draw p)
    (h : p.Window (x.low s ρ.J (sampleInBall o))) (i) :
    p.lift' (σ.named (p.slot i)) ρ.late ρ.J (x.items.2 (p.slot i)).xi (x.items.2 (p.slot i)).coins i =
      (x.low s ρ.J (sampleInBall o) i).val + 16 * scale (sampleInBall o) s.2 i := by
  obtain ⟨a, b, c⟩ := ok.range' (σ.named (p.slot i)) ρ.late ρ.J (x.items.2 (p.slot i)).xi (x.items.2 (p.slot i)).coins i hJ
  have := abs_le.1 (abs_shift o hs.2 i)
  have := h i
  refine own_lift ?_ b c (by omega) (by omega)
  rw [a]; push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, Draw.low, Draw.point, Draw.xi', Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, scale_modq]
  ring
theorem top_eq (ok : p.Ok) {s : Pair} (hs : Short s) (o : Out) (σ : Setting p) {ρ : Round p} (hJ : p.OnGrid ρ.J) (x : Draw p)
    (h : p.Window (x.low s ρ.J (sampleInBall o))) :
    x.top σ ρ = x.dither + ρ.turn - down 16 (x.low s ρ.J (sampleInBall o)) := funext fun i => by
  simp only [Draw.top, lift'_eq ok hs o σ hJ x h i, down, Pi.sub_apply, Pi.add_apply]
  push_cast
  rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, add_zero]
/-- Hints at the places where the high bits differ lead back to a near `w₁`. -/
theorem hints_back {r : Vec 6 Fq} {w : High} {h : Vec 6 Bool} (hh : ∀ i, h i = true ↔ highBits r i ≠ w i)
    (near : size (centred (r - fun i => 523776 * ((w i).val : Fq))) < 523776) : (fun i => useHint (h i) (r i)) = w :=
  Eq.trans (funext fun i => congrArg (useHint · _) (Bool.eq_iff_iff.2 ((hh i).trans decide_eq_true_iff.symm))) (useHint_of_near near)
theorem fixed_accepts (H : Bytes → Out) (pk : PK) (msg : Bytes) (σ : Sig) :
    fixed (V := fun _ => Out) H (accepts call 55 pk msg σ) = pure ((size (centred σ.z) < 524288 - 196 ∧
      σ.ct = take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode (w1At pk σ (H σ.ct))))) ∧ weight σ.h ≤ 55) := by
  simp only [accepts, verify, recompute, digest, bind_assoc, pure_bind]
  rfl
end Local

theorem ditherShown : DitherShown := fun p σ s ρ x o ok hs hJ => by
  intro ψ' h
  rw [top_eq ok hs o σ hJ x h]; abel

theorem oneLaw : OneLaw := fun p σ A s own ρ o ok hs hJ => by
  intro c
  refine ext_mean fun φ => ?_
  simp only [Setting.real, Profile.fill, Setting.behind, Setting.pass, Birth.again, mean_map, mean_map', mean_bind', mean_pure',
    mean_solved]
  rw [mean_comm (unif (Vec 5 Fq))]
  refine congrArg _ (funext fun e => ?_)
  rw [mean_comm (unif (Vec 5 Fq))]
  refine congrArg _ (funext fun m => ?_)
  refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight ((8 : Fq) • scale c (modq s.1))) _)
  refine congrArg _ (funext fun ξ => ?_)
  refine (congrArg _ (funext fun ω => ?_)).trans (mean_const _ _)
  refine congrArg _ (funext fun u' => ?_)
  refine (mean_congr _ fun cores hc => congrArg φ ?_).trans (mean_const _ _)
  set x : Draw p := ⟨(⟨ξ, ω, fun i => σ.birth.g i - σ.birth.rest i + p.lift σ.birth.named ξ ω i⟩, cores), m, u'⟩ with hx
  have xi' : x.xi' = residue σ A x.items.1 u' (image A (m.1, -m.2)) (p.moved own + modq e) := funext fun i => planted_xi hc i
  have psi : (Equiv.addRight ((8 : Fq) • scale c (modq s.1))) ξ = x.resp s c := rfl
  rw [psi]
  by_cases t2 : ∀ i, p.above i + 8 * 196 ≤ (x.resp s c i).val ∧ (x.resp s c i).val + p.below i + 8 * 196 < q
  swap
  · rw [if_neg fun h => t2 h.2, if_neg fun h => t2 h.2]
  have u : down 8 (x.resp s c) + σ.birth.g - σ.birth.rest = x.items.1.u := funext fun i => by
    have := lift_eq ok hs o σ.birth.named x i (t2 i)
    change _ = σ.birth.g i - σ.birth.rest i + (p.lift σ.birth.named x.items.1.xi x.items.1.coins i : ZMod 8)
    rw [this]; push_cast
    rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, sub_zero]
    simp only [down, Pi.sub_apply, Pi.add_apply]; ring
  have low : (16 : Fq) • (A.app ((8⁻¹ : Fq) • (x.resp s c - up x.items.1.u)) - scale c (image A s) - image A (m.1, e - m.2) + σ.R -
      p.moved own + p.moved ρ.J) + up u' = x.low s ρ.J c := by
    have : (8⁻¹ : Fq) • (x.resp s c - up x.items.1.u) = (8⁻¹ : Fq) • (x.items.1.xi - up x.items.1.u) + scale c (modq s.1) := by
      rw [Draw.resp, add_sub_right_comm, smul_add, smul_inv8]
    rw [this, Draw.low, Draw.point, xi', residue, image_mask, image_neg_mask, Common.image, scale_add, app_add, app_scale]
    simp only [smul_add, smul_sub]; abel
  rw [u, low]
  by_cases t1 : p.Window (x.low s ρ.J c)
  · have v : x.view s σ ρ c = (u' + ρ.turn - down 16 (x.low s ρ.J c), x.low s ρ.J c, x.resp s c) := by
      rw [Draw.view, top_eq ok hs o σ hJ x t1]
    rw [v]; rfl
  · rw [if_neg fun h => t1 h.1, if_neg fun h => t1 h.1]

theorem commitment : Commitment := fun p σ A x own J U₀ U₁ ok hc hg hU => by
  intro e n
  have pos := cell_pos ok.cell
  have mod (i) : e i = ((x.term A σ.R i).val % p.cell : ℕ) := by
    have := Nat.div_add_mod (x.term A σ.R i).val p.cell
    rw [(cells_some.1 hc i).2] at this
    simp only [e]; omega
  have dvd (i) : 8 ∣ n i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 ?_
    have := congrFun hg i
    simp only [n, Nonce.arc] at this ⊢
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hU, ← this]; ring
  refine ⟨fun i => ?_, dvd, ?_⟩
  · rw [mod]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ pos⟩
  have d : x.term A σ.R = p.moved own + modq e := funext fun i => by
    simp only [e, modq, Profile.moved, Pi.add_apply]; push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have y : (modq fun i => n i / 8 - G) = (8⁻¹ : Fq) • (x.items.1.xi - up x.items.1.u) +
      ((8⁻¹ : Fq) • (up σ.birth.g - modq U₀) - fun _ => (G : Fq)) := funext fun i => by
    obtain ⟨k, hk⟩ := dvd i
    have k' : (n i : Fq) = 8 * k := by rw [hk]; push_cast; rfl
    have a := (ok.range σ.birth.named x.items.1.xi x.items.1.coins i).1
    simp only [n] at k'
    push_cast at k'
    simp only [modq, hk, Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0), up, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    rw [a] at k'
    linear_combination (-8⁻¹ : Fq) * k' - (k : Fq) * inv8
  rw [y, Draw.point, (term_eq σ A x _).1 d, residue, Setting.delta, image_mask, image_neg_mask, app_add]
  simp only [smul_add, smul_sub, smul_inv16']; abel

theorem signs : Signs := fun p H a s σ ρ x msg U m η ok hs hJ hU hm hη hd => by
  intro g y hp pk w ct c z hint t hw
  have g8 (i) : 0 ≤ g i ∧ g i < 8 := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt (σ.birth.g i))⟩
  have hc : sampleInBall (H ct) = c := rfl
  have hct : ct = take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w)) := by unfold ct; rfl
  have m4 (i) := abs_le.1 (size_le_iff_abs.1 hm i)
  have t2 := t.2
  simp only [Draw.view] at t2
  have zy : z = modq y + scale c (modq s.1) := funext fun i => by
    have := lift_eq ok hs (H ct) σ.birth.named x i (t2 i)
    rw [hc] at this
    simp only [z, y, modq, Pi.add_apply, scale_modq, ← Int.cast_add]
    congr 1; omega
  have short : size (centred z) < 524288 - 196 := (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun i => by
    have := t2 i; have := g8 i; have := m4 i; have := hU i
    simp only [q, G] at *
    omega)
  have near : size (centred (a.2.app z - scale c (scaleUp pk.t1) - fun i => 523776 * ((w i).val : Fq))) < 523776 := by
    refine (size_lt_iff (by norm_num)).2 fun i => ?_
    have l := top_eq ok hs (H ct) σ hJ x t.1
    have win := t.1 i
    simp only [Draw.view] at win
    have e16 : (16 : ℤ) ∣ (w i).val + (x.low s ρ.J c i).val - η i := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 ?_
      push_cast
      rw [hd, ZMod.natCast_zmod_val, show w i = _ from congrFun l i]
      simp only [down, Pi.sub_apply, Pi.add_apply]; ring
    obtain ⟨k, hk⟩ := e16
    have k' : ((w i).val : Fq) + x.low s ρ.J c i - η i = 16 * k := by
      have := congrArg (Int.cast : ℤ → Fq) hk
      push_cast at this
      rwa [ZMod.natCast_zmod_val] at this
    have p' := congrFun hp i
    have t0 := abs_le.1 (size_le_iff_abs.1 (size_scale_challenge_int (H ct) (size_low_le (image a.2 s))) i)
    rw [hc] at t0
    have η' := (size_lt_iff (by norm_num)).1 hη i
    have w16 := ZMod.val_lt (w i)
    refine Nat.lt_succ_of_le (size_le_of_int (e := k - 261888 + scale c (low (image a.2 s)) i) ?_ (by simp only [q] at *; omega))
    have point : a.2.app z - scale c (scaleUp pk.t1) = a.2.app (modq y) - scale c (modq s.2) + scale c (modq (low (image a.2 s))) := by
      rw [show pk.t1 = high (image a.2 s) from rfl, verifier_point, zy, app_add, app_scale, Common.image, scale_add]; abel
    simp only [point, Draw.low, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale_modq, modq] at k' p' ⊢
    push_cast
    linear_combination (16⁻¹ : Fq) * k' - (16⁻¹ : Fq) * p' -
      (a.2.app (modq y) i - ((scale c s.2 i : ℤ) : Fq) - k + 261888 - 523776 * ((w i).val : Fq)) * inv16 -
      (16⁻¹ : Fq) * ((w i).val : Fq) * q_zero
  have back : w1At pk ⟨ct, z, hint⟩ (H ct) = w := by
    rw [w1At_eq, hc, show pk.A = a.2 from rfl]
    exact hints_back (fun i => by simp only [hint, decide_eq_true_iff]) near
  rw [fixed_accepts]
  dsimp only
  rw [back, ← hct]
  exact congrArg pure (eq_true ⟨⟨short, rfl⟩, hw⟩)
end NunatakCores
