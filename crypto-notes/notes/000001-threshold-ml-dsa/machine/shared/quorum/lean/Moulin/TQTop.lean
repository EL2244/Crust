import Moulin.TQTwo
import Moulin.TQOr
import Moulin.QTop
/-! From refinement to security with a clock, against superposition queries. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Q E2E E2E.RO Spec Classical
set_option exponentiation.threshold 600
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

theorem map_few {R : S2.Reg' K} {Q A α β : Type} {T : QP2 R Q A α} {n : Nat} (h : T.Budget (fun _ => 0) 1 0 n) (f : α → β) :
    (T.map f).Budget (fun _ => 0) 1 0 n := h.map _
theorem few_advT₀ (code room W U C) {G : Reg XQ Y} (A : QP G (Timed XQ) Threshold.Ans Forgery) {q : Nat} (hq : A.Budget (·.cost Cmd.isXof) 1 q) (E : Env) :
    (advTQ code room W U C A E).Budget (fun _ => 0) 1 0 q := fun pad _ =>
  (QP2.Budget.viaI (I := fun _ => True) _ (fun s c _ => QP2.bi_true ((Two.free _).mono (Nat.zero_le _)))
    (Two.threefold_budget (a := 1) (b := 0) (Nat.le_refl 1) hq) _ trivial).map _
theorem few_timed {R : S2.Reg' K} {α : Type} (D : RO.Clock) {A : S2.CAdv2 R α} {q : Nat} (h : ∀ E, (A E).Budget (fun _ => 0) 1 0 q) (E : Env) :
    (S2.less (S2.timed2 D A) E).Budget (fun _ => 0) 1 0 q := by
  unfold S2.less S2.timed2
  exact map_few (QP2.Budget.viaI (I := fun _ => True) (c := fun _ => 0) _ (fun s c _ => QP2.bi_true (Two.free _)) (h E) _ trivial) _
attribute [local irreducible] E2E.QM.forgerQ in
theorem secureTQ_of (hR : Refines code room Rep) : SecureTQ code (reduceTQ code room) := by
  intro G W C A q n k r g γ hW hC hγ hq hn hA h0 h1 h2 h3 h4
  have hN : q + 2 ^ 31 * n + 2 ^ 15 * (2 * n) ≤ q + 2 ^ 32 * (n + 1) := by omega
  obtain ⟨δ, Gd⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b := advTQ_within (W := W) (C := C) hR (setup W hW) A h0 h1
  have b' := S2.Ck.timed_within C.model b
  have s1 := either_boundQ (U := setup W hW) (D := C.model) hC codec (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ Gd (by simp only [Lim.cap]; omega)
    (by dsimp only; omega) (by omega) (by omega) b (few_timed C.model (few_advT₀ code room W _ C A h0))
  have s3 := S2.calls K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ _ _ _ _ _ false (fun _ => True) _ _
    (either C.model (setup W hW)) onlyH_either b'
  simp only [reduceTQ, e, QRed.adv, stepT_eq]
  refine ⟨?_, fun t t' E M u => ?_, (budget_two s3.1 s3.2).mono (by omega)⟩
  case refine_2 =>
    have s2 := S2.Sp.callsE K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ Fig.a1025 _ _ _ _ _ t t' false _ (S2.Ck.less_within b') E M u
    have f1 := few_sim codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ t t' false
      (A := S2.less (S2.timed2 C.model (advTQ code room W (setup W hW) C A))) (few_timed C.model (few_advT₀ code room W (setup W hW) C A h0))
    have f2 := few_solvers (few_forger (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩)) (Lim.cap ⟨n, k, r, g⟩) Fig.a1025 false f1
      (forged (Signed (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩))))) E M u
    generalize QM.stmQ _ E M u = S at s2 f2 ⊢
    generalize QM.mlweQ _ E M u = D at s2 f2 ⊢
    exact ⟨⟨s2.1.mono (by omega), s2.2.mono (by omega)⟩, f2⟩
  obtain ⟨z₀, s1⟩ := s1
  refine ⟨z₀, fun z zn zs => ?_⟩
  obtain ⟨z₁, s1⟩ := s1 z zn zs
  refine ⟨z₁, fun z' zn' zs' => ?_⟩
  have a0 : 0 < q + 2 ^ 32 * (n + 1) := by omega
  have p1 : (0 : Rat) < (128 * (q + 2 ^ 32 * (n + 1) : Nat) : Rat)⁻¹ := Rat.inv_pos.2 (Rat.mul_pos (by decide) (Rat.natCast_pos.2 a0))
  have p2 : (0 : Rat) < (2 ^ 15 * (n + 1 : Nat) : Rat)⁻¹ := Rat.inv_pos.2 (Rat.mul_pos (by decide) (Rat.natCast_pos.2 (by omega)))
  have s1 := s1 z' zn' zs' _ _ _ p1 p2 p1
  have fD := facD_le (q := q) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) a0 (Nat.le_add_right ..) hN
  have fB := facB_le (q := q) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (n := n) a0 (Nat.le_add_right ..) hN
  have sm := smallQ_le (SK.γ_nonneg Gd) q n (k * r) g
  have sq : ∀ x : Rat, 0 ≤ x ^ 2 := fun x => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact sq_nn x
  have t0 : (0 : Rat) ≤ (1 + (1 / 64 : Rat)⁻¹) * (((q + 2 ^ 31 * n + 2 ^ 10 : Nat) : Rat) / 2 ^ 142) ^ 2 :=
    Rat.mul_nonneg (by decide +kernel) (sq _)
  have t3 := mean_le envLaw t0 fun E hE => mean_le Orc.goodPads t0 fun pad hp =>
    Rat.le_trans (tilt_le _ (gameET_budget (W := W) (C := C) A (cost_le hR) h0 h1 E pad) (show (0 : Rat) < 1 / 64 by decide +kernel))
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (gameET_le A hW hA E pad)
        (game_leTQ (hW := hW) (L := ⟨n, k, r, g⟩) hR hE hp A h1 h2 h3 h4)) (by decide +kernel)))
  have t4 := Two.two_leT (code := code) (room := room) (W := W) (C := C) (setup W hW) ⟨n, k, r, g⟩ A hA b'
  have nn : ∀ (x : Nat) (i j : Nat), (0 : Rat) ≤ 4 * (x : Rat) ^ i / 2 ^ j := fun x i j => Rat.div_def .. ▸ Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (inv_nonneg' (Rat.pow_nonneg (by decide)))
  have adv : 0 ≤ S2.spare (reg2 G) z fun t => S2.Sp.spare₂ z' fun t' => QM.hardQ (QM.forgerQ (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩))
      (Lim.cap ⟨n, k, r, g⟩) Fig.a1025 false (S2.Sp.simE codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ t t' false
        (S2.less (S2.timed2 C.model (advTQ code room W (setup W hW) C A)))) (forged (Signed (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩))))) :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => Rat.le_trans (QM.succKLq_nonneg _) (QM.hardq _ _)
  beta_goal
  rw [Rat.mul_assoc (21 / 20) (g : Rat)]
  refine finalQ (strict_leT (cost_le hR) A h0 h1) (env_leT A hA) t3 t4 (qsucc_nonneg ..)
    (Rat.le_trans s1 (le_of_eq' ?_)) fD.1 fD.2 fB.1 fB.2 ?_ (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (nn ..) (by decide +kernel))
      (Rat.mul_nonneg (by decide +kernel) (nn ..))) t0) sm
  · rw [total_eq, S2.kemQ, if_pos rfl, spare_eq]
    rfl
  · rw [spare_eq] at adv
    exact key_nonneg adv (QM.coll_nonneg ..) (S2.collP_nn ..) (S2.errS_nn (SK.γ_nonneg Gd) p1 p2 p1 ..)
end Threshold.Moulin
