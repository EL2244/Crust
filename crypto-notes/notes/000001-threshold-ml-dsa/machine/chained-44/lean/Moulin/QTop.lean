import Moulin.QRedDef
import Moulin.QMix
import Moulin.QRun
import Moulin.QEnv
import Moulin.QClash
import Moulin.QNum
import Moulin.QFew
import Moulin.JTop
/-! From refinement to security against superposition queries. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Q E2E E2E.RO Spec Classical
set_option exponentiation.threshold 600
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

theorem mean_le {α : Type} (d : Dist α) {f f' : α → Rat} {a t : Rat} (ht : 0 ≤ t) (h : ∀ x, d.Supp x → f x ≤ a * f' x + t) :
    d.E f ≤ a * d.E f' + t := by
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_add, E_mul_left]
  exact Rat.add_le_add_left.2 (E_le_const _ ht fun _ _ => Rat.le_refl)

theorem key_eq (d b e c p s k x : Rat) (g n : Nat) : d * (b * (g * (137 / 100 * (e + c) + 1 / 2 ^ 130) + n * (1 / 2 ^ 249) + p + s) + k + x) =
    d * (b * (g * (137 / 100 * e + 1 / 2 ^ 130) + (g * (137 / 100 * c) + n * (1 / 2 ^ 249) + p + s)) + k + x) := by grind
theorem total_eq (c : Caps2) (γ e₁ e₂ e₃ k e : Rat) (cap : Caps) (qH q qR qM qA : Nat) :
    S2.totalS c γ e₁ e₂ e₃ k (QT.keyPart cap (137 / 100) (1 / 2 ^ 130) e qH qM) q qR qM qA =
      S2.facD e₁ e₃ q (qR + 2 ^ 15 * qM) * (S2.facB e₁ e₂ e₃ q (255 * qA) (qR + 2 ^ 15 * qM) * (cap.kg * (137 / 100 * e + 1 / 2 ^ 130) +
        (cap.kg * (137 / 100 * QM.coll cap.blk (qH + 600 * qM) (2 ^ 18 * qM)) + cap.run * (1 / 2 ^ 249) + S2.collP q (qR + 2 ^ 15 * qM) +
          S2.errS γ e₁ e₂ e₃ q qR (qR + 2 ^ 15 * qM) (2 ^ 15 * qM) (256 * qM))) + k +
        S2.errD γ e₁ e₃ q (qR + 2 ^ 15 * qM) (c.nk * c.cm) (255 * qA)) := by
  unfold S2.totalS QT.keyPart
  exact key_eq ..
theorem tabs_inst {X Z : Type} (i j : DecidableEq X) (l : List Z) (v : Z) (z : List X) : @tabs X Z i l v z = @tabs X Z j l v z := by
  rw [Subsingleton.elim i j]
theorem spare_eq (G : Reg XQ Y) (z : List RCall) (z' : List (S2.Sp.IX K)) (F : (RCall → Big) → (S2.Sp.IX K → Big) → Rat) :
    (S2.spare (reg2 G) z fun t => S2.Sp.spare₂ z' (F t)) = (@tabs _ _ (fun a b => propDecidable (a = b)) (MM.univ Big) big0 z).E fun t =>
      (@tabs _ _ (fun a b => propDecidable (a = b)) (MM.univ Big) ofNonempty z').E (F t) := by
  unfold S2.spare S2.Sp.spare₂
  rw [tabs_inst _ (fun a b => propDecidable (a = b)) _ _ z']
  rfl
theorem key_nonneg {e c p s : Rat} {g n : Nat} (he : 0 ≤ e) (hc : 0 ≤ c) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    0 ≤ g * (137 / 100 * e + 1 / 2 ^ 130) + (g * (137 / 100 * c) + n * (1 / 2 ^ 249) + p + s) := by
  have a : ∀ x : Rat, 0 ≤ x → 0 ≤ 137 / 100 * x := fun x h => Rat.mul_nonneg (by decide +kernel) h
  exact Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (a e he) (by decide +kernel)))
    (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (a c hc))
      (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))) hp) hs)

theorem qsucc_nonneg {R : S2.Reg' K} {α : Type} (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
    (A : S2.Adv2 R α) (fin : Env → α → RWorld K → BP K Bool) : 0 ≤ S2.qsucc pr cd U cap c named A fin := by
  unfold S2.qsucc S2.around
  exact E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _

theorem secureQ_of (hR : Refines code room Rep) : SecureQ code (reduceQ code room) := by
  intro G W A q n k r g γ hW hγ hq hn hA h0 h1 h2 h3 h4
  have hN : q + 2 ^ 31 * n + 2 ^ 15 * (2 * n) ≤ q + 2 ^ 32 * (n + 1) := by omega
  obtain ⟨δ, Gd⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b := advQ_within (room := room) (W := W) (setup W hW) _ hR.cost A q n h0 h1
  have s1 := ((S2.Sp.finalT K).2.1 .line (reg2 G) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ δ γ Gd _ _ _ _ _
    (by simp only [Lim.cap]; omega) (by dsimp only; omega) (by omega) (by omega)).1 false _ _ (.inl rfl) trivial b
  have s3 := (S2.calls K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ Fig.a1025 _ _ _ _ _).2 false (Borne (setup W hW)) _ _
    (rforged (RSigned (setup W hW))) (SK.onlyH_forged _) b
  simp only [reduceQ, e, QRed.adv]
  refine ⟨?_, fun t t' E M u => ?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  case refine_2 =>
    have s2 := (S2.Sp.callsE K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ Fig.a1025 _ _ _ _ _ t t').1 false _ b E M u
    exact ⟨⟨s2.1.mono (by omega), s2.2.mono (by omega)⟩, few_solvers (few_forger _ _ _ _
      (few_sim _ _ _ _ t t' false (few_adv code room W (setup W hW) A h0)) _) E M u⟩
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
    Rat.le_trans (tilt_le _ (gameE_budget (W := W) _ hR.cost_le A q n h0 h1 E pad) (show (0 : Rat) < 1 / 64 by decide +kernel))
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (gameE_le hW A hA E pad)
        (game_leQ (hW := hW) (L := ⟨n, k, r, g⟩) hR hE hp A h1 h2 h3 h4)) (by decide +kernel)))
  have t4 := Rat.le_trans (two_le (code := code) (room := room) (W := W) (setup W hW) ⟨n, k, r, g⟩ A hA) (two_split _ _ A b)
  have nn : ∀ (x : Nat) (i j : Nat), (0 : Rat) ≤ 4 * (x : Rat) ^ i / 2 ^ j := fun x i j => Rat.div_def .. ▸ Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (inv_nonneg' (Rat.pow_nonneg (by decide)))
  have adv : 0 ≤ S2.spare (reg2 G) z fun t => S2.Sp.spare₂ z' fun t' => QM.hardQ (QM.forgerQ (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩))
      (Lim.cap ⟨n, k, r, g⟩) Fig.a1025 false (S2.Sp.simE codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ t t' false
        (advQ code room W (setup W hW) A)) (forged (Signed (wide (setup W hW) (Lim.cap ⟨n, k, r, g⟩))))) :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => Rat.le_trans (QM.succKLq_nonneg _) (QM.hardq _ _)
  beta_goal
  rw [Rat.mul_assoc (21 / 20) (g : Rat)]
  refine finalQ (strict_leQ _ hR.cost_le A q n h0 h1) (env_leQ A hA) t3 t4 (qsucc_nonneg ..)
    (Rat.le_trans s1 (le_of_eq' ?_)) fD.1 fD.2 fB.1 fB.2 ?_ (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (nn ..) (by decide +kernel))
      (Rat.mul_nonneg (by decide +kernel) (nn ..))) t0) sm
  · rw [total_eq, S2.kemQ, if_pos rfl, spare_eq]
    rfl
  · rw [spare_eq] at adv
    exact key_nonneg adv (QM.coll_nonneg ..) (S2.collP_nn ..) (S2.errS_nn (SK.γ_nonneg Gd) p1 p2 p1 ..)
end Threshold.Moulin
