import Faest.Proof.SepAttackWin
import Faest.Proof.SepCalls
import Faest.Proof.SepHit
import Faest.Proof.SepIndep
import Faest.Proof.SepRecover
import Faest.Proof.SepWrong
import Faest.Proof.NoCounter
/-! `thm:musep` (b) from its steps. -/
namespace Faest.Sep.Att
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat} {α β γ : Type}

theorem pick_withE (E : C.Ciph) (n) : pick (C.withE E) n = pick C n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pick, ih]; rfl

theorem pick_narrow (h : Good C) (n) : All (Narrow C) (pick C n) := by
  induction n with
  | zero => simpa [Narrow, pick] using ((admissible_iff h.params 0).1 h.zero).2
  | succ n ih =>
    refine all_bind.2 (all_of_forall (fun ch => ?_) _)
    split
    · exact ((admissible_iff h.params ch).1 ‹_›).2
    · exact ih

theorem expect_split (p : Prog Sig.empty β) (g : β → Prog Sig.empty γ) (l : List α) (f : List γ → Rat) :
    (mapList (fun _ => p.bind g) l).expect f = (mapList (fun _ => p) l).expect fun bs => (mapList g bs).expect f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [mapList, expect_bind, expect_pure, ih]
    exact congrArg _ (funext fun b => expect_comm _ _ _)

theorem miss_le (hg : Good C) (hK : SomeHit C a) (hF : RarelyWrong C a) {qs} (hq : qs ≤ 2 ^ 64) (n) :
    icm (fun E : C.Ciph => (mapList (fun _ => (pick C n).bind (seed C)) (messages qs)).expect
      fun zs => avg fun H => ind (Miss (C.withE E) a zs H)) ≤
    gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs + 1 / 2 ^ 60 + qs * (C.P.tau * 2 / 2 ^ (C.P.lam + a)) := by
  simp only [expect_split, icm]
  rw [expect_comm]
  refine expect_le_on (all_mapList (P := Narrow C) fun _ _ => pick_narrow hg n) fun δs ⟨h1, h2⟩ => ?_
  have hl : δs.length = qs := by simpa [messages] using h1
  have k := hK δs h2 (hl ▸ hq)
  rw [hl] at k
  have w : (idealCipher C.P.lam 128).expect (fun E => (mapList (seed C) δs).expect fun zs => avg fun H =>
      lsum zs fun z => ind (Wrong (C.withE E) a (uhOf C H z.iv) z)) ≤ qs * (C.P.tau * 2 / 2 ^ (C.P.lam + a)) := by
    rw [expect_comm]
    refine expect_le_on (all_mapList_length _ _) fun zs hz => ?_
    rw [expect_avg_comm]
    refine avg_le fun H => ?_
    rw [expect_lsum, ← hl, ← hz]
    exact lsum_le_length_mul fun z _ => hF _ z
  refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.2 k) (Rat.add_le_add_left.2 w))
  rw [icm, ← expect_add]
  refine expect_mono _ fun E => ?_
  rw [← expect_add]
  refine expect_mono _ fun zs => ?_
  rw [← avg_const (α := Block → C.Ans) (ind _), ← avg_add]
  exact avg_mono fun H => Rat.le_trans (ind_or_le _ _) (Rat.add_le_add_left.2 (ind_exists_le _ _))

theorem small (hg : Good C) {qs : Nat} (hq : qs ≤ 2 ^ 64) : (qs * (C.P.tau * 2 / 2 ^ (C.P.lam + a)) : Rat) ≤ 1 / 2 ^ 56 := by
  have h1 : (qs * (C.P.tau * 2) * 2 ^ 56 : Nat) ≤ 2 ^ (C.P.lam + a) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.mul_le_mul_right 2 hg.sizes.1)))
      (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right_of_le hg.params.lam_ge)))
  have h2 := Rat.natCast_le_natCast.2 h1
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at h2
  have p : (0 : Rat) < 2 ^ (C.P.lam + a) := Rat.pow_pos (by decide)
  have := div_le_div_right' (Rat.le_of_lt p) h2
  rw [Rat.div_def (2 ^ (C.P.lam + a)), Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at this
  simp only [Rat.div_def] at *
  grind

theorem game_ge (hg : Good C) (ha : a < C.P.lam) (pre : ∀ x k, (C.ext x k).setWidth C.P.lam = k)
    (hj : 2 ^ (10 * C.P.lam + 64) * C.epsNone ≤ 1 / 2 ^ 3000) (det) {qs} (hq : qs ≤ 2 ^ 64)
    {V : C.Ciph → (C.BrkSig a).Fn → Rat} (fin : C.Ciph → C.Key × PK C.P → C.Key → Prog C.O Bool)
    (hf : ∀ E kp, C.validKey kp.2 kp.1 = true → ∀ c, All (fun r => r.1 = true ∨ Jam (C.withE E) r.2) (run (fin E kp kp.1) c))
    (hV : ∀ E s, V E ((C.withE E).brk a s fun _ => true) = probROM ((C.withE E).keyGen.bind fun kp =>
      (mapList ((C.withE E).signBits det kp.1 kp.2) (messages qs)).bind
        (tail ((C.withE E).brk a s fun _ => true) s kp.2 (fin E kp)))) :
    1 - gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs - 1 / 2 ^ 50 ≤ (C.brkLaw a).mean V := by
  rw [epsNone_eq] at hj
  have m := miss_le hg (someHit hg a ha) (rarelyWrong hg a ha) hq (2 ^ 32)
  have sm := small (a := a) hg hq
  have step (E : C.Ciph) : 1 ≤ (C.brkLaw a E).expect (V E) +
      ((mapList (fun _ => (pick C (2 ^ 32)).bind (seed C)) (messages qs)).expect
        (fun zs => avg fun H => ind (Miss (C.withE E) a zs H)) + (1 / 2 ^ 100 + 1 / 2 ^ 3000)) := by
    rw [← expect_const (C.brkLaw a E) (_ + (1 / 2 ^ 100 + 1 / 2 ^ 3000)), ← expect_add, brkLaw, expect_bind]
    refine le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun s _ => ?_
    rw [expect_pure, hV, probROM_eq, wp_bind, wp_keyGen,
      ← expect_const (C.withE E).keyGen (_ + (1 / 2 ^ 100 + 1 / 2 ^ 3000)), ← expect_add]
    refine le_expect_on keyGen_valid fun kp hk => ?_
    have := fail_le (a := a) (independent (hg.withE E)) (recovers (C := C.withE E) hg.params pre) det hk (hf E kp hk) s hq
    rw [pick_withE] at this
    refine Rat.le_trans this (Rat.add_le_add_left.2 ?_)
    rw [Rat.add_assoc]
    exact Rat.add_le_add_left.2 (Rat.add_le_add_left.2 hj)
  have t := le_expect_on (all_of_forall step (idealCipher C.P.lam 128)) fun _ h => h
  rw [expect_add, expect_add, expect_const] at t
  have n : (1 / 2 ^ 60 + 1 / 2 ^ 56 + (1 / 2 ^ 100 + 1 / 2 ^ 3000) : Rat) ≤ 1 / 2 ^ 50 := by decide +kernel
  unfold Law.mean icm at *
  clear step hj hV hf
  generalize Prog.expect (idealCipher _ _) _ = X at t ⊢
  generalize Prog.expect (idealCipher _ _) _ = Y at t m
  generalize (1 / 2 ^ 100 + 1 / 2 ^ 3000 : Rat) = e at *
  generalize gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs = g at *
  generalize (qs * (C.P.tau * 2 / 2 ^ (C.P.lam + a)) : Rat) = w at *
  grind

end Faest.Sep.Att

namespace Faest.Sep
theorem brkAttack_of (hN : ∀ C, Good C → ∀ a, Figure C a) : BrkAttack := fun s T b owf ext cons a _ ha hT hC det qs hq =>
  have g := (good s T b).withF owf ext cons
  ⟨attackCalls g a qs, fun _ h =>
    have e := Att.game_ge g ha hC.1 (stems_epsNone_le s T b) det hq
      (fun E kp k => Att.forge (C := Ctx.withE _ E) k kp.2 qs)
      (fun E _ hk => Att.forge_wins (C := Ctx.withE _ E) g.params ⟨hT.1, hT.2, hT.3, hT.4⟩ hC hk qs) fun E t => by
        simp only [Prog.inWorld, h E]; exact Att.game_eq (C := Ctx.withE _ E) det t _ hq
    ⟨e, fun h1 h2 => Std.lt_of_lt_of_le (hN _ g a qs hq h1 h2) e⟩⟩

theorem brkRecovers : BrkRecovers := fun s T b owf ext cons a _ ha pre det qs hq =>
  Att.game_ge ((good s T b).withF owf ext cons) ha pre (stems_epsNone_le s T b) det hq
    (fun _ kp k => .pure (k == kp.1)) (fun _ _ _ _ => .inl (beq_self_eq_true _)) fun E t => by
      generalize ({ faest s T b with owf := owf, ext := ext, cons := cons } : Ctx) = C at E t ⊢
      refine congrArg probROM (congrArg (Prog.bind _) (funext fun ⟨k, pk⟩ => ?_))
      simp only [Prog.bind_eq, Prog.pure_eq, Att.sim_recover (C := C.withE E), Prog.bind_assoc', Prog.pure_bind']
      rfl

theorem signerCalls : SignerCalls := fun s _ _ _ _ _ _ _ _ k pk msg rho =>
  ⟨_, Ideal.Sane.calls_signO s.paramsOK k pk msg rho, fun E => Ideal.Sane.given_signO E k pk msg rho⟩

end Faest.Sep
