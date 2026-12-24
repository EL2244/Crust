import Adaptive.SeedUnbox
import Adaptive.SeedPatch
import Model.AG.Main
/-! From the typed game over mlkemS to the bounds. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN E2E.Fig Fields MM Spec Classical Orc
variable {W : Num → Com} {Z : Size} {ν : Nat} {γ δ x : Rat}

section
variable {L : Kem1} {d : Dist Bytes} {key : Bytes → L.EK × L.DK} {Y : Seeds L} (e : L.gen = d.map key)
  (e1 : Y = ⟨d.map fun x => ((key x).1, x), fun x => (key x).2⟩)
include e e1
theorem genS_E (g : L.EK × L.DK → Rat) : Y.gen.E (fun y => g (y.1, Y.dk y.2)) = L.gen.E g := by
  subst e1; rw [e, E_map, E_map]
theorem genS_supp {y} (h : Y.gen.Supp y) : L.gen.Supp (y.1, Y.dk y.2) := by
  subst e1
  obtain ⟨s, a, rfl⟩ := Dist.supp_map h
  rw [e]
  exact PB.supp_bind_of a ⟨1, List.mem_singleton.2 rfl, by decide⟩
theorem good_gen (G : L.toKem.Good δ γ) : Y.kem.toKem.Good δ γ :=
  ⟨(genS_E e e1 fun _ => 1).trans G.gen_mass, G.enc_mass, fun _ h => G.gen_ok _ (genS_supp e e1 h),
    Rat.le_trans (le_of_eq' (genS_E e e1 fun y => (L.enc y.1).Pr fun r => decide (L.dec y.2 r.1 ≠ r.2))) G.correct,
    fun _ h => G.spread _ (genS_supp e e1 h)⟩
theorem cca_gen (D) : advCCA Y.kem.toKem D = advCCA L.toKem D := by
  have t : ∀ b, ccaWin Y.kem.toKem b D = ccaWin L.toKem b D := fun b => by
    rw [ccaWin, ccaWin, ← genS_E e e1]
  unfold advCCA; rw [t, t]
end
theorem gen_octets : mlkem.gen = (Orc.octets 64).map Kem.keyGen := by unfold mlkem; dsimp only
theorem seedsK_eq : seedsK = ⟨(Orc.octets 64).map fun x => ((Kem.keyGen x).1, x), fun x => (Kem.keyGen x).2⟩ := by rw [seedsK]
theorem goodS (G : mlkem.toKem.Good δ γ) : mlkemS.toKem.Good δ γ := good_gen (L := mlkem) (Y := seedsK) (key := Kem.keyGen) gen_octets seedsK_eq G
theorem cca_eq (D : Bytes → Bytes → AK.Ky → Skel.Prog Bytes AK.Ky Bool) : advCCA mlkemS.toKem D = advCCA mlkem.toKem D :=
  cca_gen (L := mlkem) (Y := seedsK) (key := Kem.keyGen) gen_octets seedsK_eq D
theorem forged_oneS : rforgedN (K := mlkemS) .one = rforgedA := by funext E o U s; exact rforgedN_one ..
theorem onlyH_forgedS : OnlyHA (rforgedA (K := mlkemS)) := fun E o U s => SK.onlyH_forged (RSigned U) E o s
theorem arS {t c g v s s' : Rat} (hg : 0 ≤ g) (h : t - c ≤ g * (v + s)) (l : s ≤ s') : t ≤ g * (v + s') + c := by
  have := Rat.mul_le_mul_of_nonneg_left l hg
  grind
attribute [local irreducible] koAll2 in
theorem boundsS_of (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hγ : Spread γ) (hq : Z.q ≤ 2 ^ 252) (hn : Z.n ≤ 2 ^ 59)
    {B : RAdvA mlkemS Out} (J : WithinA B (Z.q + 2 ^ 32 * Z.n) (Z.q + 2 ^ 32 * Z.n) (2 * Z.n) Z.n) {a : Rat} {N m : Nat}
    (h1 : x ≤ 21 / 20 * (a + (N : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 + m / 2 ^ 400) (hN : N ≤ Z.all 0) (hm : m ≤ Z.all 0)
    (h2 : ∀ δ, mlkemS.toKem.Good δ γ → a ≤ rplayA (setupOf W) Z.cap Z.n false BorneA B rforgedA (boxLE mlkemS codec Z.k Z.r) +
      (advOpen mlkemS Z.k Z.r (kemA codec (setupOf W) Z.cap Z.n false B) + roLossA ⟨Z.n, Z.k, Z.r⟩ γ (Z.q + 2 ^ 32 * Z.n) (2 * Z.n))) :
    BoundsS x (redOfS W Z B) Z ν γ := by
  have H := hopsA mlkemS
  obtain ⟨w, ε, s, r⟩ := lower H.low End.one_ok (sets_wide (setsOf hW) Z.cap) Z.cap
    (H.refB codec (setupOf W) Z.cap Z.n Z.k Z.r false _ B _ _ _ _ J)
  have t := H.ref codec (setupOf W) Z.cap Z.n Z.k Z.r false (by omega) .one B
  rw [checks_eq] at s
  rw [forged_oneS] at t
  simp only [succ3, prog3N_one] at r
  have l : Z.all 0 ≤ 2 ^ 255 := by unfold Size.all; omega
  have le : Z.q + 2 ^ 32 * Z.n + 600 * (2 * Z.n) + 384 * (2 ^ 19 * (2 * Z.n)) + 3 + 1026 * (8 * (2 ^ 19 * (2 * Z.n))) + 4 ≤ Z.all 0 := by
    unfold Size.all; omega
  have u := tail holds1025 tier62 (n := Z.cap.blk) (by simp only [Size.cap]; omega) (by omega) _ w ε s r
  obtain ⟨δ, G⟩ := kem_good hγ
  obtain ⟨-, b, c⟩ := H.store codec (setupOf W) Z.cap ⟨Z.n, Z.k, Z.r⟩ false _ _ _ _ _ B J
  exact ⟨arB (arJ h1 (Rat.add_nonneg (by decide +kernel) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le hN hm))
      (h2 δ (goodS G)) (Rat.le_trans t (arS Rat.natCast_nonneg u (seeds3_le (by omega)))) (smallA_le (SK.γ_nonneg G) (by unfold Size.all; omega)),
    b.mono (by omega), c.mono (by unfold Size.all; omega), fun sb M v => ((asks2 a1025 _ _ w (Nat.le_refl _)).2.1 sb M v).mono (by omega)⟩
attribute [local irreducible] rprogA in
theorem pads_leS (U : Setup) {β : Type} (pr pr') {fin : EndA K β} {fin' : EndA mlkemS β} (hf : OnlyHA fin) (e1 : ∀ U s, pr' U (tW seedsK s) ↔ pr U s)
    (e2 : ∀ E o U s, fin' E o U (tW seedsK s) = tp seedsK (fin E o U s)) (B : Orc.Pad → RAdvA K β) {a m : Nat}
    (h1 : ∀ pad E, (B pad E).Budget (RCmdA.cost RCmd.isRo 0) a) (h2 : ∀ pad E, (B pad E).Budget (RCmdA.cost RCmd.isMsg 1) m)
    (G : Env → Orc.Pad → PP Bool) (h : ∀ E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad → (under Ω (G E pad)).E ind ≤
      (under Ω (endA Z E pr fin (unS Ω (B pad E)) { U := U } ({}, {}))).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (G E pad) ind) ≤
      rplayA U Z.cap Z.n false pr' (fun E => .coin Orc.padLaw fun pad => tR seedsK (B pad E)) fin' (boxRA mlkemS codec Z.k Z.r) +
        ((a + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((a + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (G E pad) ind ≤
      ((rprogA U Z.cap Z.n false pr' (fun E => tR seedsK (B pad E)) fin' E).out (boxRA mlkemS codec Z.k Z.r)).E ind + c := fun E pad hE hp => by
    refine Rat.le_trans (runP_le _ _ _ _ fun Ω => Rat.le_trans (h E pad Ω hE hp) (le_of_eq' (unS_eq Ω U pr fin (B pad) _).symm)) ?_
    rw [← game_like seedsK U Z.cap Z.n false pr pr' β (B pad) fin fin' E e1 (e2 E), ← unboxS, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2
      (coll_leS codec Z.k Z.r _ _ ((hopsU K).count U Z.cap Z.n false pr _ (B pad) fin E a m hf (h1 pad E) (h2 pad E)).2.1))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (G E pad) ind) ≤
      ((rprogA U Z.cap Z.n false pr' (fun E => .coin Orc.padLaw fun pad => tR seedsK (B pad E)) fin' E).out (boxRA mlkemS codec Z.k Z.r)).Pr id + c :=
    fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold rprogA Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
end Threshold.Moulin
