import Model.PM.Stmt
/-! The hops in a row. -/
namespace E2E.PM
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PF2.Lw E2E.Fig
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab valS simM valC valH solved goodM judged coreW pTwice succ3 envLaw

theorem succKM_nonneg (B : ForgerM) : 0 ≤ succKM B :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
theorem succKM_all (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) :
    succKM (koAllM H n Q T) = (Dist.unif (List.range Q)).E fun j => succKM (koM H n (T j)) := by
  simp only [succKM, shiftedM, koAllM, Prog.via, Prog.bind, Dist.Pr, PG.out_coin]
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun E => ?_
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun ρ => ?_
  rw [E_comm (Dist.unif (List.range Q))]
theorem pTwice_nonneg (sb : Sb) : 0 ≤ pTwice sb := by unfold pTwice; exact E_nonneg _ fun _ => ind_nonneg _
theorem goodM_nonneg (H E ρ sd m t n A) : 0 ≤ goodM H E ρ sd m t n A := by unfold goodM; exact E_nonneg _ fun _ => ind_nonneg _
theorem twice_sum (h : StBall) (b : Nat) : ixLaw.E (fun i => ((32 * b : Nat) : Rat) * pTwice i.sb) ≤ (b : Rat) / 2 ^ 243 := by
  have z : ∀ sb, 0 ≤ ((32 * b : Nat) : Rat) * pTwice sb := fun sb => Rat.mul_nonneg Rat.natCast_nonneg (pTwice_nonneg sb)
  rw [E_ix]
  refine Rat.le_trans (E_mono _ (g := fun sb => ((32 * b : Nat) : Rat) * pTwice sb) fun sb => E_le_const _ (z sb) fun _ _ =>
    E_le_const _ (z sb) fun _ _ => E_le_const _ (z sb) fun _ _ => E_le_const _ (z sb) fun _ _ => Rat.le_refl) ?_
  rw [E_mul_left]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) (le_of_eq' ?_)
  have e : ((2 : Rat) ^ 243)⁻¹ = 32 * (1 / 2 ^ 248) := by decide +kernel
  rw [Rat.div_def (b : Rat), e, Rat.natCast_mul]
  generalize (1 : Rat) / 2 ^ 248 = p
  simp only [Rat.natCast_ofNat]
  grind
theorem tail_ar {a b c d e f g u : Rat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d + u) (h4 : d ≤ e) (h5 : e ≤ f) (h6 : f ≤ g) : a ≤ g + u := by grind
theorem tail_mono {n qH qM l : Nat} : 0 ≤ δ2 n (qH + 3 * l) qM - poolLoss n qH qM := by
  have a := AG.rest_nonneg n (qH + 3 * l) qM
  have b : poolLoss n qH qM ≤ poolLoss n (qH + 3 * l) qM :=
    Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (cast_le (by omega)
      (div_nonneg' (Rat.add_nonneg Rat.natCast_nonneg zero_le_one') (Rat.pow_nonneg (by decide)))))
  generalize δ2 n (qH + 3 * l) qM = x at *
  generalize poolLoss n (qH + 3 * l) qM = y at *
  generalize poolLoss n qH qM = z at *
  grind
structure Parts : Prop where
  blk : StBlk
  bud : StBud
  apart : StApart
  renyi : StRenyi
  one : StOne
  late : StLate
  cut : StCut
  ball : StBall
  swap : StSwap
  alg : StAlg
  case : StCase
  shift : StShift
  hard : StHard
theorem one_keyM (P : Parts) {H : AnaL} (hH : H.Holds) (l n qH qM : Nat) (hq : qM ≤ 2 ^ 255) (A : Env → Adv2)
    (hb : ∀ E, Budget Q2.isHash (A E) qH ∧ Budget Q2.isMsg (A E) qM) {y : Rat}
    (hy : y ≤ envLaw.E (fun E => succ3 (many l) E n (A E)) + poolLoss n qH qM)
    (hδ : H.δ n (qH + 3 * l + 96 * qM + 2) + δ2 n (qH + 3 * l) qM ≤ y) :
    (y - (H.δ n (qH + 3 * l + 96 * qM + 2) + δ2 n (qH + 3 * l) qM)) ^ (H.b + 1) ≤
      H.C n * (succKM (koM H n A) + ((n / 8 : Nat) : Rat) / 2 ^ 243) ^ H.b := by
  have z : ∀ sb, 0 ≤ ((32 * (n / 8) : Nat) : Rat) * pTwice sb := fun sb => Rat.mul_nonneg Rat.natCast_nonneg (pTwice_nonneg sb)
  obtain ⟨b1, b2, b3⟩ := AG.ar5 hy (AG.plus_const envLaw tail_mono fun E => P.blk l E n (A E) qH qM (hb E).1 (hb E).2 hq) hδ
  rw [env_ix fun E k => if k.pass then valS E k (evM l E k n (A E)) else 0] at b1 b3
  let G : Lw.Ix → Rat := fun i => (H.ana.simW.E fun m => goodM H i.E i.k.rho i.sd m (tOf i.A i.s) n (A i.E)) +
    ((32 * (n / 8) : Nat) : Rat) * pTwice i.sb
  have G0 : ∀ i, 0 ≤ G i := fun i => Rat.add_nonneg (E_nonneg _ fun _ => goodM_nonneg ..) (z _)
  have bd := fun i : Lw.Ix => P.bud l i.E i.k n (A i.E) qH qM (hb _).1 (hb _).2
  have r := P.renyi P.apart H hH n _ (fun i => evM l i.E i.k n (A i.E)) G G0 (fun i => by have := bd i; rwa [Ix.mat] at this) (fun i ap => by
    have ap' : KL.Apart (cutA (i.E.xa i.k.rho)) := by rwa [Ix.mat]
    have e : evM l i.E i.k n (A i.E) = judged l i.E i.k.rho (tOf i.A i.s) (coreW i.E i.k.rho (tOf i.A i.s) n (A i.E)) := by
      unfold evM; rw [Ix.mat]; rfl
    have s := (bd i _ List.mem_cons_self).2
    refine AG.plus_const _ (z _) fun m => E_le_const _ (Rat.add_nonneg (goodM_nonneg ..) (z _)) fun y _ => ?_
    have g0 : ∀ r : Bool × List Y, 0 ≤ ind r.1 := fun _ => ind_nonneg _
    refine tail_ar (P.one H _ _ _ m y _ ap' _ _ _ g0) (P.late H _ _ _ m _ _ _ _ g0)
      (P.cut H _ _ _ m _ _ _ _ _ (fun r => ⟨g0 r, ind_le_one _⟩) s) (P.swap H _ _ _ m _ ap' _ _ _ g0) ?_ (P.shift.1 ..)
    rw [e]; exact P.case P.alg H _ _ _ m _ l ap' _) b1
  have v : ixLaw.E G ≤ succKM (koM H n A) + ((n / 8 : Nat) : Rat) / 2 ^ 243 := by
    rw [P.shift.2]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (twice_sum P.ball _))
  exact Rat.le_trans (pow_le_pow_left b2 b3 _) (Rat.le_trans r
    (Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (E_nonneg _ G0) v _) (PG.C_nonneg hH n)))
theorem tail_of (P : Parts) : StTail := fun H hH _ _ _ R l n Q qH qM hn hq T hb _ ε hx hε => by
  have c0 : (0 : Rat) ≤ ((n / 8 : Nat) : Rat) / 2 ^ 243 := div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))
  rw [δ3_eq]
  refine AG.flat hH R hn hq (Nat.le_refl _) ε (fun j => succKM (koM H n (T j)) + ((n / 8 : Nat) : Rat) / 2 ^ 243)
    (fun _ => Rat.add_nonneg (succKM_nonneg _) c0) (fun j h => one_keyM P hH l n qH qM (by omega) (T j) (hb j) (hε j) h) hx ?_
  refine Rat.le_trans (AG.plus_const _ c0 fun _ => Rat.le_refl) (Rat.add_le_add_right.2 ?_)
  rw [← succKM_all]; exact P.hard _

end E2E.PM
