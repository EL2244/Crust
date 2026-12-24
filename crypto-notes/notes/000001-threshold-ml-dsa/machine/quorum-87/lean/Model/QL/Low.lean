import Model.QL.LowC
/-! The average over the tables, the key and the seed. -/
set_option exponentiation.threshold 5000
namespace E2E.QM
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2 E2E.PF2.Lw
attribute [local irreducible] unifT draws tab iid keyLaw matLaw xaLaw outer

attribute [local irreducible] Lighter.Level.matLaw Lighter.Layer.Sp.bad
theorem Lq.mat_part' (g : Mat → Rat) (h : ∀ A, 0 ≤ g A) {c : Rat} (hc : KL.toLevel.matLaw.E g ≤ c) : ixLaw.E (fun i => g (cutA i.A)) ≤ c :=
  mat_part g h hc
theorem Lq.lowG {H : AnaL} (hH : H.Holds) (n q : Nat) (P : Lw.Ix → FS Lighter.Sol) (G : Lw.Ix → Rat) (G0 : ∀ i, 0 ≤ G i)
    (hA : ∀ i, Budget Lighter.CallS.isHash (P i) q ∧ Budget Lighter.CallS.isSample (P i) (n / 8))
    (hG : ∀ i, KL.winSim i.E.sib (cutA i.A) H.ana.toSims 769537 (KL.abar (cutA i.A) i.s) i.sd (KL.lowP i.E.sib (cutA i.A) (P i)) ≤ G i)
    (x : Rat) (hx : x = ixLaw.E fun i => if i.k.pass then (draws Lighter.wideN 0 3926).E fun w => KL.winS0 i.E.sib (cutA i.A) (keyC i.k w) 769537 (P i) else 0)
    (hδ : H.δ n q ≤ x) : (x - H.δ n q) ^ (H.b + 1) ≤ H.C n * ixLaw.E G ^ H.b := by
  have C0 : 0 ≤ H.C n := Lighter.Layer.C_nonneg hH _
  have e0 : 0 ≤ ixLaw.E G := E_nonneg _ G0
  have w1 : ∀ i : Lw.Ix, ((draws Lighter.wideN 0 3926).E fun w => KL.winS0 i.E.sib (cutA i.A) (keyC i.k w) 769537 (P i)) ≤ 1 := fun i =>
    E_le_const _ zero_le_one' fun _ _ => Lighter.Layer.winS0_le_one ..
  unfold AnaL.δ at hδ ⊢
  split at hδ
  case isFalse c =>
    have : x ≤ 1 := hx ▸ E_le_const _ zero_le_one' fun i _ => by
      split
      · exact w1 i
      · exact zero_le_one'
    rw [if_neg c, ar6 this hδ, zero_pow']
    exact Rat.mul_nonneg C0 (Rat.pow_nonneg e0)
  case isTrue c =>
    rw [if_pos c]
    obtain ⟨hQ, hq⟩ := c
    obtain ⟨p0, p1, p2, p3, -⟩ := hH.pos
    let W : Lw.Ix → Rat := fun i => KL.winL i.E.sib (cutA i.A) i.s false i.sd (fun _ => 0) 769537
      (KL.lowP i.E.sib (cutA i.A) (P i))
    let ε : Lw.Ix → Rat := fun i => if Short i.s ∧ rowL.KeyTest i.s ∧ H.ana.bad (cutA i.A) = false then W i else 0
    have η0 : (0 : Rat) < 1 / 2 ^ 5000 := by decide +kernel
    have c0 : (0 : Rat) ≤ Lighter.lossH q + Lighter.lossH q := Rat.add_nonneg (Lighter.lossH_nn q) (Lighter.lossH_nn q)
    have d0 : 0 ≤ ((n / 8 : Nat) : Rat) * (H.ana.F ^ 32 * H.ana.δ) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_trans zero_le_one' p3)) p1)
    have h1 : x ≤ ixLaw.E fun i => ε i + ind (H.ana.bad (cutA i.A)) + (Lighter.lossH q + Lighter.lossH q + Lighter.Layer.Sp.bad KL (cutA i.A)) := by
      rw [hx, E_ix, E_ix]
      refine E_mono _ fun sb => E_mono_supp fun s hs => E_mono _ fun sd => E_mono _ fun M => E_mono _ fun xa => ?_
      have sh := PF.keyLaw_short hs
      generalize hi : (⟨sb, s, sd, M, xa⟩ : Lw.Ix) = i
      have sh' : Short i.s := hi ▸ sh
      have u0 := Rat.add_nonneg c0 (Lighter.Layer.Sp.bad_nonneg (K := KL) (A := cutA i.A))
      split
      · rename_i hp
        have kt : rowL.KeyTest i.s := of_decide_eq_true hp
        cases hb : H.ana.bad (cutA i.A)
        · have e : ε i = W i := if_pos ⟨sh', kt, hb⟩
          rw [e, ind_false]
          refine ar2 ?_
          exact Lighter.Layer.to_flat LF.KL_fit LF.KL_full LF.KL_ok 769537 hq hQ (hA i).1 (hA i).2 i.s i.sd
        · have e : ε i = 0 := if_neg fun c => by rw [hb] at c; exact nomatch c.2.2
          rw [e, ind_true]
          exact ar3 (w1 i) u0
      · rename_i hp
        have e : ε i = 0 := if_neg fun c : _ ∧ rowL.KeyTest i.s ∧ _ => hp (_root_.decide_eq_true c.2.1)
        rw [e]; exact ar4 (ind_nonneg _) u0
    rw [E_add, E_add, E_add] at h1
    have h2 := mat_part (fun M => ind (H.ana.bad M)) (fun _ => ind_nonneg _) hH.rare
    have h3 := Lq.mat_part' (Lighter.Layer.Sp.bad KL) (fun _ => Lighter.Layer.Sp.bad_nonneg) (Lighter.Layer.Sp.bad_le LF.KL_full LF.KL_ok)
    have h4 : ixLaw.E (fun _ => (Lighter.lossH q + Lighter.lossH q : Rat)) + (1 / 2 ^ 2800 + 1 / 2 ^ 4500) ≤ 1 / 2 ^ 300 + 2 * Lighter.overH q :=
      Rat.le_trans (Rat.add_le_add_right.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) Lighter.Layer.Sp.num2
    obtain ⟨f1, f2, f3⟩ := ar5 h1 h2 h3 h4 hδ
    obtain ⟨b, hb⟩ : ∃ b, H.ana.b = b + 1 := ⟨H.ana.b - 1, by omega⟩
    have key := avg_bound ixLaw ε G (b := b) (C := H.C n)
      (ar1 η0 d0).1 C0 G0 (fun i hi => by
        by_cases c : Short i.s ∧ rowL.KeyTest i.s ∧ H.ana.bad (cutA i.A) = false
        · have e : ε i = W i := if_pos c
          rw [e] at hi ⊢
          have a := Lighter.Layer.to_sim (sb := i.E.sib) LF.KL_fit LF.KL_full LF.KL_ok hH 769537 hq hQ
            (hA i).1 (hA i).2 i.sd (s := i.s) c.1 (fun R hR => List.mem_singleton.1 hR ▸ c.2.1) c.2.2 hi
          have g := hG i
          rw [hb] at a
          exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (E_nonneg _ fun _ => ind_nonneg _) g _) C0)
        · have e : ε i = 0 := if_neg c
          rw [e] at hi
          exact absurd ((ar1 η0 d0).2 _ hi) Rat.lt_irrefl) f3
    rw [show H.b = b + 1 from hb]
    exact Rat.le_trans (pow_le_pow_left f1 f2 _) key

theorem lowq : StLowQ := by
  intro hB R H hH n m T hT x hδ
  rw [Lq.succ_ixQ]
  refine Lq.lowG hH n (96 * m) (fun i => outer i.E i.k.rho (tOf i.A i.s) n (flatT (T i.E))) _ (fun _ => Lq.goodQ_nonneg ..)
    (fun i => hB _ _ _ _ _ _ (Lq.flatT_bud (hT _))) (fun i => ?_) x ?_ hδ
  · have g := Rat.le_trans (Lq.sim_leC H i.E i.k.rho i.sd n i.s (flatT (T i.E))) (Lq.goodC_le ..)
    rw [Ix.mat] at g
    exact g
  · refine (env_ix fun E k => if k.pass then (draws Lighter.wideN 0 3926).E fun w => winO E k w n (flatT (T E)) else 0).trans
      (E_congr _ fun i => ?_)
    unfold winO
    rw [Ix.mat]
    rfl

end E2E.QM
