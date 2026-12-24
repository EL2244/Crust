import Model.PM.Stmt
import Model.QL.Low
import Model.QL.OutC
/-! Through the analysis, with H apart. -/
set_option exponentiation.threshold 5000
namespace E2E.PM.Rn
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2 E2E.PF2.Lw
open Lighter (CallS Vq)
open Lighter.Layer (hop_pool hop_fresh hop_keep hop_hide hop_low hop_flat)
attribute [local irreducible] unifT draws tab iid keyLaw matLaw xaLaw unif apartM
variable {M : Mat} {sb : Lighter.Ball} {k : Lighter.Key}

theorem chk_sol (t : Vq) (r : Bool × List Y) (τ : Table Bytes Y) : QM.Lq.chk sb M t (sol0 t r) τ = ind r.1 := by
  obtain ⟨b, u⟩ := r
  cases b with
  | false => exact Rat.le_antisymm (QM.Lq.chk_no _ _ _ _ _ rfl) (QM.Lq.chk_nonneg ..)
  | true =>
    rw [QM.Lq.chk_eq]
    exact (E_congr _ fun y => congrArg ind (decide_eq_true (QM.Out.zero_solves t _ _))).trans (QM.Out.lazy_one _ _)
attribute [local irreducible] sol0
theorem fin_sol (r : Bool × List Y) (σ : Lighter.St) : KL.finS sb M k 769537 (sol0 (KL.abar M k.s) r) σ =
    if (sol0 (KL.abar M k.s) r).μ ∈ σ.used then 0 else ind r.1 := by
  unfold Lighter.Layer.finS Lighter.Layer.fin
  split
  · rfl
  · exact chk_sol ..
noncomputable def lowM (sb : Lighter.Ball) (M : Mat) (t : Vq) (T : FS (Bool × List Y)) : FS Lighter.Sol :=
  if KL.Apart M then (apartM sb M T).map (sol0 t) else Prog.fail
theorem lowM_bud {c : CallS → Nat} {T : FS (Bool × List Y)} {q : Nat} (h : Budget c (apartM sb M T) q) (t : Vq) : Budget c (lowM sb M t T) q := by
  unfold lowM; split
  · exact PF2.bud_map h _
  · exact budget_fail _ _
open Lighter.Layer.Sp in
theorem at_keyM (hp : StApart) {T : FS (Bool × List Y)} {q Q : Nat} (hq : q ≤ 2 ^ 255) (hQ : Q ≤ 2 ^ 61) (h1 : Budget CallS.isHash T q)
    (h2 : Budget CallS.isSample T Q) (h3 : Budget CallS.isHash (apartM sb M T) q) : KL.winS0 sb M k 769537 (T.map (sol0 (KL.abar M k.s))) ≤
      Lighter.Layer.Sp.low KL sb M k 769537 (KL.lowP sb M (lowM sb M (KL.abar M k.s) T)) + (Lighter.lossH q + Lighter.lossH q + bad KL M) := by
  have c0 : (0 : Rat) ≤ Lighter.lossH q := Lighter.lossH_nn q
  have l0 : 0 ≤ Lighter.Layer.Sp.low KL sb M k 769537 (KL.lowP sb M (lowM sb M (KL.abar M k.s) T)) := E_nonneg _ fun _ => QM.Out.fin0 ..
  have w1 := Lighter.Layer.winS0_le_one (K := KL) (sb := sb) (A := M) (k := k) 769537 (T.map (sol0 (KL.abar M k.s)))
  by_cases hU : KL.Uniq M
  · by_cases hA : KL.Apart M
    · have a := hop_pool (K := KL) (sb := sb) (A := M) (k := k) 769537 (T.map (sol0 (KL.abar M k.s)))
      have b := hop_fresh (sb := sb) (k := k) LF.KL_fit LF.KL_full LF.KL_ok hU hA 769537 hq hQ
        (PF2.bud_map h1 (sol0 (KL.abar M k.s))) (PF2.bud_map h2 _)
      have m : KL.winP sb M k true 769537 (T.map (sol0 (KL.abar M k.s))) ≤ KL.winP sb M k true 769537 (lowM sb M (KL.abar M k.s) T) := by
        unfold lowM Lighter.Layer.winP
        rw [if_pos hA, E_run_map, E_run_map]
        simp only [fin_sol]
        refine hp sb M k hA _ T (fun r u => if (sol0 (KL.abar M k.s) r).μ ∈ u then 0 else ind r.1) fun r u => ?_
        split
        · exact Rat.le_refl
        · exact ind_nonneg _
      have c := hop_hide (K := KL) (sb := sb) (A := M) (k := k) 769537 hq (lowM_bud h3 (KL.abar M k.s))
      have d := E_mono (unif (univ Y)) fun y => hop_low (sb := sb) (k := k) LF.KL_fit LF.KL_full LF.KL_ok hA y 769537 (lowM sb M (KL.abar M k.s) T)
      rw [← hop_keep] at c
      have e := low_eq (K := KL) (sb := sb) (k := k) 769537 (fun _ _ => lowM sb M (KL.abar M k.s) T) fun _ => M
      exact a1 a b (Rat.le_trans m c) (Rat.le_trans d (le_of_eq' e.symm)) bad_nonneg
    · refine a2 w1 l0 c0 ?_
      unfold bad
      rw [decide_eq_true (p := ∃ w ν ν', _) (Classical.byContradiction fun g => hA fun w ν ν' a b c =>
        Classical.byContradiction fun e => g ⟨w, ν, ν', a, b, e, c⟩), ind_true]
      exact (a3 (b := 0) (ind_nonneg _)).1
  · refine a2 w1 l0 c0 ?_
    unfold bad
    rw [decide_eq_true hU, ind_true]
    exact (a3 Rat.le_refl).2 (ind_nonneg _)
attribute [local irreducible] Lighter.Level.matLaw Lighter.Layer.Sp.bad lowM
theorem to_flatM (hp : StApart) {T : FS (Bool × List Y)} {q Q : Nat} (hq : q ≤ 2 ^ 255) (hQ : Q ≤ 2 ^ 61) (h1 : Budget CallS.isHash T q)
    (h2 : Budget CallS.isSample T Q) (h3 : Budget CallS.isHash (apartM sb M T) q) (s : Nat → Int) (sd : Nat → Nat) :
    (draws Lighter.wideN 0 3926).E (fun w => KL.winS0 sb M ⟨s, sd, fun _ => 0, w⟩ 769537 (T.map (sol0 (KL.abar M s)))) ≤
      KL.winL sb M s false sd (fun _ => 0) 769537 (KL.lowP sb M (lowM sb M (KL.abar M s) T)) +
        (Lighter.lossH q + Lighter.lossH q + Lighter.Layer.Sp.bad KL M) := by
  have c1 : (0 : Rat) ≤ Lighter.lossH q + Lighter.lossH q := Rat.add_nonneg (Lighter.lossH_nn q) (Lighter.lossH_nn q)
  have b : (draws Lighter.wideN 0 3926).E (fun w => Lighter.Layer.Sp.low KL sb M ⟨s, sd, fun _ => 0, w⟩ 769537 (KL.lowP sb M (lowM sb M (KL.abar M s) T))) =
      KL.winL sb M s false sd (fun _ => 0) 769537 (KL.lowP sb M (lowM sb M (KL.abar M s) T)) :=
    hop_flat (K := KL) (sb := sb) (A := M) (s := s) sd (fun _ => 0) 769537 _
  rw [← b]
  exact AG.plus_const _ (Rat.add_nonneg c1 Lighter.Layer.Sp.bad_nonneg) fun w => at_keyM (k := ⟨s, sd, fun _ => 0, w⟩) hp hq hQ h1 h2 h3
/-- Lq.lowG for any values V below the flat game. -/
theorem lowV {H : AnaL} (hH : H.Holds) (n q : Nat) (P : Lw.Ix → FS Lighter.Sol) (V G : Lw.Ix → Rat) (G0 : ∀ i, 0 ≤ G i) (w1 : ∀ i, V i ≤ 1)
    (hA : ∀ i, Budget Lighter.CallS.isHash (P i) q ∧ Budget Lighter.CallS.isSample (P i) (n / 8))
    (hV : q ≤ 2 ^ 255 → n / 8 ≤ 2 ^ 61 → ∀ i, V i ≤ KL.winL i.E.sib (cutA i.A) i.s false i.sd (fun _ => 0) 769537 (KL.lowP i.E.sib (cutA i.A) (P i)) +
      (Lighter.lossH q + Lighter.lossH q + Lighter.Layer.Sp.bad KL (cutA i.A)))
    (hG : ∀ i, KL.winSim i.E.sib (cutA i.A) H.ana.toSims 769537 (KL.abar (cutA i.A) i.s) i.sd (KL.lowP i.E.sib (cutA i.A) (P i)) ≤ G i)
    (x : Rat) (hx : x = ixLaw.E fun i => if i.k.pass then V i else 0)
    (hδ : H.δ n q ≤ x) : (x - H.δ n q) ^ (H.b + 1) ≤ H.C n * ixLaw.E G ^ H.b := by
  have C0 : 0 ≤ H.C n := Lighter.Layer.C_nonneg hH _
  have e0 : 0 ≤ ixLaw.E G := E_nonneg _ G0
  unfold AnaL.δ at hδ ⊢
  split at hδ
  case isFalse c =>
    have : x ≤ 1 := hx ▸ E_le_const _ zero_le_one' fun i _ => by
      split
      · exact w1 i
      · exact zero_le_one'
    rw [if_neg c, Lw.ar6 this hδ, zero_pow']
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
          refine Lw.ar2 ?_
          exact hV hq hQ i
        · have e : ε i = 0 := if_neg fun c => by rw [hb] at c; exact nomatch c.2.2
          rw [e, ind_true]
          exact Lw.ar3 (w1 i) u0
      · rename_i hp
        have e : ε i = 0 := if_neg fun c : _ ∧ rowL.KeyTest i.s ∧ _ => hp (_root_.decide_eq_true c.2.1)
        rw [e]; exact Lw.ar4 (ind_nonneg _) u0
    rw [E_add, E_add, E_add] at h1
    have h2 := mat_part (fun M => ind (H.ana.bad M)) (fun _ => ind_nonneg _) hH.rare
    have h3 := QM.Lq.mat_part' (Lighter.Layer.Sp.bad KL) (fun _ => Lighter.Layer.Sp.bad_nonneg) (Lighter.Layer.Sp.bad_le LF.KL_full LF.KL_ok)
    have h4 : ixLaw.E (fun _ => (Lighter.lossH q + Lighter.lossH q : Rat)) + (1 / 2 ^ 2800 + 1 / 2 ^ 4500) ≤ 1 / 2 ^ 300 + 2 * Lighter.overH q :=
      Rat.le_trans (Rat.add_le_add_right.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) Lighter.Layer.Sp.num2
    obtain ⟨f1, f2, f3⟩ := Lw.ar5 h1 h2 h3 h4 hδ
    obtain ⟨b, hb⟩ : ∃ b, H.ana.b = b + 1 := ⟨H.ana.b - 1, by omega⟩
    have key := avg_bound ixLaw ε G (b := b) (C := H.C n)
      (Lw.ar1 η0 d0).1 C0 G0 (fun i hi => by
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
          exact absurd ((Lw.ar1 η0 d0).2 _ hi) Rat.lt_irrefl) f3
    rw [show H.b = b + 1 from hb]
    exact Rat.le_trans (pow_le_pow_left f1 f2 _) key

end E2E.PM.Rn
namespace E2E.PM
open MM Classical Skel Skel.Dist Skel.Prog E2E.PF2 E2E.PF2.Lw Rn
attribute [local irreducible] draws unif apartM sol0 tOf
theorem stRenyi : StRenyi := by
  intro hp H hH n q T G G0 hB hG x hδ
  have b1 := fun i => hB i _ List.mem_cons_self
  have b2 := fun i => hB i _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine lowV hH n q (fun i => lowM i.E.sib (cutA i.A) (KL.abar (cutA i.A) i.s) (T i)) (fun i => valS i.E i.k (T i)) G G0
    (fun i => E_le_const _ zero_le_one' fun _ _ => Lighter.Layer.winS0_le_one ..) (fun i => ⟨lowM_bud (b2 i).1 _, lowM_bud (b2 i).2 _⟩)
    (fun hq hQ i => ?_) (fun i => ?_) x rfl hδ
  · unfold valS
    rw [Ix.mat]
    exact to_flatM hp hq hQ (b1 i).1 (b1 i).2 (b2 i).1 i.s i.sd
  · rw [Lighter.Layer.winSim_eq]
    unfold lowM
    split
    · next a =>
      refine Rat.le_trans (E_mono _ fun m => E_mono _ fun y => le_of_eq' ?_) (hG i a)
      have e : KL.abar (cutA i.A) i.s = vq ((tOf i.A i.s).getD · 0) := (LF.vq_tOf _ _).symm
      unfold simM
      rw [E_run_map, Ix.mat, e]
      exact E_congr _ fun r => chk_sol ..
    · simp only [E_run_fail, E_zero]; exact G0 i
end E2E.PM
