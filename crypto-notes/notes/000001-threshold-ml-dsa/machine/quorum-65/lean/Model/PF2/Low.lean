import Model.PF2.LowC
import Model.Skel.Compose
import Model.Lighter.LowB
import Model.Lighter.LowC
/-! The average over the tables, the key and the seed. -/
set_option exponentiation.threshold 5000
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT draws tab iid keyLaw matLaw xaLaw Lighter.Level.matLaw Lighter.Layer.Sp.bad
namespace Lw
structure Ix where
  sb : Sb
  s : Nat → Int
  sd : Nat → Nat
  A : Mat
  xa : Rho → Mat
noncomputable def ixLaw : Dist Ix :=
  (unifT Sb).bind fun sb => keyLaw.bind fun s => (draws unifP 0 12).bind fun sd => matLaw.bind fun A => xaLaw.map fun xa => ⟨sb, s, sd, A, xa⟩
theorem E_ix (G : Ix → Rat) : ixLaw.E G = (unifT Sb).E fun sb => keyLaw.E fun s => (draws unifP 0 12).E fun sd => matLaw.E fun A =>
    xaLaw.E fun xa => G ⟨sb, s, sd, A, xa⟩ := by simp only [ixLaw, E_bind, E_map]
def Ix.k (i : Ix) : FKey := ⟨i.s, i.sd⟩
def Ix.E (i : Ix) : Env := Env.plant ⟨i.xa, i.sb⟩ i.k.rho i.A
theorem Ix.mat (i : Ix) : i.E.xa i.k.rho = i.A := if_pos rfl
theorem env_ix (G : Env → FKey → Rat) : (envLaw.E fun E => fkey.E fun k => G E k) = ixLaw.E fun i => G i.E i.k := by
  rw [E_ix]
  simp only [envLaw, fkey, E_bind, E_map]
  rw [E_comm]
  refine E_congr _ fun sb => ?_
  rw [E_comm]
  refine E_congr _ fun s => ?_
  rw [E_comm]
  exact E_congr _ fun sd => PK.plant (FKey.rho ⟨s, sd⟩) fun xa => G ⟨xa, sb⟩ ⟨s, sd⟩
theorem succ_ix (H : AnaL) (n : Nat) (A : Env → Adv2) :
    succKL (ko2 H n A) = ixLaw.E fun i => good H i.E i.k.rho i.sd n (tOf (i.E.xa i.k.rho) i.s) (A i.E) := by
  have h : succKL (ko2 H n A) = (unifT Sb).E fun sb => matLaw.E fun M => keyLaw.E fun s => xaLaw.E fun xa => (draws unifP 0 12).E fun sd =>
      good H (Ix.E ⟨sb, s, sd, M, xa⟩) (Ix.k ⟨sb, s, sd, M, xa⟩).rho sd n (tOf M s) (A (Ix.E ⟨sb, s, sd, M, xa⟩)) := by
    unfold succKL
    refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun s => ?_
    rw [PK.out_sysH]
    simp only [shifted, ko2, via, Prog.bind, run, E_bind, id]
    refine E_congr _ fun xa => E_congr _ fun sd => ?_
    unfold good
    rw [Ix.mat]
    exact E_congr _ fun m => E_congr _ fun y => E_run_bind ..
  rw [h, E_ix]
  simp only [Ix.mat]
  refine E_congr _ fun sb => ?_
  rw [E_comm]
  refine E_congr _ fun s => ?_
  exact (E_congr _ fun M => E_comm ..).trans (E_comm ..)
theorem mat_part (g : Mat → Rat) (h : ∀ A, 0 ≤ g A) {c : Rat} (hc : Lighter.level65.matLaw.E g ≤ c) : ixLaw.E (fun i => g (cutA i.A)) ≤ c := by
  have p : 0 ≤ c := Rat.le_trans (E_nonneg _ h) hc
  rw [E_ix, ← LF.mat_cut] at *
  refine E_le_const _ p fun _ _ => E_le_const _ p fun _ _ => E_le_const _ p fun _ _ => Rat.le_trans (E_mono _ fun A => ?_) hc
  exact E_le_const _ (h _) fun _ _ => Rat.le_refl
theorem winF_le (E : Env) (k : FKey) (n : Nat) (A : Adv2) : winF E k n A ≤ 1 :=
  E_le_const _ zero_le_one' fun _ _ => Lighter.Layer.winS0_le_one ..
theorem ar1 {η d : Rat} (a : 0 < η) (b : 0 ≤ d) : 0 ≤ η + d ∧ ∀ w, η + d ≤ w → 0 < w := ⟨by grind, fun _ _ => by grind⟩
theorem ar2 {w x u : Rat} (h : x ≤ w + u) : x ≤ w + 0 + u := by grind
theorem ar3 {x u : Rat} (h : x ≤ 1) (hu : 0 ≤ u) : x ≤ 0 + 1 + u := by grind
theorem ar4 {b u : Rat} (hb : 0 ≤ b) (hu : 0 ≤ u) : 0 ≤ 0 + b + u := by grind
theorem ar5 {x e b c p A η d z v : Rat} (h1 : x ≤ e + b + (c + p)) (h2 : b ≤ A) (h3 : p ≤ v) (h4 : c + v ≤ z) (h5 : A + η + d + z ≤ x) :
    0 ≤ x - (A + η + d + z) ∧ x - (A + η + d + z) ≤ e - (η + d) ∧ η + d ≤ e := by grind
theorem ar6 {x : Rat} (h1 : x ≤ 1) (h2 : 1 ≤ x) : x - 1 = 0 := by grind
end Lw
open Lw in
theorem low : StLow := by
  intro H hH n q A hA x hδ
  have C0 : 0 ≤ H.C n := Lighter.Layer.C_nonneg hH _
  have e0 : 0 ≤ succKL (ko2 H n A) := by rw [succ_ix]; exact E_nonneg _ fun _ => good_nonneg ..
  have hx : x = ixLaw.E fun i => if i.k.pass then winF i.E i.k n (A i.E) else 0 := env_ix fun E k => if k.pass then winF E k n (A E) else 0
  clear_value x
  unfold AnaL.δ at hδ ⊢
  split at hδ
  case isFalse c =>
    have : x ≤ 1 := hx ▸ E_le_const _ zero_le_one' fun i _ => by
      split
      · exact winF_le ..
      · exact zero_le_one'
    rw [if_neg c, ar6 this hδ, zero_pow']
    exact Rat.mul_nonneg C0 (Rat.pow_nonneg e0)
  case isTrue c =>
    rw [if_pos c]
    obtain ⟨hQ, hq⟩ := c
    obtain ⟨p0, p1, p2, p3, -⟩ := hH.pos
    let W : Lw.Ix → Rat := fun i => KL.winL i.E.sib (cutA i.A) i.s false i.sd (fun _ => 0) 724481
      (KL.lowP i.E.sib (cutA i.A) (advW i.E i.k.rho (tOf i.A i.s) n (A i.E)))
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
          unfold winF
          rw [Ix.mat]
          exact Lighter.Layer.to_flat LF.KL_fit LF.KL_full LF.KL_ok 724481 hq hQ (hA _ _ _).1 (hA _ _ _).2 i.s i.sd
        · have e : ε i = 0 := if_neg fun c => by rw [hb] at c; exact nomatch c.2.2
          rw [e, ind_true]
          exact ar3 (winF_le ..) u0
      · rename_i hp
        have e : ε i = 0 := if_neg fun c : _ ∧ rowL.KeyTest i.s ∧ _ => hp (_root_.decide_eq_true c.2.1)
        rw [e]; exact ar4 (ind_nonneg _) u0
    rw [E_add, E_add, E_add] at h1
    have h2 := mat_part (fun M => ind (H.ana.bad M)) (fun _ => ind_nonneg _) hH.rare
    have h3 := mat_part (Lighter.Layer.Sp.bad KL) (fun _ => Lighter.Layer.Sp.bad_nonneg) (Lighter.Layer.Sp.bad_le LF.KL_full LF.KL_ok)
    have h4 : ixLaw.E (fun _ => (Lighter.lossH q + Lighter.lossH q : Rat)) + (1 / 2 ^ 2800 + 1 / 2 ^ 4500) ≤ 1 / 2 ^ 300 + 2 * Lighter.overH q :=
      Rat.le_trans (Rat.add_le_add_right.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) Lighter.Layer.Sp.num2
    obtain ⟨f1, f2, f3⟩ := ar5 h1 h2 h3 h4 hδ
    obtain ⟨b, hb⟩ : ∃ b, H.ana.b = b + 1 := ⟨H.ana.b - 1, by omega⟩
    have key := avg_bound ixLaw ε (fun i => good H i.E i.k.rho i.sd n (tOf (i.E.xa i.k.rho) i.s) (A i.E)) (b := b) (C := H.C n)
      (ar1 η0 d0).1 C0 (fun _ => good_nonneg ..) (fun i hi => by
        by_cases c : Short i.s ∧ rowL.KeyTest i.s ∧ H.ana.bad (cutA i.A) = false
        · have e : ε i = W i := if_pos c
          rw [e] at hi ⊢
          have a := Lighter.Layer.to_sim (sb := i.E.sib) LF.KL_fit LF.KL_full LF.KL_ok hH 724481 hq hQ
            (hA i.E i.k.rho (tOf i.A i.s)).1 (hA _ _ _).2 i.sd (s := i.s) c.1 (fun R hR => List.mem_singleton.1 hR ▸ c.2.1) c.2.2 hi
          have g := sim_le H i.E i.k.rho i.sd n i.s (A i.E)
          rw [hb] at a
          rw [Ix.mat] at g ⊢
          exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (E_nonneg _ fun _ => ind_nonneg _) g _) C0)
        · have e : ε i = 0 := if_neg c
          rw [e] at hi
          exact absurd ((ar1 η0 d0).2 _ hi) Rat.lt_irrefl) f3
    rw [succ_ix, show H.b = b + 1 from hb]
    exact Rat.le_trans (pow_le_pow_left f1 f2 _) key
end E2E.PF2
