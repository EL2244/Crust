import Model.PH.TiedL
import Model.PH.TiedF
import Model.PH.ReadyR
import Model.PH.Top
set_option exponentiation.threshold 400
/-! Ready holders keep shares of the secret of the public key, unless a key generation has passed Tie on a false shift. -/
namespace E2E.SR.Ft
open Lean.Grind MM Fields Classical Skel E2E E2E.RO PB.Tr
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem tied_fit (H : RInv c s x σ z) (f : SKC.W.Both c.W c.E z.w.1 z.w.2.1) : RTied c.U c.E s := fun hd rid u => by
  obtain ⟨y, d, live, a, ka, fam, t, al⟩ := ready_fit H f.1 u
  obtain ⟨P, m, u⟩ := u
  obtain ⟨P', v, -, -, -, -, -, -, e, g⟩ := up_partySlot H m u
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨ok, y', sh, ft, et⟩ := f.2 _ _ P' k v (e.trans hk)
  have ey : ∀ n, n < 3840 → y' n = y n := fun n hn => by
    have := (Fit.unique (hon_distP ok) (hon_len ok) (ft.1 n) (t.key.2.2.1.1 n)).trans (t.key.2.2.2 n)
    simp only [keySec, if_pos hn] at this
    rw [← PC.cenP_small (sh n hn), this, PC.cenP_small (t.key.1 n hn)]
  obtain rfl : ka = keySec y := Sec.ext' t.key.2.2.2 fun n => by
    rw [Fit.unique (hon_distQ ok) (hon_len ok) (t.key.2.2.1.2 n) (ft.2 n)]
    exact ite_congr rfl (fun l => by rw [ey n (by omega)]) fun _ => rfl
  rw [hk] at al
  exact ⟨k, y, d, live, a, fam, _, hk, et ▸ PB.Alg.tOf_congr _ ey, t, al⟩
end E2E.SR.Ft

namespace E2E.RO
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.SR E2E.SKC
attribute [local irreducible] unifT W.Both RTied
variable {K : Kem1}

theorem ind_imp {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) : ind (decide a) ≤ ind (decide b) := by
  by_cases y : a
  · rw [decide_eq_true (h y)]; exact ind_le_one _
  · rw [decide_eq_false y]; exact ind_nonneg _
theorem tied_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) {qR qM : Nat}
    (h1 : ∀ E, Budget RCmd.isRo (A E) qR) (h2 : ∀ E, Budget RCmd.isMsg (A E) qM) :
    rplay U cap np false (Borne U) A (runtied U) (boxESys K cd nk cm) ≤
      cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + (qR + 86 * qM : Nat) / 2 ^ 407) := by
  refine E_le_const _ (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384)) (Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.add_nonneg (PG.inv_pow_nonneg 258) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))))) fun E _ => ?_
  let c : Cx := ⟨cd, U, cap, E, np, nk, cm, false, sm⟩
  let p : IW → Lb → (TP → Option Big) → Bool := fun w lb lk => decide (Tied1 c.W w.1 lb lk ∧ ¬ W.Both c.W E w.1 w.2.1)
  let G : W.OutL → Bool := fun r => decide (Tied c.W r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ W.Both c.W E r.1.2.1.1 r.2)
  obtain ⟨B, b1, b2⟩ := midP_out c p (hopLift K) ((A E).map fun _ => ()) qR qM (Budget.bind (m := 0) (h1 E) fun _ => trivial)
    (Budget.bind (m := 0) (h2 E) fun _ => trivial) {} ({}, {}) ([], [])
  obtain ⟨B', c1, c2⟩ := hopRows _ _ _ B _ b1
  have a := val_hiP c p (fun s => decide ¬ RTied U E s) (fun s x σ z lb H t y => decide_eq_true ⟨t, fun g => of_decide_eq_true y (Ft.tied_fit H g)⟩)
    ((A E).map fun _ => ()) {} ({}, {}) {} (En.z0 cap) (fun _ => none) (En.rinv0 _) ⟨fun _ m => (nomatch m), fun _ _ _ _ _ m => nomatch m⟩ fun _ => rfl
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans a (Rat.le_trans (hiP_mid c p _ {} (En.z0 cap) _ [] ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩)
    (Rat.le_trans (b2 (iw0 cap) _ [] fun _ => rfl) (Rat.le_trans (c2 _ (stB c) _ (payP p) (fun r => ind (G ((r.1, r.2.1.1, r.2.2), r.2.1.2.1)))
      (fun a t tb tb' g => ind_imp fun y => ⟨y.1.mono g, y.2⟩) (fun a t tb tt g => ind_imp fun y => ⟨y.1.rows g, y.2⟩) fun _ => ind_nonneg _)
      (Rat.le_trans (le_of_eq' (ext_ctrlL c B' _ _ _ _)) (Rat.le_trans (lazy_eqP c B' G) (W.both_le B' _ c1 G fun _ => of_decide_eq_true)))))))
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  unfold rprog runtied
  rw [← via_unit _ (A E) _ fun t => if Borne U t then .ret (decide ¬ RTied U E t) else .ret false]
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact (i1 _).trans (E_run_bind ..)
end E2E.RO
