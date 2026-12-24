import Model.AX.BoxJ
import Model.AK.Stmt
/-! The hop from boxJ to boxI, with the further calls. -/
namespace E2E.AX.BJ
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

noncomputable def guard (cd : Codec) (s : XH K) (q : BQX K) : XP K (BAX K × XH K) :=
  if FairX cd s q then .ask q fun a => .ret (a, (q, a) :: s) else Prog.fail
noncomputable def VX (cd : Codec) (bx : ISt K → BQ K → KP K (BA K × ISt K)) (nk cm : Nat) (T : XP K Bool) (h : XH K) (x : ISt K × KX K) : Rat :=
  ((T.via (guard cd) h).run (xstep bx nk cm) x).E fun y => ind y.1.1
noncomputable def VL (cd : Codec) (nk cm : Nat) : XP K Bool → XH K → Lg K → RS K → Rat
  | .ret b, _, _, _ => ind b
  | .ask q f, h, l, r => if FairX cd h q then stepL cd nk cm q (fun a => VL cd nk cm (f a) ((q, a) :: h)) l r else 0
  | .coin d f, h, l, r => d.E fun b => VL cd nk cm (f b) h l r
variable {bx : ISt K → BQ K → KP K (BA K × ISt K)}
theorem VX_ask (q : BQX K) (f : BAX K → XP K Bool) (h x) : VX cd bx nk cm (.ask q f) h x =
    if FairX cd h q then (xstep bx nk cm x q).E fun y => VX cd bx nk cm (f y.1) ((q, y.1) :: h) y.2 else 0 := by
  unfold VX; rw [Prog.via, Prog.E_run_bind, guard]
  split
  · simp only [Prog.run, E_bind, E_pure]
  · exact E_fail ..
theorem VX_nn (T : XP K Bool) (h x) : 0 ≤ VX cd bx nk cm T h x := E_nonneg _ fun _ => ind_nonneg _
theorem VX_le (T : XP K Bool) (h x) : VX cd bx nk cm T h x ≤ 1 := E_le_const _ (by decide) fun _ _ => ind_le_one _
theorem VX_out (T : XP K Bool) : ((fairX cd T).out (boxX bx nk cm)).Pr id = VX cd bx nk cm T [] ({}, {}, []) := by
  unfold Dist.Pr Prog.out fairX
  rw [E_map, E_bind]
  exact (E_pure _ _).trans (Prog.E_run_map ..)
theorem fn_VL (T : XP K Bool) : ∀ h l, Fn (VL cd nk cm T h l) := by
  induction T with
  | ret b => exact fun _ _ => ⟨fun _ _ _ => rfl, fun _ => ind_nonneg _, fun _ => ind_le_one _⟩
  | coin d f ih => exact fun h l => ⟨fun r r' e => E_congr _ fun b => (ih b h l).resp r r' e, fun r => E_nonneg _ fun b => (ih b h l).nn r,
      fun r => E_le_const _ (by decide) fun b _ => (ih b h l).le r⟩
  | ask q f ih =>
    intro h l
    by_cases c : FairX cd h q
    · rw [show VL cd nk cm (.ask q f) h l = stepL cd nk cm q (fun a => VL cd nk cm (f a) ((q, a) :: h)) l from funext fun _ => if_pos c]
      exact fn_stepL (fun a => ih a _) q l
    · rw [show VL cd nk cm (.ask q f) h l = fun _ => 0 from funext fun _ => if_neg c]
      exact ⟨fun _ _ _ => rfl, fun _ => Rat.le_refl, fun _ => by decide⟩
theorem VX_le_VL (T : XP K Bool) : ∀ h l (r : RS K), VX cd (boxJ cd) nk cm T h (r.1, r.2, l) ≤ VL cd nk cm T h l r := by
  induction T with
  | ret b => intro h l r; simp only [VX, Prog.via, Prog.run, E_pure]; exact Rat.le_refl
  | coin d f ih => intro h l r; simp only [VX, Prog.via, Prog.run, E_bind]; exact E_mono _ fun b => ih b h l r
  | ask q f ih =>
    intro h l r
    rw [VX_ask, VL]; split
    · have a : (xstep (boxJ cd) nk cm (r.1, r.2, l) q).E (fun y => VX cd (boxJ cd) nk cm (f y.1) ((q, y.1) :: h) y.2) ≤
          (xstep (boxJ cd) nk cm (r.1, r.2, l) q).E fun y => VL cd nk cm (f y.1) ((q, y.1) :: h) y.2.2.2 (y.2.1, y.2.2.1) :=
        E_mono _ fun y => ih y.1 _ y.2.2.2 (y.2.1, y.2.2.1)
      cases q <;> first | exact a | skip
      unfold stepL; dsimp only; split
      · next v e => rw [X_open_val _ _ _ _ _ e]; exact ih _ _ l r
      · exact E_le_const _ (by decide) fun _ _ => VX_le ..
    · exact Rat.le_refl

def costX (γ : Rat) (N M : Nat) (q : BQX K) : Rat := callX q * cA N M + ownX q * cO γ N + checkX q * w256
theorem ar_one {a b u w x : Rat} (ha : 0 ≤ a) (hu : 0 ≤ u) (h : x ≤ b + 2 * u) : x ≤ (1 : Nat) * a + (1 : Nat) * (b + 2 * u) + (0 : Nat) * w := by
  rw [show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl]; grind
theorem ar_nil {a b w : Rat} : 0 ≤ (0 : Nat) * a + (0 : Nat) * b + (0 : Nat) * w := by
  rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
theorem ar_le {b u : Rat} (hu : 0 ≤ u) : b ≤ b + 2 * u := by grind
theorem step_allX {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) {q : BQX K} {h s g k l c o N M F X B}
    (C : CtxX cd h s g k c o N M q F X B) : GoalX cd nk cm s g k l q F X B (costX γ N M q) := by
  have z := Rat.mul_nonneg (cast_nn N hγ) w256_nn
  have w : ∀ {x : Nat → Rat}, StX q x → x N ≤ costX γ N M q → GoalX cd nk cm s g k l q F X B (costX γ N M q) := fun a b =>
    Rat.le_trans (a cd nk cm h s g k l c o N M F X B C) (Rat.add_le_add_left.2 b)
  have p := stPush (K := K)
  cases q with
  | q x =>
    rcases enc_or x with e | ⟨cv, tk, i, j, p, rfl⟩
    · exact st_q hK hγ e C
    · exact w (stEnc δ γ hK hγ cv tk i j p) (ar_one cA_nn z Rat.le_refl)
  | pad => exact w p.1 (ar_one cA_nn z (ar_le z))
  | give v => exact w (p.2.1 v) (ar_one cA_nn z (ar_le z))
  | dup a => exact w (p.2.2.1 a) (ar_one cA_nn z (ar_le z))
  | «open» a => exact w (p.2.2.2.1 a) (ar_one cA_nn z (ar_le z))
  | plant sv tk i j e m => exact w (p.2.2.2.2 sv tk i j e m) (ar_one cA_nn z (ar_le z))
  | trees => exact w st_trees ar_nil
  | key p => exact w (st_key p) ar_nil
  | log => exact w st_log ar_nil

theorem run_leX {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (N M : Nat) (T : XP K Bool) :
    ∀ h s g k l c o a b d, Full cd (baseX h) s g k c o → T.Budget ownX a → T.Budget checkX b → T.Budget callX d → c + d ≤ N → o + a ≤ M →
      U s g k (VL cd nk cm T h l) ≤ VX cd (boxI cd true) nk cm T h (s, k, l) + (d * cA N M + a * cO γ N + b * w256) := by
  have z2 : 0 ≤ cO γ N := Rat.add_nonneg cB_nn (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (cast_nn N hγ) w256_nn))
  have nn : ∀ a b d : Nat, 0 ≤ (d : Rat) * cA N M + a * cO γ N + b * w256 := fun a b d =>
    Rat.add_nonneg (Rat.add_nonneg (cast_nn d cA_nn) (cast_nn a z2)) (cast_nn b w256_nn)
  induction T with
  | ret x =>
    intro h s g k l c o a b d _ _ _ _ _ _
    have h2 : VX cd (boxI cd true) nk cm (.ret x) h (s, k, l) = ind x := by simp only [VX, Prog.via, Prog.run, E_pure]
    rw [h2]
    exact Rat.le_trans (U_le_const (ind_nonneg x) fun _ => Rat.le_refl)
      (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (add_le' Rat.le_refl (nn a b d)))
  | coin D f ih =>
    intro h s g k l c o a b d H ha hb hd hc he
    have h2 : VX cd (boxI cd true) nk cm (.coin D f) h (s, k, l) = D.E fun x => VX cd (boxI cd true) nk cm (f x) h (s, k, l) := by
      simp only [VX, Prog.via, Prog.run, E_bind]
    rw [h2]
    exact Rat.le_trans (U_coin D fun x => fn_VL (f x) h l)
      (E_le_add D (nn a b d) fun x hx => ih x h s g k l c o a b d H (ha x hx) (hb x hx) (hd x hx) hc he)
  | ask q f ih =>
    intro h s g k l c o a b d H ha hb hd hc he
    by_cases hf : FairX cd h q
    · have a1 := ha.1; have b1 := hb.1; have d1 := hd.1
      have h2 := step_allX (nk := nk) (cm := cm) (N := N) (M := M) (l := l) hK hγ (F := fun x => VL cd nk cm (f x) ((q, x) :: h))
        (X := fun y => VX cd (boxI cd true) nk cm (f y.1) ((q, y.1) :: h) y.2)
        ⟨H, fun x => fn_VL _ _, fun _ => VX_nn _ _ _, nn (a - ownX q) (b - checkX q) (d - callX q), by omega, by omega, hf,
          fun x l' s' g' k' H' => ih x _ s' g' k' l' _ _ _ _ _ H' (ha.2 x) (hb.2 x) (hd.2 x) (by omega) (by omega)⟩
      rw [show VL cd nk cm (.ask q f) h l = stepL cd nk cm q (fun a => VL cd nk cm (f a) ((q, a) :: h)) l from funext fun _ => if_pos hf,
        VX_ask, if_pos hf]
      have c1 : (a : Rat) = (a - ownX q : Nat) + ownX q := by rw [← Rat.natCast_add]; congr 1; omega
      have c2 : (b : Rat) = (b - checkX q : Nat) + checkX q := by rw [← Rat.natCast_add]; congr 1; omega
      have c3 : (d : Rat) = (d - callX q : Nat) + callX q := by rw [← Rat.natCast_add]; congr 1; omega
      exact Rat.le_trans h2 (le_of_eq' (ar_run c1 c2 c3))
    · exact Rat.le_trans (U_le_const Rat.le_refl fun r => le_of_eq' (if_neg hf)) (Rat.add_nonneg (VX_nn _ _ _) (nn a b d))

end E2E.AX.BJ

namespace E2E.AX
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK BJ
theorem hopBoxX (K : Kem1) : StmtBoxX K := by
  intro cd δ γ hK nk cm nc m n T hc hm hn
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := exists_supp' hK.gen_mass
    obtain ⟨r, _⟩ := exists_supp' (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : Full (K := K) cd [] {} { cd := cd } {} 0 0 :=
    ⟨⟨by simp, by simp, by simp, by simp, by simp [look], by simp, by simp [look], by simp [look], by simp, by simp, by simp, by simp,
      by simp, fun _ _ _ _ _ _ _ w => (nomatch w.1)⟩, fun _ _ _ _ _ w => (nomatch w.1), rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [kindAt, makers], rfl, by simp, by simp [Car],
      by simp [makers]⟩
  have h1 := run_leX (nk := nk) (cm := cm) hK hγ n m T [] {} { cd := cd } {} [] 0 0 m nc n H hm hc hn (by omega) (by omega)
  have h2 : VL cd nk cm T [] [] ({}, {}) ≤ U {} { cd := cd } {} (VL cd nk cm T [] []) := by
    show _ ≤ (Dist.pure _).E _
    rw [E_pure]
    exact Vg_ge (fn_VL T [] []) ⟨by simp, by simp, by simp⟩
      ⟨rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, rfl, fun x => by
        split
        · rename_i t; exact (ent_none rfl (tree_not_vk t) (by simp)).symm
        · rfl, fun _ => rfl, rfl, rfl, rfl⟩
  rw [VX_out, VX_out]
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans (VX_le_VL T [] [] ({}, {})) (Rat.le_trans h2 h1))) ?_
  rw [Rat.add_assoc]; exact Rat.add_le_add_left.2 (δBox_ge' hγ nc m n)
end E2E.AX
