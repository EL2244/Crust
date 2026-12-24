import Target.Split
import Target.RealA
/-! The values of both games as means over tables. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open Problems (Y Env Mat Sb Sol unifT matLaw flatT)
open FinSum (univ card)
open Modular (Fq)
variable {X : Type}

theorem fullOf (α : Type) [FinSum.FinT α] : Full (univ α) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem fullY : Full (univ Y) := fullOf Y
theorem pay_pv (T : Prog Bytes Y Sol) (w : Sol → Y → Rat) : Large fun zs =>
    pay T w = (tabs (univ Y) (fun _ => 0) zs).E fun h => pv h (fun x => w x (h (input x))) T :=
  (run_large fullY (fun _ => 0) (T.bind fun x => .ask (input x) fun y => .ret (x, y))).imp fun _ _ a => by
    have b := a fun r => w r.1 r.2
    simp only [Prog.E_run_bind, Prog.run, Dist.E_bind, Dist.E_pure, Br.pv_bind'] at b
    exact b
theorem pay_ev {R : Reg X Y} (inH : X → Option Bytes) (T : QP R X Y Sol) (w : Sol → Y → Rat) : Large fun zs : List (Bytes ⊕ X) =>
    pay (((T.den id).via (spare inH) []).map (·.1)) w =
      (tabs (univ Y) (fun _ => 0) zs).E fun h => ev (fun p => h (keyOf inH p)) (fun x => w x (h (.inl (input x)))) T R.v0 :=
  (run_large fullY (fun _ => 0) (((T.den id).mapQ (keyOf inH)).bind fun x => .ask (.inl (input x)) fun y => .ret (x, y))).imp
    fun _ _ a => by
      have b := a fun r => w r.1 r.2
      simp only [Prog.E_run_bind, Prog.run, Dist.E_bind, Dist.E_pure, Br.pv_bind', pv_mapQ, pv_den] at b
      refine Eq.trans ?_ b
      unfold pay
      rw [Prog.E_run_map]
      refine spare_run inH (T.den id) (f := fun r => (lazy (univ Y) r.2 (input r.1)).E fun s => w r.1 s.1) (fun x σ ρ e => ?_) [] [] []
        (fun _ => rfl) fun _ => rfl
      cases z : look σ (input x) with
      | some y => rw [E_lazy_some z, E_lazy_some ((e _).trans z)]
      | none => rw [E_lazy_none z, E_lazy_none ((e _).trans z)]
variable {ζ : Nat} (hζ : 1 ≤ ζ) (A : Wide)
include hζ
theorem wins_pv (T : Prog Pt Ball Sol) : Large fun gs => ((tabs (univ Ball) first gs).E fun γ =>
    pv γ (fun x => ind (decide (Good ζ (left A) (right A) (γ (point x.μ x.w1)).poly x))) T) ≤ wins ζ A (T.bind finish) := by
  unfold wins Prog.out Dist.Pr
  simp only [Dist.E_map, Dist.E_bind, Dist.E_pure, id]
  generalize hf : (fun x : (Nat → Int) × Octets => (Prog.ask (image A x.fst, x.snd) fun c => Prog.ret (decide
    ((∀ n < 256 * 16, (x.fst n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, x.fst (256 * 15 + j) = c.coef j)) : Prog Pt Ball Bool)) = f
  refine (run_large (fullOf Ball) first ((T.bind finish).bind f)).imp fun gs _ a => ?_
  rw [a ind]
  subst hf
  refine Dist.E_mono _ fun γ => ?_
  rw [Br.pv_bind', Br.pv_bind']
  refine pv_mono γ (fun x => ?_) T
  by_cases h : Good ζ (left A) (right A) (γ (point x.μ x.w1)).poly x
  · obtain ⟨e, h1, h2⟩ := finish_ok hζ h
    simp only [finish, pv, e]
    rw [decide_eq_true h, decide_eq_true ⟨h1, h2⟩]
  · rw [decide_eq_false h]
    exact (pv_test γ (fun _ => pv_test γ (test_ind id) _) _).1
theorem wins_ev {R : Reg Pt Ball} (T : QP R Pt Ball Sol) : Large fun gs => ((tabs (univ Ball) first gs).E fun γ =>
    ev γ (fun x => ind (decide (Good ζ (left A) (right A) (γ (point x.μ x.w1)).poly x))) T R.v0) ≤
      wins ζ A ((T.bind fun x => .ofProg (finish x)).den id) := by
  rw [QP.den_bind_ofProg]
  simpa only [pv_den] using wins_pv hζ A (T.den id)
end MlDsa.Target
