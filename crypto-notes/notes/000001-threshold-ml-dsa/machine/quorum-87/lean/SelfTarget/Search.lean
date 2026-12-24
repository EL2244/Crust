import SelfTarget.Real
import SelfTarget.PayDeg
import SelfTarget.SearchA
import SelfTarget.Numbers
/-! The search for a value of H whose stream runs out. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)
variable {X : Type} {q : Nat} {β : Rat}

attribute [local irreducible] MM.FinT.elems Fills
theorem pay_pv' (y0 : Y) (T : Prog Bytes Y Sol) (w : Sol → Y → Rat) : Large fun zs =>
    pay T w = (tabs (univ Y) y0 zs).E fun h => pv h (fun x => w x (h (input x))) T :=
  (run_large fullY y0 (T.bind fun x => .ask (input x) fun y => .ret (x, y))).imp fun _ _ a => by
    have b := a fun r => w r.1 r.2
    simp only [Prog.E_run_bind, Prog.run, Dist.E_bind, Dist.E_pure, Br.pv_bind'] at b
    exact b
theorem pay_ev' (y0 : Y) {R : Reg X Y} (inH : X → Option Bytes) (T : QP R X Y Sol) (w : Sol → Y → Rat) :
    Large fun zs : List (Bytes ⊕ X) => pay (((T.den id).via (spare inH) []).map (·.1)) w =
      (tabs (univ Y) y0 zs).E fun h => ev (fun p => h (keyOf inH p)) (fun x => w x (h (.inl (input x)))) T R.v0 :=
  (run_large fullY y0 (((T.den id).mapQ (keyOf inH)).bind fun x => .ask (.inl (input x)) fun y => .ret (x, y))).imp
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
theorem pay_one (T : Prog Bytes Y Sol) {bad : Y → Bool} {c : Rat} (hc : 1 ≤ c) (h : ¬ ∃ v, bad v = false) (hb : (unifT Y).Pr bad ≤ β) :
    pay T (fun _ y => ind (bad y)) ≤ c * β := by
  have a := all_bad fullY (fun _ => 0) (fun v => by cases e : bad v; exact absurd ⟨v, e⟩ h; rfl) hb
  have b := (pay_test T (w := fun _ y => ind (bad y)) fun _ _ => ⟨ind_nonneg _, ind_le_one _⟩).2
  have d := mul_le_mul' hc a zero_le_one' zero_le_one'
  rw [Rat.mul_one] at d
  exact Rat.le_trans b d
theorem pay_rareC {T : Prog Bytes Y Sol} (h : T.Budget (fun _ => 1) q) (bad : Y → Bool) (hb : (unifT Y).Pr bad ≤ β) :
    pay T (fun _ y => ind (bad y)) ≤ (q + 1) * β := by
  by_cases g : ∃ v, bad v = false
  · obtain ⟨v, hv⟩ := g
    obtain ⟨zs, -, e⟩ := (pay_pv' v T fun _ y => ind (bad y)).some
    exact e ▸ pv_rare hb hv h input zs
  · exact pay_one T (by have : (0 : Rat) ≤ q := Rat.natCast_nonneg; grind) g hb
theorem pay_rareQ {R : Reg X Y} {T : QP R X Y Sol} (h : T.Budget (fun _ => 1) 1 q) (inH : X → Option Bytes) (bad : Y → Bool)
    (hb : (unifT Y).Pr bad ≤ β) :
    pay (((T.den id).via (spare inH) []).map (·.1)) (fun _ y => ind (bad y)) ≤ 4 * (2 * (q : Rat) + 1) ^ 2 * β := by
  by_cases g : ∃ v, bad v = false
  · obtain ⟨v, hv⟩ := g
    obtain ⟨zs, -, e⟩ := (pay_ev' v inH T fun _ y => ind (bad y)).some
    exact e ▸ ev_rare fullY hb hv (keyOf inH) h (fun x => .inl (input x)) zs
  · refine pay_one _ ?_ g hb
    have a : (1 : Rat) ≤ 2 * (q : Rat) + 1 := by have : (0 : Rat) ≤ q := Rat.natCast_nonneg; grind
    have := one_le_pow a 2
    grind
theorem short_mean : ((unifT Sb).E fun sb => (unifT Y).Pr fun y => decide (¬ Fills (sb (cut y)))) ≤ 1 / 2 ^ 528 := by
  unfold Dist.Pr
  rw [Dist.E_comm]
  exact Dist.E_le_const _ (by decide +kernel) fun y _ =>
    Rat.le_trans (le_of_eq' (mean_at (cut y) fun s : Str => ind (decide (¬ Fills s)))) out_rare
end Threshold.Target
