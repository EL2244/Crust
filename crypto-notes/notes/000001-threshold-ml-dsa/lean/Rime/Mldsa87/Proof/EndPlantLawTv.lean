import Rime.Mldsa87.Proof.EndPlantDefs
import Rime.Mldsa87.Proof.EndPlantWorld
import Rime.Mldsa87.Proof.ToolTv
import Rime.Proof.Box.RenyiEach
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open Rime.Core (each_bind each_pmf_map unif_each)
open scoped ENNReal
variable {α β γ δ : Type}

theorem each_mix {n : ℕ} (P : PMF α) (S : Fin n → Prop) :
    ((each n fun _ => P).bind fun x => (each n fun _ => P).map fun y k => if S k then y k else x k) = each n fun _ => P := by
  have one (k : Fin n) : (P.bind fun x => P.map fun y => if S k then y else x) = P := by
    by_cases h : S k
    · simp only [h, if_true, PMF.bind_const]; exact PMF.map_id P
    · simp only [h, if_false]
      exact (congrArg P.bind (funext fun x => PMF.map_const P x)).trans (PMF.bind_pure P)
  refine Eq.trans ?_ (congrArg (each n) (funext one))
  rw [each_bind]
  exact congrArg _ (funext fun x => (each_pmf_map (fun _ => P) fun k y => if S k then y else x k).symm)
theorem swap_three (p : PMF α) (q : PMF β) (r : PMF γ) (F : α → β → γ → PMF δ) :
    (p.bind fun x => q.bind fun y => r.bind fun z => F x y z) = q.bind fun y => r.bind fun z => p.bind fun x => F x y z := by
  rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
theorem tv_same_le (p : PMF α) (K K' : α → PMF β) {e : ℝ≥0∞} (h : ∀ a, tv (K a) (K' a) ≤ e) : tv (p.bind K) (p.bind K') ≤ e :=
  (tv_bind_le p p K K' h).trans_eq (by rw [tv_self, zero_add])

variable {ρ : Row} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (d : Data ρ) (k : Fin ρ.K)
abbrev Att (ρ : Row) := Digits ρ × Offsets × Option (Option Pair)
def lateOne (ch : Option Challenge) : PMF (Att ρ) := (unif (Digits ρ × Offsets)).bind fun s => (Constants.coin O.φ).bind fun f =>
  (ch.elim (pure 0) fun c => d.law O k s.1 c).map fun Z => (s.1, s.2, ch.map fun _ => if f then none else some Z)
def openOne (ch : Option Challenge) : PMF (Att ρ) := (unif (Digits ρ × Offsets)).bind fun s => (unif Cn).map fun r =>
  let op := ch.map fun c => O.sum d.A #d.a.H c d.a.e (d.offset k c) (d.a.d k) r
  (op.elim s.1 (·.1), s.2, op.map (·.2))
theorem lateOne_none : lateOne O d k none = openOne O d k none := by
  refine congrArg _ (funext fun s => ?_)
  exact ((congrArg _ (funext fun _ => PMF.map_const _ (s.1, s.2, none))).trans (PMF.bind_const _ _)).trans
    (PMF.map_const _ (s.1, s.2, none)).symm
theorem lateOne_some (c : Challenge) : lateOne O d k (some c) = (unif Offsets).bind fun y =>
    (Lat.late (sumLaw ρ #d.a.H c d.a.e) (O.cell d.A (d.offset k c)) O.φ (d.a.d k)).map fun x => (x.1, y, some x.2) := by
  unfold lateOne
  rw [unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun y => ?_)
  rw [Lat.late, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [Tok.mix, PMF.map_bind]
  refine congrArg _ (funext fun f => ?_)
  cases f
  · rw [if_neg Bool.false_ne_true, PMF.map_comp]; rfl
  · rw [if_pos rfl, PMF.pure_map]; exact PMF.map_const _ (u, y, some none)
theorem openOne_some (c : Challenge) : openOne O d k (some c) = (unif Offsets).bind fun y =>
    ((unif Cn).map (O.sum d.A #d.a.H c d.a.e (d.offset k c) (d.a.d k))).map fun x => (x.1, y, some x.2) := by
  unfold openOne
  rw [unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  refine Eq.trans ?_ (PMF.bind_const (unif (Digits ρ)) _)
  refine congrArg _ (funext fun u => congrArg _ (funext fun y => ?_))
  rw [PMF.map_comp]; rfl
theorem tv_le_farSum (h : Fit O d) {c : Challenge} (hc : admissible ρ.filt c) :
    tv (Lat.late (sumLaw ρ #d.a.H c d.a.e) (O.cell d.A (d.offset k c)) O.φ (d.a.d k))
      ((unif Cn).map (O.sum d.A #d.a.H c d.a.e (d.offset k c) (d.a.d k))) ≤ .ofReal O.farSum := by
  unfold Opener.farSum
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => tv_le_one _ _))]
  exact le_iSup_of_le d.A (le_iSup_of_le (d.a.d k) (le_iSup_of_le (#d.a.H) (le_iSup_of_le c (le_iSup_of_le d.a.e
    (le_iSup_of_le (d.offset k c) (le_iSup_of_le ⟨h.1, h.2.2.2.2 k, card_pos.2 ⟨_, h.2.2.1⟩, h.2.2.2.1, hc⟩ le_rfl))))))
theorem tv_one (h : Fit O d) {ch : Option Challenge} (hc : ∀ c ∈ ch, admissible ρ.filt c) :
    tv (lateOne O d k ch) (openOne O d k ch) ≤ .ofReal O.farSum := by
  cases ch with
  | none => rw [lateOne_none, tv_self]; exact zero_le
  | some c =>
    rw [lateOne_some, openOne_some]
    exact tv_same_le _ _ _ fun _ => (tv_map _ _ _).trans (tv_le_farSum O d k h (hc c rfl))
theorem chal_admissible {base : Bytes → Out} {c : Coins ρ} {o : Fin ρ.K → Out} :
    ∀ ch ∈ chal d base c o k, admissible ρ.filt ch := by
  intro ch h
  unfold chal challenge at h
  split_ifs at h with a e
  · exact Option.some.inj (Option.mem_def.1 h) ▸ e
  · exact (Option.not_mem_none _ h).elim
  · exact (Option.not_mem_none _ h).elim
variable {T : ℕ} (a : Place ρ T)
def gather (c : Coins ρ) (o : Fin ρ.K → Out) (v : Fin ρ.K → Att ρ) : EntV ρ :=
  (fun k => (v k).1, fun k => (v k).2.1, c, o, fun k => (v k).2.2)
theorem lateLaw_eq : lateLaw O a = (unif (Coins ρ)).bind fun c => (unif (Fin ρ.K → Out)).bind fun o =>
    (each ρ.K fun k => lateOne O a.2.1 k (chalW a.1 a.2.1 c o k)).map (gather c o) := by
  refine (swap_three _ _ _ _).trans (congrArg _ (funext fun c => congrArg _ (funext fun o => ?_)))
  unfold lateOne
  rw [each_bind, PMF.map_bind, ← unif_each]
  refine congrArg₂ PMF.bind (unif_inst _ _ _ _) (funext fun s => ?_)
  rw [each_bind, PMF.map_bind]
  refine congrArg _ (funext fun fl => ?_)
  rw [each_pmf_map, PMF.map_comp]
  rfl
theorem openLaw_eq : openLaw O a = (unif (Coins ρ)).bind fun c => (unif (Fin ρ.K → Out)).bind fun o =>
    (each ρ.K fun k => openOne O a.2.1 k (chalW a.1 a.2.1 c o k)).map (gather c o) := by
  refine (swap_three _ _ _ _).trans (congrArg _ (funext fun c => congrArg _ (funext fun o => ?_)))
  unfold openOne
  rw [each_bind, PMF.map_bind, ← unif_each]
  refine congrArg₂ PMF.bind (unif_inst _ _ _ _) (funext fun s => ?_)
  rw [each_pmf_map, PMF.map_comp, ← unif_each]
  exact congrArg₂ PMF.map rfl (unif_inst _ _ _ _)
theorem tv_laws (h : Fit O a.2.1) : tv (lateLaw O a) (openLaw O a) ≤ .ofReal (ρ.K * O.farSum) := by
  rw [lateLaw_eq, openLaw_eq]
  refine tv_same_le _ _ _ fun c => tv_same_le _ _ _ fun o => (tv_map _ _ _).trans ((tv_each _ _ _).trans ?_)
  refine (sum_le_sum fun k _ => tv_one O a.2.1 k h (chal_admissible a.2.1 k)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
end Rime.Mldsa87.Ideal
