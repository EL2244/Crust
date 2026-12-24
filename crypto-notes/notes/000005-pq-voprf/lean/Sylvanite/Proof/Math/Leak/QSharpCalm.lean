import Sylvanite.Proof.Math.Leak.QSharpCore
import Sylvanite.Proof.Math.Leak.QSharpOuter
import Sylvanite.Proof.Math.Quantum.CalmTop
/-! Proof/Math/Quantum/CalmTop.lean for the parties with leakage. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

theorem Comp.Owes.unmap {Q α β : Type} {R : Q → Type} {w : ∀ q, R q → ℕ} {x : Comp Q R α} {f : α → β} {n}
    (h : Owes w (f <$> x) n) : Owes w x n := by
  have : ∀ t b, Owed w (f <$> x) t (fun _ => b) → Owed w x t fun _ => b := by
    clear h
    induction x with
    | pure a => exact fun _ _ h => h
    | query q k ih => exact fun t b h r => ih r _ _ (h r)
    | sample p k ih => exact fun t b h a => ih a _ _ (h a)
  exact fun t => this _ _ (h t)

namespace Final.QPrfL
open Quantum hiding hon
open Suite Suite.QPrf QPrf Model Scheme Bridge Seeding Function Leak Setting
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {α : Type} {c : ∀ q, (C.suite N).cl.R q → ℕ} {p v n : ℕ} {σ : Bytes → ℕ}

theorem pays_firstL {Q τ β : Type} {R : Q → Type} {w : ∀ q, R q → ℕ} {x : τ → Comp Q R (Words × Option β)}
    (h : ∀ t, Owes w (x t) p) (ts : List τ) : Owes w (firstL x ts) (ts.length * p) := by
  induction ts with
  | nil => exact .pure _
  | cons t ts ih =>
    refine ((h t).bind (m := ts.length * p) fun ⟨l, o⟩ => ?_).mono (by simp [add_mul, add_comm])
    cases o
    exacts [ih.map _, .pure _]

theorem pays_afterTag (r t n l) : Owes (clT c σ) (afterTag T.W r t n l) 0 := by
  unfold afterTag; split
  exacts [(pays_up (pays_lift (pays_hash _))).map _, .pure _]

theorem owing_tell {Q Leak Leak' : Type} {R : Q → Type} {M : Model Q R} (ρ : Retell Q R Leak Leak') {ν : ∀ q, R q → ℕ}
    (hc : ∀ r t n, Owes ν (ρ.look r t n) 0) {A : M.Adv Srv (Srv.Ans Leak') α} (h : Owing ν A n) (s) :
    Owing ν (ρ.tell s A) n := by
  refine Owes.map (Owing.wrap (w := fun _ => 0) (m := 0) (fun q s => ?_) h (Calls.zero _) s) _
  have k : ∀ q, Owing ν (srv q : M.Adv Srv (Srv.Ans Leak) _) 0 := fun _ _ _ => le_rfl
  have l : ∀ i t n, Owing ν (alone (hon (ρ.looked s i t n)) : M.Adv Srv (Srv.Ans Leak) _) 0 :=
    fun i t n => .hon (by
      unfold Retell.looked; cases (s.getD i ([], none)).2
      exacts [.pure _, (hc _ _ _).map _])
  cases q
  case value => exact Owes.bind (m := 0) (l _ _ _) fun _ => (k _).map _
  case check => exact Owes.bind (m := 0) (l _ _ _) fun _ => (k _).map _
  all_goals exact (k _).map _

variable (hL : L.Ok) (h : (C.suite N).cl.Spare c p v)
  (hp : ∀ st K w y r, Owes c (N.proveCl st K w y r) p)
include hL h hp

theorem stillsL : Stills (S := T.SL L) (T.LL L) (T.EL L) (clT c σ) (P.blindTries * p) v where
  validate _ _ := (pays_up ((pays_validate _ _).map _)).map _
  start k t l := by
    dsimp only [XL, Leak.clientSim]; split
    swap; · exact .pure _
    split_ifs
    · exact .pure _
    refine (pays_up (pays_lift (((pays_hash _).bind fun r => ?_).mono (zero_add _).le))).map _
    split
    swap; · exact .pure _
    intro t ts
    refine Owes.bind (m := 0) (pays_cl ((pays_firstL (p := p) (fun τ => Owes.map ?_ _) _).mono
      (by simp))) (fun _ => .pure _) t
    unfold attempt
    split
    swap; · exact .pure _
    dsimp only; split
    swap; · exact .pure _
    refine Owes.bind (m := 0) (Owes.unmap (hL.cl .. ▸ hp _ _ _ _ _)) fun o => ?_
    split <;> exact .pure _
  finish st r := ((Setting.stills (T := T) h).finish st r).map _
  reply st := (Setting.stills (T := T) h).reply st
  again pk t r y := (Owes.unmap ((Setting.stills (T := T) h).again pk t r y)).map _
  verdict _ _ _ _ _ := by
    dsimp only [LL, Leak.lastT]; split_ifs
    exacts [(pays_afterTag _ _ _ _).map _, .pure _]

theorem restL_owing {M : Reg Bytes} {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {qE qS}
    (hE : Calls B Srv.wEval qE) (hS : Calls B Srv.wSession qS) (hσ : Outweighs T c σ)
    (hB : Owing (clT c σ) B n) (m) :
    Owing (clT c) (restL L T B m) (n + (v * qE + (P.blindTries * p + v) * qS)) :=
  owing_tell _ (fun _ _ _ => pays_afterTag _ _ _ _) (slimRest_owing (stillsL hL h hp)
    (viaAdv_calls _ _ hE) (viaAdv_calls _ _ hS) (owing_hat h hσ hB) _) _

omit hL h hp
variable {M : Reg (TQ C N)} {u : ℕ} {d : (C.suite N).ServerKey}

open Classical in
/-- From the real game to extracted requests, with `w` reads of challenges and `j` query streams that pass the test. -/
theorem real_le_extracted_calmK (hm : Makes L T) {X : QExtractor C N u} {dl₀ cm₀ dl cm} {wm : (C.suite N).cl.Q → ℕ}
    {ps : ∀ q, (C.suite N).cl.R q → ℕ} {cc : ℕ} (hX : X.Sound (C.suite N).RelCl dl₀ cm₀)
    (hC : X.Calm wm ps cc dl cm) (h₁ : ∀ q, wm q ≤ 1) (h₂ : ∀ q r, ps q r ≤ 1) {A₁ : Rest M α}
    {qH qE qV w j : ℕ} (hA : Slimmed A₁ qH qE qV) (hw : ∀ m, Owing (clT fun q _ => wm q) (A₁ m) w)
    (hj : ∀ m, Owing (clT ps) (A₁ m) j) (E : α → Prop) :
    rt (Pr ((typK L T).fresh.real (newKeys u >>= A₁)) E) ≤
      rt (Ex (phaseK L T u) fun o => if Distinct u o.1 then
        Pr (realLaw (sks u d o.1) (advB T X d A₁ o.1 (secs u o.1)) o.2)
          (fun r => X.ok r.2 ∧ E r.1) else 0) + (dl (4 * w + cc * qE) (j + qE) qH qE + cm qH qE) +
      rt (Pr (phaseK L T u) fun o => ¬ Distinct u o.1) := by
  have hE : ∀ m, Calls (advV T (A₁ m)) Srv.wEval qE := fun m =>
    (toV C N).keep.calls ((lay C N).calls (hA.eval m) _) _
  let W : _ → ℝ≥0∞ := fun o : List (Made C N) × Log (Q₂ C N) (R₂ C N) => if Distinct u o.1 then
    Pr ((whole T (u := u) d A₁ o.1).run (prodH (C.suite N).cl.ro (ro (unif (R₂ C N)))) ([], o.2))
      (fun r => E r.1.1) else 0
  have h1 : Pr ((typK L T).fresh.real (newKeys u >>= A₁)) E ≤
      Ex (phaseK L T u) W + Pr (phaseK L T u) fun o => ¬ Distinct u o.1 := by
    refine (real_le_wholeK d hm A₁ hA.slim E).trans ?_
    rw [pr_eq_ex (phaseK L T u), ← ex_add]
    refine ex_mono _ fun o _ => ?_
    by_cases hd : Distinct u o.1
    · simp [W, hd]
    · simpa [W, hd] using Privacy.Pr_le_one _ _
  refine ((rt_mono h1).trans (rt_add_le _ _)).trans (add_le_add ?_ le_rfl)
  generalize e : dl _ _ qH qE = x
  rw [← rt_of_sq (x + cm qH qE), ← ex_const (phaseK L T u) (_ ^ 2)]
  refine rt_Ex_le _ fun o _ => ?_
  rw [rt_of_sq]
  simp only [W]
  split_ifs with hd
  swap; · exact le_self_add
  refine (hC _ _ _ (4 * w + cc * qE) (j + qE) qH qE ?_ ?_ ?_ ?_ (decSrv (sks u d o.1)) () o.2
    (fun r : α × Unit => E r.1)).trans ?_
  · refine Owes.cost ?_ (trans_owing (fun q _ => h₁ q) _ _ _ _ (advV_owing (hw _))
      (hE _) (fun _ _ => rfl) (fun _ _ => le_rfl) ?_ (fun _ _ => le_rfl)
      fun _ _ => rfl)
    · rintro ((I | _) | q | _ | (_ | _ | _))
      exacts [⟨(I.born (regV T M).init).support_nonempty.some.1⟩, ⟨()⟩, by cases q <;> infer_instance,
        ⟨true⟩, ⟨none⟩, ⟨none⟩, ⟨()⟩]
    · rintro (q | q) r
      exacts [Nat.le_mul_of_pos_left _ (by norm_num), le_rfl]
  · refine (trans_owing h₂ _ _ _ _ (advV_owing (hj _)) (hE _) (a := 1) (b := 1)
      (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) ?_ (fun _ _ => le_rfl) fun _ _ => rfl).mono (by omega)
    rintro (q | q) r
    exacts [(one_mul _).ge, le_rfl]
  · refine cost_trans T _ _ _ _ (b := 1) (cost_transC T _ _ _ _ _ (fun _ => 0) ?_ ?_ ?_) ?_
      (advV_hashes T (hA.hash _))
    any_goals (intros; exact le_rfl)
    rintro (q | q) <;> simp [ProofSys.wH]
  · refine cost_trans T _ _ _ _ (b := 0) (cost_transC T _ _ _ _ _ Srv.wEval ?_ ?_ ?_) ?_
      (advV_calls T (hA.eval _))
    all_goals (intros; exact le_rfl)
  rw [← add_assoc, e]
  refine add_le_add ((rt_add_le _ _).trans (add_le_add (rt_mono ?_) (rt_of_sq _).le)) le_rfl
  have h := out_congr_eval (L := o.2) (L' := o.2) fun H => (eval_map ..).trans
    (eval_extracted T (pos u o.1) (secs u o.1) (sks u d o.1) (o.2.overlay H) hX (sks_inj hd d)
      (advV T (A₁ (shown o.1))) (failed u o.1))
  refine le_of_eq_of_le ?_ (congrArg (Pr · fun r => X.ok r.2 ∧ E r.1) h).le
  simp only [Sylvanite.out, run_map, Privacy.Pr_map]

end Final.QPrfL
end Sylvanite
