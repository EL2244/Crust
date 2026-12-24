import Sylvanite.Spec.Leak.QRedSim
import Sylvanite.Proof.Math.Leak.QSharpKit
import Sylvanite.Proof.Math.Leak.QExtraMain
import Sylvanite.Proof.Math.Quantum.StopClaims
/-!
Lemmas for pseudorandomness and guessing with leakage: the thin outer simulator, the chance that KeyGen fails, and the
quantities `Sums`, `fourL` and `madeL` of the search that stops, with bounds on `fourL`.
-/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting

theorem Retell.priced {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type} {M : Reg Q}
    (ρ : Retell Q R Leak Leak') {X : QSim R R' M Leak} {w a p c} (h : X.Priced w a p)
    (hl : ∀ r t m, (ρ.look r t m).Cost (fun q => p (.inl q)) c) :
    (ρ.sim X).Priced w a fun q => p q + match q with | .inr (.permit ..) => c | _ => 0 where
  wake _ := (h.wake _).map _
  query _ _ := (h.query ..).map _
  call q s := by
    refine (Cost.sim h.call ?_ _).map _
    rcases q with q | q
    · exact (Cost.ask _).map _
    cases q
    case permit =>
      exact Cost.bind' (Cost.subst (fun q => Cost.ask (w := p) (Sum.inl q)) (ρ.cost_looked hl ..))
        (fun _ => (Cost.ask _).map _) (add_comm ..).le
    all_goals exact (Cost.ask _).map _

namespace QPrfL
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {α : Type}

theorem tell_str (u) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) :
    (retell T.W).tell [] (slimL L T u (T.str B)) = T.str (newKeys u >>= restSL L T B) := by
  have hf : ∀ {β} (c : Comp (TQ C N) (TR C N) β), c.Cost Quantum.wStr 0 → ∀ t : Unit,
      (hon c : (T.qmodel M).Prog β).sim (fun x (t : Unit) => (·, t) <$> upOp _ x) t =
        (·, t) <$> (hon c : (qrom (TR C N) (regS C N M)).Prog β) := fun c _ _ =>
    (sim_unit ..).trans (congrArg _ ((subst_subst ..).trans rfl))
  have a := liftT_slim (M := T.qmodel M) (M₁ := qrom (TR C N) (regS C N M))
    (f := fun x (t : Unit) => (·, t) <$> upOp _ x) (freePublicL L T) hf u B ()
  have b := Retell.liftT_tell (retell T.W) (M := T.qmodel M) (M₁ := qrom (TR C N) (regS C N M))
    (f := fun x (t : Unit) => (·, t) <$> upOp _ x) (fun _ _ _ => free_afterTag T ..) hf []
    (slimL L T u B) ()
  rw [a, liftT_str, liftT_str] at b
  exact b.symm.trans (congrArg T.str (Retell.tell_newKeys ..))

section
variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  {X₀ : QSim (TR C N) R' (regS C N M) ℕ} {u : ℕ}

theorem thinOuterL_steady (hX : X₀.Steady) : (thinOuterL L T u X₀).Steady := by
  have h := QSim.Steady.extend (Retell.steady (retell T.W) hX) (T.SL L) (T.LL L) (T.XL L) (T.EL L) u
  rintro (q | q) s hq
  exacts [h (.inl (.inl q)) s (by simp), h (.inr q) s (by simpa using hq)]

theorem ideal_thinL (hX : X₀.Steady) {A : (Qrom M).Adv Srv (Srv.Ans Shown) α} (hu : Calls A Srv.wKey u) :
    ((T.SL L).lower T.β.lower).ideal (thinOuterL L T u X₀).simulator A =
      T.sch.ideal X₀.simulator (T.str (newKeys u >>= restSL L T (upA T.β.lower askStr A))) := by
  rw [thinOuterL, ideal_onStr, ideal_strSim, ideal_extend _ _ _ _ (Retell.steady _ hX)
    (calls_upStr _ hu.upA), Retell.ideal_sim (S := T.sch) (S' := T.SL L) _ rfl rfl rfl hX]
  exact congrArg _ (tell_str u _)
end

theorem fail_leK (hm : Makes L T) (u : ℕ) {ε}
    (h : Pr (T.model.run (hon (typK L T).make)) (·.2 = none) ≤ ε) :
    Pr (phaseK L T u) (fun o => failed u o.1 ≠ []) ≤ u * ε := by
  refine le_trans ?_ ((Scheme.keys_none (S := typK L T) T.pointwise u).trans (mul_le_mul_right h _))
  rw [← phaseK_fst hm]
  erw [Privacy.Pr_map]
  refine Privacy.Pr_mono _ fun o ho hf => ?_
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hf
  have hl : j.1 < o.1.length := (phaseK_support hm o ho).1.symm ▸ j.2
  refine ⟨o.1[j.1], List.getElem_mem _, ?_⟩
  have : o.1[j.1].2 = none := by
    simpa [QPrf.key?, List.getElem?_eq_getElem hl] using (List.mem_filter.1 hj).2
  exact this

variable {kept : Kept C N} (κ : T.PrfKit) [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ}

variable (L K) in
/-- The search that stops at one of `m` places is bounded through `x`, which stands for the advantage of a
reduction. -/
def Sums (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) (l : ℕ) (two : Bool) (m : ℕ+)
    (x : ℝ≥0∞) : Prop :=
  rt (Ex (phaseK L T (u + 1)) (sumP T (standIn κ.π) (κ.X (u + 1)) (restL L T B) two m)) ≤ rt (u + 1 : ℕ) *
    (rt (K * (x + ((if two then (l : ℝ≥0∞) / (m : ℕ) else 1) + 1) / 2 ^ num(level))) + rekeying (u + 1) l)

variable (L) in
noncomputable abbrev fourL (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) (W : α → Prop) : ℝ≥0∞ :=
  okValK L T (standIn κ.π) (κ.X (u + 1)) (κ.points _) (restL L T B) W

variable (L) in
open Classical in
/-- `fourL` on the runs in which all keys were made, with distinct ids. -/
noncomputable def madeL (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) (W : α → Prop) : ℝ≥0∞ :=
  Ex (phaseK L T (u + 1)) fun o => if Distinct (u + 1) o.1 ∧ failed (u + 1) o.1 = [] then
    Ex (PMF.uniformOfFintype _) fun Z => val4Z T (κ.X (u + 1)) (parK L T (standIn κ.π) (κ.points _))
      (restL L T B) o.1 (fun r => if (κ.X (u + 1)).ok r.2 ∧ W r.1 then 1 else 0) Z o.2 else 0

theorem fourL_le_made {u} (hf : Pr (phaseK L T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) ≤
      (u + 1 : ℕ) * (1 / 2 ^ 230)) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) (W) :
    rt (fourL L κ u B W) ≤ rt (madeL L κ u B W) + rt (u + 1 : ℕ) / 2 ^ 115 := by
  classical
  have a : fourL L κ u B W ≤ madeL L κ u B W +
      Pr (phaseK L T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) := by
    rw [pr_eq_ex, madeL, ← ex_add]
    refine ex_mono _ fun o _ => ?_
    by_cases e : failed (u + 1) o.1 = []
    · simp only [e, and_true]; exact le_self_add
    · refine le_add_left (le_trans ?_ (if_pos e).ge)
      split_ifs
      · exact ex_le_of_le _ fun Z _ => ex_le_of_le _ fun _ _ => by
          beta_reduce; split_ifs <;> simp
      · exact bot_le
  refine (rt_mono a).trans ((rt_add_le ..).trans (add_le_add le_rfl ?_))
  refine (rt_le_pow (rt (u + 1 : ℕ)) 1 230 115 0 (hf.trans_eq ?_) (by norm_num) rfl).trans_eq
    (div_eq_mul_inv ..).symm
  rw [rt_sq, one_mul, one_div]

variable (ho : OuterL L T b) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv) (hy : KeyHyp L T kept)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))

include hX in
theorem fourL_le {u} (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α)
    (hA : ∀ m, Calls (restL L T B m) Srv.wFat 0) (W) : fourL L κ u B W ≤
      Pr ((typK L T).ideal (innerL L κ M (u + 1)).simulator (newKeys (u + 1) >>= restL L T B)) W := by
  refine le_trans ?_ (ideal_ge_V (V := parK L T (standIn κ.π) (κ.points _)) (κ.phys _) (hX _)
    (fun _ => rfl) hA W)
  have kv : ∀ n, keysV (parK L T (standIn κ.π) (κ.points (u + 1))) n = iter (mkK L T) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [keysV, ih]; rfl
  rw [kv]
  refine ex_mono _ fun o _ => ?_
  split_ifs
  · rw [← val4_eq]
    refine ex_mono _ fun r _ => ?_
    beta_reduce
    split_ifs with a b c
    exacts [le_rfl, (c b.2).elim, bot_le, le_rfl, le_rfl]
  · exact bot_le

end QPrfL
end Sylvanite.Final
