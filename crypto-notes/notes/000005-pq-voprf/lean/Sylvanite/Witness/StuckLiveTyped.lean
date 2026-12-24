import Sylvanite.Witness.StuckLive
import Sylvanite.Witness.PrfSylvanite
/-! The experiment of the stuck-generator witnesses, for Sylvanite, over typed hash queries. -/
open ENNReal
namespace Sylvanite.Witness.Pop1
open Final Final.Model Final.Scheme Privacy Witness.Live Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

theorem stuck_of_det {Q R α} {c : Comp Q R α} (h : c.Det) : stuck c = c := by
  induction h with
  | pure a => rfl
  | query q k _ ih => exact congrArg _ (funext ih)

theorem stuck_coin {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (ι : ∀ q, Comp Q' R' (R q)) (p : PMF β) (f : β → Comp Q R α)
    (h : ((f p.support_nonempty.some).subst ι).Det) :
    stuck ((coin p >>= f).subst ι) = (f p.support_nonempty.some).subst ι := stuck_of_det h

open Classical in
/-- KeyGen succeeds, and Blind with the seed r gives different requests for the two lists. -/
noncomputable def apart {S : Suite} (Z : Seeding S) (r : Z.Sd) (t : S.H.Tag) (x₀ x₁ : S.Inputs) :
    Z.M Bool := do
  let some (_, sk) ← Z.keyGen (← coin (PMF.uniformOfFintype Z.Sd)) | pure false
  let a ← Z.blind ⟨sk.kid, sk.full⟩ t x₀ r
  let b ← Z.blind ⟨sk.kid, sk.full⟩ t x₁ r
  pure (decide (a.map Prod.fst ≠ b.map Prod.fst))

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

include T in
private theorem det_blindN' (ck t xs rnd) : ((C.seeding N).blindN ck t xs rnd).Det := by
  refine Det.bind (Det.bind ?_ fun _ => Det.bind (det_forFin fun _ => ?_) fun _ =>
    det_forFin fun _ => ?_) fun ts => det_zlift ((det_hash _).bind fun r => ?_)
  iterate 3 exact .ask _
  split
  swap; · exact .pure _
  refine (det_forFin fun _ => (det_hash _).map _).bind fun x => ?_
  split
  · exact .pure _
  refine det_liftCl ?_
  generalize List.ofFn ts = l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    refine Det.bind ?_ fun o => ?_
    · unfold Seeding.blindAttempt; dsimp only
      split
      swap; · exact .pure _
      split
      swap; · exact .pure _
      refine Det.bind (T.detCl ..) fun o => ?_
      rcases o with _ | π
      · exact .pure _
      · dsimp only; split_ifs <;> exact .pure _
    · cases o
      exacts [ih.map _, .pure _]

theorem differ_eq (hL : T.Lens) (t x₀ x₁) : ∃ r,
    Pr (out (unif _) (differ (stuckRnd (scheme T.W (attempts T.W) T.Good T.β)) (T.W.tag t)
      (T.W.inputs x₀) (T.W.inputs x₁)) []) (· = false) =
    Pr (out (unif _) (apart (C.seeding N) r t x₀ x₁) []) (· = false) := by
  let r : Digest := (PMF.uniformOfFintype Digest).support_nonempty.some
  refine ⟨r, ?_⟩
  have law : out (unif (C.seeding N).R) (apart (C.seeding N) r t x₀ x₁) [] =
      out (unif _) ((apart (C.seeding N) r t x₀ x₁).subst T.β.read) [] := by
    rw [← liftR_lower, out, out, T.β.law, liftR_raise, run_map, PMF.map_comp]; rfl
  rw [law]
  refine congrArg (Pr · _) (ro_eq_of_eval _ fun O _ => ?_)
  have rd : ∀ {α} (c : (C.seeding N).M α),
      (c.subst T.β.read).eval (R := RB Bytes Block) O = c.eval (zf (T.ext O)) :=
    fun c => eval_subst_of _ _ _ (fun q => T.eval_lower O (.inr q)) c
  simp only [differ, keyed, apart, eval_bind, eval_coin, rd]
  erw [PMF.bind_map]
  congr 1; funext s
  obtain ⟨o, ho⟩ := (T.det_keyGen s).eval_pure (zf (T.ext O))
  have hk := (T.det_keyGen s).val_of_eval ho
  have hg : ∃ b : _ → Bytes, ((scheme T.W (attempts T.W) T.Good T.β).keyGen (encD s)).eval
      (R := RB Bytes Block) O =
      PMF.pure (0, o.map fun x => ((x.2, b x), T.W.pk (x.2.pk, x.2.π))) := by
    refine ⟨fun x => C.encSk s x.1 (zf (T.ext O) (.inr (.kid2 x.2.π))) x.2.kid,
      (T.eval_subst_lower ..).trans ?_⟩
    simp only [Final.typed, partialInv_left encD_injective _, attempts]
    erw [eval_zf, eval_bind, eval_map, ho, PMF.pure_map, PMF.pure_bind]
    rcases o with _ | ⟨a, k⟩ <;> rfl
  obtain ⟨b, hg⟩ := hg
  simp only [Function.comp, ho, PMF.pure_bind]
  erw [hg, PMF.pure_bind]
  rcases o with _ | ⟨a, k⟩
  · rfl
  have hv : ((C.seeding N).wValidate T.W (T.W.pk (k.pk, k.π))).eval (zf (T.ext O)) =
      PMF.pure (some ⟨k.kid, k.full⟩) := by
    rw [wValidate, partialInv_left T.pk_inj]
    exact eval_of_val (checkKey_keyGen T.supported T.completePk T.costPk.det hk)
  have hi : Injective T.W.inputs := fun _ _ e => funext fun i =>
    T.W_ok.input (congrFun (List.ofFn_injective e) i)
  have hr : ∀ xs, (reqOf (stuckRnd (scheme T.W (attempts T.W) T.Good T.β)) (T.W.pk (k.pk, k.π))
      (kref C k.kid) (T.W.tag t) (T.W.inputs xs)).eval (R := RB Bytes Block) O =
      (((C.seeding N).blind ⟨k.kid, k.full⟩ t xs r).eval (zf (T.ext O))).map
        (Option.map fun o => T.W.req o.1) := fun xs => by
    have e1 : ((scheme T.W (attempts T.W) T.Good T.β).validate (T.W.pk (k.pk, k.π))
        (some (kref C k.kid))).eval (R := RB Bytes Block) O = PMF.pure (0, some ⟨k.kid, k.full⟩) := by
      refine (T.eval_subst_lower ..).trans ?_
      simp only [Final.typed, attempts, hL.pk _ _ _ _ hk]
      erw [eval_map, eval_zf, eval_map, hv, PMF.pure_map, PMF.pure_map]
      simp [expect, Option.filter]; rfl
    have e2 : (stuckRnd (scheme T.W (attempts T.W) T.Good T.β)).blind ⟨k.kid, k.full⟩ (T.W.tag t)
        (T.W.inputs xs) = ((Prod.map id (Option.map (Prod.map id some))) <$> liftR
          ((C.seeding N).wBlind T.W ⟨k.kid, k.full⟩ (T.W.tag t) (T.W.inputs xs) r)).subst T.β.lower := by
      refine stuck_coin T.β.lower _ _ ?_
      erw [subst_map]
      refine (det_lower _ ?_).map _
      simp only [attempts, wBlind, partialInv_left T.W_ok.tag _, partialInv_left hi _]
      exact (det_blindN' T ..).map _
    simp only [reqOf, eval_bind]
    erw [e1, PMF.pure_bind]
    dsimp only
    rw [e2]
    erw [eval_map, T.eval_subst_lower, eval_map, eval_zf]
    simp only [wBlind, partialInv_left T.W_ok.tag _, partialInv_left hi _, Seeding.blind]
    erw [eval_map, eval_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1; funext ⟨_, o⟩; cases o <;> rfl
  simp only [Option.map_some, eval_bind, eval_map]
  erw [hr, hr, PMF.bind_map]
  congr 1; funext a
  simp only [Function.comp, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure (decide_eq_decide.2 (not_congr ?_)))
  cases a <;> cases b <;> simp [T.req_inj.eq_iff]

/-- Under a fixed seed, Blind gives different requests for different inputs, except with
probability ε. -/
def Apart {S : Suite} (Z : Seeding S) (ε : ℝ≥0∞) : Prop :=
  ∀ r t x₀ x₁, x₀ ≠ x₁ → Pr (out (unif _) (apart Z r t x₀ x₁) []) (· = false) ≤ ε

variable {T} (hL : T.Lens) {ε : ℝ≥0∞} (hA : Apart (C.seeding N) ε) {t : Bytes}
include hL hA

theorem differ_le {x₀ x₁} (h₀ : Allowed P.nMain (P.e != 0) t x₀) (h₁ : Allowed P.nMain (P.e != 0) t x₁)
    (ne : x₀ ≠ x₁) : Pr (out (unif _) (differ (stuckRnd (scheme T.W (attempts T.W) T.Good T.β))
      t x₀ x₁) []) (· = false) ≤ ε := by
  have e : ∀ xs, Allowed P.nMain (P.e != 0) t xs → Admissible T.W t xs := fun xs => by
    rw [Setting.W, Consts.admissible_iff, Allowed]; simp
  obtain ⟨⟨t, rfl⟩, x₀, rfl⟩ := e _ h₀
  obtain ⟨-, x₁, rfl⟩ := e _ h₁
  obtain ⟨r, hr⟩ := differ_eq T hL t x₀ x₁
  exact hr.trans_le (hA r t x₀ x₁ fun c => ne (c ▸ rfl))

theorem syl_stuck_popriv1 {x₀ x₁} (h₀ : Allowed P.nMain (P.e != 0) t x₀)
    (h₁ : Allowed P.nMain (P.e != 0) t x₁) (hl : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) :
    let S := stuckRnd (scheme T.W (attempts T.W) T.Good T.β)
    1 - 2 * ε ≤ S.popriv1Adv (M := rom _ _) (looker t x₀ x₁ (replays S t x₀)) :=
  stuck_broken _ hl (fun H => (laws T hL H).validate) (differ_le hL hA h₀ h₁ ne)

theorem syl_stuck_dict {l : List Bytes} {len} (hn : l.Nodup) (h2 : 2 ≤ l.length)
    (hl : ∀ x ∈ l, x.length = len) (h : ∀ x ∈ l, Allowed P.nMain (P.e != 0) t (List.replicate P.nMain x)) :
    let S := stuckRnd (scheme T.W (attempts T.W) T.Good T.β)
    1 - l.length ^ 2 * ε ≤ S.pwAdv (M := rom _ _) 0 (1 / l.length) (watcher S (dict l h2) t l) :=
  stuck_dict _ hn h2 hl (fun H => (laws T hL H).validate) fun x hx y hy ne =>
    differ_le hL hA (h x hx) (h y hy) fun c =>
      ne (List.replicate_right_injective C.hmain.ne' c)

end Sylvanite.Witness.Pop1
