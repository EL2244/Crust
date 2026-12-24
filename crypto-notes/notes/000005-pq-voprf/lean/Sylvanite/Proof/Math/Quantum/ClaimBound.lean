import Sylvanite.Proof.Math.Quantum.ClaimTools
import Sylvanite.Proof.Math.Quantum.ClaimGood
import Sylvanite.Proof.Math.Quantum.QSound
import Sylvanite.Proof.Math.Quantum.ClientDefs
/-! The two one-shot bounds: an accepted key without a witness, and a bad set of hash values. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum.Claim
open Sylvanite.Comp Final Privacy Suite Seeding Bridge
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (KQ Z Bq)] [Fintype A] [Nonempty A]
  {M : Reg (KQ Z Bq)} {α : Type} (Fit : S.P.PkWit → Prop)

abbrev qa (s : S.H.Seed) : KQ Z Bq := .inr (.inl (.inl (.expA s)))

/-- The part of `H` that key proofs read. -/
def pkPart (H : ∀ q, KR Z Bq A q) : ∀ q, S.pk.R q := fun q => H (.inr (.inl (.inr (.inr q))))

/-- The matrix that a key expands to. -/
def matOf (H : ∀ q, KR Z Bq A q) (pk : PubKey S.H) : Option S.P.MatA := S.H.toA (H (qa pk.seed))

/-- The key is accepted under `H` and has no witness. -/
def Unsound (H : ∀ q, KR Z Bq A q) (k : Option (PubKey S.H × S.pk.Proof)) : Prop :=
  ∃ pk π a, k = some (pk, π) ∧ matOf H pk = some a ∧
    (S.pk.verify pk a π).eval (pkPart H) = PMF.pure true ∧ ¬ ∃ w, S.RelPk Fit pk a w

/-- The PRF key of a public key under `H`. -/
noncomputable def keyAt (H : ∀ q, KR Z Bq A q) (pk : PubKey S.H) : S.P.Blk → S.P.F :=
  S.keyOf Fit ⟨pk.mat, (matOf H pk).getD 0⟩

def hasOn (H : ∀ q, KR Z Bq A q) (l : List (KQ Z Bq)) (e : Ent Z) : Prop :=
  ∃ q ∈ l, ent q (H q) = e

/-- The values of `H` on at most `n` listed inputs collide or give a zero point. -/
def BadOn (n : ℕ) (H : ∀ q, KR Z Bq A q) (l : List (KQ Z Bq)) : Prop :=
  l.length ≤ n ∧ Bad (keyAt Fit H) (hasOn H l)

def embPk : Emb S.pk.R (KR Z Bq A) where
  dec | .inr (.inl (.inr (.inr q))) => some ⟨q, .refl _⟩ | _ => none
  inj := by
    rintro (q | ((q | q | q) | q)) (q' | ((q' | q' | q') | q')) a a' h h' e <;> cases h <;> cases h'
    cases e; rfl

def embA : Emb (fun _ : S.H.Seed => S.H.RA) (KR Z Bq A) where
  dec | .inr (.inl (.inl (.expA s))) => some ⟨s, .refl _⟩ | _ => none
  inj := by
    intro q q' a a' h h' e
    split at h <;> cases h
    split at h' <;> cases h'
    cases e; rfl

variable {Fit}

theorem cost_wKey {B : Prog (KR Z Bq A) M _ (KR Z Bq A) α} {T : ℕ}
    (h : B.Cost (weight 1 fun _ => 1) T) : B.Cost (weight 1 Z.wKey) T :=
  h.mono_weight (by rintro ((_ | _) | q); exacts [le_rfl, le_rfl, Z.wKey_le q])

theorem unsound_le {εpk : ℕ → ℝ≥0∞} (hs : S.pk.QSound (S.RelPk Fit) εpk)
    (c : Prog (KR Z Bq A) M _ (KR Z Bq A) α) (E : α → Prop)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) (Option (PubKey S.H × S.pk.Proof))} {T : ℕ}
    (hB : B.Cost (weight 1 Z.wKey) T)
    (h : ∀ H, Pr (evalAt c H) E ≤ Pr (evalAt B H) (Unsound Fit H)) :
    Pr ((qrom _ M).run c) E ≤ εpk T := by
  classical
  by_cases hn : Nonempty (PubKey S.H × S.pk.Proof)
  swap
  · refine ((mean_pr c E).le_const fun H => (h H).trans (pr_eq_zero ?_).le).trans zero_le
    rintro _ - ⟨pk, π, -⟩; exact hn ⟨pk, π⟩
  obtain ⟨k₀⟩ := hn
  have law : (embPk (Z := Z) (Bq := Bq) (A := A)).keep.Law := Emb.keep_law _
  refine Local.fix_le _ law c E fun H₂ => ?_
  refine le_trans ?_ (hs (fun pk => (matOf H₂ pk).getD 0) _
    ((·.getD k₀) <$> embPk.keep.fixed H₂ B) T ((embPk.keep.fixed_cost' H₂ (by
      rintro (q | ((q | q | q) | q))
      case inr.inl.inr.inr => exact (Cost.ask _).map _
      all_goals exact (Cost.ask _).mono (Nat.zero_le _)) hB).map _))
  refine le_of_le_of_eq ((mean_pr _ _).le_add (ε := 0) (mean_pr _ _) fun H₁ => ?_) (add_zero _)
  rw [add_zero, Local.evalAt_fixed]
  refine (h _).trans ?_
  rw [← Local.evalAt_fixed]
  have e := evalAt_bind_liftR (embPk.keep.fixed H₂ B) (fun k => ((k.getD k₀, ·) <$>
    S.pk.verify (k.getD k₀).1 ((matOf H₂ (k.getD k₀).1).getD 0) (k.getD k₀).2)) H₁
  refine le_of_le_of_eq ?_ (congrArg (Pr · _) (e.symm.trans (congrArg (evalAt · H₁) ?_)))
  · rw [pr_bind_ex, pr_eq_ex]
    refine ex_mono _ fun k _ => ?_
    split_ifs with hk
    swap; · exact zero_le
    obtain ⟨pk, π, a, rfl, ha, hv, hw⟩ := hk
    have ha' : matOf H₂ pk = some a := ha
    have hv' : (S.pk.verify pk a π).eval H₁ = PMF.pure true := hv
    simp only [Option.getD_some, ha', eval_map, hv', PMF.pure_map, Pr_pure]
    rw [if_pos ⟨trivial, hw⟩]
  · refine Eq.trans ?_ (bind_map_left (m := Prog S.pk.R _ S.pk.Q S.pk.R) _ _ _).symm
    congr 1; funext k; exact subst_map ..

open Classical in
/-- Reads the listed inputs and tests them against the keys `kf`. -/
noncomputable def readBad (n : ℕ) (kf : PubKey S.H → S.P.Blk → S.P.F) (l : List (KQ Z Bq)) :
    Comp (KQ Z Bq) (KR Z Bq A) Bool :=
  if l.length ≤ n then (fun H => decide (Bad kf (hasOn H l))) <$> readAll ask l else .pure false

theorem hasOn_congr {H H' : ∀ q, KR Z Bq A q} {l} (h : ∀ q ∈ l, rel q → H' q = H q) {kf} :
    Bad kf (hasOn H l) → Bad kf (hasOn H' l) :=
  Bad.mono fun _ hx ⟨q, a, b⟩ => ⟨q, a, by rw [h q a (rel_of_ent (b ▸ hx))]; exact b⟩

theorem bad_le {κ εx εT : ℝ≥0∞} (hs : S.H.Spread εx εT) (h1 : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ)
    (h2 : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ)
    (c : Prog (KR Z Bq A) M _ (KR Z Bq A) α) (E : α → Prop)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) (List (KQ Z Bq))} {T n : ℕ}
    (hB : B.Cost (weight 1 fun _ => 1) T)
    (h : ∀ H, Pr (evalAt c H) E ≤ Pr (evalAt B H) (BadOn Fit n H)) :
    Pr ((qrom _ M).run c) E ≤ 8 * ((T + n : ℕ) : ℝ≥0∞) ^ 2 *
      ((T + n : ℕ) * κ + 3 * εx + (T + n : ℕ) * εT) := by
  classical
  have law : (embA (Z := Z) (Bq := Bq) (A := A)).drop.Law := Emb.drop_law _
  refine Local.fix_le _ law c E fun g => ?_
  let kf : PubKey S.H → S.P.Blk → S.P.F := fun pk =>
    S.keyOf Fit ⟨pk.mat, (S.H.toA (g pk.seed)).getD 0⟩
  refine le_trans ?_ (search_judge (j := readBad n kf) (L₀ := []) (dep (kf := kf))
    (fun q _ => cap hs h1 h2 _ q) (embA.drop.fixed_cost g hB) (fun l => ?_) (fun l => ?_) (by simp)
    (fun hb => ?_) fun l L p _ e hp hg => ?_)
  · rw [← qrom_run]
    refine le_of_le_of_eq ((mean_pr _ _).le_add (ε := 0) (mean_pr _ _) fun H => ?_) (add_zero _)
    rw [add_zero, Local.evalAt_fixed, pr_judge (E := BadOn Fit n (embA.drop.Φ H g)), Local.evalAt_fixed]
    · exact h _
    intro l
    obtain ⟨H', e, hH⟩ := eval_readAll l H
    have hr : ∀ q ∈ l, rel q → H' q = embA.drop.Φ H g q := fun q hq hr => (hH q hq).trans (by
      rcases q with q | ((q | q) | q)
      · rfl
      · cases q <;> first | rfl | exact hr.elim
      · rfl
      · rfl)
    unfold readBad
    split_ifs with hl
    · refine ⟨decide (Bad kf (hasOn H' l)), by rw [eval_map, e, PMF.pure_map], decide_eq_true_iff.trans
        ⟨fun b => ⟨hl, hasOn_congr (fun q a b => (hr q a b).symm) b⟩, fun b => hasOn_congr hr b.2⟩⟩
    · exact ⟨false, rfl, by simp [BadOn, hl]⟩
  · unfold readBad; split_ifs
    exacts [(readAll_det l).map _, .pure _]
  · unfold readBad; split_ifs with hl
    exacts [((readAll_qbound l).mono hl).map _, .pure _ _]
  · have : Bad kf fun _ : Ent Z => False := hb.mono fun _ _ ⟨_, _, a, _⟩ => by simp at a
    simp [Bad, Coll, Zero] at this
  · unfold readBad at e
    split_ifs at e
    · simp only [Log.evalLog_map, Option.map_eq_some_iff, decide_eq_true_eq] at e
      obtain ⟨H', e, hb⟩ := e
      exact hg (hb.mono fun _ _ ⟨q, a, b⟩ => ⟨q, _, hp q _ (evalLog_readAll e q a), b⟩)
    · simp at e

/-- The bound on bad hash values after `T` queries. -/
noncomputable def badErr (κ εx εT : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ := 8 * T ^ 2 * (T * κ + 3 * εx + T * εT)

/-- What the one-shot bounds ask of a suite. -/
structure Hyp (Z : Seeding S) (Fit : S.P.PkWit → Prop) (εpk : ℕ → ℝ≥0∞) (κ εx εT : ℝ≥0∞) : Prop where
  sound : S.pk.QSound (S.RelPk Fit) εpk
  det : ∀ st ctx π, (S.pk.verify st ctx π).Det
  spread : S.H.Spread εx εT
  sd : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ
  kid : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ

/-- An event that implies one of the two claims under every function. -/
theorem claims_le {εpk κ εx εT} (hy : Hyp Z Fit εpk κ εx εT)
    (c : Prog (KR Z Bq A) M _ (KR Z Bq A) α) (E : α → Prop)
    {B₁ : Prog (KR Z Bq A) M _ (KR Z Bq A) (Option (PubKey S.H × S.pk.Proof))}
    {B₂ : Prog (KR Z Bq A) M _ (KR Z Bq A) (List (KQ Z Bq))} {T₁ T₂ n : ℕ}
    (h₁ : B₁.Cost (weight 1 Z.wKey) T₁) (h₂ : B₂.Cost (weight 1 fun _ => 1) T₂)
    (h : ∀ H, Pr (evalAt c H) E ≤
      Pr (evalAt B₁ H) (Unsound Fit H) + Pr (evalAt B₂ H) (BadOn Fit n H)) :
    Pr ((qrom _ M).run c) E ≤ εpk T₁ + badErr κ εx εT (T₂ + n) := by
  classical
  let j₁ : Option (PubKey S.H × S.pk.Proof) → Comp (KQ Z Bq) (KR Z Bq A) Bool := fun
    | none => .pure false
    | some k => ask (R := KR Z Bq A) (qa k.1.seed) >>= fun r => match S.H.toA r with
      | none => .pure false
      | some a => (fun b => b && decide (¬ ∃ w, S.RelPk Fit k.1 a w)) <$>
        (S.pk.verify k.1 a k.2).subst fun q => ask (R := KR Z Bq A) (.inr (.inl (.inr (.inr q))))
  let all : List (KQ Z Bq) := Finset.univ.toList.map qa
  let j₂ : List (KQ Z Bq) → Comp (KQ Z Bq) (KR Z Bq A) Bool := fun l =>
    (fun H => decide (BadOn Fit n H l)) <$> readAll ask (l ++ all)
  have e₁ : ∀ H, Pr (evalAt (B₁ >>= fun a => liftR (j₁ a)) H) (· = true) =
      Pr (evalAt B₁ H) (Unsound Fit H) := fun H => pr_judge _ fun
    | none => ⟨false, rfl, by simp [Unsound]⟩
    | some (pk, π) => by
      cases ha : S.H.toA (H (qa pk.seed)) with
      | none => exact ⟨false, by simp [j₁, ha], by simp [Unsound, matOf, ha]⟩
      | some a =>
        obtain ⟨b, hb⟩ := (hy.det pk a π).eval_pure (H := pkPart H)
        refine ⟨b && decide (¬ ∃ w, S.RelPk Fit pk a w), ?_, ?_⟩
        · simp only [j₁, eval_bind, eval_ask, PMF.pure_bind, ha, eval_map]
          rw [eval_subst_of (pkPart H) H _ (fun _ => rfl), hb, PMF.pure_map]
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨rfl, hw⟩; exact ⟨pk, π, a, rfl, ha, hb, hw⟩
          · rintro ⟨_, _, a', e, ha', hv, hw⟩
            cases e
            obtain rfl := Option.some.inj (ha.symm.trans ha')
            exact ⟨(PMF.mem_support_pure_iff _ _).1 (by rw [← hv, hb]; simp) |>.symm |>.symm, hw⟩
  have e₂ : ∀ H, Pr (evalAt (B₂ >>= fun a => liftR (j₂ a)) H) (· = true) =
      Pr (evalAt B₂ H) (BadOn Fit n H) := fun H => pr_judge _ fun l => by
    obtain ⟨H', e, hH⟩ := eval_readAll (l ++ all) H
    have hk : keyAt Fit H' = keyAt Fit H := funext fun pk => by
      simp only [keyAt, matOf, hH (qa pk.seed) (List.mem_append_right _
        (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _))))]
    refine ⟨decide (BadOn Fit n H' l), by rw [eval_map, e, PMF.pure_map], ?_⟩
    rw [decide_eq_true_iff, BadOn, BadOn, hk]
    refine and_congr_right fun _ => ?_
    exact ⟨hasOn_congr fun q a _ => (hH q (by simp [a])).symm, hasOn_congr fun q a _ => hH q (by simp [a])⟩
  refine le_trans (le_of_le_of_eq ((mean_pr c E).le_add (ε := 0)
    ((mean_pr (B₁ >>= fun a => liftR (j₁ a)) (· = true)).add
      (mean_pr (B₂ >>= fun a => liftR (j₂ a)) (· = true))) fun H => by
    rw [add_zero, e₁, e₂]; exact h H) (add_zero _)) (add_le_add ?_ ?_)
  · exact unsound_le hy.sound _ _ h₁ fun H => (e₁ H).le
  · exact bad_le hy.spread hy.sd hy.kid _ _ h₂ fun H => (e₂ H).le

end Sylvanite.Quantum.Claim
