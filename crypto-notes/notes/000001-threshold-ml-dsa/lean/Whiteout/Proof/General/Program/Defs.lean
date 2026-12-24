import Whiteout.Proof.Base.Sharing
import Whiteout.Proof.General.Games
/-! # Programming the challenge hash: the relation -/

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program

def Cpl {A B : Type} (R : A → B → Prop) (e : ℝ≥0∞) (p : PMF A) (q : PMF B) : Prop :=
  ∃ μ : PMF (A × B), μ.map Prod.fst = p ∧ μ.map Prod.snd = q ∧ Pr μ (fun x => ¬ R x.1 x.2) ≤ e

section
variable {A B Ω : Type} {R : A → B → Prop} {e : ℝ≥0∞}

lemma Pr_map (ω : PMF Ω) (g : Ω → A) (E : A → Prop) : Pr (ω.map g) E = Pr ω (fun w => E (g w)) := by
  unfold Pr; rw [PMF.toOuterMeasure_map_apply]; rfl

lemma Pr_bind (ω : PMF Ω) (f : Ω → PMF A) (E : A → Prop) :
    Pr (ω.bind f) E = ∑' w, ω w * Pr (f w) E := by
  unfold Pr; rw [PMF.toOuterMeasure_bind_apply]

lemma Pr_mono (ω : PMF Ω) {E E' : Ω → Prop} (h : ∀ w, E w → E' w) : Pr ω E ≤ Pr ω E' :=
  ω.toOuterMeasure.mono h

lemma Pr_le_one (ω : PMF Ω) (E : Ω → Prop) : Pr ω E ≤ 1 :=
  (ω.toOuterMeasure.mono (Set.subset_univ _)).trans
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le

lemma Pr_false (ω : PMF Ω) {E : Ω → Prop} (h : ∀ w, ¬ E w) : Pr ω E = 0 := by
  have : {x | E x} = ∅ := Set.eq_empty_of_forall_notMem h
  unfold Pr; rw [this]; simp

lemma Pr_eq_tsum (ω : PMF Ω) (E : Ω → Prop) : Pr ω E = ∑' w, ω w * (if E w then 1 else 0) := by
  unfold Pr; rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun w => ?_
  by_cases h : E w <;> simp [Set.indicator, h]

lemma Cpl.mono {e' : ℝ≥0∞} {p : PMF A} {q : PMF B} (h : Cpl R e p q) (he : e ≤ e') : Cpl R e' p q := by
  obtain ⟨μ, h1, h2, h3⟩ := h; exact ⟨μ, h1, h2, h3.trans he⟩

lemma cpl_map (ω : PMF Ω) (g : Ω → A) (g' : Ω → B) (h : Pr ω (fun w => ¬ R (g w) (g' w)) ≤ e) :
    Cpl R e (ω.map g) (ω.map g') :=
  ⟨ω.map fun w => (g w, g' w), by rw [PMF.map_comp]; rfl, by rw [PMF.map_comp]; rfl,
    by rw [Pr_map]; exact h⟩

lemma cpl_map0 (ω : PMF Ω) (g : Ω → A) (g' : Ω → B) (h : ∀ w, R (g w) (g' w)) :
    Cpl R e (ω.map g) (ω.map g') :=
  cpl_map ω g g' ((Pr_false ω fun w hw => hw (h w)).le.trans zero_le)

lemma cpl_pure {a : A} {b : B} (h : R a b) : Cpl R e (PMF.pure a) (PMF.pure b) := by
  have := cpl_map0 (R := R) (e := e) (PMF.pure ()) (fun _ => a) (fun _ => b) fun _ => h
  simpa [PMF.pure_map] using this

lemma cpl_one (p : PMF A) (q : PMF B) : Cpl R 1 p q :=
  ⟨p.bind fun a => q.map fun b => (a, b),
    by rw [PMF.map_bind]; simp only [PMF.map_comp]
       have : ∀ a : A, q.map (Prod.fst ∘ fun b => (a, b)) = PMF.pure a := fun a => PMF.map_const q a
       simp only [this]; exact PMF.bind_pure p,
    by rw [PMF.map_bind]; simp only [PMF.map_comp]
       have : ∀ a : A, q.map (Prod.snd ∘ fun b => (a, b)) = q := fun a => PMF.map_id q
       simp only [this]; exact PMF.bind_const p q,
    Pr_le_one _ _⟩

lemma cpl_bind' (ω : PMF Ω) (f : Ω → PMF A) (f' : Ω → PMF B) (ε : Ω → ℝ≥0∞)
    (h : ∀ w, Cpl R (ε w) (f w) (f' w)) : Cpl R (∑' w, ω w * ε w) (ω.bind f) (ω.bind f') := by
  choose μ h1 h2 h3 using h
  refine ⟨ω.bind μ, ?_, ?_, ?_⟩
  · rw [PMF.map_bind]; simp only [h1]
  · rw [PMF.map_bind]; simp only [h2]
  · rw [Pr_bind]; exact ENNReal.tsum_le_tsum fun w => by gcongr; exact h3 w

lemma cpl_bind0 (ω : PMF Ω) (f : Ω → PMF A) (f' : Ω → PMF B) (h : ∀ w, Cpl R 0 (f w) (f' w)) :
    Cpl R e (ω.bind f) (ω.bind f') :=
  (cpl_bind' ω f f' (fun _ => 0) h).mono (by simp)

lemma cpl_bind_bad (ω : PMF Ω) (f : Ω → PMF A) (f' : Ω → PMF B) (Bad : Ω → Prop)
    (h : ∀ w, ¬ Bad w → Cpl R 0 (f w) (f' w)) (hb : Pr ω Bad ≤ e) : Cpl R e (ω.bind f) (ω.bind f') := by
  refine (cpl_bind' ω f f' (fun w => if Bad w then 1 else 0) fun w => ?_).mono ?_
  · by_cases hw : Bad w
    · simpa [hw] using cpl_one _ _
    · simpa [hw] using h w hw
  · rw [← Pr_eq_tsum]; exact hb

end
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)
abbrev TT : Y4 τ → τ.Ct → τ.Ch → Prop := fun _ _ _ => True
def Fr (b : Base τ) (i : τ.Pa) (cm : τ.Cm) : Prop := b.fr i cm ≠ none
def merge (tp tO : Tab τ) : Tab τ := fun p => match tp p with | some v => some v | none => tO p
noncomputable def ndef (t : Tab τ) : ℕ := (Finset.univ.filter fun p => (t p).isSome).card

noncomputable def A3 (s : S3 τ) (ct : τ.Ct) (c : τ.Ch) (j : τ.Pa) : τ.V :=
  if (s.a.ans ct j).isSome then s.a.con ct j else
    match s.b.opn j ct with | some r => P.con s.sh ct j r c | none => 0

noncomputable def A4 (y : Y4 τ) (ct : τ.Ct) (j : τ.Pa) : τ.V :=
  if (y.a.ans ct j).isSome then y.a.con ct j else
    match y.b.opn j ct with | some r => P.con' ct j r | none => 0

def Spent (b : Base τ) (ct : τ.Ct) : Prop :=
  ∀ m ∈ ct.2.1, ct.2.2 m ∈ b.seen ∧ ∀ p, ¬ Fr b p (ct.2.2 m)

structure BInv (b : Base τ) (a : Ans τ) : Prop where
  fr_seen : ∀ i cm, Fr b i cm → cm ∈ b.seen
  fr_tc : ∀ i cm, Fr b i cm → ∀ key, b.tc key ≠ some cm
  fr_uniq : ∀ i j cm, Fr b i cm → Fr b j cm → i = j
  fr_hon : ∀ i cm, Fr b i cm → i ∉ P.C
  tc_seen : ∀ key cm, b.tc key = some cm → cm ∈ b.seen
  tc_inj : ∀ k1 k2 cm, b.tc k1 = some cm → b.tc k2 = some cm → k1 = k2
  ans_spent : ∀ ct j, (a.ans ct j).isSome → Spent b ct
  opn : ∀ j ct, (b.opn j ct).isSome → ¬ Fr b j (ct.2.2 j) ∧ j ∈ P.HS ct ∧ P.d + 1 ≤ ct.2.1.card ∧
    (∀ m ∈ ct.2.1, ct.2.2 m ∈ b.seen) ∧ a.ans ct j = none
  opn_bnd : ∀ j ct, (b.opn j ct).isSome → b.bnd j ct

structure Rel (s : τ.Z) (k : ℕ) (g : S3 τ) (p : X4 τ × (τ.Ct → τ.Z)) : Prop where
  view : g.b.view = p.1.1.b.view
  tc : g.b.tc = p.1.1.b.tc
  fr : g.b.fr = p.1.1.b.fr
  seen : g.b.seen = p.1.1.b.seen
  led : g.b.led = p.1.1.b.led
  bnd : g.b.bnd = p.1.1.b.bnd
  df : g.df = p.1.1.df
  opnS : ∀ j ct, (g.b.opn j ct).isSome = (p.1.1.b.opn j ct).isSome
  opnE : ∀ j ct, ¬ p.1.1.opened ct → g.b.opn j ct = p.1.1.b.opn j ct
  ans : g.a.ans = p.1.1.a.ans
  th : g.th = merge p.1.1.tp p.1.2
  cnt : ndef g.th ≤ k * (τ.K2 + 1)
  key : g.b.view.1.1 = P.Abar s
  lagr : ∀ S : Finset τ.Pa, P.d + 1 ≤ S.card → ∑ i ∈ S, P.lam S i • g.sh i = P.pr (s + P.δ (P.Abar s))
  sc : ∀ j ∈ P.C, g.b.view.1.2 j = g.sh j
  inv : BInv P g.b g.a
  dead : ∀ ct, ¬ p.1.1.opened ct → P.d + 1 ≤ ct.2.1.card →
    (∃ j ∈ P.HS ct, g.b.opn j ct = none ∧ g.a.ans ct j = none) ∨
    (∃ j ∈ ct.2.1, ct.2.2 j ∈ g.b.seen ∧ ¬ Fr g.b j (ct.2.2 j) ∧
      ∀ wh, P.cls wh = ct.kc → g.b.tc (j, wh) ≠ some (ct.2.2 j))
  opened : ∀ ct, p.1.1.opened ct → Spent g.b ct ∧ ∃ ops : τ.Pa → τ.Wh,
    (∀ j ∈ ct.2.1, ∀ wh, g.b.tc (j, wh) = some (ct.2.2 j) → wh = ops j) ∧
    (∀ j, (g.th (P.pts (P.Abar s) ct (P.W ct ops) j)).isSome) ∧
    P.chosen ct (P.Abar s) (P.W ct ops) (fun j => g.th.get (P.pts (P.Abar s) ct (P.W ct ops) j))
      = (p.1.1.rcd ct).1
  live_opened : ∀ ct, p.1.1.live ct → p.1.1.opened ct
  gone : ∀ ct, p.1.1.opened ct → ¬ p.1.1.live ct →
    (∃ j ∈ P.HS ct, g.b.opn j ct = none ∧ g.a.ans ct j = none) ∨ ∀ j ∈ P.HS ct, g.b.opn j ct = none
  tot : ∀ ct c, p.1.1.live ct → (p.1.1.rcd ct).1 = some c →
    ¬ (∃ j ∈ P.HS ct, g.b.opn j ct = none ∧ g.a.ans ct j = none) →
    ∑ j ∈ P.HS ct, A3 P g ct c j = ∑ j ∈ P.HS ct, A4 P p.1.1 ct j + P.pr (p.2 ct) +
      P.cV c (P.pr (P.δ (P.Abar s)) - ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • g.sh j)

def StepOK (p2 : ℝ≥0∞) (Q : Qry τ → Prop) : Prop :=
  ∀ s k g p, Rel P s k g p → Q (𝒜.next g.b.view) →
    Cpl (Rel P s (k + 1)) ((k * (τ.K2 + 1) : ℕ) * p2) (step3 P 𝒜 g) (step4 P 𝒜 TT s p)

end Whiteout.General.Program
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

noncomputable def fillF (t : Tab τ) (E : Set τ.Pt) (g : τ.Pt → τ.CT) : Tab τ :=
  fun p => if p ∈ E then some ((t p).getD (g p)) else t p
lemma fill_eq (t : Tab τ) (E : Set τ.Pt) : fill t E = (unif (τ.Pt → τ.CT)).map (fillF t E) := rfl

lemma fillF_of_defined {t : Tab τ} {E : Set τ.Pt} (h : ∀ p ∈ E, (t p).isSome) (g) : fillF t E g = t := by
  funext p; unfold fillF; split_ifs with hp
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h p hp); simp [hv]
  · rfl

lemma fill_of_defined {t : Tab τ} {E : Set τ.Pt} (h : ∀ p ∈ E, (t p).isSome) : fill t E = PMF.pure t := by
  rw [fill_eq]
  have : fillF t E = Function.const _ t := funext fun g => fillF_of_defined h g
  rw [this, PMF.map_const]
lemma fill_empty (t : Tab τ) : fill t ∅ = PMF.pure t := fill_of_defined (by simp)

lemma fillF_some {t : Tab τ} {p v} (h : t p = some v) (E g) : fillF t E g p = some v := by
  unfold fillF; split_ifs <;> simp [h]

lemma fillF_isSome {t : Tab τ} {p} (h : (t p).isSome) (E g) : fillF t E g p = t p := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h; rw [fillF_some hv, hv]

lemma fillF_merge (tp tO : Tab τ) (E : Set τ.Pt) (g) :
    fillF (merge tp tO) E g = merge tp (fillF tO {x | x ∈ E ∧ tp x = none} g) := by
  funext p; unfold fillF merge
  cases h : tp p <;> by_cases hp : p ∈ E <;> simp [h, hp]

lemma look_eq (tp tO : Tab τ) (E : Set τ.Pt) (g) {p} (hp : p ∈ E) :
    (tp p).getD (restrict {x | x ∈ E ∧ tp x = none} (fillF tO {x | x ∈ E ∧ tp x = none} g) p)
      = (fillF (merge tp tO) E g).get p := by
  rw [fillF_merge]; unfold restrict Tab.get merge
  cases h : tp p <;> simp [h, hp, Tab.get]

lemma ndef_fillF (t : Tab τ) (E : Finset τ.Pt) (g) : ndef (fillF t (E : Set τ.Pt) g) ≤ ndef t + E.card := by
  unfold ndef
  refine (Finset.card_le_card (t := (Finset.univ.filter fun p => (t p).isSome) ∪ E) ?_).trans
    (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
  by_cases h : p ∈ E
  · exact Or.inr h
  · left; simpa [fillF, h] using hp

lemma ndef_fillF_single (t : Tab τ) (p g) : ndef (fillF t {p} g) ≤ ndef t + (τ.K2 + 1) := by
  have := ndef_fillF t {p} g
  simp only [Finset.coe_singleton, Finset.card_singleton] at this; omega

lemma ndef_fillF_range (t : Tab τ) (f : Fin τ.K2 → τ.Pt) (g) :
    ndef (fillF t (Set.range f) g) ≤ ndef t + (τ.K2 + 1) := by
  have := ndef_fillF t (Finset.univ.image f) g
  have h2 : (Finset.univ.image f).card ≤ τ.K2 := Finset.card_image_le.trans (by simp)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this; omega

lemma plainX_empty (x : X4 τ) (h : x.1.ask P 𝒜 = ∅) :
    plainX P 𝒜 x = (x.1.plain P 𝒜 (restrict ∅ x.2)).map fun y => (y, x.2) := by
  unfold plainX; rw [h, fill_empty, PMF.pure_bind]

lemma plainX_eq (x : X4 τ) : plainX P 𝒜 x = (unif (τ.Pt → τ.CT)).bind fun g =>
    (x.1.plain P 𝒜 (restrict (x.1.ask P 𝒜) (fillF x.2 (x.1.ask P 𝒜) g))).map
      fun y => (y, fillF x.2 (x.1.ask P 𝒜) g) := by
  unfold plainX; rw [fill_eq, PMF.bind_map]; rfl
lemma upd2_same {A B X : Type} (f : A → B → X) (a b x) : upd2 f a b x a b = x := by simp [upd2]

lemma upd2_apply {A B X : Type} (f : A → B → X) (a b x a' b') :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h1 : a' = a
  · subst h1; by_cases h2 : b' = b
    · subst h2; simp
    · simp [h2]
  · simp [h1]

lemma Rel.say {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) (q : Qry τ) (r : Rsp τ)
    (E : Set τ.Pt) (γ : τ.Pt → τ.CT) (hE : ndef (fillF g.th E γ) ≤ ndef g.th + (τ.K2 + 1)) :
    Rel P s (k + 1) { g with b := g.b.say q r, th := fillF g.th E γ }
      (({ p.1.1 with b := p.1.1.b.say q r }, fillF p.1.2 {x | x ∈ E ∧ p.1.1.tp x = none} γ), p.2) := by
  refine { h with view := ?_, th := ?_, cnt := ?_, inv := { h.inv with }, opened := ?_ }
  · simp [Base.say, h.view]
  · show fillF g.th E γ = _; rw [h.th, fillF_merge]
  · have := h.cnt; show ndef (fillF g.th E γ) ≤ _; nlinarith
  · intro ct hct
    obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct hct
    refine ⟨h1, ops, h2, fun j => ?_, ?_⟩
    · show (fillF g.th E γ _).isSome; rw [fillF_isSome (h3 j)]; exact h3 j
    · rw [← h4]; congr 1; funext j; show Tab.get (fillF g.th E γ) _ = _
      unfold Tab.get; rw [fillF_isSome (h3 j)]
lemma fillF_empty (t : Tab τ) (γ) : fillF t ∅ γ = t := fillF_of_defined (by simp) γ

lemma Rel.say0 {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) (q : Qry τ) (r : Rsp τ) :
    Rel P s (k + 1) { g with b := g.b.say q r } (({ p.1.1 with b := p.1.1.b.say q r }, p.1.2), p.2) := by
  have := h.say P q r ∅ (fun _ => Classical.arbitrary _) (by rw [fillF_empty]; omega)
  simpa [fillF_empty] using this

end Whiteout.General.Program
end

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Program

lemma run_unif_map_of_fibre {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A → B)
    (h : ∀ b b', (Finset.univ.filter fun a => f a = b).card = (Finset.univ.filter fun a => f a = b').card) :
    (unif A).map f = unif B := by
  ext b
  have h1 := Base.Sharing.unif_map_apply f b
  have hs : Fintype.card A = Fintype.card B * (Finset.univ.filter fun a => f a = b).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp),
      Finset.sum_congr rfl fun b' _ => h b' b]
    simp
  unfold unif
  rw [h1, PMF.uniformOfFintype_apply, hs]
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hm : (Finset.univ.filter fun a => f a = b).card ≠ 0 := by
    intro h0; rw [h0] at hs; omega
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hm) (by simp), mul_one]

theorem unif_comp_inj {I J X : Type} [Fintype (J → X)] [Nonempty (J → X)] [Fintype (I → X)]
    [Nonempty (I → X)] (f : I → J) (hf : Function.Injective f) :
    (unif (J → X)).map (fun g => g ∘ f) = unif (I → X) := by
  refine run_unif_map_of_fibre _ fun h h' => ?_
  refine Finset.card_bij' (fun g _ => Function.extend f h' g) (fun g _ => Function.extend f h g)
    ?_ ?_ ?_ ?_
  · intro g _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Function.extend_comp hf _ _
  · intro g _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Function.extend_comp hf _ _
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    funext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj; rw [hf.extend_apply, ← hg]; rfl
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    funext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj; rw [hf.extend_apply, ← hg]; rfl
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]

end Whiteout.General.Program
end
