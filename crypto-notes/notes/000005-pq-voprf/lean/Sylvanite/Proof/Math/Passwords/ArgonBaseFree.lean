import Sylvanite.Proof.Math.Passwords.ArgonBase
import Sylvanite.Proof.Math.Passwords.RaidFree
import Sylvanite.Proof.Math.Passwords.RaidForge
/-! The ideal game with cells, conditioned on Argon2id and the second function. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model MeasureTheory
open Sylvanite.Comp hiding pure
variable [Channel]
set_option linter.unusedSectionVars false

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard' : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {L : Loss} {a c qH q : ℕ} {b : Bool}
  {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α}

theorem fst_sim_note {Q σ : Type} {R : Q → Type} (n : Q → σ → σ) (c : Comp Q R β) (s : σ) :
    Prod.fst <$> c.sim (fun q l => (·, n q l) <$> Comp.ask q) s = c := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext fun r => ih r _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r _)

theorem fst_logC (c : MA ef blank β) : Prod.fst <$> logC ef blank c = c := fst_sim_note ..

/-- Both functions fixed. -/
noncomputable abbrev fix₂ {P} {RP : P → Type} (φA : Arg → O) (φF : Triple → O) (c : CA ef blank RP β) :
    (ef.model blank).Adv P RP β :=
  via (fixP (RP := fun _ => O) φF) (via (fixP (RP := fun _ => O) φA) c)

theorem fix_readF {P} {RP : P → Type} (φA φF) (l : List (Entry O)) :
    ∃ φ, fix₂ φA φF (readF ef blank l : CA ef blank RP _) = pure φ := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons e l ih =>
    obtain ⟨φ, ih⟩ := ih
    rcases e with e | u
    · exact ⟨φ, ih⟩
    · refine ⟨Function.update φ u.1 (φF u.1), ?_⟩
      simp only [fix₂, via, readF, subst_bind, subst_map] at ih ⊢
      rw [ih]; rfl

theorem fix_ideal (φA φF) (c : MA ef blank β) :
    Prod.fst <$> fix₂ φA φF (flagged ef ob blank (envIdeal ef blank) c) =
      via (bySnd (RZ := fun _ : Z => Block) (RP := fun _ : ℕ => Block)) (c.subst (res ef blank φA φF true)) := by
  have : ∀ d : CA ef blank IR (β × List (Entry O)), Prod.fst <$> fix₂ φA φF (d >>= fun o =>
      (fun φ => (o.1, Clash ob φ o.2)) <$> readF ef blank o.2) = fix₂ φA φF (Prod.fst <$> d) := fun d => by
    simp only [fix₂, via, subst_bind, subst_map, map_bind]
    refine congrArg _ (funext fun o => ?_)
    obtain ⟨φ, e⟩ := fix_readF (ef := ef) (blank := blank) (RP := IR) φA φF o.2
    simp only [fix₂, via] at e
    rw [e]; rfl
  rw [flagged, this, via, ← subst_map, ← subst_map, fst_logC]
  simp only [fix₂, via, subst_subst]
  congr 1; funext q
  rcases q with (e | x | p) | q | e
  · rfl
  · rfl
  · simp only [cells, res]
    rcases dec (O := O) p with _ | t | ⟨a, _, m⟩ | p <;> rfl
  · rfl
  · rfl

theorem runP_map {Q R} {M : Model Q R} {P γ : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)]
    [∀ p, Nonempty (RP p)] (f : γ → β) (c : M.Adv P RP γ) : runP _ (f <$> c) = (runP _ c).map f := by
  simp [runP_eq_runH, runH, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem lin_argon {K St SK γ δ ε : Type} {Φ : β → γ → Tab K St SK → Prop} {Ψ : δ → ε → Tab K St SK → Prop} {f f'}
    (e : ∀ a a' T t, Φ a a' T → Ψ (f (a, t)) (f' (a', t)) T) {T c c'} (h : Lin Φ T c c') (t : ArgTable) :
    Lin Ψ T (f <$> c.sim withArgon t) (f' <$> c'.sim withArgon t) := by
  induction h generalizing t with
  | pure h => exact .pure (e _ _ _ _ h)
  | sample p _ ih => exact .sample p fun r => ih r t
  | block s _ ih => exact .block s fun r => ih r t
  | rand n _ ih => exact .rand n fun r => ih r t
  | hard c s y _ ih => exact .sample _ fun r => ih r.1 r.2
  | gen _ ih => exact .gen fun r => ih r t
  | corrupt h _ ih => exact .corrupt h fun r => ih r t
  | evaluate g r h _ ih => exact .evaluate g r h fun r => ih r t
  | validate pk kref _ ih => exact .validate pk kref fun r => ih r t
  | blind g x h _ ih => exact .blind g x h fun r => ih r t
  | finalize r h _ ih => exact .finalize r h fun r => ih r t

theorem stretched_linear {G RG} {g : Game G RG α} (h : g.Linear) : g.stretched.Linear := fun K St SK => by
  obtain ⟨R, h₀, h₁, h₂, h₃⟩ := h K St SK
  refine ⟨fun s s' T => R s.1 s'.1 T ∧ s.2 = s'.2, ?_, ?_, fun _ _ _ _ => id, fun a _ _ _ e => h₃ a _ _ _ e.1⟩
  · have := lin_argon (Ψ := fun (s : _ × ArgTable) (s' : _ × ArgTable) T => R s.1 s'.1 T ∧ s.2 = s'.2) (f := id) (f' := id)
      (fun _ _ _ _ e => ⟨e, rfl⟩) h₀ []
    rwa [id_map, id_map] at this
  · rintro (q | a) ⟨s, t⟩ ⟨s', _⟩ T ⟨e, rfl⟩
    · exact lin_argon (fun _ _ _ _ e => ⟨e.1, e.2, rfl⟩) (h₁ q s s' T e) t
    · exact .sample _ fun r => .pure ⟨rfl, h₂ 1 s s' T e, rfl⟩

theorem pr_runI (c : MA ef blank β) (E : β → Prop) : Pr (runI ef ob blank c) (fun o => E o.1) =
    ∫⁻ φA, ∫⁻ φF, Pr (runIdeal ef blank (c.subst (res ef blank φA φF true))) E
      ∂fnLaw (fun _ : Triple => O) ∂fnLaw fun _ : Arg => O := by
  rw [runI, pr_fix]
  refine lintegral_congr fun φA => ?_
  rw [pr_fix]
  refine lintegral_congr fun φF => ?_
  rw [runIdeal, ← fix_ideal (ob := ob), runP_map, Privacy.Pr_map]

theorem free_guess₃ (h : Setting ef ob blank S X L a c) (hA : ABounded A qH q) (name : α → Option Bytes)
    (hg : π.g + 1 ≤ π.g' ∨ (π.g ≤ π.g' ∧ ∀ x, name x = none)) :
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A))) (fun o => (¬ o.1.2.aux.spent ∧ ∃ w ∈ name o.1.1,
      o.1.2.1.pw.map Prod.snd = some w) ∨ ¬ o.1.2.aux.Good) ≤
      π.p + twinErr L π.g' (rtotal (2 * a + 2) (2 * c) qH q) + (q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  rw [pr_runI _ fun o : α × GS ef ob blank (codedSim ef ob blank X) =>
    (¬ o.2.aux.spent ∧ ∃ w ∈ name o.1, o.2.1.pw.map Prod.snd = some w) ∨ ¬ o.2.aux.Good]
  have top : ∀ {I : Type} {f : (I → O) → ℝ≥0∞} {e : ℝ≥0∞}, (∀ φ, f φ ≤ e) → ∫⁻ φ, f φ ∂fnLaw (fun _ : I => O) ≤ e :=
    fun h => (lintegral_mono h).trans_eq (by simp)
  refine top fun φA => top fun φF => ?_
  rw [top_res]
  exact free_guess ⟨h.laws, h.reg, h.one, fixed_cost h.cost φA φF true⟩ (lift_bounded hA) name hg

theorem free_swap₃ (hA : ABounded A qH q) (b' : Bool) (E : α → Prop) :
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A))) (fun o => E o.1.1 ∧ o.1.2.1.Within π ∧ ¬ o.1.2.aux.spent ∧
      o.1.2.aux.Good) ≤
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b' (lift A))) (fun o => E o.1.1 ∧ o.1.2.1.Within π ∧ ¬ o.1.2.aux.spent ∧
      o.1.2.aux.Good) + (q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  let F : α × GS ef ob blank (codedSim ef ob blank X) → Prop := fun o =>
    E o.1 ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good
  rw [pr_runI _ F, pr_runI _ F]
  have add : ∀ {I : Type} (f : (I → O) → ℝ≥0∞) (e : ℝ≥0∞),
      ∫⁻ φ, f φ + e ∂fnLaw (fun _ : I => O) = ∫⁻ φ, f φ ∂fnLaw (fun _ : I => O) + e := fun f e => by
    rw [lintegral_add_right _ measurable_const]; simp
  rw [← add]
  refine lintegral_mono fun φA => ?_
  rw [← add]
  refine lintegral_mono fun φF => ?_
  rw [top_res, top_res]
  exact free_swap (lift_bounded hA) b' E

theorem forged₃ (hA : ABounded A qH q) :
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A)))
      (fun o => o.1.2.1.forged ∧ ¬ o.1.2.aux.spent) ≤ q / 2 ^ num(digestBits) := by
  rw [pr_runI _ fun o : α × GS ef ob blank (codedSim ef ob blank X) => o.2.1.forged ∧ ¬ o.2.aux.spent]
  have top : ∀ {I : Type} {f : (I → O) → ℝ≥0∞} {e : ℝ≥0∞}, (∀ φ, f φ ≤ e) → ∫⁻ φ, f φ ∂fnLaw (fun _ : I => O) ≤ e :=
    fun h => (lintegral_mono h).trans_eq (by simp)
  refine top fun φA => top fun φF => ?_
  rw [top_res]
  exact forged_le (lift_bounded hA)

end Sylvanite.Pw.Raid.Argon
