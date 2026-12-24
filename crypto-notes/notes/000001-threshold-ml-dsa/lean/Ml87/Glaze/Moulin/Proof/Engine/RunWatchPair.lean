import Ml87.Glaze.Moulin.Proof.Engine.RunInvStep
-- A copy of `Moulin.Proof.Engine.RunWatchPair`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β β' γ γ' : Type} {H : Bytes → Out} {U : Upper F} {C : U.σ → U.σ → Prop}
variable (H C) in
def Paired (S : β → β' → Prop) (p : Mid F β) (p' : Mid F β') : Prop := ∀ u u', C u u' → ∀ (g : β × U.σ → ℝ≥0∞) g',
  (∀ b b' t t', S b b' → C t t' → g (b, t) ≤ g' (b', t')) → mean (lawU H U p u) g ≤ mean (lawU H U p' u') g'
variable {S : β → β' → Prop}
theorem Paired.pure {b b'} (h : S b b') : Paired H C S (Pure.pure b) (Pure.pure b') := fun u u' hu g g' hg => by
  simpa only [lawU_pure, mean_pure] using hg b b' u u' h hu
theorem Paired.bind {T : γ → γ' → Prop} {p p'} {f : β → Mid F γ} {f' : β' → Mid F γ'} (h : Paired H C S p p')
    (hf : ∀ b b', S b b' → Paired H C T (f b) (f' b')) : Paired H C T (p >>= f) (p' >>= f') := fun u u' hu g g' hg => by
  simp only [lawU_bind, mean_bind]
  exact h u u' hu _ _ fun b b' t t' hb ht => hf b b' hb t t' ht g g' hg
theorem Paired.map {T : γ → γ' → Prop} {p p'} {f : β → γ} {f' : β' → γ'} (h : Paired H C S p p')
    (hf : ∀ b b', S b b' → T (f b) (f' b')) : Paired H C T (f <$> p) (f' <$> p') :=
  h.bind (f := fun b => Pure.pure (f b)) (f' := fun b => Pure.pure (f' b)) fun b b' hb => .pure (hf b b' hb)
theorem Paired.ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q p' q'} (hc : c ↔ c')
    (h : c' → Paired H C S p p') (h' : ¬ c' → Paired H C S q q') :
    Paired H C S (if c then p else q) (if c' then p' else q') := by
  by_cases h0 : c'
  · rw [if_pos (hc.2 h0), if_pos h0]; exact h h0
  · rw [if_neg (mt hc.1 h0), if_neg h0]; exact h' h0
theorem Paired.advance (exact : Bool) (p : PartyProg G α) :
    Paired H C (fun y y' => y = y' ∧ Next p y') (Engine.advance exact p) (Engine.advance exact p) := by
  induction p with
  | ret a => exact .pure ⟨rfl, .ret a⟩
  | coin n k ih =>
    intro u u' hu g g' hg
    simp only [Engine.advance, lawU_coin, mean_bind]
    exact mean_mono _ fun i _ => ih i u u' hu g g' fun b b' t t' hb => hg b b' t t' ⟨hb.1, .coin i hb.2⟩
  | ask x k ih =>
    cases x with
    | send m => exact .pure ⟨rfl, .fly m k⟩
    | draw l =>
      intro u u' hu g g' hg
      simp only [Engine.advance, lawU_bind, mean_bind]
      erw [lawU_draw, lawU_draw, mean_map, mean_map]
      exact mean_mono _ fun z _ => ih z u u' hu g g' fun b b' t t' hb => hg b b' t t' ⟨hb.1, .draw z hb.2⟩
theorem Paired.refl (p : Mid F β) : Paired H (U := U) Eq Eq p p := by
  rintro u _ rfl g g' hg
  exact mean_mono _ fun r _ => hg _ _ _ _ rfl rfl

variable {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable (base coins) in
def Recoined (u u' : U.σ) : Prop := ∃ c, u' = coins u c ∧ c.length = (base u).length
theorem recoined_of_map {lay} (hU : IdealRules H U base coins takes lay) {p : U.σ → PMF (β × U.σ)}
    (hp : ∀ w c, p (coins w c) = (p w).map fun r => (r.1, coins r.2 c)) {u u'} (hu : Recoined base coins u u')
    {g g' : β × U.σ → ℝ≥0∞} (hg : ∀ b b' t t', b = b' → Recoined base coins t t' → g (b, t) ≤ g' (b', t')) :
    mean (p u) g ≤ mean (p u') g' := by
  obtain ⟨c, rfl, hc⟩ := hu
  have h0 := hp u (base u)
  rw [(hU.set u []).2.2.1] at h0
  rw [hp, mean_map]
  refine mean_mono _ fun r hr => hg _ _ _ _ rfl ⟨c, rfl, ?_⟩
  rw [h0, PMF.mem_support_map_iff] at hr
  obtain ⟨r', -, rfl⟩ := hr
  simp only [(hU.set _ _).1, hc]
theorem Paired.outer {lay} (hU : IdealRules H U base coins takes lay) {x : F.Q} (hx : F.outer x) :
    Paired H (Recoined base coins) Eq (Coin.call (Top.base x)) (Coin.call (Top.base x)) := fun u u' hu g g' hg => by
  erw [lawU_base, lawU_base]
  exact recoined_of_map hU (p := fun w => distM H (U.answer x w)) (fun w c => hU.outer x w c hx) hu hg
theorem Paired.enter {lay} (hU : IdealRules H U base coins takes lay) (v : F.W) (e : Outputs G) :
    Paired H (Recoined base coins) Eq (Coin.call (Top.enter v e)) (Coin.call (Top.enter v e)) := fun u u' hu g g' hg => by
  erw [lawU_enter, lawU_enter]
  exact recoined_of_map hU (p := fun w => distM H (U.enter v e w)) (fun w c => hU.enter v e w c) hu hg
theorem Paired.toss {lay} (hU : IdealRules H U base coins takes lay) (r : ℕ) (v v' : Points G) :
    Paired H (Recoined base coins) Eq (inTop F (F.box none (.toss r v))) (inTop F (F.box none (.toss r v'))) := by
  rintro u _ ⟨c, rfl, hc⟩ g g' hg
  simp only [lawU_inTop, hU.toss, (hU.set u c).1, hc]
  split_ifs with h
  · simp only [mean_map, (hU.set u c).2.1]
    refine mean_mono _ fun x _ => hg _ _ _ _ rfl ⟨(r, v', x) :: c, ((hU.set u _).2.1 _).symm, ?_⟩
    simp only [(hU.set u _).1, List.length_cons, hc]
  · simp only [mean_pure]
    exact hg _ _ _ _ rfl ⟨c, rfl, hc⟩
end Moulin.Engine
