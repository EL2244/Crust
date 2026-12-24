import Freshet.Dealing.Proof.LazyViews.Moves
import Freshet.Dealing.Proof.CarriesNaming
import Freshet.Dealing.Statement.Carries
/-! # The lazy game to the views game under the first layer, for each event that related ends carry -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- The test of the views game's end. -/
def endW (W : Test G) (a : Rho × Mat) (r : Forgery G × Sim G × World G) : ℝ≥0∞ :=
  mean (lawWith roV (Views.valid a r.2.2.1 (forgeryOf a r.2.1.l.s r.1)) r.2.2.2)
    fun o => ind (W o.1 r.2.2.1 (forgeryOf a r.2.1.l.s r.1).M)
theorem tested_playing (W : Test G) (𝒜 : Adversary G) : tested bareStep W (playing 𝒜) =
    mean (unif (Rho × Mat)) fun a =>
      mean (lawWith (hV a) ((each G.N fun _ => G.Γ.keygen).via fun x => (vcall (.hash x) : VP G Out))
          (.empty, fun _ => none)) fun k =>
        mean (lawWith (under (hV a) (simHost a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
          (endW W a) := by
  unfold tested
  congr 1; funext a
  unfold playing
  rw [mean_lawWith_seq, via_each]
  congr 1; funext k
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  rw [mean_lawWith_pure]; rfl
/-- From related ends, with each vouch from some session, the event `E` holds at most as often as the test `W`. -/
def Ends (E : Ending G → Prop) (W : Test G) : Prop := ∀ κ a pub (F : Forgery G) (σ : Joint G), Rel κ σ → Sourced a σ.L.s →
  mean (lawWith roL (passes a pub F) σ.TL) (fun r => ind (E ⟨a, pub, F, r.1, σ.L.s⟩)) ≤ endW W a (F, σ.R, σ.VS, σ.TV)

/-- **The lazy game to the views game under the first layer.** -/
theorem lazy_le_tested (hG : G.Fit) {E : Ending G → Prop} {W : Test G} (hE : Ends E W)
    (h0 : ∀ e, Sourced e.a e.s → E e → Nonempty (Fin G.U)) (𝒜 : Adversary G) :
    lazyChance 𝒜 E ≤ (tested bareStep W (playing 𝒜)).toReal + lazyChanceT 𝒜 badL := by
  rw [lazyChance_eq_traced, lazyChanceT_eq, lazyChanceT_eq, tested_playing]
  have le1V : ∀ a r, endW W a r ≤ 1 := fun _ _ => mean_le_one _ fun _ => ind_le_one _
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (le1V _))
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (endL_le_one _ _ _)) ?_
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  let good (pub : Keys G) (r : Forgery G × (LState G × Trace G) × TabL G) : ℝ≥0∞ :=
    if ¬ Bad r.2.1.1 ∧ Sourced a r.2.1.1.s then endL a pub (fun e => E e.toEnding) r else 0
  have good1 : ∀ pub r, good pub r ≤ 1 := fun pub r => by
    simp only [good]; split_ifs; exacts [endL_le_one _ _ _ _, zero_le]
  have run : ∀ (κ : Fin G.U) (k : Fin G.N → G.Γ.PK × G.Γ.SK) (TL : TabL G) (w : World G),
      Rel κ ⟨.empty, TL, .empty, w.1, w.2⟩ →
      mean (lawWith (under roL (lHostT a fun i => (k i).2)) (𝒜 (a, fun i => (k i).1)) ((.empty, []), TL))
          (good fun i => (k i).1) ≤
        mean (lawWith (under (hV a) (simHost a fun i => (k i).2)) (𝒜 (a, fun i => (k i).1)) (.empty, w)) (endW W a) := by
    intro κ k TL w h0
    refine run_good
      (Rl := fun (s : (LState G × Trace G) × TabL G) (t : Sim G × World G) => Rel κ ⟨s.1.1, s.2, t.1, t.2.1, t.2.2⟩)
      (Bd := fun s => Bad s.1.1) (fun x s t r hb => ?_) (fun x s hb => mem_under (stays a _ x s.1.1 hb))
      (good1 _) (fun r hb => if_neg fun c => c.1 hb) (fun F s t r => ?_) _ _ _ h0
    · have := moveStep hG x κ a (fun i => (k i).2) ⟨s.1.1, s.2, t.1, t.2.1, t.2.2⟩ r hb
      unfold under lHostT
      rw [lawWith_map, PMF.map_comp]
      exact Coupled.map this
    · simp only [good]
      split_ifs with c
      · exact hE κ a _ F ⟨s.1.1, s.2, t.1, t.2.1, t.2.2⟩ r c.2
      · exact zero_le
  have split : ∀ pub (r : Forgery G × (LState G × Trace G) × TabL G), Sourced a r.2.1.1.s →
      endL a pub (fun e => E e.toEnding) r ≤ good pub r + endL a pub badL r := fun pub r h => by
    by_cases hb : Bad r.2.1.1
    · exact ((endL_le_one _ _ _ _).trans (le_mean _ fun o _ => (ind_pos (badL_of_bad rfl hb)).ge)).trans le_add_self
    · exact (if_pos ⟨hb, h⟩ : good pub r = _).ge.trans le_self_add
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r hr => split _ r ?_) ?_
  · exact lawWith_inv (Inv := fun s : (LState G × Trace G) × TabL G => Sourced a s.1.1.s)
      (fun x s hs => mem_under (P := fun L => Sourced a L.s) (sources a _ x s.1.1 hs)) _ (fun _ _ e => by cases e) r hr
  · simp only [mean_add]
    refine add_le_add ?_ le_rfl
    rcases isEmpty_or_nonempty (Fin G.U) with hU | ⟨⟨κ⟩⟩
    · refine (mean_le _ fun _ _ => mean_le _ fun r _ => ?_).trans zero_le
      simp only [good]
      split_ifs with c
      · exact mean_le _ fun o _ => (ind_neg fun e => (h0 _ c.2 e).elim hU.elim).le
      · exact le_rfl
    have h := cpl_keys hG.1 κ a (each G.N fun _ => G.Γ.keygen) _
      (fun k => mean (lawWith (under (hV a) (simHost a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
        (endW W a))
      (fun k => mean_le_one (lawWith (under roL (lHostT a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1))
        ((.empty, []), k.2)) (good1 fun i => (k.1 i).1)) fun k k' e => by
        rw [← e.1]; exact run κ k.1 k.2 k'.2 e.2
    rwa [one_mul, add_zero] at h

/-! ## The three events -/
variable {κ : Fin G.U} {σ : Joint G} {a : Rho × Mat} {F : Forgery G}
theorem served_same (h : Rel κ σ) : served a σ.R.l.s F = served a σ.L.s F := by
  have e : ∀ τ l, (σ.L.s.proc τ l).keys = (σ.R.l.s.proc τ l).keys := fun τ l => (h.link.same.proc τ l).keys
  have : ∀ τ, Serves a σ.R.l.s F τ = Serves a σ.L.s F τ := fun τ => by simp only [Serves, e]
  simp only [served, this]
theorem serves_of_served {s : State G} {τ : Fin G.U} (h : served a s F = some τ) : Serves a s F τ := by
  have := List.find?_some h
  exact of_decide_eq_true this
/-- Consent in the served session is consent in the views game. -/
theorem ends_consented : Ends (G := G) Ending.Consented fun ok s M => ¬ (ok ∧ Views.fewFinal s M) := by
  intro κ a pub F σ h _
  by_cases c : Ending.Consented ⟨a, pub, F, True, σ.L.s⟩
  swap
  · exact (mean_le _ fun r _ => (ind_neg fun e => c e).le).trans zero_le
  obtain ⟨τ, hτ, v, hv, hc⟩ := c
  refine (mean_le_one _ fun _ => ind_le_one _).trans (le_mean _ fun o _ => (ind_pos fun w => ?_).ge)
  have e : forgeryOf a σ.R.l.s F = forgeryAt τ F := by
    rw [forgeryOf, served_same h, show served a σ.L.s F = some τ from hτ]; rfl
  have few : Views.fewFinal σ.VS (Names.named τ F.M) := by have := w.2; dsimp only at this; rwa [e] at this
  refine absurd (lt_of_le_of_lt (card_le_card fun l hl => ?_) few) (not_lt.2 hc)
  replace hl := ((@mem_filter (Party G) _ (_) _ l).1 hl).2
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨hl.1, ?_⟩
  rw [(place_named hv.symm).1, (h.centre τ).link.votes.v3 l v hl.1, hl.2]; rfl
/-- A finalization that passes with an honest vouch is valid in the views game. -/
theorem ends_passed (hG : G.Fit) : Ends (G := G) Ending.Passed fun ok _ _ => ok ∧ True := by
  intro κ₀ a pub F σ h₀ hs
  rcases hκ : served a σ.L.s F with _ | κ
  · refine (mean_le _ fun r _ => (ind_neg fun ⟨_, n, h1, h2⟩ => ?_).le).trans zero_le
    obtain ⟨τ, v⟩ := hs _ _ h2
    exact List.find?_eq_none.1 hκ τ (List.mem_finRange τ) (decide_eq_true ⟨n, h1, v⟩)
  have h := h₀.centre κ
  have e : forgeryOf a σ.R.l.s F = forgeryAt κ F := by rw [forgeryOf, served_same h, hκ]; rfl
  obtain ⟨n, hl, k, t, tab, hk, hm⟩ := serves_of_served hκ
  obtain ⟨henc, hterms⟩ := hG.2.2.1 _ _ _ _ hm
  let c : Prop := G.covers F.terms (G.view F.M) ∧ (F.pk.rho = a.1 → F.pk.A = a.2)
  have left : mean (lawWith roL (passes a pub F) σ.TL) (fun r => ind (⟨a, pub, F, r.1, σ.L.s⟩ : Ending G).Passed) ≤
      mean (lawWith roL (accepts (fun x => read (G := G) (.h x)) 55 F.pk (Core.formatted F.salt F.M) F.sig) σ.TL)
        fun r => ind (r.1 ∧ c) := by
    unfold passes
    rw [mean_lawWith_seq, ← mean_ahead Point.law (each G.D fun i =>
      (G.Γ.verify (pub (F.who i)) (G.str F.pk F.terms) (F.vouches i)).via fun x => read (G := G) (.h x)) _
      (fun ok => ind (ok ∧ c))]
    refine mean_mono _ fun r _ => ?_
    rw [mean_lawWith_seq]
    refine mean_mono _ fun r' _ => ?_
    rw [mean_lawWith_pure]
    exact ind_mono fun e => ⟨e.1.2.2.2, e.1.2.1, e.1.2.2.1⟩
  refine left.trans ?_
  by_cases hc : c
  swap
  · exact (mean_le _ fun r _ => (ind_neg fun e => hc e.2).le).trans zero_le
  obtain ⟨hcov, hA⟩ := hc
  obtain ⟨v, hv, hkv⟩ := exists_global hG.1 (hG.2.2.2 κ k tab _ (hterms ▸ hcov))
  obtain ⟨hpl, hbody⟩ := place_named hv
  have hw : G.views.view (Names.named κ F.M) / G.L = G.offset κ + k := by rw [hpl, ← hkv]; exact index_div κ v
  obtain ⟨key, hkey, ht⟩ := h.link.votes.keys _ k t hl hk
  have hpk : F.pk = PK.of a key.t := by
    obtain ⟨e1, e2⟩ := PK.encode_inj henc
    have e3 := hA e1
    rcases hF : F.pk with ⟨rho, A, t1⟩
    rw [hF] at e1 e2 e3
    simp only [PK.of] at e1 e2 e3 ⊢
    rw [e1, e2, e3, ht]
  have hval : Views.valid a σ.VS (forgeryAt κ F) = (do
      let ok ← accepts (Views.hashH (St := G.views)) 55 F.pk (Core.formatted F.salt F.M) F.sig
      pure (G.views.view (Names.named κ F.M) / G.L < G.views.U ∧
        G.views.view (Names.named κ F.M) / G.L = G.views.view (Names.named κ F.M) / G.L ∧ ok)) := by
    have e : σ.VS.keys (forgeryAt κ F).κ = some key := by
      show σ.VS.keys (G.views.view (Names.named κ F.M) / G.L) = _
      rw [hw]; exact hkey
    unfold Views.valid
    rw [e, hpk]
    show (accepts _ 55 _ (Core.formatted F.salt (G.views.body (Names.named κ F.M))) F.sig >>= _) = _
    rw [hbody]
    rfl
  unfold endW
  dsimp only
  rw [e, hval, mean_lawWith_seq, accepts_via, accepts_via (Views.hashH (St := G.views)),
    mean_hash _ (fun ok => ind (ok ∧ c)) σ.TL σ.TV h.link.tabs.h]
  refine mean_mono _ fun r _ => ?_
  rw [mean_lawWith_pure]
  exact ind_mono fun e => ⟨⟨hw ▸ key_index_lt κ k, rfl, e.1⟩, trivial⟩
/-- Without consent in the served session, such a finalization wins the views game. -/
theorem ends_rest (hG : G.Fit) :
    Ends (G := G) (fun e => e.Passed ∧ ¬ e.Consented) fun ok s M => ok ∧ Views.fewFinal s M := by
  intro κ₀ a pub F σ h₀ hs
  by_cases cons : Ending.Consented ⟨a, pub, F, True, σ.L.s⟩
  · exact (mean_le _ fun r _ => (ind_neg fun e => e.2 cons).le).trans zero_le
  rcases hκ : served a σ.L.s F with _ | κ
  · refine (mean_le _ fun r _ => (ind_neg fun ⟨⟨_, n, h1, h2⟩, _⟩ => ?_).le).trans zero_le
    obtain ⟨τ, v⟩ := hs _ _ h2
    exact List.find?_eq_none.1 hκ τ (List.mem_finRange τ) (decide_eq_true ⟨n, h1, v⟩)
  have h := h₀.centre κ
  have e : forgeryOf a σ.R.l.s F = forgeryAt κ F := by rw [forgeryOf, served_same h, hκ]; rfl
  obtain ⟨n, hl, k, t, tab, hk, hm⟩ := serves_of_served hκ
  obtain ⟨henc, hterms⟩ := hG.2.2.1 _ _ _ _ hm
  by_cases hcov : G.covers F.terms (G.view F.M)
  swap
  · unfold passes
    rw [mean_lawWith_seq]
    refine (mean_le _ fun r _ => ?_).trans zero_le
    rw [mean_lawWith_seq]
    refine mean_le _ fun r' _ => ?_
    rw [mean_lawWith_pure]
    exact (ind_neg fun e => hcov e.1.1.2.1).le
  obtain ⟨v, hv, hkv⟩ := exists_global hG.1 (hG.2.2.2 κ k tab _ (hterms ▸ hcov))
  have few : Views.fewFinal σ.VS (Names.named κ F.M) := by
    refine lt_of_le_of_lt (card_le_card (t := {l | l ∉ G.C ∧ (σ.L.s.proc κ l).v3 v = some F.M}) fun l hl => ?_)
      (not_le.1 fun c => cons ⟨κ, hκ, v, hv.symm, c⟩)
    replace hl := ((@mem_filter (Party G) _ (_) _ l).1 hl).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hl.1, ?_⟩
    have h2 := hl.2
    rw [(place_named hv).1, h.link.votes.v3 l v hl.1] at h2
    obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.1 h2
    rw [hy, (Names.named_inj e2).2]
  refine le_trans (mean_mono _ fun r _ => ind_mono fun e => e.1) ((ends_passed hG κ₀ a pub F σ h₀ hs).trans ?_)
  unfold endW
  dsimp only
  rw [e]
  exact mean_mono _ fun o _ => ind_mono fun w => ⟨w.1, few⟩
end Freshet.Dealing.LazyViews
