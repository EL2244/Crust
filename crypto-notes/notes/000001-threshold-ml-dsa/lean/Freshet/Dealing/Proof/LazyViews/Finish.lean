import Freshet.Dealing.Proof.LazyViews.Steps
import Common.Tools.Encoding
/-! # The end of the two runs

An honest vouch from a session names a key that an honest party formed there, which is the views game's key of the
block's view. The stock verifier reads `H` alone, which is equal on both sides, and the calls that test the card's vouches
before it do not change the law of its verdict. The honest finalize votes on the block in the views game are among those
that the preparation's game counts. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α β : Type}

/-- Calls of random oracles made ahead do not change the law of a program's result. -/
theorem mean_ahead {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (q : Prog Z V β)
    (φ : β → ℝ≥0∞) (T : Tab V) :
    mean (lawWith (ro ν) p T) (fun r => mean (lawWith (ro ν) q r.2) fun r' => φ r'.1) =
      mean (lawWith (ro ν) q T) fun r' => φ r'.1 := by
  induction p generalizing T with
  | ret x => exact mean_pure _ _
  | draw μ k ih => simp only [lawWith, mean_bind, ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases h : T z with _ | v
    · rw [ro_none ν h, mean_map]
      exact (ro_early ν z q T h (φ := fun r' => φ r'.1) fun _ _ _ => rfl).symm
    · rw [ro_some ν h, mean_pure]
/-- A program on `H` alone has one law of its result in both games. -/
theorem mean_hash (p : P α) (φ : α → ℝ≥0∞) (TL : TabL G) (TV : TabV G) (h : ∀ x, TL (.h x) = TV (.h x)) :
    mean (lawWith roL (p.via fun x => read (G := G) (.h x)) TL) (fun r => φ r.1) =
      mean (lawWith roV (p.via (Views.hashH (St := G.views))) TV) fun r => φ r.1 := by
  induction p generalizing TL TV with
  | ret x => simp only [Prog.via, lawWith, mean_pure]
  | draw μ k ih =>
    simp only [Prog.via, lawWith, mean_bind]
    exact congrArg _ (funext fun b => ih b TL TV h)
  | ask x k ih =>
    show mean ((roL (.h x) TL).bind fun r => lawWith roL ((k r.1).via fun x => read (G := G) (.h x)) r.2) _ =
      mean ((roV (.h x) TV).bind fun r => lawWith roV ((k r.1).via (Views.hashH (St := G.views))) r.2) _
    rw [mean_bind, mean_bind]
    rcases e : TV (.h x) with _ | v
    · rw [roL, roV, ro_none _ ((h x).trans e), ro_none _ e, mean_map, mean_map]
      refine congrArg _ (funext fun v => ih v _ _ fun y => ?_)
      dsimp only
      by_cases hy : y = x
      · subst hy; simp only [update_self]
      · rw [update_of_ne (fun e => hy (Point.h.inj e)), update_of_ne (fun e => hy (Views.Point.h.inj e)), h]
    · rw [roL, roV, ro_some _ ((h x).trans e), ro_some _ e, mean_pure, mean_pure]
      exact ih v TL TV h
theorem accepts_via {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (ω : ℕ) (k : PK) (m : Bytes) (sg : Sig) :
    accepts hash ω k m sg = (accepts (call : Bytes → P Out) ω k m sg).via hash := by
  rw [via_accepts']; simp only [via_call]

theorem mem_finalizers {s : State G} {a : Rho × Mat} {pk : PK} {M : Bytes} {i : Party G} :
    i ∈ s.finalizers a pk M ↔ i ∉ G.C ∧ ∃ κ v t, G.global κ v = G.view M ∧ (s.proc κ i).keys (keyOf v) = some t ∧
      (PK.of a t).encode = pk.encode ∧ (s.proc κ i).v3 v = some M := by
  simp only [State.finalizers, mem_filter, mem_univ, true_and]

/-- **The end.** -/
theorem finish (hG : G.Fit) : Finish G := by
  intro κ a pub F σ h
  by_cases hv : ∃ n, F.who n ∉ G.C ∧ VouchedIn a σ.L.s κ (F.who n) (G.str F.pk F.terms)
  swap
  · exact (mean_le _ fun r _ => (ind_neg fun e => hv e.2).le).trans zero_le
  obtain ⟨n, hl, k, t, tab, hk, hm⟩ := hv
  obtain ⟨henc, hterms⟩ := hG.2.2.1 _ _ _ _ hm
  -- the verdict of the lazy game, through the verifier alone
  let c : Prop := G.covers F.terms (G.view F.M) ∧ (F.pk.rho = a.1 → F.pk.A = a.2) ∧
    #(σ.L.s.finalizers a F.pk F.M) < G.N - 2 * G.f
  have left : mean (lawWith roL (passes a pub F) σ.TL)
      (fun r => ind ((⟨a, pub, F, r.1, σ.L.s⟩ : Ending G).Forged ∧ ∃ n, F.who n ∉ G.C ∧
        VouchedIn a σ.L.s κ (F.who n) (G.str F.pk F.terms))) ≤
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
    exact ind_mono fun e => ⟨e.1.1.2.2.2, e.1.1.2.1, e.1.1.2.2.1, e.1.2⟩
  refine left.trans ?_
  by_cases hc : c
  swap
  · exact (mean_le _ fun r _ => (ind_neg fun e => hc e.2).le).trans zero_le
  obtain ⟨hcov, hA, hfew⟩ := hc
  -- the key of the block's view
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
  have few : Views.fewFinal σ.VS (Names.named κ F.M) := by
    refine lt_of_le_of_lt (card_le_card fun i hi => ?_) hfew
    obtain ⟨-, hi1, hi2⟩ := mem_filter.1 hi
    have e3 : (σ.L.s.proc κ i).v3 v = some F.M := by
      refine Option.map_injective (fun _ _ e => (Names.named_inj e).2 : Injective (Names.named κ)) ?_
      rw [← h.link.votes.v3 i v hi1, ← hpl]; exact hi2
    obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 (h.link.inv.v3Keys i v (by rw [e3]; exact Option.some_ne_none _))
    obtain ⟨key', hkey', e4⟩ := h.link.votes.keys i (keyOf v) t' hi1 ht'
    rw [hkv, hkey] at hkey'
    have e5 : (PK.of a t').encode = F.pk.encode := by rw [hpk, ← e4, Option.some.inj hkey']
    exact mem_finalizers.2 ⟨hi1, κ, v, t', hv.symm, ht', e5, e3⟩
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
  rw [hval, mean_lawWith_seq, accepts_via, accepts_via (Views.hashH (St := G.views)),
    mean_hash _ (fun ok => ind (ok ∧ c)) σ.TL σ.TV h.link.tabs.h]
  refine mean_mono _ fun r _ => ?_
  rw [mean_lawWith_pure]
  exact ind_mono fun e => ⟨⟨hw ▸ key_index_lt κ k, rfl, e.1⟩, few⟩
end Freshet.Dealing.LazyViews
