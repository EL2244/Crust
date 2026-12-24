import Frm.GatShamir
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Pb L X X₀ M U O A C : Type}

theorem map_pure' {α β : Type} (f : α → β) (x : α) : (Dist.pure x).map f = Dist.pure (f x) := by
  simp [Dist.map, Dist.bind, Dist.pure]
/-- A source with hidden values beside its records has records that are created by calls of the adversary (Born) if the source has. -/
noncomputable def maskBorn (S : Src Pt Pb X₀ A C) (Z : Born S.init S.hon S.adv) (D : Dist U) (emb : U → Nat → X₀ → X) :
    Born (withMask S D emb).init (withMask S D emb).hon (withMask S D emb).adv where
  entry (s : U × S.σ) g := (Z.entry s.2 g).map fun x => (x.1, emb s.1 g x.2)
  val (s : U × S.σ) g := (Z.val s.2 g).map (emb s.1 g)
  Live (s : U × S.σ) g := Z.Live s.2 g
  born := Z.born
  Ok (s : U × S.σ) := Z.Ok s.2
  ok0 s h := by obtain ⟨u, _, h⟩ := supp_bind h; obtain ⟨t, ht, rfl⟩ := supp_map h; exact Z.ok0 t ht
  okS s a r h o := by obtain ⟨t, ht, rfl⟩ := supp_map h; exact Z.okS _ a t ht o
  start s g h := by obtain ⟨u, _, h⟩ := supp_bind h; obtain ⟨t, ht, rfl⟩ := supp_map h; exact Z.start t g ht
  read s i g o := by
    obtain ⟨x, e, hx⟩ := Z.read s.2 i g o
    refine ⟨x.map fun x => (x.1, emb s.1 g x.2), ?_, fun z ez => ?_⟩
    · show (S.hon s.2 (i, g)).map (fun r => (r.1.map fun x => (x.1, emb s.1 g x.2), (s.1, r.2))) = _
      rw [e]; exact map_pure' _ _
    · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 ez
      exact ⟨by simp only [(hx y rfl).1, Option.map_some], (hx y rfl).2⟩
  keep s a r g z h e := by
    obtain ⟨t, ht, rfl⟩ := supp_map h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Z.keep _ a t g y ht hy, Option.map_some]
  live s a r g h e := by obtain ⟨t, ht, rfl⟩ := supp_map h; exact Z.live _ a t g ht e
  link s g z e := by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e; simp only [Z.link _ g y hy, Option.map_some]
  stay s a r g z h e := by
    obtain ⟨t, ht, rfl⟩ := supp_map h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Z.stay _ a t g y ht hy, Option.map_some]
  fixed s a r g h e := by obtain ⟨t, ht, rfl⟩ := supp_map h; simpa only [Option.isSome_map] using Z.fixed _ a t g ht e

variable [CommRing K] [Mod K X] [Mod K M] [Mod K O] {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)
/-- **Conditional sums on a dealer with coins of its own**, for values and masks in a finite module listed by u. -/
theorem gate_dealt {R : Type} (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := X) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') (hc : ∀ i, S.com i = 0) {u : List (X × M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv) :
    Realizes 0 (gateEngine V γ S co B Q'
      (dealerG S B.cor (coins K (unif u) (S.dim 0)) (maskBorn Y Z D fun w g x => (x, V.cov w g))))
      (((((simG R B.cor (coins K (unif u) (S.dim 0)) Z.born).left _ _).right _ _).right _ _).comp
        (((quadSim S (locP S co) B.cor d A C).right _ _).comp (covSim V γ B.cor A C))) ((gbox B Q').on Y) :=
  gate_of V γ S co B Q' hD hd hQ hL hS hV hC hM
    (dealerG_realizes (covered V Y) (maskBorn Y Z D fun w g x => (x, V.cov w g)) hc hS (fair_unif S hn hm))

end Frm.Dl
