import ExactSeeds.Statement.RealDealers
import ExactSeeds.Proof.DealingsLeaders
import ExactSeeds.Proof.RedrawRule
/-! # The game with real dealers, down to the stock signer -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common ExactSeeds.Lines ExactSeeds.Batch Batch
theorem realDealers : RealDealers := by
  intro W Γ G X S h cap give
  suffices step : ∀ pk s x u, (X.steps W Γ S h cap pk s x u).Same (steps pk.1.2 (circuits W Γ (X.dealing S h) S.C cap pk s) x u) from
    ⟨step, fun _ _ => Prog.Same.pr (.right _ fun _ => .right _ fun _ => .left (.serve_host _ (step _ _) _) _) _⟩
  intro pk s x u
  rcases x with x | x | ⟨b, p⟩ | _ | _
  case inr.begin =>
    obtain ⟨d, st⟩ := u
    simp only [Dealers.steps, steps]
    cases d.reqs[b]? with
    | none => rfl
    | some r =>
      simp only [Option.elim_some]
      split_ifs
      · refine .left ?_ _
        have := Prog.Same.sample_map (Q := W.Q) (R := W.R) (X.deal S r p) (fun v => (v.2, X.clear r v.1)) fun v =>
          pure { st with values := (st.values.1, st.values.2.1, update st.values.2.2 b (some v)) }
        rw [(give r p).1] at this
        exact this.symm.trans (Prog.Same.symm (Prog.Same.sample_pair (draw G r) ((X.dealing S h).rest r) _))
      · rfl
  all_goals rfl
theorem realize_of (bound : WrittenUnforgeable) {Γ : Profile} {G : Program Γ.N} {X : Dealers G} {S : Sets Γ.N G.f} (hS : S.Valid)
    (ties : ∀ r p F D, ∃ y, X.Tie r p F y D) (give : ∃ h, X.Give S h) (valid : Γ.Valid) (hG : G.Sound) (slots : G.slots = Γ.σ)
    (f : G.f = Γ.f) : X.Realize Γ S := by
  obtain ⟨h, give⟩ := give
  refine ⟨ties, h, fun r p v hv => congrArg (X.entries r p.1) ((give r p).2.1 v hv), fun W cap strong B =>
    ((realDealers W Γ G X S h cap give).2 strong B).trans (writtenSimulated W Γ G _ _ cap strong B valid hG slots f),
    fun H e Q L B hδ => ?_⟩
  simp only [(realDealers _ Γ G X S h Q give).2]
  exact bound H e Γ G _ S.C Q L B valid hG slots f ((card_le_card hS.1).trans (hS.2.1.trans f).le) hδ
theorem cast_num (s : Pool) (x : ZMod s.m) : (num s.n (bit x.val) : ZMod s.m) = x := by rw [num_val, ZMod.natCast_zmod_val]
theorem codesRealize_of (bound : WrittenUnforgeable) : CodesRealize := fun _ G K k _ P ι _ S c hΓ hS hc hk =>
  realize_of bound (G := G.onCodes k) hS (fun _ p _ D => ⟨fun s g d => bit (s.sign * p s g d + c.shift D s g d).val,
    fun s _ _ _ _ _ => cast_num s _⟩) (codesDealt _ K k P ι G S c hS hc) hΓ.1 ((programs _ G hΓ.2.2.2).1 k hk hc.1) hΓ.2.1 hΓ.2.2.1
theorem leadersRealize_of (bound : WrittenUnforgeable) : LeadersRealize := fun _ G c S hΓ hS hf hc room => by
  have give := leadersDealt _ c G S hS hf (by omega)
  have hG := (programs _ G hΓ.2.2.2).2 c hc room
  refine ⟨realize_of bound (G := G.onLeaders c) hS (fun r p F D => ⟨fun s l o => bit (ZMod.val _), fun s _ _ _ _ _ => cast_num s _⟩)
    give.1 hΓ.1 hG hΓ.2.1 hΓ.2.2.1, realize_of bound (G := G.onLeaders c) hS (fun r p F D =>
      ⟨(fun s l o => bit (S.aim G p 0 D s l o).val, S.aim G p 0 D .round), ?_⟩) give.2 hΓ.1 hG hΓ.2.1 hΓ.2.2.1⟩
  dsimp only [Sets.targets]
  split_ifs
  exacts [fun _ _ _ _ => cast_num .round _, fun s _ _ _ _ _ => cast_num s _]
end ExactSeeds.Proof
