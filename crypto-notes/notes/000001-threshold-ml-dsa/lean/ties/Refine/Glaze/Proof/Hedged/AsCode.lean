import Refine.Glaze.Proof.Crate.AsCode
import Refine.Glaze.Proof.Public
import Refine.Glaze.Statement.Hedged
/-! # The public calls beside the game with hedged seeds -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
theorem startReached {Y : Setup} (K : Funs Y) (h g dealt i S m seed) (s : Hosted Y) (a : HasSigner (Y := Y) i S) :
    ∀ z ∈ (wholeAt K h g dealt (.inr (.send i S (.start m))) seed s).support, z = (none, s) ∨ ∃ B c,
      (z.1, z.2.signers i S) = seen (s.signers i S) (wholeStep ((K.over h).X g B) (dealt i) i S { s.signers i S with coins := c } (.start m (str seed))) := by
  intro z hz
  have run (B σ s') (e : s'.signers i S = s.signers i S) (hz : z ∈ (runsTold (K.over h) g dealt i S (.start m) seed B σ s').support) :
      (z.1, z.2.signers i S) = seen (s.signers i S) (wholeStep ((K.over h).X g B) (dealt i) i S σ (.start m (str seed))) := by
    have := (hosts Y (K.over h) g dealt i S s').1 (.start m) seed B σ (by simp)
    have m' : (z.1, z.2.signers i S) ∈ ((runsTold (K.over h) g dealt i S (.start m) seed B σ s').map (fun z => (z.1, z.2.signers i S))).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
    rw [this, PMF.support_pure, Set.mem_singleton_iff, e] at m'
    exact m'
  simp only [wholeAt, if_neg (not_not.2 a)] at hz
  split at hz
  · split_ifs at hz
    all_goals first
      | (simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; exact .inl hz)
      | (obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz; have := run _ _ _ (by rfl) hr; exact .inr ⟨_, _, this⟩)
  · exact .inr ⟨0, _, run _ _ _ rfl hz⟩
theorem hostsHedged_of : HostsHedged := by
  intro Y K h g dealt i S x seed s a
  refine ⟨fun st ns => ?_, fun m => startReached K h g dealt i S m seed s a⟩
  cases x with
  | commit m =>
    unfold wholeAt wholeStep
    dsimp only [Request.call]
    rw [if_neg (not_not.2 a), PMF.pure_map]
    congr 1
    simp only [↓reduceIte]
    generalize Signer.step _ _ _ (s.signers i S) _ = r
    rcases r with _ | ⟨y, σ'⟩ <;> simp [seen]
  | check m => simp only [wholeAt, if_pos (And.intro a st)]; exact (hosts Y (K.over h) g dealt i S s).1 _ seed 0 _ (by simp)
  | score m => simp only [wholeAt, if_pos (And.intro a st)]; exact (hosts Y (K.over h) g dealt i S s).1 _ seed 0 _ (by simp)
  | prove m => simp only [wholeAt, if_pos (And.intro a st)]; exact (hosts Y (K.over h) g dealt i S s).1 _ seed 0 _ (by simp)
  | start m => simp at ns
  | _ => simp [Request.step] at st
theorem hedgedAsCode_of : HedgedAsCode := by
  intro _ g A K Z a hw m ok inside pr ea hr per fit mine ρ hρ t₀ n₀ A' e Δ rules heavy shape L C n Qr Y F T B s i S X H σ h c okc x u ec seed
  have := offer_eq σ c okc
  have st := h.stands (Glaze.joined g A _ K Z hw m ok inside pr)
  rw [st.key, st.group, if_neg fun y => y.2 mine] at this
  obtain ⟨c', ok', call, run⟩ := this
  have same : c'.call = x.call seed := by
    rw [call, ec, H.key]
    have z : str (0 : Glaze.Game.B32) = .replicate 32 0 := List.ofFn_const 32 0
    cases x <;> simp [seed, z, Request.fresh, Request.call, Request.step, Call.hedged, hedge, Glaze.stream, keyFor]
  rw [run, ← same]
  exact ((asCode g A K Z a hw m ok inside pr ea hr per fit).2 ρ hρ t₀ n₀ A' e Δ rules heavy shape L C n Qr F T B s i S H).1 σ h c' ok'
end Refine.Glaze.Play
