import ExactSeeds.Proof.RoundsViewsKeys
import ExactSeeds.Proof.RoundsViewsCalls
/-! # The claims on approvals and on many keys pass to batches in rounds -/
noncomputable section
namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch

theorem gamesSimulated : GamesSimulated := fun W Γ G Δ C cap h => by
  have many (new) (B : KeyForger W Γ Δ) : (keysWin W Γ Δ C cap new B).Same
      ((keysToIdeal W Γ Δ B).serve (Keys.own W Γ Δ.rule C cap) [] >>= fun r => match r.2[r.1.1]? with
        | some ⟨a, s, some true, st⟩ => do pure ((← accepts W.hash 55 (.of a (image a.2 s)) r.1.2.1 r.1.2.2) ∧ new st r.1.2.1 r.1.2.2)
        | _ => pure False) :=
    ((keysViews W Γ G Δ C cap _ B h).left _).trans (.of_eq (by
      simp only [keysOverIdeal, keysToIdeal, serve_map, bind_map_left]; rfl))
  refine ⟨fun k B => Prog.Same.pr (.right _ fun a => .right _ fun s => ((views W Γ G Δ C cap _ s _ _ h).left _).trans (.of_eq ?_)) _,
    fun B => ⟨fun strong => ((many _ B).trans (.of_eq ?_)).pr W.env, fun k => ((many _ B).trans (.of_eq ?_)).pr W.env,
      fun n => generates_keysToIdeal⟩⟩
  · simp only [overIdeal, toIdeal, serve_map, bind_map_left]
    rfl
  all_goals
    refine congrArg _ (funext fun ⟨⟨j, m, σ⟩, ks⟩ => ?_)
    dsimp only
    generalize ks[j]? = o
    rcases o with _ | ⟨a, s, _ | _ | _, st⟩ <;> rfl
theorem fewVotes_of (one : Approvals.OneKey) (many : Approvals.ManyKeys) : FewVotes := fun H e Γ G Δ C cap k h hk => by
  obtain ⟨a, b⟩ := gamesSimulated (.plain H e) Γ G Δ C cap h
  refine ⟨fun B => ?_, fun B => ?_⟩
  · rw [a, simulated _ Γ G Δ C cap false B h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact one H e Γ Δ.rule C cap k _ h.1 hk
  · rw [(b B).1, (b B).2.1]
    exact many H e Γ Δ.rule C cap k _ h.1 hk
theorem roundsKeysUnforgeable_of (keys : Keys.Unforgeable) (votes : Approvals.Unforgeable) : Batch.KeysUnforgeable :=
  fun H e Γ G Δ C Q n L B h hC small runs => by
    obtain ⟨a, b, c⟩ := (gamesSimulated (.plain H e) Γ G Δ C Q h).2 B
    have k := keys H e Γ Δ.rule C Q n L _ h.1 hC small (c _ runs)
    exact ⟨(a false).le.trans k.1, (b _).le.trans (votes H e Γ Δ.rule C Q n L _ h.1 hC small (c _ runs)), (a true).le.trans k.2⟩
theorem roundsWhole_of (whole : Further.Whole) : Batch.Whole :=
  fun X b Γ G Δ C strong Q n L M B pre solver h hC small runs tries ball => by
    obtain ⟨a, -, c⟩ := (gamesSimulated (Fips204.Fixed.plain X b) Γ G Δ C Q h).2 B
    have w := whole X b Γ Δ.rule C strong Q n L M _ pre solver h.1 hC small (c _ runs) tries ball
    exact ⟨(a strong).le.trans w.1, w.2⟩
theorem roundsAtDesign_of (design : Further.AtDesign) : Batch.AtDesign :=
  fun X Γ G Δ C strong Q n B pre solver h hC slots f hQ runs => by
    obtain ⟨a, -, c⟩ := (gamesSimulated (Fips204.Fixed.plain X .least) Γ G Δ C Q h).2 B
    exact (a strong).le.trans (design X Γ Δ.rule C strong Q n _ pre solver h.1 hC slots f hQ (c _ runs))
end ExactSeeds.Proof
