import RobustTables.Proof.Run.Plan

/-! # The run for `u`: one move of a run is one step of the inner game -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Fold
variable {Q β α : Type} {A : Q → Type} (g : (z : Q) → β → PMF (A z × β)) {U : Sets p.Party p.f} {val : Under → Under}

/-- The record of the runs and the state of the tools, as the game keeps them. -/
def track (P : Pub Y C) (S : Priv Y C) : Y.Track := ⟨P.known, fun b => (P.offers b).map fun o => (o.1, S.masks b), P.string, P.runs⟩
def tools (P : Pub Y C) (S : Priv Y C) : Tools Y C := ⟨P.ch, P.hs, S.wl, P.cs, S.tl⟩

theorem both_pure {α α' : Type} {a : α} {a' : α'} {φ : α → ℝ≥0∞} {φ' : α' → ℝ≥0∞} (e : φ a = φ' a') : mean (.pure a) φ = mean (.pure a') φ' := by
  rw [mean_pure, mean_pure, e]
theorem law_extra (z : Y.Extra C) (s : β × Tools Y C) : lawWith (machine g) (extra z) s = machine g (.inl (.inr z)) s := by
  simp only [extra, lift, own, via_call]; exact lawWith_call _ _ _
theorem law_tool (x : Y.Tool C) (s : β × Tools Y C) : lawWith (machine g) (tool x) s = machine g (.inr x) s := lawWith_call _ _ _
theorem law_act (o : Op Y C) (S : Priv Y C) : lawWith (valued U val) (act o) S = valued U val o S := lawWith_call _ _ _
theorem law_lift (x : Prog Q A α) (t : β) (τ : Tools Y C) :
    lawWith (machine g) (lift (lift x) : Y.Over C Q A α) (t, τ) = (lawWith g x t).map fun r => (r.1, r.2, τ) := by
  rw [lawWith_abs (h := g) (fun t : β => (t, τ)) (h' := fun z s => (g z s.1).map fun r => (r.1, r.2, s.2)) (fun _ _ => rfl), lift, lift, lawWith_via,
    lawWith_via]
  congr 1
  funext z s
  rw [lawWith_call, lawWith_call]; rfl
theorem mean_world (c : Ask Y C) (P : Pub Y C) (S : Priv Y C) (φ : c.Ans × Pub Y C × Priv Y C → ℝ≥0∞) :
    mean (world U val c (P, S)) φ = mean (lawWith (valued U val) (steps c.F c.v c.x P) S) fun r => φ (r.1.1, r.1.2, r.2) := mean_map _ _ _

/-- The record `F'` and the values `v'` agree with those that the offers keep. -/
structure Agree (val : Under → Under) (F F' : X.Front) (v' : Under) (P : Pub Y C) : Prop where
  names : F'.names = F.names
  stage : F'.stage = F.stage
  crew : ∀ j b, F.stage j b = .ready → j ∈ X.crew b \ C
  held : ∀ b o, P.offers b = some o → v'.s = (val o.2.1).s ∧ ∀ a ∈ X.attempts b,
    v'.x a = (val o.2.1).x a ∧ v'.r a = (val o.2.1).r a ∧ F.at' (some (.attempt a)) = o.2.2 a
variable {F F' : X.Front} {v v' : Under} {P : Pub Y C} (S : Priv Y C)

theorem onBatch_eq (hR : Reads Y C U) (h : Agree val F F' v' P) (j : p.Party) (b : Name) :
    (P.ground b = none ∧ ∀ (γ : Type 1) (no : γ) f, onBatch F' v' (track P S) j b no f = no) ∨
    ∃ G G', P.ground b = some G ∧ (∀ u : Y.Sight, u.sending C U.1 G' b j = u.sending C U.1 (S.fill val b G) b j ∧
      u.entering C G' b j U = u.entering C (S.fill val b G) b j U) ∧
      ∀ (γ : Type 1) (no : γ) f, onBatch F' v' (track P S) j b no f = if Ready C F j b then f G' else no := by
  rcases hk : P.known with _ | k
  · exact .inl ⟨by simp [Pub.ground, hk], fun _ _ _ => by simp [onBatch, track, hk]⟩
  rcases ho : P.offers b with _ | o
  · exact .inl ⟨by simp [Pub.ground, hk, ho], fun _ _ _ => by simp [onBatch, track, hk, ho]⟩
  refine .inr ⟨⟨o.2.1, k, o.1, 0, o.2.2⟩, ⟨v', k, o.1, S.masks b, fun a => F'.at' (some (.attempt a))⟩, by simp [Pub.ground, hk, ho],
    fun u => hR _ _ b j u (fun a ha => ?_) (h.held b o ho).1 rfl rfl rfl, fun _ no f => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (h.held b o ho).2 a ha
    exact ⟨h1, h2, (congrArg (fun n : Option Item → Option (Wire.Named X.R) => (n (some (.attempt a))).getD {}) h.names).trans h3⟩
  · have : Ready C F j b ↔ F'.stage j b = .ready := by rw [h.stage]; exact ⟨fun k => k.1, fun k => ⟨k, h.crew j b k⟩⟩
    simp only [onBatch, track, hk, ho, Option.map_some, this]

section
variable {γ : Type} (t : β) (τ : Tools Y C) (φ : γ × β × Tools Y C → ℝ≥0∞) (ψ : γ × Priv Y C → ℝ≥0∞)
theorem mean_chain (z) (f : SeedEngine.Hashing.Ans Y.Coins z → Y.Over C Q A γ) : mean (lawWith (machine g) (extra (.inl z) >>= f) (t, τ)) φ =
    mean (chainRo z τ.ch) fun r => mean (lawWith (machine g) (f r.1) (t, { τ with ch := r.2 })) φ := by
  rw [mean_lawWith_seq, law_extra]; exact mean_map _ _ _
theorem mean_send (c) (f : Y.Msg → Y.Over C Q A γ) : mean (lawWith (machine g) (tool (.inl c) >>= f) (t, τ)) φ =
    mean (Wording.ideal c τ.wl) fun r => mean (lawWith (machine g) (f r.1) (t, { τ with wl := r.2 })) φ := by
  rw [mean_lawWith_seq, law_tool]; exact mean_map _ _ _
theorem mean_say (G b j u) (f : Y.Msg → Code γ) : mean (lawWith (valued U val) (act (.say G b j u) >>= f) S) ψ =
    mean (Wording.ideal (u.sending C U.1 (S.fill val b G) b j) S.wl) fun r => mean (lawWith (valued U val) (f r.1) { S with wl := r.2 }) ψ := by
  rw [mean_lawWith_seq, law_act]; exact mean_map _ _ _
theorem mean_tally (x) (f : Committing.Act.Ans (Y.tallying C).Blinds x → Y.Over C Q A γ) :
    mean (lawWith (machine g) (tool (.inr x) >>= f) (t, τ)) φ = mean (lawWith hashRo
      (Tallying.steps Tallying.ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True x (τ.cs, τ.tl)) τ.hs) fun r =>
      mean (lawWith (machine g) (f r.1.1) (t, { τ with cs := r.1.2.1, tl := r.1.2.2, hs := r.2 })) φ := by
  rw [mean_lawWith_seq, law_tool]; exact mean_map _ _ _
theorem mean_enter (G b j u cs) (f : (Y.tallying C).Entry × Prop → Code γ) : mean (lawWith (valued U val) (act (.enter G b j u cs) >>= f) S) ψ =
    mean (Tallying.ideal (.enter u.last j (tallyFrame C b u) (u.entering C (S.fill val b G) b j U)) S.tl) fun r =>
      mean (lawWith (valued U val) (f (r.1, S.tl.Others u.last (X.crew b) j ∧
        (S.tl.goal u.last (tallyFrame C b u) (u.entering C (S.fill val b G) b j U)).Tight univ)) { S with tl := r.2 }) ψ := by
  rw [mean_lawWith_seq, law_act]; exact mean_map _ _ _
end

theorem onward_mean {G G' : Y.Ground} {j b} {u : Y.Sight} (same : u.sending C U.1 G' b j = u.sending C U.1 (S.fill val b G) b j ∧
      u.entering C G' b j U = u.entering C (S.fill val b G) b j U) (t : β) (φ : (Option (Y.Msg ⊕ Y.Dg) × Y.Track × Passed Y) × β × Tools Y C → ℝ≥0∞) :
    mean (lawWith (machine g) (if u.said.length < Sight.rounds Y b then do
          let m : Y.Msg ← tool (.inl (u.sending C U.1 G' b j))
          pure (some (Sum.inl m), (track P S).put j b u .talking, none)
        else do
          let h : Option Y.Dg ← tool (.inr (.commit u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G' b j U)))
          pure (h.map Sum.inr, (track P S).put j b u (if h = none then .over else .committed), none)) (t, tools P S)) φ =
      mean (lawWith (valued U val) (onward G j b u P) S) fun r => φ ((r.1.1.1, track r.1.2 r.2, r.1.1.2), t, tools r.1.2 r.2) := by
  unfold onward
  rw [same.1, same.2]
  by_cases c : u.said.length < Sight.rounds Y b
  · rw [if_pos c, if_pos c]
    refine (mean_send ..).trans (Eq.trans ?_ (mean_say ..).symm)
    exact mean_congr _ fun r _ => both_pure rfl
  · rw [if_neg c, if_neg c]
    refine (mean_tally ..).trans ?_
    by_cases o : P.cs.Open u.last j (tallyFrame C b u)
    · rw [if_pos o]
      refine Eq.trans ?_ (mean_enter ..).symm
      have o' : (tools P S).cs.Open u.last j ⟨X.crew b, univ, u.name⟩ := o
      simp only [Tallying.steps, if_pos o', Committing.State.commitTo, bind_assoc, mean_lawWith_sample_seq, mean_lawWith_call_seq, pure_bind,
        mean_lawWith_pure]
      rfl
    · have o' : ¬ (tools P S).cs.Open u.last j ⟨X.crew b, univ, u.name⟩ := o
      simp only [Tallying.steps, if_neg o', if_neg o, mean_lawWith_pure]
      rfl

theorem running_mean (hR : Reads Y C U) (h : Agree val F F' v' P) (x : Y.Turn C) (t : β)
    (φ : (x.Reply × Y.Track × Passed Y) × β × Tools Y C → ℝ≥0∞) :
    mean (lawWith (machine g) (running U F' v' (track P S) x) (t, tools P S)) φ =
      mean (world U val ⟨F, v, x⟩ (P, S)) fun r => φ ((r.1.1, track r.2.1 r.2.2, r.1.2), t, tools r.2.1 r.2.2) := by
  rw [mean_world]
  have still {γ : Type} (a : γ) (φ : (γ × Y.Track × Passed Y) × β × Tools Y C → ℝ≥0∞) :
      mean (lawWith (machine g) (pure (a, track P S, none)) (t, tools P S)) φ =
        mean (lawWith (valued U val) (pure ((a, none), P)) S) fun r => φ ((r.1.1.1, track r.1.2 r.2, r.1.1.2), t, tools r.1.2 r.2) :=
    both_pure rfl
  cases x with
  | ask z =>
    cases z with
    | inl z =>
      have e : (∃ b x, (Sum.inl z : Y.Extra C) = .inl (.name (b, x)) ∧ (track P S).offers b = none) ↔ ∃ b x, z = .name (b, x) ∧ P.offers b = none := by
        simp [track]
      simp only [running, steps, e]
      split
      · exact still _ _
      · rw [mean_lawWith_map, mean_lawWith_map, law_extra, mean_lawWith_map, mean_lawWith_sample]
        exact mean_map _ _ _
    | inr z =>
      simp only [running, steps, reduceCtorEq, false_and, exists_false, if_false]
      rw [mean_lawWith_map, mean_lawWith_map, law_extra, mean_lawWith_map, mean_lawWith_sample]
      exact mean_map _ _ _
  | fix k => exact both_pure rfl
  | offer b o =>
    have e : ((track P S).known ≠ none ∧ (track P S).offers b = none ∧ ∀ a ∈ X.attempts b, F'.names (some (.attempt a)) ≠ none) ↔
        P.known ≠ none ∧ P.offers b = none ∧ ∀ a ∈ X.attempts b, F.names (some (.attempt a)) ≠ none := by simp [track, h.names]
    simp only [running, steps, e]
    split
    · rw [mean_lawWith_map, mean_lawWith_map, law_act, mean_lawWith_sample]
      refine Eq.trans (mean_congr _ fun μ _ => ?_) (mean_map _ _ _).symm
      congr 4
      simp only [track, Track.mk.injEq, true_and, and_true]
      funext c
      by_cases k : c = b
      · subst k; simp
      · simp [update_of_ne k]
    · exact still _ _
  | start j b x =>
    rcases onBatch_eq S hR h j b with ⟨e, no⟩ | ⟨G, G', e, same, yes⟩
    · simp only [running, steps, e, no]; exact still _ _
    · simp only [running, steps, e, yes]
      by_cases c : Ready C F j b
      · by_cases c' : P.runs j b = none ∧ ∀ y ∈ P.string b, y = x
        · rw [if_pos c, if_pos (show (track P S).runs j b = none ∧ ∀ y ∈ (track P S).string b, y = x from c'), if_pos (And.intro c c')]
          refine (mean_chain ..).trans (Eq.trans ?_ (mean_lawWith_sample_seq ..).symm)
          refine mean_congr _ fun r _ => (mean_send ..).trans (Eq.trans ?_ (mean_say ..).symm)
          rw [(same _).1]
          exact mean_congr _ fun r _ => both_pure rfl
        · rw [if_pos c, if_neg (show ¬ ((track P S).runs j b = none ∧ ∀ y ∈ (track P S).string b, y = x) from c'), if_neg fun k : _ ∧ _ => c' k.2]
          exact still _ _
      · rw [if_neg c, if_neg fun k : _ ∧ _ => c k.1]; exact still _ _
  | reply j b y =>
    rcases onBatch_eq S hR h j b with ⟨e, no⟩ | ⟨G, G', e, same, yes⟩
    · simp only [running, steps, e, no]; exact still _ _
    · have er : (track P S).runs = P.runs := rfl
      simp only [running, steps, e, yes, er]
      rcases P.runs j b with _ | ⟨u, _ | _ | _⟩
      case some.talking =>
        by_cases c : Ready C F j b
        · by_cases c' : u.Takes b y
          · simp only [if_pos c, if_pos c', if_pos (And.intro c c')]
            refine (mean_chain ..).trans (Eq.trans ?_ (mean_lawWith_sample_seq ..).symm)
            refine mean_congr _ fun r _ => ?_
            split
            · exact both_pure rfl
            · exact onward_mean g S (P := { P with ch := r.2 }) (same ⟨u.name, r.1.1, u.said ++ [(y, r.1.2)]⟩) t φ
          · simp only [if_pos c, if_neg c', if_neg fun k : _ ∧ _ => c' k.2]; exact still _ _
        · simp only [if_neg c, if_neg fun k : _ ∧ _ => c k.1]; exact still _ _
      all_goals simp only [ite_self]; exact still _ _
  | root j b y =>
    rcases onBatch_eq S hR h j b with ⟨e, no⟩ | ⟨G, G', e, same, yes⟩
    · simp only [running, steps, e, no]; exact still _ _
    · have er : (track P S).runs = P.runs := rfl
      simp only [running, steps, e, yes, er]
      rcases P.runs j b with _ | ⟨u, _ | _ | _⟩
      case some.committed =>
        by_cases c : Ready C F j b
        · simp only [if_pos c]
          refine (mean_tally ..).trans ?_
          simp only [Tallying.steps, mean_lawWith_pure]
          exact mean_pure _ _
        · simp only [if_neg c]; exact still _ _
      all_goals simp only [ite_self]; exact still _ _
  | list j b y =>
    rcases onBatch_eq S hR h j b with ⟨e, no⟩ | ⟨G, G', e, same, yes⟩
    · simp only [running, steps, e, no]; exact still _ _
    · have er : (track P S).runs = P.runs := rfl
      simp only [running, steps, e, yes, er]
      rcases P.runs j b with _ | ⟨u, _ | _ | _⟩
      case some.committed =>
        by_cases c : Ready C F j b
        · simp only [if_pos c]
          refine (mean_tally ..).trans ?_
          simp only [Tallying.steps, mean_lawWith_map, mean_lawWith_sample]
          refine mean_congr _ fun r _ => (mean_pure _ _).trans ?_
          by_cases k : r.1.1 = none
          · simp only [if_pos k]; rfl
          · simp only [if_neg k]; rfl
        · simp only [if_neg c]; exact still _ _
      all_goals simp only [ite_self]; exact still _ _
end Fold
end RobustTables.Run
