import RobustTools.Proof.BatchAcrossDefs
/-! The middle world of the wider engine in the mode false is its ideal world. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open SeedEngine.Proof.Game.ToIdeal
variable {y₀ : G.Entry} {X : G.Profile} {M : G.Program → G.Matching}

theorem twin_takes (hX : X.Ok M) {s : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} {c : G.Copy} (hc : s.runs i n = .live c) (e : G.Str) :
    Twin X M (takes₀ X M s i n c e) (takes X M s i n c e) := by
  have deep (hi : i ∈ c.req.prog.dealers) : c.req.prog.layers i ≤ G.deep := by
    obtain ⟨x, hx⟩ := hs i n c (.inr hc)
    exact ((hX.good x _ hx).1.shape.dealers i hi).2.2.1
  unfold takes₀ takes
  dsimp only
  rcases s.tracks c.view.rid with _ | T
  · exact .pure _
  · refine .ite (fun _ => (twin_advance _ _ _ _ _).bind fun o => ?_) fun _ => .pure _
    rcases o with _ | v
    · exact .pure _
    · have t (T : G.Track) := twin_sends (X := X) (M := M) (M c.req.prog) s i n { c with view := v } T deep
      exact .ite (fun _ => ((twin_follows _ _ _).bind fun _ => twin_spoils _ _ _ _ _).bind t) fun _ => (Twin.pure _).bind t

theorem plus_drop (hX : X.Ok M) (c : Plus G) {s : G.Sim × Aux G} (hs : Parsed X s.1) (u : G.Func × Tb G) :
    lawWith (fh X M) ((plusMid y₀ X M c s).via drop) u = lawWith (fh X M) (plusFront y₀ X M c s) u := by
  have other : lawWith (fh X M) (((plusFront y₀ X M c s).via fun d => (call (Sum.inl d) : Plays G _)).via drop) u =
      lawWith (fh X M) (plusFront y₀ X M c s) u := by
    rw [via_via]; simp only [via_call, drop, via_self]
  obtain ⟨s, a⟩ := s
  cases c with
  | fix k => simp only [plusMid, plusFront, via_map, lawWith_map, front_drop hX _ hs]
  | enter i n =>
    rcases hc : s.runs i n with _ | c | c | _ <;> simp only [plusMid, plusFront, hc]
    case joining =>
      split_ifs
      · simp only [via_map, lawWith_map, front_drop hX _ hs]
      · rfl
    all_goals rfl
  | hear i n e =>
    rcases hc : s.runs i n with _ | c | c | _ <;> simp only [plusMid, plusFront, hc]
    case live =>
      split_ifs
      · rfl
      · simp only [via_bind, usr, via_call, drop, lawWith_seq, via_map, lawWith_map, (twin_takes hX hs hc e).law]
    all_goals rfl
  | spoil P rid =>
    rcases hc : s.tracks rid with _ | T <;> simp only [plusMid, plusFront, hc]
    · rfl
    · split_ifs
      · simp only [via_map, lawWith_map, (twin_spoils _ _ _ _ _).law]
      · rfl
  | _ => exact other

theorem parsed_takes₀ {s : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} {c : G.Copy} (hc : s.runs i n = .live c) (e : G.Str) :
    Common.Leaves (fun r => Parsed X r.2) (takes₀ X M s i n c e) := by
  unfold takes₀
  dsimp only
  split
  · split
    · refine Ends.seq _ fun o => ?_
      rcases o with _ | v
      · exact hs
      · dsimp only
        split
        all_goals exact Ends.seq _ fun _ => parsed_sends₀ (L := { c with view := v }) hs _ _ _ (hs i n c (.inr hc)) _
    · exact hs
  · exact hs

theorem parsed_front (c : G.Call) (h : (∃ i, c = .draw i) ∨ ∃ i n y, c = .verdict i n y) {s : G.Sim} (hs : Parsed X s) :
    Common.Leaves (fun r => Parsed X r.2) (Setting.front X M c s) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, n, y, rfl⟩
  · exact Ends.map _ fun _ => hs
  · exact Ends.via (parsed_simulator (.verdict i n y) hs) _

theorem parsed_plusMid (c : Plus G) {s : G.Sim × Aux G} (hs : Parsed X s.1) :
    Common.Leaves (fun r => Parsed X r.2.1) (plusMid y₀ X M c s) := by
  obtain ⟨s, a⟩ := s
  cases c with
  | fix k => exact Ends.map' (parsed_front₀ (.fix k) hs) fun _ h => h
  | enter i n =>
    simp only [plusMid]
    split
    · split
      · exact Ends.map' (parsed_front₀ _ hs) fun _ h => h
      · exact hs
    · exact hs
  | hear i n e =>
    simp only [plusMid]
    split
    · next c hc =>
      split
      · exact Ends.seq _ fun _ => Ends.map' (parsed_takes₀ hs hc e) fun _ h => h
      · exact hs
    · exact hs
  | hash z => refine Ends.via ?_ _; refine Ends.map _ fun _ => ?_; exact hs
  | draw i => refine Ends.via ?_ _; refine Ends.map' (parsed_front (M := M) _ (.inl ⟨i, rfl⟩) hs) fun _ h => ?_; exact h
  | start i x priv =>
    refine Ends.via (Ends.seq _ fun o => ?_) _
    split
    · exact Ends.map' (Ends.via (parsed_simulator _ hs) _) fun _ h => h
    · exact hs
  | result i n => refine Ends.via ?_ _; refine Ends.map _ fun _ => ?_; exact hs
  | probe i P v => exact hs
  | finish i n =>
    refine Ends.via ?_ _
    simp only [plusFront]
    split
    · split
      · exact Ends.map' (parsed_front _ (.inr ⟨_, _, _, rfl⟩) hs) fun _ h => h
      · exact hs
    · exact hs
  | track P rid => exact hs
  | spoil P rid =>
    simp only [plusMid]
    split
    · split
      · exact Ends.map _ fun _ => hs
      · exact hs
    · exact hs
  | look => exact hs
  | clash => exact hs

theorem parsed_midP {mode : Bool} (c : Plus G) (s : MidP G) (hs : Parsed X s.1.1) :
    ∀ r ∈ (midP y₀ X M mode c s).support, Parsed X r.2.1.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (parsed_plusMid c hs) s.2 y hy

theorem midP_drop {α : Type} (p : Prog (Plus G) Plus.Ans α) (s : MidP G) :
    (lawWith (midP y₀ X M false) p s).map (fun r => (r.1, (r.2.1, r.2.2.1.F, r.2.2.2.tab))) =
      lawWith (under (fh X M) fun c S => (plusMid y₀ X M c S).via drop) p (s.1, s.2.1.F, s.2.2.tab) := by
  refine lawWith_abs (fun s : MidP G => (s.1, s.2.1.F, s.2.2.tab)) (fun c s => ?_) p s
  rw [midP, under, under, ← plays_drop]
  simp only [PMF.map_comp]; rfl

theorem toIdealP (hX : X.Ok M) {α : Type} (p : Prog (Plus G) Plus.Ans α) (g : α → ℝ≥0∞) :
    mean (runMidP y₀ X M false p) (fun r => g r.1) = mean (runIdeal y₀ X M p) (fun r => g r.1) := by
  have e (ω : Omega G) : mean (lawWith (midP y₀ X M false) p ((Sim₀, .start), Vault.first ω, Tape.first)) (fun r => g r.1) =
      mean (lawWith (under (fh X M) (plusFront y₀ X M)) p ((Sim₀, .start), (Vault.first ω).F, fun _ => none)) fun r => g r.1 := by
    rw [← lawWith_congr (h := under (fh X M) fun c S => (plusMid y₀ X M c S).via drop) (Inv := fun s => Parsed X s.1.1)
      (fun c s hs => by rw [under, under, plus_drop hX c hs]) (fun c s hs r hr => ?_) p parsed_first]
    · exact ((congrArg (mean · fun r => g r.1) (midP_drop p ((Sim₀, .start), Vault.first ω, Tape.first))).symm.trans (mean_map ..)).symm
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact leaves_via (parsed_plusMid c hs) _ _ _ w hw
  rw [runMidP, mean_bind, runIdeal, Env.mean_law]
  simp only [e, mean_lawWith_serve]
  simp only [func, oracle, Env.random, mean_map, mean_bind, mean_pure, mean_unif_prod, Vault.first, mean_const]
  rfl

end RobustTools.Proof.Batch
