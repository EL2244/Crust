import MoulinHelped.Adaptive.Proof.SaneDefs
import MoulinHelped.Adaptive.Static.Proof.Programs.All
/-! # The set of fallen parties, sure results, and the form of a move -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β : Type} {F D C : Finset (Party G)} {j : Party G}

/-! ## The set of fallen parties -/
@[simp] theorem corrupt_of (C : Finset (Party G)) : @Setup.corrupt (Bad.of C) G = C := by
  ext j
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
theorem Setup.Fit.ok (fit : G.Fit) (h : G.Bears C) : @Setup.Ok (Bad.of C) G :=
  ⟨fit.1, fun ρ => ⟨(fit.2 ρ).1, by rw [corrupt_of]; exact h ρ, (fit.2 ρ).2.2⟩⟩
theorem Setup.Bears.mono (h : G.Bears D) (s : F ⊆ D) : G.Bears F :=
  fun ρ => (card_le_card (inter_subset_inter subset_rfl s)).trans (h ρ)
theorem Setup.Fit.fitting (fit : G.Fit) : Fitting (G := G) Task.plan := @planned (Bad.of (G := G) ∅) G fit
@[simp] theorem Stand.fallen_without (z : Stand G) : (z.without j).fallen = insert j z.fallen := by
  ext i; simp [Stand.fallen, Stand.without]

/-! ## Results that are sure -/
section
variable {m : Type → Type u} [Monad m] [LawfulMonad m] {p q : α → Prop} {q' : β → Prop} {x : m α}
theorem Sure.pure {a : α} (h : p a) : Sure p (pure a : m α) := SatisfiesM.pure h
theorem Sure.bind {f : α → m β} (h : Sure p x) (hf : ∀ a, p a → Sure q' (f a)) : Sure q' (x >>= f) := SatisfiesM.bind h hf
theorem Sure.map {f : α → β} (h : Sure p x) (hf : ∀ a, p a → q' (f a)) : Sure q' (f <$> x) := SatisfiesM.map h (hf _)
theorem Sure.mono (h : Sure p x) (hq : ∀ a, p a → q a) : Sure q x := SatisfiesM.imp h (hq _)
theorem Sure.any (x : m α) : Sure (fun _ => True) x := SatisfiesM.trivial
theorem Sure.run {σ : Type} {x : StateT σ m α} (h : Sure p x) (s : σ) : Sure (fun r => p r.1) (x.run s) :=
  SatisfiesM_StateT_eq.1 h s
end
theorem Sure.pmf {p : α → Prop} {x : PMF α} (h : Sure p x) : ∀ a ∈ x.support, p a := by
  obtain ⟨y, rfl⟩ := h
  intro a ha
  rw [PMF.monad_map_eq_map, PMF.support_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact b.2
theorem Sure.fixed [Bad] {p : α → Prop} {x : X α} (h : Sure p x) (g : Oracles) : ∀ a ∈ (fixed g x).support, p a := by
  obtain ⟨y, rfl⟩ := h
  intro a ha
  rw [Up.fixed_map, PMF.support_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact b.2
theorem Sure.onBox [Bad] {p : α → Prop} {x : OverIdeal α} (h : Sure p x) (g : Oracles) (l : List KeyState) : ∀ r ∈ (onBox G g x l).support, p r.1 := by
  obtain ⟨y, rfl⟩ := h
  intro a ha
  rw [onBox_map, PMF.support_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact b.1.2

/-! ## The form of a move -/
/-- Some reply to each later move. -/
def OnlineMove.some : (x : OnlineMove G) → x.Reply
  | .ora z => (Ora.law z).support_nonempty.some | .look => ([], [], []) | .next .. => .quiet | .sign .. => .quiet
  | .fastSign .. => .quiet | .fastNext .. => .quiet | .peek .. => .other
/-- Surroundings that give fixed values. -/
def fixedMode (T : Table G) (v : ℕ → Pair) (b : Bool) (f : Party G → OutputShares) (e : Response G) : Mode G Id :=
  ⟨fun _ => T, fun _ _ => v, fun _ _ => b, fun _ _ _ => f, fun _ => e, OnlineMove.some⟩
section
variable [Bad] {m : Type → Type u} [Monad m] [LawfulMonad m] (ρ : Task G → Plan) (μ : Mode G m) (w : World G)
omit [Bad] in
theorem sure_drawn (d : Transcript G) : Sure (fun W => ∃ T : Table G, ∀ μ' : Mode G Id, μ'.table w = T → w.drawn μ' d = W) (w.drawn μ d) := by
  unfold World.drawn
  rcases d.sid with _ | I
  · exact .pure ⟨0, fun _ _ => rfl⟩
  · dsimp only
    by_cases hl : (w.tables.lookup I).isSome = true
    · simp only [if_pos hl]; exact .pure ⟨0, fun _ _ => rfl⟩
    · simp only [if_neg hl]
      exact (Sure.any _).map fun T _ => ⟨T, fun μ' hT => by rw [hT]; rfl⟩
theorem sure_settle (c : ℕ) (b : PrepRun G) (q : PreCommit G (PrepResult G)) : Sure (fun y => ∃ (f : Party G → OutputShares) (e : Response G),
    ∀ μ' : Mode G Id, (∀ w a κ, μ'.firstCommit w a κ = f) → (∀ x, μ'.enter x = e) → w.settle μ' c b q = y) (w.settle μ c b q) := by
  cases q with
  | send s k => rw [settle_fly]; exact .pure ⟨0, .quiet, fun μ' _ _ => rfl⟩
  | fail => rw [settle_fail]; exact .pure ⟨0, .quiet, fun μ' _ _ => rfl⟩
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done]
    rcases hI : ({ b with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]
      exact .pure ⟨0, .quiet, fun μ' _ _ => by rw [settle_done, pass_none (h := hI)]; rfl⟩
    · rw [pass_eq (h := hI)]
      unfold World.firstAt
      by_cases hl : (w.committed.lookup I).isSome = true
      · rw [if_pos hl, pure_bind]
        refine (Sure.any _).map fun e _ => ⟨0, e, fun μ' _ he => ?_⟩
        rw [settle_done, pass_eq (h := hI)]; simp only [World.firstAt, if_pos hl]
        show (μ'.enter _, _) = _; rw [he]; rfl
      · rw [if_neg hl, bind_map_left]
        refine (Sure.any _).bind fun f _ => (Sure.any _).map fun e _ => ⟨f, e, fun μ' hf he => ?_⟩
        rw [settle_done, pass_eq (h := hI)]; simp only [World.firstAt, if_neg hl]
        show (μ'.enter _, _) = _; rw [he, hf]; rfl
/-- Each result of a move of the static game is its result for some values of the draws. -/
theorem sure_moves (x : Move G) : Sure (Moves ρ w x) (answer ρ μ x w) := by
  cases x with
  | start j t =>
    rw [answer_start]
    exact (Sure.any _).bind fun b _ => .pure ⟨fixedMode 0 0 b 0 .quiet, by rw [answer_start]; rfl⟩
  | abort c => rw [answer_stop]; exact .pure ⟨fixedMode 0 0 false 0 .quiet, by rw [answer_stop]; rfl⟩
  | look => exact .pure ⟨fixedMode 0 0 false 0 .quiet, rfl⟩
  | online x =>
    rw [answer_after]
    refine (Sure.any _).map fun v _ => ⟨{ fixedMode 0 0 false 0 .quiet with online := fun y => if h : y = x then h ▸ v else y.some }, ?_⟩
    rw [answer_after]; show ((if h : x = x then h ▸ v else _), w) = (v, w); rw [dif_pos rfl]
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none ρ μ w hh]
      exact .pure ⟨fixedMode 0 0 false 0 .quiet, by rw [answer_reply_none ρ _ w hh]; rfl⟩
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word ρ μ w ha hh]
      exact .pure ⟨fixedMode 0 0 false 0 .quiet, by rw [answer_reply_word ρ _ w ha hh]; rfl⟩
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply ρ μ w ha hh]
      refine (sure_drawn μ w _).bind fun W ⟨T, hT⟩ => Sure.bind (p := fun v => ¬ Draws a → v = a.own.2) ?_ fun v hv =>
        (sure_settle μ W c _ q).mono fun y ⟨f, e, hs⟩ => ⟨fixedMode T v false f e, ?_⟩
      · split_ifs with hd
        · exact (Sure.any _).mono fun _ _ h => absurd hd h
        · exact .pure fun _ => rfl
      · rw [answer_reply ρ _ w ha hh, hT _ rfl]
        show ((if Draws a then v else a.own.2 : Id (ℕ → Pair)) >>= fun v' => W.settle (fixedMode T v false f e) c (heard a r p v') q) = y
        rw [show (if Draws a then v else a.own.2 : Id (ℕ → Pair)) = v by split_ifs with hd; exacts [rfl, (hv hd).symm]]
        exact hs _ (fun _ _ _ => rfl) fun _ => rfl
omit [LawfulMonad m] in
/-- A start with no cap on the kind of run. -/
theorem begin_eq (j : Party G) (t : Task G) : begin μ j t w = μ.takes t j >>= fun b =>
    pure (if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ b = true then (.sent {}, w.begun Task.plan j t) else (.quiet, w)) := by
  simp only [begin]
  congr 1; funext b
  split_ifs with hs
  · simp only [World.settle, World.begun, Plan.party, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.cont]
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
    simp [Run.send]
  · rfl
theorem sure_begin (j : Party G) (t : Task G) : Sure (fun y => w.StepF Task.plan y.2) (begin μ j t w) := by
  rw [begin_eq]
  refine (Sure.any _).bind fun b _ => .pure ?_
  split_ifs with hs
  exacts [.begun hs.1 hs.2.1 hs.2.2.1, .same]
variable {ρ w} in
theorem Moves.stepF {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) (plain : ∀ c r p, x = .reply c r p → w.Plain c p) : w.StepF ρ y.2 := by
  obtain ⟨μ, rfl⟩ := h
  cases x with
  | start j t =>
    rw [answer_start]
    show w.StepF ρ (if w.Starts j t (μ.takes t j) then ((.sent {}, w.begun ρ j t) : Response G × World G) else (.quiet, w)).2
    split_ifs with hs
    exacts [.begun hs.1 hs.2.1 hs.2.2.1, .same]
  | abort c =>
    rw [answer_stop]
    rcases ha : w.runs[c]? with _ | a
    exacts [.same, .quiet ha]
  | look => exact .same
  | online x => exact .same
  | reply c r p => exact .reply μ (plain c r p rfl)
end
theorem Stand.names_plain (z : Stand G) (c : ℕ) (p : Private G) : @World.Plain G (Bad.of z.fallen) z.w c (z.names c p) := by
  intro a ha h i hi
  rw [corrupt_of] at hi
  rw [Stand.names, if_pos ⟨a, ha, h⟩]
  exact if_neg hi
theorem sure_host [Bad] {m : Type → Type 1} [Monad m] [LawfulMonad m] (μ : Mode G (StateT (State G) m)) (x : Move G) (z : GameState G) :
    Sure (fun y => Moves Task.plan z.1 x (y.1, y.2.1)) (host μ x z) :=
  ((sure_moves Task.plan μ z.1 x).run z.2).map fun _ h => h
/-- A move in any surroundings makes one step. -/
theorem Stand.move_steps {m : Type → Type 1} [Monad m] [LawfulMonad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) (ρ : Rounds G m) (x : Move G) (z : Stand G) :
    Sure (fun y => z.Steps y.2) (z.move η μ ρ x) := by
  let _ := Bad.of z.fallen
  have plain (x : Move G) (h : ∀ c r p, x = .reply c r p → z.w.Plain c p) : Sure (fun y : x.Reply × Stand G => z.Steps y.2)
      ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x (z.w, z.s)) :=
    (sure_host μ x _).map fun _ e => ⟨rfl, e.stepF h⟩
  match x with
  | .start j t => exact ((sure_begin μ z.w j t).run z.s).map fun _ h => ⟨rfl, h⟩
  | .online (.sign c ts msg) => exact (Sure.any _).map fun _ _ => ⟨rfl, .same⟩
  | .online (.fastSign c ts msg x) => exact (Sure.any _).map fun _ _ => ⟨rfl, .same⟩
  | .online (.fastNext c r x) => exact (Sure.any _).map fun _ _ => ⟨rfl, .same⟩
  | .online (.peek ..) => exact plain _ nofun
  | .reply c r p => exact plain (.reply c r (z.names c p)) fun _ _ _ e => by cases e; exact z.names_plain c p
  | .abort c => exact plain _ nofun
  | .look => exact plain _ nofun
  | .online (.ora _) => exact plain _ nofun
  | .online (.next ..) => exact plain _ nofun
  | .online .look => exact plain _ nofun
/-- The caps hold at the final set. -/
theorem Stand.Capped.last {G : Setup} {z : Stand G} (h : z.Capped) : letI := Bad.of z.fallen
    (∀ t : Task G, z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2) ∧
      ((z.opened.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum ≤ G.maxAttempts := h _ subset_rfl
end MoulinHelped.Adaptive
