import ExactSeeds.Proof.Redraw
import ExactSeeds.Proof.RoundsViewsOne
/-! # The simulation under the rule whose coins are the program -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open LowerBounds.Exact (law)
open scoped ENNReal

section Types
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G}
/-- Values under the second rule, read under the first. -/
def firstValues (v : Values Q R Γ.N Δ.written τ) : Values Q R Γ.N Δ.rule τ :=
  ⟨v.go, v.spoil, v.settle, v.top, v.shift, v.mark, v.low, v.band, v.release⟩
/-- Wires under the first rule, read under the second. -/
def secondHeld (h : Held Δ.rule) : Held Δ.written := ⟨h.kept, h.fresh, h.gate, h.parts, h.slot, h.spoils⟩
theorem host_ask (v : Values Q R Γ.N Δ.written τ) (C : Finset (Fin Γ.N)) (cap : ℕ) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : Online.Key) (x : Ask Γ.N Δ.rule) (st : State Γ.N τ) :
    host Γ Δ.rule C cap up hash pk (firstValues v) (.inr x) st =
      Prod.map Δ.answer id <$> host Γ Δ.written C cap up hash pk v (.inr (Δ.ask x)) st := by
  cases x with
  | approve | name | restart => rfl
  | join i b | verdict i b p | closeRun i n =>
    simp only [host, Dealing.ask]
    split
    · rw [apply_ite (Functor.map _)]; rfl
    · rfl
  | go b z named =>
    simp only [host, Dealing.ask]
    split
    · rw [apply_ite (Functor.map _), map_bind]; rfl
    · rfl
  | spoil b =>
    simp only [host, Dealing.ask]
    split
    · rw [map_bind]; rfl
    · rfl
  | start i r =>
    simp only [host, Dealing.ask]
    rw [apply_ite (Functor.map _), apply_ite (Functor.map _), Functor.map_map]
    rfl
  | approved i n =>
    simp only [host, Dealing.ask]
    split
    · rw [apply_ite (Functor.map _), Functor.map_map]; rfl
    · rfl
  | top | closeAttempt | drop =>
    simp only [host, Dealing.ask]
    rw [apply_ite (Functor.map _)]; rfl
  | look r w a e =>
    simp only [host, Dealing.ask]
    rw [apply_ite (Functor.map _)]
    refine if_congr Iff.rfl ?_ rfl
    rw [map_bind]
    refine congrArg _ (funext fun c => ?_)
    split
    all_goals simp only [apply_ite (Functor.map _), map_bind, map_pure]
    all_goals rfl
  | reply i n y =>
    simp only [host, Dealing.ask]
    split
    · rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl rfl ?_
      rw [map_bind]
      refine congrArg _ (funext fun c => ?_)
      rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl ?_ rfl
      split
      all_goals simp only [map_bind, map_pure]
      all_goals rfl
    · rfl
theorem along_second (A : Mat) (s : Pair) : Along (Q := Q) (R := R) secondHeld (trueValues Γ.N Δ.rule G.slots A s)
    (firstValues (trueValues Γ.N Δ.written G.slots A s)) := by
  constructor <;> intros <;> rfl

/-- On openings and values that can occur, both rules draw the same coins. -/
theorem coins_eq (hG : G.Sound) {z : Note Δ} {o : Opened} {m : Made} (ho : o ∈ (openings G z.r).support)
    (hk : m.kept ∈ (many z.r.kept (nonce 3) 0).support) (hf : m.fresh ∈ (many z.r.fresh (nonce 2) 0).support)
    (hg : m.gates ∈ (many z.r.gates (unif Gate) 0).support) : Δ.written.coins (z, o) m = Δ.rule.coins (z, o) m := by
  refine bind_congr_support (ideal G z.r) fun ⟨k, f, g, ζ⟩ hv => ?_
  simp only [ideal_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
  obtain ⟨_, a, _, b, _, -, _, c, rfl, rfl, rfl, rfl⟩ := hv
  have e {k f} (a : k ∈ (many z.r.kept (nonce 3) 0).support) (b : f ∈ (many z.r.fresh (nonce 2) 0).support) :=
    written _ G (z.start m.nonces) hG o ho k f m.gates ζ (by
      simp only [ideal_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨_, a, _, b, _, hg, _, c, rfl⟩)
  refine congrArg (· >>= _) ?_
  split_ifs
  exacts [e hk hf, e a b]
theorem several_right {α β : Type} (n : ℕ) (p : PMF α) (d : α) {f f' : (ℕ → α) → Prog Q R β}
    (e : ∀ v ∈ (many n p d).support, (f v).Same (f' v)) : (several n p d >>= f).Same (several n p d >>= f') :=
  ((several_same n p d).left f).trans ((Prog.Same.sample_right _ e).trans ((several_same n p d).left f').symm)
theorem go_second (hG : G.Sound) {z : Note Δ} {o : Opened} (ho : o ∈ (openings G z.r).support) (A : Mat) (s : Pair) (b named)
    (h : Held Δ.rule) : ((trueValues (Q := Q) (R := R) Γ.N Δ.written G.slots A s).go b z.r (z, o) named (secondHeld h)).Same
      (secondHeld <$> (trueValues Γ.N Δ.rule G.slots A s).go b z.r (z, o) named h) := by
  refine (Prog.Same.of_eq (true_go ..)).trans (.trans ?_ (.of_eq (congrArg _ (true_go (ρ := Δ.rule) ..)).symm))
  simp only [map_bind, map_pure]
  refine several_right _ _ _ fun k hk => several_right _ _ _ fun f hf => several_right _ _ _ fun g hg => .of_eq ?_
  refine (congrArg (sample · >>= _) (coins_eq hG ho hk hf hg)).trans ?_
  refine congrArg _ (funext fun ω => congrArg _ (funext fun ζ => congrArg _ (held_ext rfl rfl rfl rfl (funext fun x => ?_) rfl)))
  refine if_congr Iff.rfl (funext fun P => funext fun j => ?_) rfl
  cases P <;> rfl
end Types

variable (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ) (pk : Online.Key) (s : Pair)
/-- The parties under the second rule, with the asks and answers of the first. -/
abbrev parties₂ := host Γ Δ.rule C cap (fun y => call (R := W.R) y) W.hash pk (firstValues (trueValues Γ.N Δ.written G.slots pk.1.2 s))
/-- The simulator over these parties. -/
def served₂ : Back Δ W.R W.R ((ℕ → Option Opened) × State Γ.N (Held Δ.written)) := below (simulator W Γ Δ) (parties₂ W Γ Δ C cap pk s)
variable {W Γ Δ C cap pk s}
/-- A result of a step, with its wires read under the second rule. -/
def second {α : Type} (r : α × Right Δ) : α × Desk Δ × (ℕ → Option Opened) × State Γ.N (Held Δ.written) :=
  (r.1, r.2.1, r.2.2.1, lifted secondHeld r.2.2.2)
theorem passing_second {x : Ask Γ.N Δ.rule} (hx : ¬ IsGo x) (d os st) :
    passing (served₂ W Γ Δ C cap pk s) d (os, lifted secondHeld st) x = second <$> passing (served W Γ Δ C cap pk s) d (os, st) x := by
  have : (served₂ W Γ Δ C cap pk s).base (.inr x) (os, lifted secondHeld st) =
      (fun r => (r.1, os, r.2)) <$> parties₂ W Γ Δ C cap pk s (.inr x) (lifted secondHeld st) := by
    cases x
    case go => exact (hx trivial).elim
    all_goals simp [served₂, below, simulator, Functor.map_map]
  rw [passing, passing, this, served_base _ _ _ _ _ _ _ hx, parties₂, host_over (along_second _ _) _ _ _ _ _ hx]
  simp only [Functor.map_map]
  rfl
theorem going_second (hG : G.Sound) {t : Late Δ} (h : Inv pk.1.2 t) {z : Note Δ} (hz : t.d.note z.b = some z) (spoil : Bool) :
    (going (served₂ W Γ Δ C cap pk s) t.d (t.os, lifted secondHeld t.st) z spoil).Same
      (second <$> going (served W Γ Δ C cap pk s) t.d (t.os, t.st) z spoil) := by
  have n := h.note _ z hz
  obtain ⟨o, ho, m, -⟩ := n.opened
  obtain ⟨B, hB, er⟩ : ∃ B, t.st.batches[z.b]? = some B ∧ B.req = z.r := by
    have := n.req
    rw [← h.reqs, reqs, List.getElem?_map] at this
    exact Option.map_eq_some_iff.1 this
  have base : (served₂ W Γ Δ C cap pk s).base (.inr (.go z.b (z, z.seen) (Δ.known z.pieces).named)) (t.os, lifted secondHeld t.st) =
      (fun r => (r.1, t.os, r.2)) <$> parties₂ W Γ Δ C cap pk s (.inr (.go z.b (z, o) (Δ.known z.pieces).named))
        (lifted secondHeld t.st) := by
    rw [show o = (t.os z.b).getD .blank by rw [ho]; rfl]
    simp [served₂, below, simulator, Functor.map_map]
  rw [going_served t.d t.os hB, ho, er, going, base, bind_map_left, parties₂]
  erw [host_go _ (st := lifted secondHeld t.st) hB]
  rw [er]
  by_cases ready : Ready C cap t.st z.b B (Δ.known z.pieces).named
  · rw [if_pos ready, if_pos (show Ready C cap (lifted secondHeld t.st) z.b B _ from ready), bind_assoc, map_bind]
    refine ((go_second hG m _ s _ _ _).left _).trans (.of_eq ((bind_map_left ..).trans (congrArg _ (funext fun y => ?_))))
    refine (if_pos rfl).trans ?_
    cases spoil
    exacts [rfl, passing_second (x := .spoil z.b) not_false _ _ (went t.st z.b B y)]
  · rw [if_neg ready, if_neg (show ¬ Ready C cap (lifted secondHeld t.st) z.b B _ from ready)]
    exact .of_eq (if_neg nofun)
/-- From each state that the simulation reaches, a step is the same under both rules. -/
theorem steps_second (hG : G.Sound) {t : Late Δ} (h : Inv pk.1.2 t) (x : W.Q ⊕ Move Δ) :
    (steps pk.1.2 (served₂ W Γ Δ C cap pk s) x (t.d, t.os, lifted secondHeld t.st)).Same
      (second <$> steps pk.1.2 (served W Γ Δ C cap pk s) x (t.d, t.os, t.st)) := by
  have live (b) {k k'} (e : ∀ z, t.d.note z.b = some z → (k z).Same (second <$> k' z)) :
      (living (R := W.R) t.d (t.os, lifted secondHeld t.st) b k).Same (second <$> living t.d (t.os, t.st) b k') := by
    unfold living
    split_ifs
    · rfl
    · cases a : t.d.note b with
      | none => rfl
      | some z => exact e z ((h.note b z a).index ▸ a)
  rcases x with y | m
  · exact .of_eq (by simp [steps, served, served₂, below, simulator, host, Functor.map_map, second])
  rw [steps_inr, steps_inr]
  rcases m with x | ⟨b, p⟩ | ⟨b, F, y, given⟩ | ⟨b, given⟩
  · cases x
    case go => rfl
    case spoil b =>
      simp only [moving]
      split_ifs
      exacts [.of_eq (passing_second (x := .spoil b) not_false ..), live b fun z a => going_second hG h a true]
    all_goals exact .of_eq (passing_second (by exact not_false) ..)
  · simp only [moving]
    cases t.d.reqs[b]? <;> simp only [Option.elim]
    · rfl
    · split_ifs
      · exact .of_eq (by simp [served, served₂, below, simulator, opening, second])
      · rfl
  · refine live b fun z a => ?_
    split_ifs
    all_goals first | exact going_second hG h a _ | rfl
  · refine live b fun z a => ?_
    split_ifs
    exacts [going_second hG h a _, going_second hG h a _, .refl _]
/-- The forger under the second rule and the parties below it, as one host. -/
theorem serve_written (B : Forger W Γ Δ) (st : State Γ.N (Held Δ.written)) :
    (toWritten W Γ Δ B pk).serve (host Γ Δ.written C cap (fun y => call (R := W.R) y) W.hash pk
        (trueValues Γ.N Δ.written G.slots pk.1.2 s)) st =
      (fun r => (r.1, r.2.2.2)) <$> (B pk).serve (steps pk.1.2 (served₂ W Γ Δ C cap pk s)) ((firstSim Γ Δ).1, fun _ => none, st) := by
  have one {α : Type} (B : Player W Γ Δ α) (d os st) :
      (B.serve (steps pk.1.2 (simulator W Γ Δ)) (d, os)).serve (parties₂ W Γ Δ C cap pk s) st =
        (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> B.serve (steps pk.1.2 (served₂ W Γ Δ C cap pk s)) (d, os, st) := by
    induction B using Prog.induction_do generalizing d os st with
    | hp a => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
    | hc x k ih =>
      simp only [serve_seq, serve_call, map_bind, steps_serve, bind_map_left, ih]
      rfl
  rw [toWritten, serve_via]
  refine (congrArg (Prog.serve · _ st) (funext fun x => funext fun st => ?_ : _ = parties₂ W Γ Δ C cap pk s)).trans ?_
  · rcases x with y | x
    · simp [host]
    · rw [parties₂, host_ask, serve_map, serve_call]; rfl
  · rw [toIdeal, serve_map, one, Functor.map_map]; rfl
/-- Whole runs agree on each test that reads the result, the signed messages, the given signatures and the world. -/
theorem runs_second {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)} (hG : G.Sound) (small : G.f ≤ 255) {α : Type}
    (B : Player W Γ Δ α) (e : E) (φ : α → List Bytes → List (Bytes × Sig) → E → ℝ≥0∞) :
    (mean (lawWith g (B.serve (steps pk.1.2 (circuits W Γ Δ C cap pk s)) (firstReal Γ Δ)) e)
      fun r => φ r.1.1 r.1.2.2.signed r.1.2.2.given r.2) =
    mean (lawWith g (B.serve (steps pk.1.2 (served₂ W Γ Δ C cap pk s)) ((firstSim Γ Δ).1, fun _ => none, State.start (Held.empty _))) e)
      fun r => φ r.1.1 r.1.2.2.2.signed r.1.2.2.2.given r.2 := by
  have key := mean_kernel (under g (steps pk.1.2 (circuits W Γ Δ C cap pk s))) (under g (steps pk.1.2 (served₂ W Γ Δ C cap pk s)))
    (fun u : Late Δ × E => u.1.hid.map fun v => ((u.1.d, u.1.store v), u.2))
    (fun u => ((u.1.d, u.1.os, lifted secondHeld u.1.st), u.2)) (fun u => Inv pk.1.2 u.1) (fun x F F' hF u hu => by
      simp only [under, mean_map] at hF ⊢
      rw [steps_second hG hu x, mean_lawWith_map]
      exact tied_steps hG small hu x _ _ (fun a t e h => hF a (t, e) h) u.2)
    (fun r => φ r.1 r.2.1.2.signed r.2.1.2.given r.2.2) (fun r => φ r.1 r.2.1.2.2.signed r.2.1.2.2.given r.2.2)
    (fun a u _ => by rw [mean_map]; exact mean_const _ (φ a u.1.st.signed u.1.st.given u.2)) B (Late.first Δ, e) (inv_first _)
  rw [mean_map] at key
  rw [mean_lawWith_serve, mean_lawWith_serve]
  exact Eq.trans (Eq.symm (mean_pure' (Late.first Δ).γ _)) key
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem writtenSimulated : WrittenSimulated := fun W Γ G Δ C cap strong B valid hG slots f => by
  have small : G.f ≤ 255 := small_of_suits ⟨valid, hG, slots, f⟩
  simp only [World.Pr, Env.pr_eq_mean, game, Protocol.game, ← slots, mean_lawWith_seq]
  refine congrArg _ (congrArg _ (funext fun e => congrArg _ (funext fun a => congrArg _ (funext fun s => ?_))))
  rw [serve_written (pk := (a.1, image a.1.2 s.1)), mean_lawWith_map]
  exact runs_second (pk := (a.1, image a.1.2 s.1)) hG small (B _) s.2 fun r signed given e => mean (lawWith W.env.answer
    (accepts W.hash 55 (.of a.1 (image a.1.2 s.1)) r.1 r.2) e) fun y => mean (lawWith W.env.answer
      (pure (y.1 ∧ if strong then (r.1, r.2) ∉ given else r.1 ∉ signed)) y.2) fun r => ind r.1
theorem writtenUnforgeable_of (h : Protocol.Unforgeable) : WrittenUnforgeable :=
  fun H e Γ G Δ C Q L B valid hG slots f hC hδ => by
    simp only [Within, writtenSimulated _ Γ G Δ C Q _ B valid hG slots f]
    exact h H e Γ Δ.written C Q L _ valid hC hδ
end ExactSeeds.Proof
