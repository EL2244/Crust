import Graupel.Turns.Crew.Proof.OneSet
import Graupel.Turns.Crew.Proof.Placed
import Graupel.Turns.Keys.Proof.FormZero.PlacedBase
/-! # After key generation, form 0 by turns: pads and coins may be read at Graupel's views -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late
open Graupel.Turns.Crew.Pass (Host guardedHost)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Drawn)
open Graupel.Proof.Text (via_twice serve_then map_twice map_then then_assoc lazy_of_fixed)
open scoped ENNReal
variable {α β Q Q' Q'' D D₀ T τ κ ρ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-- A host below the stages joins its state to theirs. -/
theorem staged_nest {mark no} (h : (x : Q) → T → Prog Q' R' (R x × T)) (μ : D₀ → T → PMF κ) (put : κ → T → ρ × T) (mv : D → T → Bool × T)
    (k : (z : Q') → τ → Prog Q'' R'' (R' z × τ)) (x) (s : Staged (T × τ)) :
    Law.nest (staged mark no h μ put mv) k x ((s.1, s.2.1, s.2.2.1), s.2.2.2) =
      (fun r => (r.1, (r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)) <$> staged mark no (Law.nest h k) (fun c s => μ c s.1)
        (fun y s => ((put y s.1).1, (put y s.1).2, s.2)) (fun d s => ((mv d s.1).1, (mv d s.1).2, s.2)) x s := by
  rcases x with (x | d) | c <;> simp only [Law.nest, staged] <;> split_ifs <;> try rfl
  rw [Proof.Text.serve_map, map_twice, map_twice, map_twice]
theorem fixed_nest (g) (h : (x : Q) → T → Prog Q' R' (R x × T)) (k : (z : Q') → τ → Prog Q'' R'' (R' z × τ))
    (last : α → T → Prog Q' R' β) (fin : β × τ → Prog Q'' R'' Bool) (p s t) :
    fixed g ((p.serve h s >>= fun r => last r.1 r.2).serve k t >>= fin) true = val (fun x s => fixed g (Law.nest h k x s))
      (fun a s => fixed g ((last a s.1).serve k s.2 >>= fin) true) p (s, t) := by
  rw [← fixed_run, Law.serve_serve, map_then, serve_then, then_assoc]

variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} (aim : Aim F Z (α × Pass.Noted))
variable (F Z C) in
abbrev ghost (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans) : Host F Z R (Late × Ghost E) :=
  Crew.hosting F Z (Ghost.answer F C route) fun r x s _ => Ghost.act F Z C route hidden r x s
section
variable {route : (c : Cells) → Prog Q R c.Ans} {hidden : (c : PrfCall) → Digest → Prog Q R c.Ans} (f : (x : Q) → Prog Q' R' (R x))
  {route' : (c : Cells) → Prog Q' R' c.Ans} {hidden' : (c : PrfCall) → Digest → Prog Q' R' c.Ans}
  (e : ∀ c, Plain c → (route c).via f = route' c)
include e
theorem plain_via {p : Here β} (h : Only Plain p) : (p.via route).via f = p.via route' := (via_twice ..).trans (h.via_eq e)
variable (e' : ∀ c v, (hidden c v).via f = hidden' c v)
include e'
theorem ghost_via (x s) : (ghost F Z C route hidden x s).via f = ghost F Z C route' hidden' x s := by
  rw [ghost, Crew.hosting_via]
  congr 1
  · funext z s u; exact (Hop.via_map ..).trans (congrArg _ (plain_via f e (plain_answer ..)))
  funext r x s _ ⟨u, γ⟩
  rcases x with _ | _ | x
  · exact (Hop.via_map ..).trans (congrArg _ (plain_via f e (plain_opening ..)))
  · exact (Hop.via_map ..).trans (congrArg _ (plain_via f e (plain_approval ..)))
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans ?_))
  congr 1
  funext c l
  rcases c with z | y | ⟨j, y⟩
  · exact (Hop.via_map ..).trans (congrArg _ (plain_via f e (only_call trivial)))
  · rfl
  · refine (Hop.via_map ..).trans (congrArg _ ?_)
    split_ifs; exacts [rfl, e' .., rfl]
omit e e'
variable (F Z C) in
abbrev ghosts (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans) :=
  listed (fun q => route (.inr (.inl (.base q)))) fun l => ghost F Z C (fun c => (routed l c).via route) hidden
variable (F Z C) in
abbrev touching := turning F Z C fun t (u : Late × Ghost E) => ({ u.1 with touched := t }, u.2)
variable (o C) in
def whole (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans)
    (A : Player o (Crew.scheme F Z) Change α) : Prog Q R Bool :=
  Hop.play ((dealt F Z C).begun C (fun z => (oracles z).via route) ((Late.start, Ghost.start), false, []))
    ((dealt F Z C).hosted o (ghosts F Z C route hidden) (noting F Z Opens) (touching F Z C))
    (ended false fun a s => Ghost.last F Z route aim (a, s.2) (s.1.2.1, s.1.2.2.1)) A
include e e'
theorem whole_via (A) : (whole o C aim route hidden A).via f = whole o C aim route' hidden' A := by
  refine (via_play ..).trans ?_
  unfold whole
  congr 1
  · rw [begun_eq, begun_eq, Hop.via_map, via_twice]
    exact congrArg (fun r => _ <$> Prog.via r _) (funext fun z => plain_via f e (only_call trivial))
  · funext x s
    refine (staged_via ..).trans (congrArg (staged _ _ · _ _ _ x s) (funext fun x => funext fun s => (Hop.via_map ..).trans
      (congrArg _ ((listed_via ..).trans ?_))))
    congr 1
    · exact funext fun q => e (.inr (.inl _)) trivial
    · funext l x s
      exact ghost_via f (fun c h => plain_via f e (only_routed (fun _ => trivial) l h)) e' x s
  · funext a s
    refine (ended_via ..).trans (congrArg (ended false · a s) (funext fun a => funext fun s => ?_))
    unfold Ghost.last
    split_ifs; exacts [plain_via f e (plain_verdict ..), rfl]
end
theorem by_place (A) : (lazy Wide.dist (boxed false (whole o C aim aside' readAt A)) (fun _ => none) true).toReal ≤
    (placed F Z o C aim).chance A := by
  have e : (placed F Z o C aim).chance A = (lazy Cells.dist (whole o C aim call lowCell A) (fun _ => none) true).toReal := by
    refine (Dealt.chance_playing ..).trans ?_
    have : (fun l x s => (ghost F Z C call lowCell x s).via (routed l)) = fun l => ghost F Z C (routed l) lowCell := by
      funext l x s
      refine ghost_via _ (fun _ _ => via_call ..) ?_ x s
      rintro ⟨k, _ | _ | _⟩ v <;> rfl
    simp only [whole, ghosts, via_self, aware_eq, this]
    rfl
  rw [e, ← seat_keeps false, whole_via aim _ (route' := fun c => (aside' c).via (unnoted false))
    (hidden' := fun c v => (readAt c v).via (unnoted false)), ← whole_via aim (unnoted false) (fun _ _ => rfl) fun _ _ => rfl]
  · exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => boxed_le ..)
  · rintro ((_ | _) | _ | _) h <;> first | rfl | exact h.elim
  · rintro ⟨k, _ | _ | ⟨_, _, u, _⟩⟩ v <;> rfl

/-! ## After the change -/
variable (g : (z : Wide) → z.Ans) (l : List Mask)
/-- The table of the box that code reads through routed l. -/
def widened : (z : Wide) → z.Ans | .inl c => shifted l (fun c => g (.inl c)) c | z => g z
theorem high_widened : high (widened g l) = shifted l (high g) := by
  funext c
  rcases c with (_ | ⟨_, _ | _ | _⟩) | (_ | _ | ⟨x, a⟩) | _ <;> try rfl
  show eval _ (moved ownCell l (.own x a)) = eval _ (moved ownCell l (.own x a))
  simp only [moved]
  cases l.find? _ <;> rfl
theorem named_routed (x s log) : fixed g ((ghost F Z C (fun c => (routed l c).via aside') readAt x s).serve naming log) =
    fixed (widened g l) ((namedHost F Z C x s).serve naming log) := by
  rw [← ghost_via (route := aside') (hidden := readAt) (fun | .inl n => call (Sum.inl n) | .inr c => (routed l c).via aside')
    (fun _ _ => via_call ..) (by rintro ⟨k, _ | _ | _⟩ v <;> rfl), serve_via, fixed_serve, fixed_serve]
  congr 1
  funext c log
  rcases c with _ | _ | (_ | _ | ⟨x, a⟩) | _ <;> try rfl
  show fixed g (((moved ownCell l (.own x a)).via aside').serve naming log) = .pure (eval _ (moved ownCell l (.own x a)), log)
  simp only [moved]
  cases l.find? _ <;> rfl
abbrev lateVal := val (fun x s => fixed (high g) (Dealt.kept (aware (guardedHost F Z C true)) (noting F Z Opens) x s))
  fun a s => fixed (high g) (judged F Z aim a s.2 s.1.2) true
abbrev namedVal := val (fun x s => fixed g (Law.nest (Dealt.kept (ghosts F Z C aside' readAt) (noting F Z Opens)) naming x s))
  fun a s => fixed g ((Ghost.last F Z aside' aim (a, s.1.2) (s.1.1.2.1, s.1.1.2.2.1)).serve naming s.2 >>= fun r =>
    pure (r.1 && decide (Rename.Matched r.2))) true
variable (k : Keys)
theorem named_ask (x f c u n log) : namedVal (C := C) aim g (.ask x f) (((k, c, u, true, l), n), log) =
    avg (fixed (widened g l) ((namedHost F Z C x (c, u)).serve naming log)) fun y =>
      namedVal (C := C) aim g (f y.1.1) (((k, y.1.2.1, y.1.2.2, true, l), noting F Z Opens k c x y.1.1 ++ n), y.2) := by
  rw [namedVal, val_ask, Law.nest, Dealt.kept, ghosts, listed_late, map_twice, Proof.Text.serve_map, map_twice, fixed_map, avg_map,
    named_routed]
  rfl
theorem frozen_rest (p) : ∀ c u γ n log, Frozen F γ log → 1 ≤ namedVal (C := C) aim g p (((k, c, (u, γ), true, l), n), log) := by
  induction p with
  | ret a =>
    intro c u γ n log h
    refine le_of_eq (Eq.symm ((val_ret ..).trans ?_))
    simp only [Ghost.last, if_neg h.1]
    exact (congrArg (PMF.pure · true) (by simpa using h.2)).trans (PMF.pure_apply_self _)
  | draw q f ih => exact fun c u γ n log h => ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b c u γ n log h)).trans_eq (val_draw ..).symm
  | ask x f ih =>
    intro c u γ n log h
    rw [named_ask]
    exact (avg_const ..).ge.trans (avg_le_avg fun y m => ih _ _ _ _ _ _ (mem_fixed (h.move x) _ y m))
theorem good_rest {handle} (p) : ∀ c u γ n log, Good C handle c u γ log →
    lateVal (C := C) aim g p ((k, c, u, true, l), n) ≤ namedVal (C := C) aim g p (((k, c, (u, γ), true, l), n), log) := by
  induction p with
  | ret a =>
    intro c u γ n log ⟨_, ap, z, _, src⟩
    refine (val_ret ..).trans_le (le_of_eq (Eq.symm ((val_ret ..).trans ?_)))
    simp only [Ghost.last, if_pos ap, plain_serve, map_then, matched oneSet z ap src, decide_true, Bool.and_true, bind_pure]
    exact congrArg (· true) (plain_fixed g (plain_verdict ..))
  | draw q f ih => exact fun c u γ n log h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c u γ n log h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro c u γ n log h
    rw [named_ask, lateVal, val_ask, Dealt.kept, aware_eq, listed_late, map_twice, fixed_map, avg_map, fixed_routed, ← high_widened]
    exact h.move _ oneSet x (fun _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)
      (fun r c' u' γ' log' h' => aware_eq (guardedHost F Z C true) ▸ ih r c' u' γ' _ log' h') fun y h' => frozen_rest aim g l k _ _ _ _ _ _ h'

/-! ## The stages -/
theorem by_name (A) : (late F Z o C aim true).chance A ≤
    (lazy Wide.dist (boxed true (whole o C aim aside' readAt A)) (fun _ => none) true).toReal := by
  refine (Dealt.chance_playing ..).trans_le ?_
  rw [← seat_keeps true]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  have plain : Only Plain ((Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via oraCell) := (only_true _).via fun _ _ => only_call trivial
  rw [fixed_route]
  unfold boxed whole Hop.play
  rw [begun_eq, begun_eq, ← via_twice, serve_then, then_assoc, fixed_bind, fixed_bind g, bind_true, bind_true]
  refine le_of_le_of_eq ?_ (plain_avg g plain ..).symm
  rw [fixed_map, avg_map]
  refine avg_le_avg fun y m => ?_
  obtain ⟨p, e⟩ := mem_fixed (leaves_dealer F Z _) _ y m
  obtain ⟨k, s⟩ := y
  obtain rfl : s = idle Z k.table p := e
  refine ((fixed_run ..).trans (congrArg (val _ · _ _) (funext fun a => funext fun s => fixed_ended ..))).trans_le
    (le_of_le_of_eq (le_trans ?_ (val_along (fun s : Staged (_ × _) => ((s.1, s.2.1, s.2.2.1), s.2.2.2)) (fun _ => True)
      (fin := worth fun a s => fixed g ((Ghost.last F Z aside' aim (a, s.1.2) (s.1.1.2.1, s.1.1.2.2.1)).serve naming s.2 >>= fun r =>
        pure (r.1 && decide (Rename.Matched r.2))) true) (fun _ _ _ => leaves_true _) (fun x s _ => staged_nest _ _ _ _ _ x s) ?_ _
      (some (), none, _, []) trivial)) (fixed_nest ..).symm)
  swap
  · rintro a ⟨t, _ | _ | _, s⟩ -
    exacts [zero_le, zero_le, (congrArg (fun p => fixed g (Prog.serve naming p s.2 >>= _) true) (id_map _)).ge]
  let Rel (s : Dealt.Held (Crew.scheme F Z) (Late × Bool × List Mask) Release.Entry) t := ∃ k table p l,
    s = ((k, early F Z C table p, Late.start, false, l), []) ∧
    t = ((((k, early F Z C table p, (Late.start, Ghost.start (E := E)), false, l), ([] : Pass.Noted))), ([] : List Entry))
  have ora : ∀ x s s' (G G' : _ → ℝ≥0∞), x.isOracle → Rel s s' → (∀ r t t', Rel t t' → G (r, t) ≤ G' (r, t')) →
      avg (fixed (high g) (Dealt.kept (aware (guardedHost F Z C true)) (noting F Z Opens) x s)) G ≤
        avg (fixed g (Law.nest (Dealt.kept (ghosts F Z C aside' readAt) (noting F Z Opens)) naming x s')) G' := by
    rintro ((z | q) | _ | _ | _) _ _ G G' hx ⟨k, table, p, l, rfl, rfl⟩ le <;> first
      | exact (avg_pure ..).trans_le ((le _ _ _ ⟨_, _, _, _, rfl, rfl⟩).trans_eq (avg_pure ..).symm) | cases hx
  refine staged_le Rel Rel ora ?_ ora ?_ _ _ _ ⟨_, _, _, _, rfl, rfl⟩
  · rintro c _ _ ⟨k, table, p, l, rfl, rfl⟩
    exact ⟨rfl, fun _ _ => ⟨rfl, _, _, p, l, rfl, rfl⟩⟩
  · rintro d _ _ q ⟨k, table, p, l, rfl, rfl⟩ pass
    exact ⟨pass, good_rest aim g _ _ q _ _ _ _ _ ⟨fun i m => (early_corrupt F Z C _ p i).2 m, nofun,
      sound_early F Z C d k table p l, fun _ _ => 0, nofun⟩⟩
theorem _root_.Graupel.Turns.Keys.FormZero.placed_le : Placed := fun _ _ _ _ _ A aim =>
  (by_name aim A).trans ((boxed_eq Cells.dist (fun c : PrfCall => c.2.dist) _).trans_le (by_place aim A))
end Graupel.Turns.Keys.FormZero.Wrap
