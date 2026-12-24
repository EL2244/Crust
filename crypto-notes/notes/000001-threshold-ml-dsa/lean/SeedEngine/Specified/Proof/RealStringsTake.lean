import SeedEngine.Specified.Proof.RealPlain
import SeedEngine.Keyed.Proof.LaidFill
/-! A party that takes private replies and the reply in one step is the party in query form behind the layer for strings. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (IsFix)
open SeedEngine.Proof.Game.Layer (Knows)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {I : Intake G}

/-- The state after a private reply. -/
def realAside (i : G.H) (n : ℕ) (s : G.Real) (y : (p : G.Place) × (G.kind (G.sort p)).V) : G.Real :=
  match s.runs i n with
  | .live L => { s with runs := put s.runs i n (
      if L.req.prog.target y.1 = some i ∧ L.got y.1 = none then .live { L with got := update L.got y.1 (some y.2) } else .stopped) }
  | _ => s

theorem asks_aside (i : G.H) (n : ℕ) (s : G.Real) (y : (p : G.Place) × (G.kind (G.sort p)).V) :
    asks X (.aside i n y.1 y.2) s = pure ((), realAside i n s y) := by
  simp only [asks, engine, realAside]
  cases s.runs i n <;> rfl

theorem real_foldl (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) :
    l.foldlM (fun s y => Prod.snd <$> asks X (.aside i n y.1 y.2) s) s = pure (l.foldl (realAside i n) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih => simp only [List.foldlM_cons, List.foldl_cons, asks_aside, map_pure, pure_bind, ← ih]

theorem real_forM (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) :
    Prog.serve (asks X) (l.forM fun y => call (R := Call.Ans G) (.aside i n y.1 y.2)) s = pure ((), l.foldl (realAside i n) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    refine (serve_seq (asks X) (call (R := Call.Ans G) (.aside i n y.1 y.2)) _ s).trans ?_
    rw [serve_call, asks_aside, pure_bind]
    exact ih _

theorem real_foldl_idle {i : G.H} {n : ℕ} {s : G.Real} (h : ∀ L, s.runs i n ≠ .live L)
    (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) : l.foldl (realAside i n) s = s := by
  have one (y) : realAside i n s y = s := by
    unfold realAside
    split
    · next L hL => exact absurd hL (h L)
    · rfl
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, one, ih]

variable (X) in
/-- The layer knows the runs, the parties keep their invariant, and the mark of named streams is b. -/
def RealHolds (b : Bool) (d : G.Desk) (s : G.Real) : Prop := Knows d s ∧ Keyed.Proof.Inv X s ∧ b = s.known.isSome

theorem RealHolds.desk {b : Bool} {d : G.Desk} {s : G.Real} (h : RealHolds X b d s) (fill : G.Fill) {c : G.Call} (hc : ¬ IsFix c) :
    Common.Leaves (fun r => RealHolds X b r.1.2 r.2) ((desk X fill c d).serve (asks X) s) := by
  refine Keyed.Proof.Ends.and (Keyed.Proof.knows_asks h.1 c) ?_
  obtain ⟨c', g, e, -, k⟩ := SeedEngine.Proof.Game.Layer.desk_one (X := X) (fill := fill) c d
  have hc' : ¬ IsFix c' := by
    rcases k with rfl | ⟨i, n, e, e', y, -, rfl⟩
    exacts [hc, fun ⟨_, a⟩ => nomatch a]
  rw [e, serve_map, serve_call]
  exact Keyed.Proof.Ends.map' (Keyed.Proof.Ends.and (Keyed.Proof.inv_asks h.2.1 c') (Keyed.Proof.known_asks s hc'))
    fun a ha => ⟨ha.1, h.2.2.trans ha.2.symm⟩

theorem RealHolds.foldl {b : Bool} {d : G.Desk} {s : G.Real} (h : RealHolds X b d s) (i : G.H) (n : ℕ)
    (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) : RealHolds X b d (l.foldl (realAside i n) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons y l ih =>
    refine ih ?_
    have := h.desk (fun _ _ _ _ e => e) (c := .aside i n y.1 y.2) fun ⟨_, a⟩ => nomatch a
    simp only [Setting.desk, serve_map, serve_call, asks_aside] at this
    exact this

theorem intake_reply (i : G.H) (n : ℕ) (e : G.Str) (entry : G.Entry) (d : G.Desk) (s : G.Real) :
    (intake X I (.reply i n e entry) d).serve (asks X) s = (desk X I.fill (.reply i n e entry) d).serve (asks X)
      (((d.runs i n).elim [] fun y => I.split y.1 i y.2.1 e).foldl (realAside i n) s) := by
  simp only [intake]
  refine (serve_seq ..).trans ?_
  rw [real_forM, pure_bind]

theorem RealHolds.intake {b : Bool} {d : G.Desk} {s : G.Real} (h : RealHolds X b d s) {c : G.Call} (hc : ¬ IsFix c) :
    Common.Leaves (fun r => RealHolds X b r.1.2 r.2) ((intake X I c d).serve (asks X) s) := by
  have base := h.desk I.fill hc
  cases c with
  | reply i n e entry =>
    rw [intake_reply]
    exact (h.foldl ..).desk _ hc
  | _ => exact base

theorem intake_taking {d : G.Desk} {s : G.Real} (h : Knows d s) (c : G.Call) :
    (fun r => (r.1.1, r.2)) <$> (intake X I c d).serve (asks X) s = taking X I c s := by
  cases c with
  | reply i n e entry =>
    rw [intake_reply]
    simp only [desk, serve_map, serve_call, Functor.map_map, taking]
    refine (id_map _).trans ?_
    split
    · next L hL =>
      rw [h.live i n L hL, real_foldl, pure_bind]
      rfl
    · next no =>
      rw [real_foldl_idle fun L hL => no L hL]
      simp only [asks]
  | _ =>
    simp only [intake, desk, serve_map, serve_call, Functor.map_map, taking]
    exact id_map _

/-- No party reads a stream before known streams are named. -/
theorem taking_unread {s : G.Real} (hs : Keyed.Proof.Inv X s) (hk : ¬ s.known.isSome) (c : G.Call) :
    (taking X I c s).Calls Sum.isRight 0 := by
  have base := real_unread hs hk c
  cases c with
  | reply i n e entry =>
    simp only [taking]
    split
    · next L hL => exact absurd (hs.runs i n L (.inr hL)).2.1 hk
    · exact base
  | _ => exact base

end SeedEngine.Specified.Proof
