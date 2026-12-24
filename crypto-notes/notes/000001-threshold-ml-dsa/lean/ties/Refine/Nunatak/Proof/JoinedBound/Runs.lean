import Refine.Nunatak.Proof.JoinedBound.Defs
import Refine.Nunatak.Proof.Joined.Runs
import Refine.Nunatak.Proof.Keygen.Bound.Step
import Refine.Nunatak.Proof.Keygen.Bound.Returns
import Refine.Nunatak.Proof.Keygen.Bound.Counted
import Nunatak.Whole.Bound.Proof.Pair
/-! # The calls on the instances of key generation -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt)
open _root_.Nunatak.Whole.Bound (Wins isRead guard_cases via_idle)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)

variable {B : Keygen.Hashes} {C : Keygen.Linked.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {F : Prf B} {c : Party}
  {keys : Identity} {g : Keygen.Game.Coded}
theorem near_ret {α β : Type} {R : α → β → Prop} {a b} (h : Near R (fun _ => False) (.ret a) (.ret b)) : R a b := by
  cases h with
  | ret r => exact r
  | bad b => exact b.elim
variable (C T c keys) in
/-- The runs on the code, the relay's notes and the model's runs agree, and no call has failed to return. -/
def Even (w : Keygen.Bound.World B) (N : List Keygen.Game.Note) (rs : Both B) : Prop :=
  Keygen.Bound.Inv C T.1 c keys w N rs ∧ w.broke = false ∧ ∀ t ∈ w.runs, Keygen.Bound.Live C T.1 t.toLinked
theorem relay_unread (s) (m : Run B) (N) : (relay c s m N).Calls isRead 0 := by
  cases m with
  | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
  | deliver => exact Keygen.Bound.calls_deliver c _ 0 (fun _ _ _ _ _ _ _ => le_rfl) _ _ _ _ _
  | oracle => exact .map (.call_zero rfl _)
  | opens j i =>
    simp only [relay]
    split
    · trivial
    · exact .map (.call_zero rfl _)
/-- The model's guard refuses no call of the relay. -/
theorem relay_guard (s s') (m : Run B) (N) : (relay c s m N).via ((Pairs B c).guard s') = relay c s m N :=
  via_idle (fun x hx => by
    rcases x with x | ρ | _ | _ | _ | _ | _
    case inr.share | inr.batch => cases hx
    all_goals rfl) (relay_unread s m N)
theorem kept_cases {w N rs} (E : Even C T c keys w N rs) (j : ℕ) {i : Party} (z : i ≠ c) :
    kept w.plain j i = none ∧ ((rs[j]?).bind fun r => (r.run.party i).kept) = none ∨ ∃ y sh, ∃ r ∈ rs[j]?, ∃ n cs,
      kept w.plain j i = some y ∧ (r.run.party i).kept = some sh ∧ (r.run.party i).me = i ∧
        Keygen.IsShare (Keygen.Game.hashes T.1 cs C.toOutside n) y (r.run.party i) sh := by
  simp only [kept, Keygen.Bound.World.plain, List.getElem?_map]
  rcases E.1.cases j with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;> rw [a, d]
  · exact .inl ⟨rfl, rfl⟩
  have ph : Keygen.Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  rw [Option.map_some, Option.bind_some, Option.bind_some]
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  · exact .inl ⟨rfl, ph.1.place.2.2.2⟩
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    exact .inr ⟨y, sh, R, rfl, _, _, rfl, m, (M.game.self i z).1, S⟩
  · exact .inl ⟨rfl, ph.1⟩
theorem pair_cases {w N rs} (E : Even C T c keys w N rs) (k : ℕ) {i : Party} (z : i ≠ c) :
    kept w.plain (runOf c k i) i = none ∧ keptAt (fused c rs k) 0 i = none ∨ ∃ y sh, ∃ R ∈ (fused c rs k)[0]?, ∃ n cs,
      kept w.plain (runOf c k i) i = some y ∧ keptAt (fused c rs k) 0 i = some sh ∧ (R.party i).me = i ∧
        Keygen.IsShare (Keygen.Game.hashes T.1 cs C.toOutside n) y (R.party i) sh := by
  rcases kept_cases E (runOf c k i) z with ⟨a, b⟩ | ⟨y, sh, r, d, n, cs, a, b, me, S⟩
  · refine .inl ⟨a, ?_⟩
    simp only [keptAt, fused, List.getElem?_cons_zero, Option.bind_some]
    rcases e : rs[runOf c k i]? with _ | r <;> rw [e] at b
    · rfl
    · exact b
  · refine .inr ⟨y, sh, _, rfl, n, cs, a, ?_⟩
    simp only [keptAt, fused, List.getElem?_cons_zero, Option.bind_some, Option.mem_def.1 d, Option.elim_some]
    exact ⟨b, me, S⟩
variable (G : Keygen.Generates) (D : Keygen.Bound) (W : Words64) (P : Keygen.Game.Points B T.1) (K : Keygen.Game.Takes B)
  (E : Keygen.Game.Expands B F) (ks : Keyed keys)
include G D W P K E ks in
theorem run_move (s) (m : Run B) {w N rs} (I : Even C T c keys w N rs) :
    Near (fun a b => a.1 = b.1.1 ∧ Even C T c keys a.2 b.1.2 b.2) (fun _ => False) (runs C T c keys s m w)
      ((relay c s m N).serve (modelRuns T F c keys g) rs) := by
  have calls n cs := (@G W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1
  have binds n cs := (@D W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).1
  have same : modelRuns T F c keys g = Keygen.Bound.modelHost g T.1 F c keys := funext₂ (modelRuns_eq T F c keys g)
  have one (m : Keygen.Bound.Move B (Raw padLen)) (M : Keygen.Bound.Matched g C T.1 F c keys (Keygen.Bound.Inv C T.1 c keys) m) :
      Near (fun a b => a.1 = b.1.1 ∧ Even C T c keys a.2 b.1.2 b.2) (fun _ => False) (Keygen.Bound.host c C T.1 F keys m w)
        ((Keygen.Bound.relay c m N).serve (modelRuns T F c keys g) rs) := by
    rw [same]
    exact ((Near.of_twin (M w N rs I.1)).left (Keygen.Bound.host_live F c calls binds ks m w I.2)).mono fun _ _ r => ⟨r.1.1, r.1.2, r.2⟩
  cases m with
  | start ρ => exact one (.start ρ) (Keygen.Bound.matched_start calls ks ρ)
  | deliver k i z src => exact one (.deliver k i z src) (Keygen.Bound.matched_deliver calls binds P K E ks k i z src)
  | oracle z => exact one (.oracle z) fun w N rs I => .ret ⟨rfl, I⟩
  | opens k i =>
    simp only [runs, relay]
    split
    · exact .ret ⟨rfl, I⟩
    have x := one (.opens k i) (Keygen.Bound.matched_opens k i)
    have kc := fun z => kept_cases I k (i := i) z
    simp only [Keygen.Bound.relay, Keygen.Bound.askModel, serve_map, serve_call, Keygen.Bound.host, modelRuns, real,
      Nunatak.Engine.Keygen.Bind.hostOn] at x ⊢
    rcases I.1.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;> simp only [a, d] at x ⊢
    · exact .ret ⟨rfl, I⟩
    by_cases z : i = c
    · simp only [z, if_true]
      exact .ret ⟨rfl, I⟩
    simp only [z, if_false] at x ⊢
    replace x := near_ret x
    refine .ret ⟨congrArg some (Prod.ext (Option.some.inj x.1) ?_), x.2⟩
    rcases kc z with ⟨a', b⟩ | ⟨y, sh, r, d', n, cs, a', b, me, S⟩
    · rw [d, Option.bind_some] at b
      show Option.map _ (kept w.plain k i) = Option.map _ (R.run.party i).kept
      rw [a', b]; rfl
    · obtain rfl : r = R := Option.some.inj ((Option.mem_def.1 d').symm.trans d)
      show Option.map _ (kept w.plain k i) = Option.map _ (r.run.party i).kept
      rw [a', b]
      exact congrArg some (congrArg₂ Prod.mk (Keygen.Game.seen_eq S me) (funext S.keys))
include G D W P K E ks in
theorem first_near {α : Type} (s) (p : Prog (Run B) Run.Reply α) {w N rs} (I : Even C T c keys w N rs) {Bad} :
    Near (fun a b => a.1 = b.1.1 ∧ Even C T c keys a.2 b.1.2 b.2) Bad (p.serve (runs C T c keys s) w)
      ((p.serve (relay c s) N).serve (modelRuns T F c keys g) rs) := by
  induction p generalizing w N rs with
  | ret a => exact .ret ⟨rfl, I⟩
  | draw l k ih => exact .draw l fun x => ih x I
  | ask m k ih =>
    show Near _ _ (runs C T c keys s m w >>= _) ((relay c s m N >>= _).serve _ _)
    rw [serve_seq]
    refine (run_move (g := g) G D W P K E ks _ m I).bind (fun a b r => ?_) fun _ x => x.elim
    obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [e]; exact ih r₁ i
/-- The first stage of the forger is the adversary's first stage through the relay. -/
theorem one_eq (mac : Mac) (A : Adversary B) : (toBound c mac A).one =
    (fun r => ((r.1.1, r.1.1, r.1.2, r.2), [])) <$> A.first.serve (relay c fun _ _ => False) [] := by
  have h : (A.first.serve (relay c fun _ _ => False) []).Calls isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun m N => relay_unread _ m N) (.none _ _) _
  refine (Nunatak.Whole.Bound.serve_idle (o := isRead) (fun x hx => ?_) h.map).trans (Functor.map_map ..)
  rcases x with x | ρ | _ | _ | _ | _ | _
  case inr.share | inr.batch => cases hx
  all_goals rfl

end Refine.Nunatak.Joined.Bound
