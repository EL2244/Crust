import Refine.Nunatak.Proof.Joined.Defs
import Refine.Nunatak.Proof.Keygen.Game.Returns
/-! # The calls on the runs of key generation -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey)
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt piecesOf keyOf refusal)
open _root_.Nunatak.Whole.Bytes (RunCall RunReply realRuns)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine (b32Bytes)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)

theorem Near.left {α β : Type} {R : α → β → Prop} {Bad p q} {P : α → Prop} (h : Near R Bad p q) (l : Leaves P p) :
    Near (fun a b => R a b ∧ P a) Bad p q := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw l' _ ih => exact .draw l' fun x => ih x (l x)
  | right l' _ ih => exact .right l' fun x => ih x l
  | bad b => exact .bad b
theorem Near.mono {α β : Type} {R R' : α → β → Prop} {Bad p q} (h : Near R Bad p q) (i : ∀ a b, R a b → R' a b) :
    Near R' Bad p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw l _ ih => exact .draw l ih
  | right l _ ih => exact .right l ih
  | bad b => exact .bad b
theorem Near.map {α β α' β' : Type} {R : α' → β' → Prop} {Bad p q} {f : α → α'} {g : β → β'}
    (h : Near (fun a b => R (f a) (g b)) (fun b => Bad (g b)) p q) : Near R Bad (f <$> p) (g <$> q) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind (fun _ _ r => .ret r) fun _ x => x

variable {B : Keygen.Hashes} {C : Keygen.Game.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {F : Prf B} {c : Party}
  {g : Keygen.Game.Coded}
variable (C T c) in
/-- The runs on the code, the relay's notes and the model's runs agree, and no call has failed to return. -/
def Even (w : Keygen.Game.World B) (N : List Keygen.Game.Note) (rs : Held B) : Prop :=
  Keygen.Game.Inv C T.1 c w N rs ∧ w.broke = false ∧ ∀ t ∈ w.runs, Keygen.Game.Live C T.1 t
variable (T F c g) in
/-- A program of the forger on the runs, under the guard. -/
def guarded {α : Type} (s : ℕ → Prop) (q : Above B α) (rs : Held B) : world.Prog (α × Held B) :=
  (q.via ((Runs B).guard s)).serve (modelRuns T F c g) rs
theorem modelRuns_inl (y rs) : modelRuns T F c g (.inl y) rs = Keygen.Game.modelHost g T.1 F c y rs := by
  unfold modelRuns realRuns Keygen.Game.modelHost
  rw [via_via]
  congr 1
  funext x
  rcases x with _ | e
  exacts [rfl, e.elim]
theorem guarded_ask (s) (x : Engine.Keygen.Wire.Ask field (kem B) (Raw padLen)) (h : ∀ k i, x ≠ .share k i)
    (h' : ∀ k i p z, x ≠ .batch k i p z) (rs) :
    guarded T F c g s (lift (Keygen.Game.askModel x)) rs = Keygen.Game.modelHost g T.1 F c (.inr x) rs := by
  unfold guarded lift Keygen.Game.askModel
  rw [via_call, via_call, ← modelRuns_inl]
  cases x with
  | share => exact absurd rfl (h _ _)
  | batch => exact absurd rfl (h' _ _ _ _)
  | _ => exact serve_call ..
theorem guarded_bind {α β : Type} (s) (q : Keygen.Game.Above B (Raw padLen) α) (f : α → Keygen.Game.Above B (Raw padLen) β) (rs) :
    guarded T F c g s (lift (q >>= f)) rs = guarded T F c g s (lift q) rs >>= fun r => guarded T F c g s (lift (f r.1)) r.2 := by
  simp only [guarded, lift, via_bind, serve_seq]
theorem guarded_relay (s) (m : Keygen.Game.Move B (Raw padLen)) (h : ∀ k i, m ≠ .share k i) (h' : ∀ k i p z, m ≠ .batch k i p z)
    (N rs) : guarded T F c g s (lift (Keygen.Game.relay c m N)) rs = Keygen.Game.below g T.1 F c m N rs := by
  unfold Keygen.Game.below
  cases m with
  | share => exact absurd rfl (h _ _)
  | batch => exact absurd rfl (h' _ _ _ _)
  | start ρ =>
    simp only [Keygen.Game.relay]
    rw [guarded_bind, serve_seq, guarded_ask _ _ (fun _ _ e => by cases e) (fun _ _ _ _ e => by cases e)]
    exact congrArg₂ _ (serve_call ..).symm rfl
  | oracle z =>
    simp only [Keygen.Game.relay, guarded, lift, via_map, serve_map, via_call, serve_call]
    exact congrArg _ ((serve_call ..).trans (modelRuns_inl ..))
  | deliver k i z honest =>
    simp only [Keygen.Game.relay]
    split
    · rfl
    split
    · rfl
    rw [guarded_bind, serve_seq, guarded_ask _ _ (fun _ _ e => by cases e) (fun _ _ _ _ e => by cases e)]
    refine congrArg₂ _ (serve_call ..).symm (funext fun r => ?_)
    obtain ⟨_ | o, rs'⟩ := r <;> rfl
theorem kept_cases {w N rs} (E : Even C T c w N rs) (k : ℕ) {i : Party} (z : i ≠ c) :
    kept w k i = none ∧ keptAt rs k i = none ∨ ∃ y sh, ∃ R ∈ rs[k]?, ∃ n cs, kept w k i = some y ∧ keptAt rs k i = some sh ∧
      (R.party i).me = i ∧ Keygen.IsShare (Keygen.Game.hashes T.1 cs C n) y (R.party i) sh := by
  rcases E.1.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩
  · exact .inl ⟨by rw [kept, a]; rfl, by rw [keptAt, d]; rfl⟩
  have ph := M.phase i z
  rw [kept, keptAt, a, d, Option.bind_some, Option.bind_some]
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  · exact .inl ⟨rfl, ph.1.place.2.2.2⟩
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    exact .inr ⟨y, sh, R, rfl, _, _, rfl, m, (M.self i z).1, S⟩
  · exact .inl ⟨rfl, ph.1⟩
variable (G : Keygen.Generates) (W : Words64) (P : Keygen.Game.Points B T.1) (K : Keygen.Game.Takes B) (E : Keygen.Game.Expands B F)
include G W P K E in
theorem run_move (s) (m : Run B) {w N rs} (I : Even C T c w N rs) :
    Near (fun a b => a.1 = b.1.1 ∧ Even C T c a.2 b.1.2 b.2) (fun _ => False) (runs C T c s m w) (guarded T F c g s (relay c m N) rs) := by
  have calls n cs := (@G W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1
  have one (m : Keygen.Game.Move B (Raw padLen)) (h : ∀ k i, m ≠ .share k i) (h' : ∀ k i p z, m ≠ .batch k i p z)
      (M : Keygen.Game.Matched g C T.1 F c (Keygen.Game.Inv C T.1 c) m) :
      Near (fun a b => a.1 = b.1.1 ∧ Even C T c a.2 b.1.2 b.2) (fun _ => False) (Keygen.Game.host C T.1 F c m w)
        (guarded T F c g s (lift (Keygen.Game.relay c m N)) rs) := by
    rw [guarded_relay s m h h']
    exact ((Near.of_twin (M w N rs I.1)).left (Keygen.Game.host_live F c calls m w I.2)).mono fun _ _ r => ⟨r.1.1, r.1.2, r.2⟩
  cases m with
  | start ρ => exact one (.start ρ) (fun _ _ e => by cases e) (fun _ _ _ _ e => by cases e) (Keygen.Game.matched_start calls ρ)
  | deliver k i z honest => exact one (.deliver k i z honest) (fun _ _ e => by cases e) (fun _ _ _ _ e => by cases e) (Keygen.Game.matched_deliver calls P K E k i z honest)
  | oracle z => exact one (.oracle z) (fun _ _ e => by cases e) (fun _ _ _ _ e => by cases e) fun w N rs I => .ret ⟨rfl, I⟩
  | opens k =>
    simp only [runs, relay, guarded, via_map, serve_map, via_call]
    by_cases x : s k
    · rw [show Nunatak.Whole.Bytes.guard (L' := padLength) s (.inr k : RunCall field (kem B) padLen) = pure none from if_pos x]
      exact .ret ⟨funext fun i => (if_pos (.inl x)).trans (ite_self _).symm, I⟩
    rw [show Nunatak.Whole.Bytes.guard (L' := padLength) s (.inr k : RunCall field (kem B) padLen) =
      call (R := RunReply field (kem B) padLen padLength) (.inr k) from if_neg x, serve_call]
    refine .ret ⟨funext fun i => ?_, I⟩
    by_cases z : i = c
    · simp [z]
    simp only [x, z, false_or, if_false]
    rcases kept_cases I k z with ⟨a, b⟩ | ⟨y, sh, R, d, n, cs, a, b, me, S⟩
    · rw [a]
      unfold keptAt at b
      rcases e : rs[k]? with _ | R <;> rw [e] at b
      · rfl
      · exact (congrArg (Option.map _) b).symm
    · unfold keptAt at b
      rw [a, Option.mem_def.1 d] at *
      rw [Option.bind_some] at b ⊢
      rw [b]
      exact congrArg some (congrArg₂ Prod.mk (Keygen.Game.seen_eq S me) (funext S.keys))

/-- The first stage's handlers. -/
abbrev firstCode (m : Run B) (s : Keygen.Game.World B × List ℕ) : world.Prog (m.Reply × Keygen.Game.World B × List ℕ) :=
  (fun r => (r.1, r.2, m.opened ++ s.2)) <$> runs C T c (fun _ => False) m s.1
abbrev noting (x : (Runs B).O) (opened : List ℕ) : Above B ((Runs B).RO x × List ℕ) :=
  (·, ((Runs B).opens x).toList ++ opened) <$> (Runs B).guard (fun _ => False) x
theorem noting_lift {α : Type} (q : Keygen.Game.Above B (Raw padLen) α) (o) :
    (lift q).serve noting o = (·, o) <$> (lift q).via ((Runs B).guard fun _ => False) := by
  unfold lift
  rw [serve_via, via_via, ← serve_still]
  congr 1
  funext x s
  rw [serve_call, via_call]; rfl
theorem noting_relay (m : Run B) (N o) : (relay c m N).serve noting o =
    (·, m.opened ++ o) <$> (relay c m N).via ((Runs B).guard fun _ => False) := by
  cases m with
  | opens k => simp only [relay, serve_map, via_map, serve_call, via_call, noting, Functor.map_map]; rfl
  | _ => exact noting_lift ..
include G W P K E in
theorem first_near {α : Type} (p : Prog (Run B) Run.Reply α) {w N rs o} (I : Even C T c w N rs) {Bad} :
    Near (fun a b => a.1 = b.1.1.1 ∧ a.2.2 = b.1.2 ∧ Even C T c a.2.1 b.1.1.2 b.2) Bad (p.serve (firstCode (C := C) (T := T) (c := c)) (w, o))
      (((p.serve (relay c) N).serve noting o).serve (modelRuns T F c g) rs) := by
  induction p generalizing w N rs o with
  | ret a => exact .ret ⟨rfl, rfl, I⟩
  | draw l k ih => exact .draw l fun x => ih x I
  | ask m k ih =>
    show Near _ _ (firstCode m (w, o) >>= _) (((relay c m N >>= _).serve _ _).serve _ _)
    rw [serve_seq, serve_seq, noting_relay, serve_map, bind_map_left, bind_map_left]
    refine (run_move (g := g) G W P K E _ m I).bind (fun a b r => ?_) fun _ x => x.elim
    obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [e]; exact ih r₁ i

end Refine.Nunatak.Joined
