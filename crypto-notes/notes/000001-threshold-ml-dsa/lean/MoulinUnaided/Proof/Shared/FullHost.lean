import MoulinUnaided.Proof.Whole.Channels.LateFullHost
import MoulinUnaided.Whole.ProtocolView
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.BaseView (Side Later Sighted Can left)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Block Supply Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long]

section
variable (K : After F α) (ρ : Rules G)
def engine (s : Crs G) (y : Move F) (w : World G × K.σ) : Prog K.Z K.V (y.Reply × World G × K.σ) :=
  (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve K.around w.2
def looks (w : World G) : List (Party G × Digest G × Option Echo) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
def Plain : Move F → Prop | .coin .. => False | _ => True
variable {K ρ}
theorem answer_plain (s : Crs G) {y : Move F} (hy : Plain y) (w : World G) :
    Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w = Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) y w := by
  cases y <;> first | rfl | exact hy.elim
attribute [local irreducible] Engine.Shared.answer Moulin.Engine.answer
theorem engine_base {s} {y : F.Q} (h : F.outer y) (w : World G × K.σ) :
    engine K ρ s (.base y) w = (fun r => (some r.1, w.1, r.2)) <$> K.answer y w.2 := by
  rw [engine, answer_plain _ (by trivial), Moulin.Engine.answer, if_pos h]
  exact (Law.bind_assoc ..).trans rfl
theorem engine_inner {s} {y : F.Q} (h : ¬ F.outer y) (w : World G × K.σ) : engine K ρ s (.base y) w = pure (none, w) := by
  rw [engine, answer_plain _ (by trivial), Moulin.Engine.answer, if_neg h]; rfl
theorem engine_look {s} (w : World G × K.σ) : engine K ρ s .look w = pure (looks w.1, w) := by
  rw [engine, answer_plain _ (by trivial), Moulin.Engine.answer]; rfl
theorem moves_of_can {s y w r} (hy : Plain y) (h : Can K.ν (engine K ρ s y w) r) :
    Moves ρ s (Moulin.Engine.real ρ s) y w.1 r.2.1 := by
  obtain ⟨b, ⟨T, T', hb⟩, rfl⟩ := h.map
  rw [answer_plain _ hy] at hb
  refine moves_of_law (H := 0) (U := Toss.up K) (u := (w.2, T)) (r := (b.1, b.2, T')) ?_
  rw [lawMove, Toss.lawU_upper]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hb, rfl⟩
theorem engine_gate {s c v} (w : World G × K.σ) : engine K ρ s (.pass c v) w = pure (none, w) ∨
    ∃ a ∈ w.1.runs[c]?, ∃ e : Outputs G, (w.1.entry ρ s a = some e ∧ e.t = a.dg.1) ∧
      (a.Leads ∧ a.kept.isSome ∧ c ∉ w.1.passed ∧ w.1.Tagged .final a.dg) ∧ engine K ρ s (.pass c v) w =
      (fun r => (r.1, if r.1.isSome then { w.1 with passed := c :: w.1.passed } else w.1, r.2)) <$> K.enter v e w.2 := by
  rw [engine, answer_plain _ (by trivial), Moulin.Engine.answer]
  rcases ha : w.1.runs[c]? with _ | a
  · exact .inl rfl
  dsimp only
  split_ifs with ht
  · simp only [Moulin.Engine.real]
    rcases he : w.1.entry ρ s a with _ | e
    · exact .inl rfl
    · refine .inr ⟨a, rfl, e, ⟨he, ?_⟩, ht, (Law.bind_assoc ..).trans rfl⟩
      simp only [World.entry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
      obtain ⟨_, -, _, -, rfl⟩ := he; rfl
  · exact .inl rfl
end

abbrev Low (F : Face G) := SeedLayer.lower F (ComKeys G) Unit
variable (D : Finset (Fin 256)) (V : Taking F α) (S : BaseView.Side F It Pad Share Long V.σ)
structure Sound (Good : V.σ → Prop) (view : V.σ → Sighted G It) (quiet : (Low F).Q → Bool) : Prop where
  init : Leaves (fun y => Good y.2 ∧ ∀ g L, S.pads y.2 g L = none) V.init
  outer : F.outer S.look ∧ ∀ y, F.outer (S.step y)
  look : ∀ k, ∃ r, V.answer (S.look, none) k = pure (r, k) ∧ S.seen r = view k
  free : ∀ y k, S.free y → Leaves (·.2 = k) (V.answer (y, none) k)
  box : ∀ n v, ((Low F).box none (.toss n v)).Calls (!quiet ·) 0
  quiet : ∀ y k, quiet y → Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.answer y k)
  enter : ∀ v e k, Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.enter v e k)
  gate : ∀ v e k π₀, BaseView.Redraws (fun r => if r.1.isSome then (unif _).map fun π =>
    let o := S.refinal e.t.old (merge e.t π π₀) r.2; (some o.1, o.2) else .pure r) (V.enter v e k)
  step : ∀ y k, Good k → Leaves (fun r => Good r.2 ∧ S.Stepped k view y (S.shown y r.1, r.2)) (V.answer (S.step y, none) k)
  fresh : ∀ y k t, BaseView.Redraws (S.again k view t y) ((fun r => (S.shown y r.1, r.2)) <$> V.answer (S.step y, none) k)
  refits : ∀ k g L j π, S.pads (S.repad g L j π k).2 g L = some π ∧ S.padded (S.repad g L j π k).1
  views : ∀ k g L j π, view (S.repad g L j π k).2 = view k

variable (name : Digest G → Piece) (gate : ℕ → ℕ) (ρ : Rules G)
abbrev Code (V : Taking F α) := Prog (V.Z ⊕ Point G ⊕ Option Piece) (Two V.V (Cell2 G))
abbrev Ground := World G × V.σ × Option (Supply D G) × CrsLayer.Written
def read (s : Option Piece) (T : CrsLayer.Written) : Code V Block :=
  (T.1 s).elim (call (R := Two V.V (Cell2 G)) (Sum.inr (Sum.inr s))) pure
def step (s : Crs G) (y : Move (Low F)) (w : Ground D V) : Code V (y.Reply × Ground D V) :=
  (fun r => (r.1, r.2.1, r.2.2, w.2.2)) <$> left (engine V ρ s y (w.1, w.2.1))
def server : (y : CrsLayer.Tell F (ComKeys G) Unit) → Ground D V → Code V (y.Reply × Ground D V)
  | .move y, w => step D V ρ noStr y w
  | .start j t s, w => do
    let c ← read V none w.2.2.2
    let b ← match s with | .fixed _ => pure c | .string s _ => read V (some s) w.2.2.2
    step D V ρ (c.str b) (.start j t) w
  | .ask p, w => (·, w) <$> call (R := Two V.V (Cell2 G)) (Sum.inr (Sum.inl p))
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> read V s w.2.2.2
  | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read V none w.2.2.2
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read V (some s) w.2.2.2
  | .lead m, w => pure (m.y, w)
def steps (z : St D V) (x : Act (upper F)) := CrsLayer.layer (X := Unit) D name gate ρ.nb CrsLayer.pledges x z.1.1
def host (x : Act (upper F)) (z : St D V) : Code V (Reply x × St D V) :=
  (fun r : (Reply x × CrsLayer.Book G (ComKeys G)) × Ground D V => (r.1.1, (r.1.2, r.2), ())) <$>
    (steps D V name gate ρ z x).serve (server D V ρ) z.1.2
def flip : (y : (Point G ⊕ Option Piece) ⊕ V.Z) → Code V (Two (Cell2 G) V.V y)
  | .inl p => call (R := Two V.V (Cell2 G)) (Sum.inr p) | .inr z => call (R := Two V.V (Cell2 G)) (Sum.inl z)
theorem raise_inner (p : Prog ((Point G ⊕ Option Piece) ⊕ V.Z) (Two (Cell2 G) V.V) β) :
    raise (p.serve ((oracles G Unit).inner V.V) ()) = (·, ()) <$> p.via (flip V) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | y <;> exact congrArg (Prog.ask _) (funext ih)
theorem flip_beside (p : Prog V.Z V.V β) : (V.beside p).via (flip V) = left p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
attribute [local irreducible] Engine.Shared.answer CrsLayer.layer
theorem host_eq (x) (z : St D V) :
    raise ((entire D name gate V ρ).host x z) = host D V name gate ρ x z := by
  refine (raise_map _ _).trans ((congrArg (_ <$> ·) (raise_inner V _)).trans ?_)
  refine (Functor.map_map _ _ _).trans ?_
  refine (congrArg (_ <$> ·) ((Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (Hop.via_serve _ _ _ _)))).trans ?_
  refine (Functor.map_map _ _ _).trans (congrArg₂ (· <$> ·) rfl ?_)
  refine congrArg (fun h => Prog.serve h (steps D V name gate ρ z x) z.1.2) ?_
  funext y w
  have rd (s) : ((w.2.2.2.1 s).elim (call (R := Two (Cell2 G) V.V) (Sum.inl (Sum.inr s))) pure).via (flip V) =
      read V s w.2.2.2 := by unfold read; cases w.2.2.2.1 s <;> rfl
  have st (s) (y : Move (Low F)) : ((fun r : (y.Reply × World G) × V.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
      V.beside ((ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve V.around w.2.1)).via (flip V) = step D V ρ s y w := by
    refine (Hop.via_map _ _ _).trans ((congrArg (_ <$> ·) (flip_beside V _)).trans ?_)
    simp only [step, engine, left, Hop.via_map, Functor.map_map]
  cases y with
  | move y => exact st _ y
  | start j t s =>
    refine (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd none) (funext fun c => ?_))
    cases s
    · exact st _ _
    · exact (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd _) (funext fun b => st _ _))
  | block s => exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd s))
  | ring s => cases s <;> exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd _))
  | lead m =>
    obtain ⟨w, k, _ | s, T⟩ := w
    · rfl
    · exact congrArg (Prog.via (flip V)) (if_neg fun h : m.Keys ∧ m.n < 0 => Nat.not_lt_zero _ h.2)
  | _ => rfl
abbrev ν : (y : V.Z ⊕ Point G ⊕ Option Piece) → PMF (Two V.V (Cell2 G) y) := laws V.ν (oracles G Unit).ν
abbrev game : Game F.I (Reply (F := upper F)) α :=
  ⟨St D V, V.Z ⊕ Point G ⊕ Option Piece, Two V.V (Cell2 G), ν V, (entire D name gate V ρ).first,
    (entire D name gate V ρ).host, (entire D name gate V ρ).last⟩
abbrev Tb (V : Taking F α) := Tab (Two V.V (Cell2 G))
theorem law_eq (x) (z : St D V × Tb V) : (game D V name gate ρ).law x z =
    (lazyT (ν V) (host D V name gate ρ x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  exact congrArg (fun p => PMF.map _ (lazyT _ p z.2)) (host_eq D V name gate ρ x z.1)
variable {D V name gate ρ}
theorem can_of_law {x} {z : St D V × Tb V} {r : Reply x × St D V × Tb V} (h : r ∈ ((game D V name gate ρ).law x z).support) :
    Can (ν V) (host D V name gate ρ x z.1) (r.1, r.2.1) := by
  rw [law_eq] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨_, _, hy⟩
theorem host_pass {x : Act (upper F)} {y : CrsLayer.Tell F (ComKeys G) Unit} {f : y.Reply → Reply x × CrsLayer.Book G (ComKeys G)} {z}
    (h : steps D V name gate ρ z x = f <$> call y) : host D V name gate ρ x z =
    (fun r => ((f r.1).1, ((f r.1).2, r.2), ())) <$> server D V ρ y z.1.2 := by
  rw [host, h]
  exact (Law.bind_assoc ..).trans rfl
theorem server_look (w : Ground D V) : server D V ρ (.move .look) w = pure (looks w.1, w) := by
  rw [server, step, engine_look]; rfl
theorem serve_look {γ : Type} (k : _ → CrsLayer.Telling F (ComKeys G) Unit γ) (w : Ground D V) :
    (CrsLayer.look >>= k).serve (server D V ρ) w = (k (looks w.1)).serve (server D V ρ) w := by
  refine (Bridge.fserve_bind _ _ _ _).trans ?_
  have : (CrsLayer.look (F := F)).serve (server D V ρ) w = pure (looks w.1, w) :=
    (congrArg (· >>= _) (server_look w)).trans rfl
  rw [this, pure_bind]
theorem of_step {s} {y : Move (Low F)} {w : Ground D V} {r} (h : Can (ν V) (step D V ρ s y w) r) :
    Can V.ν (engine V ρ s y (w.1, w.2.1)) (r.1, r.2.1, r.2.2.1) ∧ r.2.2.2 = w.2.2 := by
  obtain ⟨b, hb, rfl⟩ := h.map
  exact ⟨hb.left, rfl⟩
theorem of_start {j t s} {w : Ground D V} {r} (h : Can (ν V) (server D V ρ (.start j t s) w) r) :
    ∃ s', Can (ν V) (step D V ρ s' (.start j t) w) r := by
  obtain ⟨c, -, h⟩ := h.bind
  cases s <;> obtain ⟨b, -, h⟩ := h.bind <;> exact ⟨_, h⟩
end MoulinUnaided.Whole.ProtocolView
