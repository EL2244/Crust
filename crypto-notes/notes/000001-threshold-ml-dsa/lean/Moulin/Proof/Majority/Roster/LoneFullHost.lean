import Moulin.Proof.Majority.Link.FullFirst
import Moulin.Proof.Majority.Roster.LoneFullSide
open Common Common.Hop MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace Moulin.Engine.Maj.Full.Strung.Lone
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.SeedLayer (upper lower Taking marks Block)
open MoulinUnaided.Whole.KeyStore (Store Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long]

section
variable (K : After F α) (ρ : Rules G)
def engine (y : Move F) (w : World G × K.σ) : Prog K.Z K.V (y.Reply × World G × K.σ) :=
  (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2)) <$> (ofCoins (paired ρ true y w.1)).serve K.around w.2
variable {K ρ}
attribute [local irreducible] answer
theorem engine_base {y : F.Q} (h : F.outer y) (w : World G × K.σ) :
    engine K ρ (.base y) w = (fun r => (some r.1, w.1, r.2)) <$> K.answer y w.2 := by
  rw [engine, paired, answer, if_pos h]
  swap; · nofun
  exact (Law.bind_assoc ..).trans rfl
theorem engine_inner {y : F.Q} (h : ¬ F.outer y) (w : World G × K.σ) : engine K ρ (.base y) w = pure (none, w) := by
  rw [engine, show paired ρ true (.base y : Move F) _ = answer ρ (real ρ) _ _ from rfl, answer, if_neg h]; rfl
theorem engine_look (w : World G × K.σ) : engine K ρ .look w = pure (looks w.1, w) := by
  rw [engine, show paired ρ true (.look : Move F) w.1 = answer ρ (real ρ) _ w.1 from rfl, answer]; rfl
theorem paired_of_can {y w r} (h : Can K.ν (engine K ρ y w) r) : Paired ρ y w.1 (r.1, r.2.1) := by
  obtain ⟨b, hb, rfl⟩ := h.map
  have plain {y : Move F} {k b} (hb : Can K.ν ((ofCoins (answer ρ (real ρ) y w.1)).serve K.around k) b) :
      ∃ z, b.1 = Maj.post ρ y w.1 z := by rw [answer_eq] at hb; exact can_map hb
  cases y with
  | reply c r p =>
    rw [paired] at hb
    obtain ⟨y, hy, hb⟩ := can_bind hb
    obtain ⟨z, hz⟩ := plain hy
    refine ⟨z, ?_⟩
    rw [← hz]
    split at hb
    · split at hb
      · rename_i a ha k
        obtain ⟨T, hT⟩ := can_map hb
        exact .inr ⟨a, ha, k.2.1, k.2.2, T, hT⟩
      · exact .inl (congrArg Prod.fst (can_pure hb))
    · exact .inl (congrArg Prod.fst (can_pure hb))
  | _ => exact plain hb
theorem engine_gate {c l v} (w : World G × K.σ) : engine K ρ (.gate c l v) w = pure (none, w) ∨
    ∃ a ∈ w.1.runs[c]?, ∃ e : Outputs G, e.t = a.dg.1 ∧ engine K ρ (.gate c l v) w =
      (fun r => (r.1, if r.1.isSome then { w.1 with passed := c :: w.1.passed } else w.1, r.2)) <$> K.enter v e w.2 := by
  rw [engine, show paired ρ true (.gate c l v : Move F) w.1 = answer ρ (real ρ) _ w.1 from rfl, answer]
  rcases ha : w.1.runs[c]? with _ | a
  · exact .inl rfl
  dsimp only
  split_ifs
  · simp only [real]
    rcases he : w.1.entry ρ a with _ | e
    · exact .inl rfl
    · refine .inr ⟨a, rfl, e, ?_, (Law.bind_assoc ..).trans rfl⟩
      simp only [World.entry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
      obtain ⟨_, -, _, -, rfl⟩ := he; rfl
  · exact .inl rfl
attribute [local irreducible] Maj.post in
theorem engine_reply (c x q) (w : World G × K.σ) : engine K ρ (.reply c x q) w =
    (ofCoins (pre (real ρ) (.reply c x q : Move F) w.1)).serve K.around w.2 >>= fun b =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (again ρ c (Maj.post ρ (.reply c x q : Move F) w.1 b.1))).serve K.around b.2 := by
  have e : paired ρ true (.reply c x q : Move F) w.1 = answer ρ (real ρ) (.reply c x q : Move F) w.1 >>= again ρ c := by
    rw [paired]; refine bind_congr fun y => ?_
    unfold again; cases y.2.runs[c]? <;> rfl
  rw [engine, e, answer_eq, bind_map_left, Bridge.coins_bind, Bridge.fserve_bind, _root_.map_bind]
end

abbrev Low (F : Face G) := MoulinUnaided.Whole.SeedLayer.lower F (ComKeys G) Unit
variable (D : Finset (Fin 256)) (V : Taking F α) (S : Side F It Pad Share Long V.σ)
structure Sound (Good : V.σ → Prop) (view : V.σ → Sighted G It) (quiet : (Low F).Q → Bool) : Prop where
  init : Leaves (fun y => Good y.2 ∧ ∀ g L, S.pads y.2 g L = none) V.init
  outer : F.outer S.look ∧ ∀ y, F.outer (S.step y)
  look : ∀ k, ∃ r, V.answer (S.look, none) k = pure (r, k) ∧ S.seen r = view k
  free : ∀ y k, S.free y → Leaves (·.2 = k) (V.answer (y, none) k)
  box : ∀ n v, ((Low F).box none (.toss n v)).Calls (!quiet ·) 0
  quiet : ∀ y k, quiet y → Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.answer y k)
  enter : ∀ v e k, Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.enter v e k)
  gate : ∀ v e k π₀, Redraws (fun r => if r.1.isSome then (unif _).map fun π =>
    let o := S.regate e.t.old (merge e.t π π₀) r.2; (some o.1, o.2) else .pure r) (V.enter v e k)
  step : ∀ y k, Good k → Leaves (fun r => Good r.2 ∧ S.Stepped k view y (S.shown y r.1, r.2)) (V.answer (S.step y, none) k)
  fresh : ∀ y k t, Redraws (S.again k view t y) ((fun r => (S.shown y r.1, r.2)) <$> V.answer (S.step y, none) k)
  refits : ∀ k g L j π, S.pads (S.repad g L j π k).2 g L = some π ∧ S.padded (S.repad g L j π k).1
  views : ∀ k g L j π, view (S.repad g L j π k).2 = view k

variable (name : Digest G → Piece) (gate : ℕ → ℕ) (ρ : Rules G)
abbrev Code (V : Taking F α) := Prog (V.Z ⊕ Point ⊕ Option Piece) (Two V.V Cell2)
abbrev Ground := World G × V.σ × Option (Store D G) × Written
def read (s : Option Piece) (T : Written) : Code V Block :=
  (T.1 s).elim (call (R := Two V.V Cell2) (Sum.inr (Sum.inr s))) pure
def server : (y : Tell F (ComKeys G) Unit) → Ground D V → Code V (y.Reply × Ground D V)
  | .move y, w => (fun r => (r.1, r.2.1, r.2.2, w.2.2)) <$> left (engine V ρ y (w.1, w.2.1))
  | .ask p, w => (·, w) <$> call (R := Two V.V Cell2) (Sum.inr (Sum.inl p))
  | .fix d g, w => pure ((), w.1.fix d g, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> read V s w.2.2.2
  | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read V none w.2.2.2
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read V (some s) w.2.2.2
  | .moment m, w => pure (m.y, w)
def steps (z : St D V) (x : Act (upper F)) := MoulinUnaided.Whole.KeyStore.layer (X := Unit) D name gate ρ.nb pledges x z.1.1
def host (x : Act (upper F)) (z : St D V) : Code V (Com.Reply x × St D V) :=
  (fun r : (Com.Reply x × MoulinUnaided.Whole.KeyStore.Book G (ComKeys G)) × Ground D V => (r.1.1, (r.1.2, r.2), ())) <$>
    (steps D V name gate ρ z x).serve (server D V ρ) z.1.2
def flip : (y : (Point ⊕ Option Piece) ⊕ V.Z) → Code V (Two Cell2 V.V y)
  | .inl p => call (R := Two V.V Cell2) (Sum.inr p) | .inr z => call (R := Two V.V Cell2) (Sum.inl z)
theorem raise_inner (p : Prog ((Point ⊕ Option Piece) ⊕ V.Z) (Two Cell2 V.V) β) :
    raise (p.serve ((oracles Unit).inner V.V) ()) = (·, ()) <$> p.via (flip V) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | y <;> exact congrArg (Prog.ask _) (funext ih)
theorem flip_beside (p : Prog V.Z V.V β) : (beside V p).via (flip V) = left p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
attribute [local irreducible] answer MoulinUnaided.Whole.KeyStore.layer
theorem host_eq (x) (z : St D V) :
    raise ((entire D name gate V ρ true).host x z) = host D V name gate ρ x z := by
  refine (raise_map _ _).trans ((congrArg (_ <$> ·) (raise_inner V _)).trans ?_)
  refine (Functor.map_map _ _ _).trans ?_
  refine (congrArg (_ <$> ·) ((Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (Hop.via_serve _ _ _ _)))).trans ?_
  refine (Functor.map_map _ _ _).trans (congrArg₂ (· <$> ·) rfl ?_)
  refine congrArg (fun h => Prog.serve h (steps D V name gate ρ z x) z.1.2) ?_
  funext y w
  have rd (s) : ((w.2.2.2.1 s).elim (call (R := Two Cell2 V.V) (Sum.inl (Sum.inr s))) pure).via (flip V) =
      read V s w.2.2.2 := by unfold read; cases w.2.2.2.1 s <;> rfl
  cases y with
  | move y =>
    refine (Hop.via_map _ _ _).trans ((congrArg (_ <$> ·) (flip_beside V _)).trans ?_)
    simp only [server, engine, left, Hop.via_map, Functor.map_map]
  | block s => exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd s))
  | ring s => cases s <;> exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd _))
  | moment m => obtain ⟨w, k, _ | s, T⟩ := w <;> rfl
  | _ => rfl
abbrev ν : (y : V.Z ⊕ Point ⊕ Option Piece) → PMF (Two V.V Cell2 y) := laws V.ν (oracles Unit).ν
abbrev game : Game F.I (Com.Reply (F := upper F)) α :=
  ⟨St D V, V.Z ⊕ Point ⊕ Option Piece, Two V.V Cell2, ν V, (entire D name gate V ρ true).first,
    (entire D name gate V ρ true).host, (entire D name gate V ρ true).last⟩
abbrev Tb (V : Taking F α) := Tab (Two V.V Cell2)
theorem law_eq (x) (z : St D V × Tb V) : (game D V name gate ρ).law x z =
    (lazyT (ν V) (host D V name gate ρ x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  exact congrArg (fun p => PMF.map _ (lazyT _ p z.2)) (host_eq D V name gate ρ x z.1)
variable {D V name gate ρ}
theorem can_of_law {x} {z : St D V × Tb V} {r : Com.Reply x × St D V × Tb V} (h : r ∈ ((game D V name gate ρ).law x z).support) :
    Can (ν V) (host D V name gate ρ x z.1) (r.1, r.2.1) := by
  rw [law_eq] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨_, _, hy⟩
theorem host_pass {x : Act (upper F)} {y : Tell F (ComKeys G) Unit} {f : y.Reply → Com.Reply x × MoulinUnaided.Whole.KeyStore.Book G (ComKeys G)} {z}
    (h : steps D V name gate ρ z x = f <$> call y) : host D V name gate ρ x z =
    (fun r => ((f r.1).1, ((f r.1).2, r.2), ())) <$> server D V ρ y z.1.2 := by
  rw [host, h]
  exact (Law.bind_assoc ..).trans rfl
theorem server_look (w : Ground D V) : server D V ρ (.move .look) w = pure (looks w.1, w) := by
  rw [server, engine_look]; rfl
theorem serve_look {γ : Type} (k : _ → Telling F (ComKeys G) Unit γ) (w : Ground D V) :
    (look >>= k).serve (server D V ρ) w = (k (looks w.1)).serve (server D V ρ) w := by
  refine (Bridge.fserve_bind _ _ _ _).trans ?_
  have : (look (F := F)).serve (server D V ρ) w = pure (looks w.1, w) :=
    (congrArg (· >>= _) (server_look w)).trans rfl
  rw [this, pure_bind]
theorem of_server {y : Move (Low F)} {w : Ground D V} {r} (h : Can (ν V) (server D V ρ (.move y) w) r) :
    Can V.ν (engine V ρ y (w.1, w.2.1)) (r.1, r.2.1, r.2.2.1) ∧ r.2.2.2 = w.2.2 := by
  obtain ⟨b, hb, rfl⟩ := h.map
  exact ⟨hb.left, rfl⟩
end Moulin.Engine.Maj.Full.Strung.Lone
