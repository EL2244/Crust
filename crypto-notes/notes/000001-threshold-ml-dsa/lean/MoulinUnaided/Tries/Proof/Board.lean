import MoulinUnaided.Tries.Proof.Logs
/-! # The protocol over the board, played on the network whose streams name their reader -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider Read)
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L L₀ : Limits} {α : Type}
variable (G Q Z C R) in
/-- The protocol that follows the engine, with the hand-over under the cap `G`. -/
@[reducible] def entering : Engine.Rest (Z.setup C R) (Forgery τ) := { rest Q Z C R with
  enter v e w := let t := taskOf v.key e.t; let b := w.1.shared.1.1
    if Many.Takes G Q C b v.sid t then do
      let b' := { Many.name G Q C b v.sid t with drawn := update b.drawn v.sid (← sample (handed v e)) }
      pure ((), { w.1 with shared := ((b', 0), w.1.shared.2) }, update w.2 v.sid (Live e.t (Layout.unlisted e.told)))
    else pure ((), w)
  last := Joined.Refused.last Q Z C R }
section
open MoulinUnaided.Engine Moulin.Engine
variable {E : Setup} {β : Type} (K : Rest E β) (e : K.W → Outputs E → K.σ → Prog K.Z K.V (K.T × K.σ)) (lay : Moulin.Engine.Task E → Moulin.Engine.Layout E)
def answering : (x : K.Call) → K.σ × Tossed E → Prog K.Z K.V (K.Reply x × K.σ × Tossed E)
  | .inl x, w => (fun r => (r.1, r.2, w.2)) <$> K.answer x w.1
  | .inr (none, .toss ρ v), w => if w.2.length < E.R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2)) <$> sample (unif Moulin.Engine.Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => if K.takes a.t w.1 ∧ Consistent lay w.2 a u out then
      sample (given prior (a.Agrees u)) >>= fun u' => Rest.handOver { K with enter := e } v (a.entry u' out) w else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
@[reducible] def anew (l : β → K.σ → Prog K.Z K.V Bool) : After K.face β :=
  { K.after lay with answer := answering K e lay, enter := Rest.handOver { K with enter := e }, last a w := l a w.1 }
set_option linter.auxLemma false in
theorem anew_eq (l) : (⟨Rest.face { K with enter := e, last := l }, Rest.after { K with enter := e, last := l } lay⟩ : Σ F : Face E, After F β) =
    ⟨K.face, anew K e lay l⟩ := by
  delta anew answering answering.match_1 Rest.after Rest.functionality Rest.face Rest.Reply Rest.Reply.match_1 Rest.functionality.match_1 Rest.handOver
  rfl
end
variable (G Q Z C R) in
abbrev after := anew (rest Q Z C R) (entering G Q Z C R).enter layout (Joined.Refused.last Q Z C R)
def watched (G : ℕ) (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) : LogGoal (heard G Q T L n) (Forgery τ) := fun a w => timely (logged ((board G Q T L n).bearing.unanswered 4) a w)
def lowered (B : Apart.Cutter (heard G Q T L n) T.suite (Forgery τ)) : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) :=
  fun i => Prod.fst <$> (Apart.simulator 2 B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The simulator's adversary reads no stream of the engine and does not ask whether a cut came late. -/
def Quiet (B : Apart.Cutter (heard G Q T L n) T.suite α) : Prop := ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ)
  (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false) fun _ => false) 0
def OnBoard : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n
  (B : Apart.Cutter (heard G Q T L n) T.suite (Forgery τ)) (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), Quiet B →
  (board G Q T L n).adv E C (watched G Q T L n).onBoard (Apart.simulator 2 B) ≤
    E.Pr (timely ((EngineWire.Named.game T.wider (rules n) L (after G Q Z C R) (lowered B)).via widen))
variable (s : Crs (Z.setup C R))
variable (G Q) in
def top : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → (Cfg Q × Lives) × Tossed (Z.setup C R) → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × (Cfg Q × Lives) × Tossed (Z.setup C R))
  | .inl x, k => inner ((after G Q Z C R).around x k)
  | .inr y, k => .ask (.inr (.inr y)) fun r => .ret (r, k)
variable (G) in
def real (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) :
    (y : (EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine) ⊕ EngineWire.Apart.Cut (Z.setup C R)) → Under Q T →
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (Two (EngineWire.Asking _ T.engine) (fun _ => Unit) y × Under Q T)
  | .inl y, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y t.1).serve (top G Q) t.2
  | .inr p, t => .ask (.inr (.inl (.inl p))) fun r => .ret (r, t)
def descend (x : Move (heard G Q T L₀ n).onBoard) (u : Book G Q T L₀ n × Under Q T) :
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Reply × Book G Q T L₀ n × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering s x u.1).serve (real G s T L₀ n) u.2
/-- The state of the game over the board. -/
def raised (u : Book G Q T L₀ n × Under Q T) : Config (heard G Q T L₀ n).onBoard := let g := u.2.2.1.1
  ⟨u.1.1, fun i => (g.state i, u.1.2 i), ((s, u.2.1), (g.prep, u.2.2.1.2), u.2.2.2), g.shared.2⟩
def Inv (u : Book G Q T L₀ n × Under Q T) : Prop := Logs u.1 u.2.2.1.1.log ∧ u.2.2.1.1.key = 0
abbrev streams : Move (heard G Q T L₀ n).onBoard → Bool := marks (τ := τ) (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false
theorem below_real (x) (t : Under Q T) : (below x : Lower Q T _).serve (real G s T L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> inner (gate Q t.2.1.2 (model Q).answer x t.2.1.1) := by
  rw [below, JoinedWhole.below, via_call]
  refine (serve_call ..).trans ?_
  rw [real, lines_base (F := (rest Q Z C R).face) (x := Sum.inl x) _ _ _ _ rfl]
  show _ <$> (inner ((rest Q Z C R).functionality layout (.inl x) t.2) >>= _) = _
  simp only [Engine.Rest.functionality]
  erw [inner_map, inner_map]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_real {y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q)
    (z : Store Z C R) : let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (real G s T L₀ n (.inl y) (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y w).serve (onStore G Q) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := onStore G Q) (h' := top G Q) (mark := Sum.elim outside fun _ => false)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (calls_lines (e := outside) T.wider L₀ (rules n) s (fun _ _ => rfl) (fun _ _ => rfl) hy w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with x | x
  swap; · rfl
  refine (congrArg inner ?_).trans (inner_map ..)
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Many.Takes G Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Many.Takes G Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem heard_step (i k x c m) : (heard G Q T L₀ n).step i k x c m = ((closed Q T L₀ n).step i k x c m).via raise :=
  congrArg (Prog.via · _) (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
/-- An honest step, on either side. -/
theorem step_real (hN : NoName) (bad i k x) (m : Machine) (o : Crs (Z.setup C R) × EngineWire.Whole T.engine) (live coins) (z : Sh) (hz : z.1.2 = 0) :
    let χ (z : Sh) : (heard G Q T L₀ n).onBoard.Shared := ((o, (z.1.1, live), coins), z.2)
    (((((m.step i k x).via (JoinedWhole.pass Q T.engine)).via raise).via (heard G Q T L₀ n).route).serve ((heard G Q T L₀ n).onBoard.link bad i) (χ z)).Same
      ((fun r => (r.1, χ r.2)) <$> inner ((m.step i k x).serve (link Q bad i) z)) := by
  intro χ
  rw [serve_via, serve_via, serve_via, inner, via_serve]
  refine serve_hosts (B := fun z : Sh => z.1.2 = 0) (mark := isName) (fun y z m h => WireKeys.leaves_via ((link_kept z y z m
    ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => hr.2.2.1.trans h) _) (fun y z m h => ?_) _ (hN i k x m).law z hz
  obtain ⟨⟨b, _⟩, o'⟩ := z
  cases h
  rcases y with (y | _ | _) | y
  · rfl
  · cases m
  · simp only [link, JoinedWhole.pass, raise, Protocol.route, Prog.serve, Scheme.link, inner]
    simp only [← bind_pure_comp, ← Prog.bind_eq, via_bind, LawfulMonad.bind_assoc]; rfl
  · rw [link_act]; simp only [JoinedWhole.pass, raise, Protocol.route, Prog.serve, Scheme.link]; split_ifs <;> rfl
theorem move (hN : NoName) (x) (hx : streams x = false) {u : Book G Q T L₀ n × Under Q T} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (descend s x u).Same p ∧
    ((board G Q T L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .inl (.base x)
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q T.engine y = true := by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_real (G := G) (n := n) (L₀ := L₀) (T := T) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), descend, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, show ∀ f : _ → _ × Book G Q T L₀ n, (Prog.ask (.inl y) fun r => .ret (f r) : Lower Q T _) = f <$> call (R := Two (EngineWire.Asking _ T.engine) fun _ => Unit) (Sum.inl y) from fun _ => rfl,
      serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (heard G Q T L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering s x (L, run) = pure (r, L, run))
      (h2 : (board G Q T L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (descend s x ((L, run), w, (g, live), coins)) ∧ ((board G Q T L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> descend s x ((L, run), w, (g, live), coins)) := by
    rw [h2, descend, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with (z | (p | z) | z) | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [descend, lowering, serve_map, below_real]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · cases hx
  · cases hx
  · by_cases h1 : ¬ L.Corrupt i ∧ (board G Q T L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), descend, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    rw [if_neg h2, serve_map, below_real]
    have asks : ((heard G Q T L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((heard G Q T L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          ((((g.state i).step i k x |>.via (JoinedWhole.pass Q T.engine)).via raise).via (heard G Q T L₀ n).route).serve
            ((heard G Q T L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      show Prog.serve _ (Prog.via _ ((heard G Q T L₀ n).step i k x () _)) _ = _
      rw [heard_step]
      simp only [if_neg h2, open_iff]
      cases asked x with
      | none => simp only [Option.elim_none, pure_bind, if_true, via_map, serve_map]; exact (if_pos trivial).symm
      | some y =>
        have e : ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) = live y.1 y.2 := propext ⟨And.right, fun h => ⟨⟨i, rfl, h1.1⟩, h⟩⟩
        show Prog.serve _ (Prog.via _ (Prog.via _ (@ite _ ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) (propDecidable _) _ _))) _ = _
        by_cases h : live y.1 y.2
        · rw [if_pos (e.mpr h), if_pos (by exact h), via_map, via_map, serve_map]
        · rw [if_neg (mt e.mp h), if_neg (by exact h)]; rfl
    by_cases h3 : Open Q live (.step i k x)
    swap
    · rw [show gate Q live (model Q).answer (.step i k x) g = pure (none, g) from if_neg h3]
      refine ⟨quiet fun t e => ?_, .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      · subst e; rcases t with _ | _ | r | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd trivial h3
      · erw [asks, if_neg h3]
        exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    have h4 : ¬ g.log.Corrupt i ∧ (model Q).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t) :=
      ⟨hb ▸ h1.1, le_trans (Set.encard_le_encard fun a ha => by
        obtain ⟨h, S, m, e⟩ := ha
        exact ⟨h, S, m, e.imp id fun ⟨j, k, e⟩ => ⟨j, k, hl.started_up e⟩⟩) h1.2.1,
        fun e t st => h1.2.2 e t (hl.started_up st)⟩
    rw [gate_open h3, step_eq, if_pos h4]
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (WireKeys.leaves_via (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
      ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => ⟨hl.step h1.2.2 h2, hr.2.2.1.trans hk⟩)) _))), Prog.Same.right _ fun _ => ?_⟩
    erw [asks, if_pos h3]
    rw [bind_map_left, hb]
    refine ((step_real hN g.log.Corrupt i k x (g.state i) (s, w) live coins g.shared hk).left _).trans (.of_eq ?_)
    show _ = _ <$> _ <$> _ <$> _ <$> inner (_ <$> Prog.serve _ _ _)
    simp only [inner_map, Functor.map_map, bind_map_left, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun r => congrArg (fun f => (some r.1.1, (⟨L.add (.step i k x r.1.1.1 r.1.1.2), f,
      ((s, w), (r.2.1.1, live), coins), r.2.2⟩ : Config _))) (funext fun j => ?_))
    by_cases e : j = i
    · subst e; simp
    · simp [raised, e]
  · exact still none rfl (by simp only [Model.answer, board, capped, Model.static, false_and, if_false])
  · by_cases h1 : ∀ i ∈ c, L.Corrupt i
    swap
    · exact still none (if_neg h1) (if_neg h1)
    rcases y with ⟨sid, t, new⟩ | ⟨sid, a⟩ | _ | y
    · refine still (some none) (if_pos h1) ((if_pos h1).trans ?_)
      rcases c with _ | c
      · rfl
      · have : g.prep.may L.Corrupt c sid t new = none := by
          simp only [Prep.may, Option.bind_eq_none_iff]; exact fun _ _ => if_neg fun h => h.2.1 (h1 c rfl)
        simp only [raised, Prep.answer, this]; rfl
    · refine still (some False) (if_pos h1) ((if_pos h1).trans ?_)
      exact congrArg (fun P => (pure (some P, raised s ((L, run), w, (g, live), coins)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) (eq_false fun h : (∃ i ∈ c, ¬ L.Corrupt i) ∧ live sid a => h.1.elim fun i hi => hi.2 (h1 i hi.1))
    · exact still (some s) (if_pos h1) (if_pos h1)
    obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [descend, lowering, serve_map, below_real, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
    refine ⟨?_, .of_eq ?_⟩
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn g.log
      rw [hp g rfl, inner_map]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      split_ifs with h
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
      · rfl
theorem play (hN : NoName) (p : Prog (Move (heard G Q T L₀ n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0) (u) (hu : Inv u) :
    (p.serve (board G Q T L₀ n).answer (raised s u) >>= fun r => timely ((board G Q T L₀ n).bearing.unanswered 4 r.1 r.2)).Below
      (p.serve (descend s) u >>= fun r => timely (inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.2.1.1.log))) := by
  induction p generalizing u with
  | ret a =>
    show (timely ((board G Q T L₀ n).bearing.unanswered 4 a (raised s u))).Below (timely (inner (MoulinUnaided.Joined.verdictBorn a u.2.2.1.1.log)))
    refine timely_below (v := inner (G := Z.setup C R) ((protocol Q).verify () a.origin.key a.msg a.sig)) (A := fun v => (v ∧ _) ∧ _)
      (B := fun v => (v ∧ _) ∧ _) ?_ ?_ fun v h => let w := hu.1.wins a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    all_goals simp only [← bind_pure_comp, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind,
      inner, via_bind, via_pure]
    all_goals rfl
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b (hp b) u hu
  | ask x f ih =>
    have m : streams x = false := by have := hp.1; cases e : streams x <;> simp_all
    obtain ⟨p, h1, h2, h3⟩ := move s hN x m hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog (Ora (Z.setup C R)) (Ora.Ans _) Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 (by simpa [m] using hp.2 r.1) r.2 hr
variable (G) in
def begin (Q : Caps) (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) : Book G Q T L₀ n × Under Q T :=
  ((⟨(), C.toList.map .corrupt⟩, fun _ => ∅), .init, (Cfg.start C Q 0, fun _ _ => False), [])
theorem inv_begin : Inv (begin G Q T L₀ n) := ⟨⟨fun i => by simp [begin, Log.Corrupt, Cfg.start], fun i k x o l e => by simp [begin, Cfg.start] at e,
  fun i k x o l e => by simp [begin] at e, nofun, fun i k t t' ⟨o, l, e⟩ => by simp [begin] at e⟩, rfl⟩
omit s
theorem game_board (B : Adversary (heard G Q T L₀ n).onBoard (Forgery τ)) :
    (board G Q T L₀ n).game C (watched G Q T L₀ n).onBoard B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board G Q T L₀ n).answer (raised s (begin G Q T L₀ n)) >>= fun r => timely ((board G Q T L₀ n).bearing.unanswered 4 r.1 r.2) := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  rw [show (watched G Q T L₀ n).onBoard = fun a g => timely ((board G Q T L₀ n).bearing.unanswered 4 a g) from rfl]
  generalize (board G Q T L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
theorem host_widen (s : Crs (Z.setup C R)) (y) (t : Under Q T) :
    (EngineWire.Named.host (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) T.wider (rules n) L₀ s (after G Q Z C R) y t).via widen =
      real G s T L₀ n y t := by
  rcases y with y | y
  swap; · rfl
  show Prog.via _ (_ <$> _) = _ <$> _
  erw [via_map, via_serve]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x k => ?_)
  rcases x with x | x
  exacts [widen_inl _, rfl]
variable (B : Apart.Cutter (heard G Q T L₀ n) T.suite (Forgery τ))
theorem whole_eq : timely ((EngineWire.Named.game T.wider (rules n) L₀ (after G Q Z C R) (lowered B)).via widen) = EngineWire.constants >>= fun s =>
    (Apart.simulator 2 B (input C)).serve (descend s) (begin G Q T L₀ n) >>= fun r => timely (inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.2.1.1.log)) := by
  rw [EngineWire.Named.game, timely]
  erw [via_bind, constants_via, LawfulMonad.bind_assoc]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  show Prog.via _ ((lowered B (((), fun i => if i ∈ C then some .init else none), s)).serve
    (EngineWire.Named.host T.wider (rules n) L₀ s (after G Q Z C R)) (begin G Q T L₀ n).2 >>=
    (fun r => (· = true) <$> ((decide ·) <$> MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret)) >>= _ = _
  erw [via_bind, via_serve, funext₂ (host_widen s)]
  have last (r : Forgery τ × Under Q T) : (((· = true) <$> ((decide ·) <$> MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret :
      Prog (Oracle ⊕ EngineWire.Apart.Cut (Z.setup C R) ⊕ Read (Z.setup C R)) _ Prop).via widen) = inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log) := by
    rw [via_map, widen_inl, inner_map, Functor.map_map]
    simp only [decide_eq_true_eq, id_map']
  erw [funext last]
  rw [lowered]
  erw [serve_map, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
  rfl
theorem onBoard (hN : NoName) (hS : Apart.SameCalls) : OnBoard := fun G Q Z C R T L n B E hB => by
  have none := (hS τ _ _ _ rounds (heard G Q T L n) T.suite B 2 0).1 _ false (fun _ => false) hB
  rw [whole_eq]
  show E.Pr ((board G Q T L n).game C (watched G Q T L n).onBoard _) ≤ _
  rw [game_board]
  exact (Prog.Below.right _ fun s => play s hN _ (none _) _ inv_begin).pr E
end MoulinUnaided.Active.Tries
