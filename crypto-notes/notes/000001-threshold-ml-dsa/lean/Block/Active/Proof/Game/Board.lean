import Block.Active.Proof.Game.Logs
import Block.Active.Proof.Engine
import Block.Refused.Joined.Proof
import MoulinUnaided.Proof.Joined.Board
import MoulinUnaided.Proof.WireKeys.Streams
import Block.Proof.Wire
/-! # The protocol over the board, played on the network whose streams name their reader -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
open MoulinUnaided.Joined (serve_hosts below_leaves serve_calls via_calls)
variable [p : Params]
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants

section
open MoulinBlock.EngineWire hiding Move Net Suite
open MoulinBlock.EngineWire.Join (mark weight)
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} {β γ : Type} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G)
theorem inner_map (f : β → γ) (p : Prog Oracle Oracle.Answer β) : inner (G := G) (f <$> p) = f <$> inner p := via_map ..
theorem lines_base {x : F.Q} (hx : F.outer x) (w) :
    Named.lines Φ ρ L s (.inl (.base x)) w = .ask (.inl (Top.base x)) fun r => .ret (some r, w) := by
  have g (h : EngineWire.Held Γ) : Named.ground ρ s (.inl (.inl (.base x))) h = .ask (.inl (Top.base x)) fun r => .ret (some r, h) := by
    rw [Named.ground, parties, Engine.answer, if_pos hx]; rfl
  show _ <$> ((_ <$> ((Named.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
  rw [g]; rfl
theorem calls_padding {o : EngineWire.Move F Γ ⊕ EngineWire.Small Γ → Bool}
    (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) (y b) :
    (Named.padding Φ y b).Calls (Sum.elim o fun _ => false) (o y).toNat := by
  have ps (x : EngineWire.Move F Γ) : (Named.pass x).Calls (Sum.elim o fun _ => false) (o (.inl x)).toNat := ⟨le_rfl, fun _ => trivial⟩
  rcases y with y | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  cases y with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    · refine .ite (Prog.Calls.bind_le (a := 0) ?_ (fun z => (ho c r held _ sum tags ▸ ps (.reply c r (cells z) sum tags)).map) (by simp)) (ps _).map
      refine Prog.Calls.map (Prog.Calls.mono (EngineWire.calls_mapM (a := 0) (fun j => Prog.Calls.map ?_) _) (by simp))
      split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact (ps _).map
  | _ => exact (ps _).map
theorem calls_lines {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) :
    Law.Calls (Sum.elim e fun _ => false) (Named.lines Φ ρ L s y w) 0 := by
  let o : EngineWire.Move F Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base _) => true | _ => false
  have := (calls_padding Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1).law
  rw [show (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  have none {Q γ : Type} {R : Q → Type} {g : (x : Q) → Named.Lines F Γ (R x)} (hg : ∀ x, Law.Calls (Sum.elim e fun _ => false) (g x) 0)
      (p : Prog Q R γ) : Law.Calls (Sum.elim e fun _ => false) (p.via g) 0 := via_calls (c := fun _ => false) hg (Prog.Calls.none _ 0).law
  refine Law.calls_map.2 (serve_calls (fun x z => ?_) this _)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (fun x h => ?_) ((EngineWire.Join.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1).mono ?_).law _)
  · rcases x with (x | x) | x
    · rw [Named.ground]
      exact Law.calls_map.2 (via_calls (c := e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (EngineWire.Join.cnt_parties ρ s hd he x h.1))
    · refine Law.calls_mono ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Law.calls_map.2 (serve_calls (c := fun _ => false) (fun _ _ => by exact fun _ _ => trivial) (Prog.Calls.none _ 0).law _)
      | _ => exact Law.calls_map.2 (none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
    · exact fun _ _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
end

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
def outside : Top (face Q Z C R) → Bool | .base (.inr (none, .toss ..)) => false | .base _ => true | _ => false
omit s in
theorem open_iff {live} (i k x) : Open Q live (.step i k x) ↔ (asked x).elim True fun y => live y.1 y.2 := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _ | _ | _ | _⟩ | _ | _ | _) | _ <;> rfl
def input (C : Finset ℕ) : Unit × (ℕ → Option (Block.Machine × Set ℕ)) := ((), fun j => (if j ∈ C then some Block.Machine.init else none).map (·, ∅))
abbrev verdict := @Block.Joined.verdictBorn
abbrev Under (Q : Caps) (T : Tools (Z.setup C R)) := EngineWire.Whole T.engine × (Cfg Q × Lives) × Tossed (Z.setup C R)
variable (Q) in
def top : (x : Top (face Q Z C R) ⊕ Read (Z.setup C R)) → (Cfg Q × Lives) × Tossed (Z.setup C R) → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × (Cfg Q × Lives) × Tossed (Z.setup C R))
  | .inl x, k => inner ((after Q Z C R).around x k)
  | .inr y, k => .ask (.inr (.inr y)) fun r => .ret (r, k)
/-- The real game as a host. -/
def real (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) :
    (y : (EngineWire.Move (face Q Z C R) T.engine ⊕ EngineWire.Small T.engine) ⊕ EngineWire.Apart.Cut (Z.setup C R)) → Under Q T →
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (Two (EngineWire.Asking _ T.engine) (fun _ => Unit) y × Under Q T)
  | .inl y, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y t.1).serve (top Q) t.2
  | .inr p, t => .ask (.inr (.inl (.inl p))) fun r => .ret (r, t)
def descend (x : Move (heard Q T L₀ n).onBoard) (u : Book Q T L₀ n × Under Q T) :
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Reply × Book Q T L₀ n × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering s x u.1).serve (real s T L₀ n) u.2
/-- The state of the game over the board. -/
def raised (u : Book Q T L₀ n × Under Q T) : Config (heard Q T L₀ n).onBoard := let g := u.2.2.1.1
  ⟨u.1.1, fun i => (g.state i, u.1.2 i), ((s, u.2.1), (g.prep, u.2.2.1.2), u.2.2.2), g.shared.2⟩
def Inv (u : Book Q T L₀ n × Under Q T) : Prop := Logs u.1 u.2.2.1.1.log ∧ u.2.2.1.1.key = 0
abbrev streams : Move (heard Q T L₀ n).onBoard → Bool := marks (τ := τ) (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false
theorem below_real (x) (t : Under Q T) : (below x : Lower Q T _).serve (real s T L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> inner (gate Q t.2.1.2 (model Q).answer x t.2.1.1) := by
  rw [below]
  refine (serve_call ..).trans ?_
  rw [real, lines_base (F := (face Q Z C R)) (x := Sum.inl x) _ _ _ _ rfl]
  show _ <$> (inner ((rest Q Z C R).functionality layout (.inl x) t.2) >>= _) = _
  simp only [Engine.Rest.functionality]
  erw [inner_map, inner_map]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_real {y : EngineWire.Move (face Q Z C R) T.engine ⊕ EngineWire.Small T.engine} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q)
    (z : Store Z C R) : let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (real s T L₀ n (.inl y) (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y w).serve (onStore Q) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := onStore Q) (h' := top Q) (mark := Sum.elim outside fun _ => false)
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
    show _ <$> ite (Taken z.1.1 v e.t) (ite (Takes Q false C z.1.1 (named v e.t).sid (taskOf (named v e.t).key (coinOf e.told) e.t)) _ _) _ =
      _ <$> ite (Taken z.1.1 v e.t) (ite (Takes Q false C z.1.1 (named v e.t).sid (taskOf (named v e.t).key (coinOf e.told) e.t)) _ _) _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
    · rfl
def raise : (y : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds Val F) → Prog ((Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds Val F)
    (Two (Two (Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans rounds)) (Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
theorem heard_step (i k x c m) : (heard Q T L₀ n).step i k x c m = (stepping Q T.engine i k x m).via raise :=
  congrArg (Prog.via · _) (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
/-- An honest step, on either side. -/
theorem step_real (hN : NoName) (bad i k x) (m : Block.Machine) (o : Crs (Z.setup C R) × EngineWire.Whole T.engine) (live coins) (z : Sh) (hz : z.1.2 = 0) :
    let χ (z : Sh) : (heard Q T L₀ n).onBoard.Shared := ((o, (z.1.1, live), coins), z.2)
    (((((m.step i k x).via (pass Q T.engine)).via raise).via (heard Q T L₀ n).route).serve ((heard Q T L₀ n).onBoard.link bad i) (χ z)).Same
      ((fun r => (r.1, χ r.2)) <$> inner ((m.step i k x).serve (link Q bad i) z)) := by
  intro χ
  rw [serve_via, serve_via, serve_via, inner, via_serve]
  refine serve_hosts (B := fun z : Sh => z.1.2 = 0) (mark := isName) (fun y z m h => MoulinUnaided.WireKeys.leaves_via ((link_kept z y z m
    ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => hr.2.2.1.trans h) _) (fun y z m h => ?_) _ (hN i k x m).law z hz
  obtain ⟨⟨b, _⟩, o'⟩ := z
  cases h
  rcases y with (y | _ | _ | sid | _) | y
  · rfl
  · cases m
  · simp only [link, pass, raise, Protocol.route, Prog.serve, Scheme.link, inner]
    simp only [← bind_pure_comp, ← Prog.bind_eq, via_bind, LawfulMonad.bind_assoc]; rfl
  · rw [link_join]; simp only [pass, raise, Protocol.route, Prog.serve, Scheme.link]; by_cases c : bad i <;> simp [c] <;> rfl
  · cases m
  · rw [link_act]; simp only [pass, raise, Protocol.route, Prog.serve, Scheme.link]; split_ifs <;> rfl
theorem move (hN : NoName) (x) (hx : streams x = false) {u : Book Q T L₀ n × Under Q T} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (descend s x u).Same p ∧
    ((board Q T L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .inl (.base x)
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q T.engine y = true := by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_real (n := n) (L₀ := L₀) (T := T) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), descend, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, show ∀ f : _ → _ × Book Q T L₀ n, (Prog.ask (.inl y) fun r => .ret (f r) : Lower Q T _) = f <$> call (R := Two (EngineWire.Asking _ T.engine) fun _ => Unit) (Sum.inl y) from fun _ => rfl,
      serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (heard Q T L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering s x (L, run) = pure (r, L, run))
      (h2 : (board Q T L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (descend s x ((L, run), w, (g, live), coins)) ∧ ((board Q T L₀ n).answer x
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
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q T L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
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
      simp only [raised, stepping]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    rw [if_neg h2, serve_map, below_real]
    have asks : ((heard Q T L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((heard Q T L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          ((((g.state i).step i k x |>.via (pass Q T.engine)).via raise).via (heard Q T L₀ n).route).serve
            ((heard Q T L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      show Prog.serve _ (Prog.via _ ((heard Q T L₀ n).step i k x () _)) _ = _
      rw [heard_step]
      simp only [stepping, if_neg h2, open_iff]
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
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (MoulinUnaided.WireKeys.leaves_via (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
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
    rcases y with ⟨sid, t, new⟩ | ⟨sid, a⟩ | _ | y | sid
    rotate_right
    · refine still (some ()) (if_pos h1) ((if_pos h1).trans ?_)
      have : ¬ ∃ i ∈ c, ¬ L.Corrupt i := fun ⟨i, a, b⟩ => b (h1 i a)
      simp only [raised]; erw [if_neg this]; rfl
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
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn id g.log
      rw [hp g rfl, inner_map]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      by_cases h : ∀ i ∈ c, g.log.Corrupt i
      swap; · erw [if_neg h, if_neg h]; rfl
      erw [if_pos h, if_pos h]
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
theorem timely_below {G : Engine.Setup} {p q : Prog (Ora G) (Ora.Ans G) Prop} {β : Type} {v : Prog (Ora G) (Ora.Ans G) β} {A B : β → Prop}
    (hp : p = A <$> v) (hq : q = B <$> v) (h : ∀ b, A b → B b) : (timely p).Below (timely q) := by
  rw [hp, hq, timely, timely, bind_map_left, bind_map_left]
  exact Prog.Below.right _ fun b => Prog.Below.map (call (R := Ora.Ans G) (.inr (.inl (.inr ())))) (A := fun l => A b ∧ ¬ l) (B := fun l => B b ∧ ¬ l)
    fun l c => ⟨h b c.1, c.2⟩
theorem play (hN : NoName) (p : Prog (Move (heard Q T L₀ n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0) (u) (hu : Inv u) :
    (p.serve (board Q T L₀ n).answer (raised s u) >>= fun r => timely ((board Q T L₀ n).bearing.unanswered 4 r.1 r.2)).Below
      (p.serve (descend s) u >>= fun r => timely (inner (verdict r.1 r.2.2.2.1.1.log))) := by
  induction p generalizing u with
  | ret a =>
    show (timely ((board Q T L₀ n).bearing.unanswered 4 a (raised s u))).Below (timely (inner (verdict a u.2.2.1.1.log)))
    refine timely_below (v := inner (G := Z.setup C R) ((protocol Q).verify () a.origin.key a.msg a.sig)) (A := fun v => (v ∧ _) ∧ _)
      (B := fun v => (v ∧ _) ∧ _) ?_ ?_ fun v h => let w := hu.1.wins a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    all_goals simp only [← bind_pure_comp, verdict, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind,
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
def begin (Q : Caps) (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) : Book Q T L₀ n × Under Q T :=
  ((⟨(), C.toList.map .corrupt⟩, fun _ => ∅), .init, (Cfg.start C Q 0, fun _ _ => False), [])
theorem inv_begin : Inv (begin Q T L₀ n) := ⟨⟨fun i => by simp [begin, Log.Corrupt, Cfg.start], fun i k x o l e => by simp [begin, Cfg.start] at e,
  fun i k x o l e => by simp [begin] at e, nofun, fun i k t t' ⟨o, l, e⟩ => by simp [begin] at e⟩, rfl⟩
omit s
theorem game_board (B : Adversary (heard Q T L₀ n).onBoard (Forgery τ)) :
    (board Q T L₀ n).game C (watched Q T L₀ n).onBoard B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q T L₀ n).answer (raised s (begin Q T L₀ n)) >>= fun r => timely ((board Q T L₀ n).bearing.unanswered 4 r.1 r.2) := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Block.Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  rw [show (watched Q T L₀ n).onBoard = fun a g => timely ((board Q T L₀ n).bearing.unanswered 4 a g) from rfl]
  generalize (board Q T L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
theorem constants_via {G : Engine.Setup} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) :
    (EngineWire.constants (G := G)).via h = EngineWire.constants := by
  unfold EngineWire.constants Engine.draws
  rw [via_bind, via_via]
  congr 2; funext x; cases x <;> rfl
theorem widen_inl {G : Engine.Setup} {β : Type} (p : Prog Oracle Oracle.Answer β) :
    (p.via fun y => .ask (.inl y) .ret).via (widen (G := G)) = inner p := by rw [via_via]; rfl
theorem host_widen (s : Crs (Z.setup C R)) (y) (t : Under Q T) :
    (EngineWire.Named.host (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) T.wider (rules n) L₀ s (after Q Z C R) y t).via widen =
      real s T L₀ n y t := by
  rcases y with y | y
  swap; · rfl
  show Prog.via _ (_ <$> _) = _ <$> _
  erw [via_map, via_serve]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x k => ?_)
  rcases x with x | x
  exacts [widen_inl _, rfl]
variable (B : Apart.Cutter (heard Q T L₀ n) T.suite (Forgery τ))
theorem whole_eq : timely ((EngineWire.Named.game T.wider (rules n) L₀ (after Q Z C R) (lowered B)).via widen) = EngineWire.constants >>= fun s =>
    (Apart.simulator 2 B (input C)).serve (descend s) (begin Q T L₀ n) >>= fun r => timely (inner (verdict r.1 r.2.2.2.1.1.log)) := by
  rw [EngineWire.Named.game, timely]
  erw [via_bind, constants_via, LawfulMonad.bind_assoc]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  show Prog.via _ ((lowered B (((), fun i => if i ∈ C then some .init else none), s)).serve
    (EngineWire.Named.host T.wider (rules n) L₀ s (after Q Z C R)) (begin Q T L₀ n).2 >>=
    (fun r => (· = true) <$> ((decide ·) <$> verdict r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret)) >>= _ = _
  erw [via_bind, via_serve, funext₂ (host_widen s)]
  have last (r : Forgery τ × Under Q T) : (((· = true) <$> ((decide ·) <$> verdict r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret :
      Prog (Oracle ⊕ EngineWire.Apart.Cut (Z.setup C R) ⊕ Read (Z.setup C R)) _ Prop).via widen) = inner (verdict r.1 r.2.2.1.1.log) := by
    rw [via_map, widen_inl, inner_map, Functor.map_map]
    simp only [decide_eq_true_eq, id_map']
  erw [funext last]
  rw [lowered]
  erw [serve_map, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
  rfl
theorem onBoard (hN : NoName) (hS : Apart.SameCalls) : OnBoard := fun Q Z C R T L n B E hB => by
  have none := (hS τ _ _ _ rounds (heard Q T L n) T.suite B 2 0).1 _ false (fun _ => false) hB
  rw [whole_eq]
  show E.Pr ((board Q T L n).game C (watched Q T L n).onBoard _) ≤ _
  rw [game_board]
  exact (Prog.Below.right _ fun s => play s hN _ (none _) _ inv_begin).pr E
end MoulinBlock.Active
