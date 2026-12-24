import MoulinUnaided.Proof.OneKey.Logs
import MoulinUnaided.Proof.OneKey.Plan
import MoulinUnaided.Proof.EngineWire.WholeBoard
import MoulinUnaided.Proof.WireKeys.Streams
/-! # The protocol over the board, played on the network with open streams -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider lines atop)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants

section
open EngineWire hiding Move Net Suite
open EngineWire.Join (mark weight)
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} {β γ : Type} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G)
theorem inner_map (f : β → γ) (p : Prog Oracle Oracle.Answer β) : inner (G := G) (f <$> p) = f <$> inner p := via_map ..
theorem lines_base {x : F.Q} (hx : F.outer x) (w) :
    lines Φ ρ L s (.inl (.base x)) w = .ask (.inl (Top.base x)) fun r => .ret (some r, w) := by
  have g (h : EngineWire.Held Γ) : ground ρ s (.inl (.inl (.base x))) h = .ask (.inl (Top.base x)) fun r => .ret (some r, h) := by
    rw [ground, parties, Engine.answer, if_pos hx]; rfl
  show _ <$> ((_ <$> ((ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
  rw [g]; rfl
theorem calls_lines {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) :
    Law.Calls (Sum.elim e fun _ => false) (lines Φ ρ L s y w) 0 := by
  let o : EngineWire.Move F Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base _) => true | _ => false
  have := (calls_paddingParts Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1).law
  rw [show 1 * (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  have none {Q γ : Type} {R : Q → Type} {g : (x : Q) → Prog _ (Two (Top.Reply F) fun _ : Handle G × (Input G Engine.Piece Engine.Piece ⊕ PadInput G) =>
      (Γ.Tag × Engine.Dealt) × Pad) (R x)} (hg : ∀ x, Law.Calls (Sum.elim e fun _ => false) (g x) 0) (p : Prog Q R γ) :
      Law.Calls (Sum.elim e fun _ => false) (p.via g) 0 := via_calls (c := fun _ => false) hg (Prog.Calls.none _ 0).law
  refine Law.calls_map.2 (serve_calls (fun x z => ?_) this _)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (fun x h => ?_) ((JoinedWhole.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1).mono ?_).law _)
  · rcases x with (x | x) | x
    · rw [ground]
      exact Law.calls_map.2 (via_calls (c := e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (JoinedWhole.cnt_parties ρ s hd he x h.1))
    · refine Law.calls_mono ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Law.calls_map.2 (serve_calls (c := fun _ => false) (fun _ _ => by exact fun _ _ => trivial) (Prog.Calls.none _ 0).law _)
      | _ => exact Law.calls_map.2 (none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
    · exact fun _ _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
end

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
abbrev Under (Q : Caps) (T : Tools (Z.setup C R)) := EngineWire.Whole T.engine × (Cfg Q × Lives) × Tossed (Z.setup C R)
/-- The real game as a host. -/
def real (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) (y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine)
    (t : Under Q T) : Prog (Ora (Z.setup C R)) (Ora.Ans _) (EngineWire.Asking _ T.engine y × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lines T.wider (rules n) L₀ s y t.1).serve (atop (Γ := T.engine) (after Q Z C R)) t.2
def lowered (x : Move (opened Q T L₀ n).onBoard) (u : Book Q T L₀ n × Under Q T) :
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Reply × Book Q T L₀ n × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering s x u.1).serve (real s T L₀ n) u.2
/-- The state of the game over the board. -/
def raised (u : Book Q T L₀ n × Under Q T) : Config (opened Q T L₀ n).onBoard := let g := u.2.2.1.1
  ⟨u.1.1, fun i => (g.state i, u.1.2 i), ((s, u.2.1), (g.prep, u.2.2.1.2), u.2.2.2), g.shared.2⟩
def Inv (u : Book Q T L₀ n × Under Q T) : Prop := Logs u.1 u.2.2.1.1.log ∧ u.2.2.1.1.key = 0
abbrev streams : Move (opened Q T L₀ n).onBoard → Bool := marks (τ := τ) Sum.isRight false fun _ => false
theorem below_real (x) (t : Under Q T) : (JoinedWhole.below Q T.engine x).serve (real s T L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> inner (gate Q t.2.1.2 (model Q).answer x t.2.1.1) := by
  rw [JoinedWhole.below, serve_call, real, lines_base (F := (rest Q Z C R).face) (x := Sum.inl x) _ _ _ _ rfl]
  show _ <$> (inner ((rest Q Z C R).functionality layout (.inl x) t.2) >>= _) = _
  simp only [Engine.Rest.functionality]
  erw [inner_map, inner_map]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_real {y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q)
    (z : Store Z C R) : let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (real s T L₀ n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$> (lines T.wider (rules n) L₀ s y w).serve (onStore Q) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := onStore Q) (h' := atop (Γ := T.engine) (after Q Z C R)) (mark := Sum.elim outside fun _ => false)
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
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
def raise : (y : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds Val F) → Prog ((Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds Val F)
    (Two (Two (Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans rounds)) (Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
theorem opened_step (i k x c m) : (opened Q T L₀ n).step i k x c m = ((closed Q T L₀ n).step i k x c m).via raise :=
  congrArg (Prog.via · _) (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
/-- An honest step, on either side. -/
theorem step_real (hN : NoName) (bad i k x) (m : Machine) (o : Crs (Z.setup C R) × EngineWire.Whole T.engine) (live coins) (z : Sh) (hz : z.1.2 = 0) :
    let χ (z : Sh) : (opened Q T L₀ n).onBoard.Shared := ((o, (z.1.1, live), coins), z.2)
    (((((m.step i k x).via (JoinedWhole.pass Q T.engine)).via raise).via (opened Q T L₀ n).route).serve ((opened Q T L₀ n).onBoard.link bad i) (χ z)).Same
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
theorem move (hN : NoName) (x) (hx : streams x = false) {u : Book Q T L₀ n × Under Q T} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (lowered s x u).Same p ∧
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
    rw [Model.answer, if_pos (by exact h1), lowered, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (opened Q T L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering s x (L, run) = pure (r, L, run))
      (h2 : (board Q T L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (lowered s x ((L, run), w, (g, live), coins)) ∧ ((board Q T L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> lowered s x ((L, run), w, (g, live), coins)) := by
    rw [h2, lowered, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with (z | z) | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [lowered, lowering, serve_map, below_real]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · cases hx
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q T L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), lowered, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    rw [if_neg h2, serve_map, below_real]
    have asks : ((opened Q T L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((opened Q T L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          ((((g.state i).step i k x |>.via (JoinedWhole.pass Q T.engine)).via raise).via (opened Q T L₀ n).route).serve
            ((opened Q T L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      show Prog.serve _ (Prog.via _ ((opened Q T L₀ n).step i k x () _)) _ = _
      rw [opened_step]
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
    rw [lowered, lowering, serve_map, below_real, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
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
theorem play (hN : NoName) (p : Prog (Move (opened Q T L₀ n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0) (u) (hu : Inv u) :
    (p.serve (board Q T L₀ n).answer (raised s u) >>= fun r => (board Q T L₀ n).unanswered 4 r.1 r.2).Below
      (p.serve (lowered s) u >>= fun r => inner (verdict r.1 r.2.2.2.1.1.log)) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map (inner (G := Z.setup C R) ((protocol Q).verify () a.origin.key a.msg a.sig)) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.wins a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q T L₀ n).unanswered 4 a (raised s u)).Below (inner (verdict a u.2.2.1.1.log))
    simp only [← bind_pure_comp, Joined.verdict, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, inner, via_bind,
      via_pure] at this ⊢
    exact this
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
theorem game_board (B : Adversary (opened Q T L₀ n).onBoard (Forgery τ)) :
    (board Q T L₀ n).game C ((board Q T L₀ n).unanswered 4) B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q T L₀ n).answer (raised s (begin Q T L₀ n)) >>= fun r => (board Q T L₀ n).unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q T L₀ n).unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
variable (A : Player Q T L₀ n (Forgery τ))
theorem whole_eq : EngineWire.wholeGame T.wider (rules n) L₀ (after Q Z C R) (lower A) = EngineWire.constants >>= fun s =>
    (simulator 2 (lifted A) (input C)).serve (lowered s) (begin Q T L₀ n) >>= fun r => inner (verdict r.1 r.2.2.2.1.1.log) := by
  rw [EngineWire.wholeGame]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  show (lower A (((), fun i => if i ∈ C then some .init else none), s)).serve (real s T L₀ n) (begin Q T L₀ n).2 >>=
    (fun r => (· = true) <$> inner ((decide ·) <$> verdict r.1 r.2.2.1.1.log)) = _
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_eq_true_eq, id_map', inner_map]
  rfl
/-- A mark that a move keeps when it is lifted. -/
theorem lifted_calls {α : Type} {A : Player Q T L₀ n α} {o o' m} (h : ∀ x, (up x).Calls o' (o x).toNat) (hA : ∀ w, (A w).Calls o m) (w) :
    (lifted A w).Calls o' m := (Prog.Calls.via (k := 1) (fun x => (h x).mono (one_mul _).ge) (hA w)).mono (one_mul m).le
theorem onBoard (hN : NoName) : OnBoard := fun Q Z C R T L n A E => by
  have none := (sameCalls τ _ _ _ rounds (opened Q T L n) T.suite (lifted A) 2 0).1 Sum.isRight false (fun _ => false)
    (lifted_calls (o := fun _ => false) (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) fun _ => .none _ 0)
  rw [whole_eq]
  show E.Pr ((board Q T L n).game C ((board Q T L n).unanswered 4) _) ≤ _
  rw [game_board]
  exact (Prog.Below.right _ fun s => play s hN _ (none _) _ inv_begin).pr E
end MoulinUnaided.OneKey
