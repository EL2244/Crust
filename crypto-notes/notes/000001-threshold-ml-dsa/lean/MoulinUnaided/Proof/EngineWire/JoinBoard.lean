import MoulinUnaided.Proof.EngineWire.JoinLogs
import MoulinUnaided.Proof.EngineWire.JoinHost
import MoulinUnaided.Proof.EngineWire.JoinTop
import MoulinUnaided.Proof.Joined.Board
/-! # The protocol over the board, played on the real engine -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Desk)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants

set_option maxRecDepth 4000 in
theorem host_base {G : Engine.Setup} {F : Engine.Face G} {Γ : EngineWire.Suite G} {α : Type} (L : Limits) (ρ : Engine.Rules G) (s : Crs G)
    (K : Engine.After F α) {x : F.Q} (hx : F.outer x) (t) :
    host (Γ := Γ) L ρ s K (.base x) t = (fun r => (some r.1, t.1, r.2)) <$> K.answer x t.2 := by
  have e : network (Γ := Γ) L ρ s (.base x) t.1 = (fun r => (some r, t.1)) <$> call (Top.base x) := by
    rw [network, EngineWire.wire, serve_map]
    erw [serve_call]
    rw [beneath, EngineWire.parties, Engine.answer, if_pos hx]
    rfl
  rw [host, e, serve_map, serve_call, Functor.map_map]
  rfl
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
abbrev Under (Q : Caps) (Γ : EngineWire.Suite (Z.setup C R)) := (Desk (Z.setup C R) × Ground Γ) × (Cfg Q × Lives) × Tossed (Z.setup C R)
/-- The real game as a host. -/
def real (L₀ : Limits) (n : ℕ) (y : EngineWire.Move (rest Q Z C R).face Γ) (t : Under Q Γ) : Prog Oracle Oracle.Answer (y.Reply × Under Q Γ) :=
  host L₀ (rules n) s (after Q Z C R) y t
def lowered (x : Move (joined Q Γ L₀ n).onBoard) (u : Book Q Γ L₀ n × Under Q Γ) :
    Prog Oracle Oracle.Answer (x.Reply × Book Q Γ L₀ n × Under Q Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering Q Γ L₀ n s x u.1).serve (real s L₀ n) u.2
/-- The state of the game over the board. -/
def raised (u : Book Q Γ L₀ n × Under Q Γ) : Config (joined Q Γ L₀ n).onBoard := let g := u.2.2.1.1
  ⟨u.1.1, fun i => (g.state i, u.1.2 i), ((s, u.2.1), (g.prep, u.2.2.1.2), u.2.2.2), g.shared.2⟩
def Inv (u : Book Q Γ L₀ n × Under Q Γ) : Prop := Logs u.1 u.2.2.1.1.log ∧ u.2.2.1.1.key = 0
theorem below_real (x) (t : Under Q Γ) : (below Q Γ x).serve (real s L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call]
  refine (host_base L₀ (rules n) s (after Q Z C R) (x := Sum.inl x) rfl t).trans ?_
  show _ <$> (rest Q Z C R).functionality layout (.inl x) t.2 = _
  simp only [Engine.Rest.functionality, Functor.map_map]
  exact Functor.map_map ..
theorem engine_real {y : EngineWire.Move (rest Q Z C R).face Γ} (hy : ∀ x, y ≠ .base x) (w) (g : Cfg Q) (z : Store Z C R) :
    let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (real s L₀ n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$>
      (network L₀ (rules n) s y w).serve (around Q Z C R) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := around Q Z C R) (h' := (after Q Z C R).around) (mark := outside)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (calls_network (e := outside) L₀ (rules n) s (fun _ _ => rfl) (fun _ _ => rfl) hy w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
/-- An honest step, on either side. -/
theorem step_real (hN : NoName) (bad i k x) (m : Machine) (o : Crs (Z.setup C R) × Desk (Z.setup C R) × Ground Γ) (live coins) (z : Sh) (hz : z.1.2 = 0) :
    let χ (z : Sh) : (joined Q Γ L₀ n).onBoard.Shared := ((o, (z.1.1, live), coins), z.2)
    ((((m.step i k x).via (pass Q Γ)).via (joined Q Γ L₀ n).route).serve ((joined Q Γ L₀ n).onBoard.link bad i) (χ z)).Same
      ((fun r => (r.1, χ r.2)) <$> (m.step i k x).serve (link Q bad i) z) := by
  intro χ
  rw [serve_via, serve_via]
  refine serve_hosts (B := fun z : Sh => z.1.2 = 0) (mark := isName) (fun y z m h => (link_kept z y z m
    ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => hr.2.2.1.trans h) (fun y z m h => ?_) _ (hN i k x m).law z hz
  obtain ⟨⟨b, _⟩, o'⟩ := z
  cases h
  rcases y with (y | _ | _) | y
  · rfl
  · cases m
  · simp only [link, pass, Protocol.route, Prog.serve, Scheme.link]
    simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
  · rw [link_act]; simp only [pass, Protocol.route, Prog.serve, Scheme.link]; split_ifs <;> rfl
theorem move (hN : NoName) (x) {u : Book Q Γ L₀ n × Under Q Γ} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (lowered s x u).Same p ∧
    ((board Q Γ L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .base x
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q Γ y = true := by cases y <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_real (n := n) (L₀ := L₀) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), lowered, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (joined Q Γ L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering Q Γ L₀ n s x (L, run) = pure (r, L, run))
      (h2 : (board Q Γ L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (lowered s x ((L, run), w, (g, live), coins)) ∧ ((board Q Γ L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> lowered s x ((L, run), w, (g, live), coins)) := by
    rw [h2, lowered, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [lowered, lowering, serve_map, below_real]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q Γ L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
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
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    rw [if_neg h2, serve_map, below_real]
    have asks : ((joined Q Γ L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((joined Q Γ L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          (((g.state i).step i k x |>.via (pass Q Γ)).via (joined Q Γ L₀ n).route).serve
            ((joined Q Γ L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      simp only [if_neg h2, open_iff]
      cases asked x with
      | none => simp only [Option.elim_none, pure_bind, if_true, via_map, serve_map]; exact (if_pos trivial).symm
      | some y =>
        have e : ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) = live y.1 y.2 := propext ⟨And.right, fun h => ⟨⟨i, rfl, h1.1⟩, h⟩⟩
        show Prog.serve _ (Prog.via _ (@ite _ ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) (propDecidable _) _ _)) _ = _
        by_cases h : live y.1 y.2
        · rw [if_pos (e.mpr h), if_pos (by exact h), via_map, serve_map]
        · rw [if_neg (mt e.mp h), if_neg (by exact h)]; rfl
    by_cases h3 : Open Q live (.step i k x)
    swap
    · rw [show gate Q live (model Q).answer (.step i k x) g = pure (none, g) from if_neg h3]
      refine ⟨quiet fun t e => ?_, .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      · subst e; rcases t with _ | _ | r | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd trivial h3
      · erw [asks, if_neg h3]
        exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    have h4 : ¬ g.log.Corrupt i ∧ (model Q).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t) :=
      ⟨hb ▸ h1.1, le_trans (Set.encard_le_encard fun a ha => by
        obtain ⟨h, S, m, e⟩ := ha
        exact ⟨h, S, m, e.imp id fun ⟨j, k, e⟩ => ⟨j, k, hl.started_up e⟩⟩) h1.2.1,
        fun e t st => h1.2.2 e t (hl.started_up st)⟩
    rw [gate_open h3, step_eq, if_pos h4]
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
      ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => ⟨hl.step h1.2.2 h2, hr.2.2.1.trans hk⟩)))), Prog.Same.right _ fun _ => ?_⟩
    erw [asks, if_pos h3]
    rw [bind_map_left, hb]
    refine ((step_real hN g.log.Corrupt i k x (g.state i) (s, w) live coins g.shared hk).left _).trans (.of_eq ?_)
    show _ = _ <$> _ <$> _ <$> _ <$> _ <$> Prog.serve _ _ _
    simp only [Functor.map_map, bind_map_left, bind_pure_comp]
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
      exact congrArg (fun P => (pure (some P, raised s ((L, run), w, (g, live), coins)) : Prog Oracle Oracle.Answer _)) (eq_false fun h : (∃ i ∈ c, ¬ L.Corrupt i) ∧ live sid a => h.1.elim fun i hi => hi.2 (h1 i hi.1))
    · exact still (some s) (if_pos h1) (if_pos h1)
    obtain ⟨x, rfl⟩ : ∃ x, y = .base x := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [lowered, lowering, serve_map, below_real, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
    refine ⟨?_, .of_eq ?_⟩
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn g.log
      rw [hp g rfl]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      split_ifs with h
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
      · rfl
theorem play (hN : NoName) (p : Prog (Move (joined Q Γ L₀ n).onBoard) Move.Reply (Forgery τ)) (u) (hu : Inv u) :
    (p.serve (board Q Γ L₀ n).answer (raised s u) >>= fun r => (board Q Γ L₀ n).unanswered 4 r.1 r.2).Below
      (p.serve (lowered s) u >>= fun r => verdict r.1 r.2.2.2.1.1.log) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map ((protocol Q).verify () a.origin.key a.msg a.sig) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.wins a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q Γ L₀ n).unanswered 4 a (raised s u)).Below (verdict a u.2.2.1.1.log)
    simp only [← bind_pure_comp, Joined.verdict, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind] at this ⊢
    exact this
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨p, h1, h2, h3⟩ := move s hN x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 r.2 hr
def begin (Q : Caps) (Γ : EngineWire.Suite (Z.setup C R)) (L₀ : Limits) (n : ℕ) : Book Q Γ L₀ n × Under Q Γ :=
  ((⟨(), C.toList.map .corrupt⟩, fun _ => ∅), fresh Γ, (Cfg.start C Q 0, fun _ _ => False), [])
theorem inv_begin : Inv (begin Q Γ L₀ n) := ⟨⟨fun i => by simp [begin, Log.Corrupt, Cfg.start], fun i k x o l e => by simp [begin, Cfg.start] at e,
  fun i k x o l e => by simp [begin] at e, nofun, fun i k t t' ⟨o, l, e⟩ => by simp [begin] at e⟩, rfl⟩
variable (B : Adversary (joined Q Γ L₀ n).onBoard (Forgery τ))
omit s
theorem game_board : (board Q Γ L₀ n).game C ((board Q Γ L₀ n).unanswered 4) B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q Γ L₀ n).answer (raised s (begin Q Γ L₀ n)) >>= fun r => (board Q Γ L₀ n).unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q Γ L₀ n).unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
def whole : Prog Oracle Oracle.Answer Prop := EngineWire.constants >>= fun s =>
  (B (input C)).serve (lowered s) (begin Q Γ L₀ n) >>= fun r => verdict r.1 r.2.2.2.1.1.log
theorem real_whole : forgery L₀ n (lower B) = (Env.random Oracle.law).Pr (whole B) := by
  rw [forgery, chance_eq, whole]
  refine congrArg (Env.random Oracle.law).Pr (congrArg _ (funext fun s => ?_))
  show (lower B (((), fun i => if i ∈ C then some .init else none), s)).serve (real s L₀ n) (begin Q Γ L₀ n).2 >>=
    (fun r => (· = true) <$> (decide ·) <$> verdict r.1 r.2.2.1.1.log) = _
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_eq_true_eq, id_map']
  rfl
theorem board_whole (hN : NoName) : (Env.random Oracle.law).Pr ((board Q Γ L₀ n).game C ((board Q Γ L₀ n).unanswered 4) B) ≤ (Env.random Oracle.law).Pr (whole B) :=
  game_board B ▸ (Prog.Below.right _ fun s => play s hN _ _ inv_begin).pr _
theorem onBoard (hN : NoName) : OnBoard := fun _ _ _ _ _ _ _ B => (board_whole B hN).trans (real_whole B).ge
theorem acts_joined (i k x c m) : ((joined Q Γ L₀ n).step i k x c m).Calls Sum.isRight 2 := by
  have h : ((m.1.step i k x).via (pass Q Γ)).Calls Sum.isRight (1 * 2) :=
    Prog.Calls.via (o := Sum.isRight) (fun y => by rcases y with (_ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (acts_step x)
  refine .ite trivial ?_
  cases asked x with
  | none =>
    show Prog.Calls _ (@ite _ True (propDecidable _) _ _) _
    rw [if_pos trivial]; exact h.map
  | some y => exact ⟨Nat.zero_le _, fun _ => .ite h.map trivial⟩
variable {f : Functions} {A : Adversary (Real (joined Q Γ L₀ n) (suite f)) (Forgery τ)} {m q : ℕ}
theorem onWire (h : Forgeries) (hB : OnBoard) (hA : Bounded f A m q) :
    wireForgery f A ≤ forgery L₀ n (lower (simulator 2 A)) + wireCost f A := by
  have := ((h τ _ _ rounds (joined Q Γ L₀ n) (suite f) (board Q Γ L₀ n) (.random Oracle.law) C 4 (2 ^ 72) (2 ^ 180) 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)).1 A
    ⟨fun w => (hA.steps w).of_le fun x => by cases x <;> exact id,
      fun w => (hA.hashes w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, acts_joined⟩).2.1
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold wireForgery wireCost toHash
  unfold leftOpen at r ⊢
  unfold price at this
  exact this.trans (add_le_add (hB Q Z C R Γ L₀ n _) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem lowering_calls {c : EngineWire.Move (rest Q Z C R).face Γ → Bool} {d : Move (joined Q Γ L₀ n).onBoard → Bool}
    (h1 : ∀ z, c (.base (.inl (.oracle z))) = d (.oracle z)) (h2 : ∀ i k x, (c (.base (.inl (.step i k x)))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.base (.inl (.ideal e (.inr y))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q Γ y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) (s x w) :
    (lowering Q Γ L₀ n s x w).Calls c (1 * (d x).toNat) := by
  rw [one_mul]
  rcases x with z | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨(h1 z).symm ▸ le_rfl, fun _ => trivial⟩
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 .., fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h4 _ _ h, fun _ => trivial⟩]
    · trivial
  · exact ⟨h3 .., fun _ => trivial⟩
theorem lower_calls {c : EngineWire.Move (rest Q Z C R).face Γ → Bool} {d : Move (joined Q Γ L₀ n).onBoard → Bool}
    (h : ∀ s x w, (lowering Q Γ L₀ n s x w).Calls c (1 * (d x).toNat)) {B : Adversary (joined Q Γ L₀ n).onBoard (Forgery τ)} {k}
    (hB : ∀ i, (B i).Calls d k) (i) : (lower B i).Calls c k :=
  ((Prog.Calls.serve (h _) (hB _) _).mono (one_mul k).le).map
theorem bounded (hA : Bounded f A m q) : EngineWire.Bounded (lower (simulator 2 A)) m q := by
  have calls := sameCalls τ _ _ _ rounds (joined Q Γ L₀ n) (suite f) A 2
  exact ⟨lower_calls (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y _ => by cases y <;> exact le_rfl)
      ((calls m).1 _ _ _ hA.messages),
    lower_calls (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y _ => by cases y <;> exact le_rfl)
      ((calls q).1 _ _ _ hA.tosses), hA.cap⟩
theorem toSigner (h : Forgeries) (hB : OnBoard) (hS : ToScheme) (hO : Online) : ToSigner := fun Q Z C R Γ L n _ _ m q ok hQ hA =>
  (onWire h hB hA).trans (add_le_add_left ((hS Q Z C R Γ L n _ m q ok (bounded hA)).trans (total_mono (hO Q C _ hQ))) _)
theorem secure (h : Forgeries) (hB : OnBoard) (hS : ToScheme) (hC : MoulinUnaided.Secure) : Secure :=
    fun Q Z C R Γ L n f A m q α k M ok hQ hα hA hk hM le => by
  have calls := sameCalls τ _ _ _ rounds (joined Q Γ L n) (suite f) A 2
  have c := counted Q Z C R Γ L n (lower (simulator 2 A)) k (5 * M)
    (fun i => (lower_calls (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h => by
      cases y <;> first | exact absurd rfl h | exact le_rfl) ((calls k).1 _ _ _ hk) i).law)
    (fun i => (lower_calls (d := (!Move.isOracle ·)) (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h =>
      Bool.toNat_le _) ((calls M).2 hM) i).law)
  rw [show 2 * (5 * M) = 10 * M by omega] at c
  have s := hC Q C (reduce L n (lower (simulator 2 A))) α k (10 * M) ⟨hQ, hα, c.1, c.2, by omega⟩
  have w := (onWire h hB hA).trans (add_le_add_left (hS Q Z C R Γ L n _ m q ok (bounded hA)) _)
  exact ⟨w.trans (add_le_add_left (total_mono s.1) _), w.trans (add_le_add_left (total_mono s.2) _)⟩
end MoulinUnaided.JoinedReal
