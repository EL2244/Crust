import MoulinUnaided.Proof.Joined.Logs
import MoulinUnaided.Proof.Joined.Top
import MoulinUnaided.Proof.Joined.Counts
import MoulinUnaided.Proof.Wire
import Common.Hops.Proof.LawPlay
/-! # The protocol over the board, played in the game of `Joined` -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs

section
variable {O X σ σ' α : Type} {RO : O → Type} {RX : X → Type}
/-- Two hosts whose states are related by a map, on the calls that a program makes. -/
theorem serve_hosts {B : σ → Prop} {φ : σ → σ'} {h : (x : X) → σ → Prog O RO (RX x × σ)} {h' : (x : X) → σ' → Prog O RO (RX x × σ')}
    {mark : X → Bool} (hb : ∀ x z, mark x = false → B z → Leaves (fun r => B r.2) (h x z))
    (hc : ∀ x z, mark x = false → B z → h' x (φ z) = (fun r => (r.1, φ r.2)) <$> h x z) (p : Prog X RX α) (hp : Law.Calls mark p 0)
    (z : σ) (hz : B z) : (p.serve h' (φ z)).Same ((fun r => (r.1, φ r.2)) <$> p.serve h z) := by
  induction p generalizing z with
  | ret a => exact .refl _
  | draw d k ih => exact Prog.Same.sample_right d fun b hb => ih b (hp b hb) z hz
  | ask x k ih =>
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    have e : (Prog.ask x k).serve h' (φ z) = h x z >>= fun r => (k r.1).serve h' (φ r.2) := by
      show (h' x (φ z) >>= fun r => (k r.1).serve h' r.2) = _
      rw [hc x z m hz, bind_map_left]
    rw [e, show (Prog.ask x k).serve h z = h x z >>= fun r => (k r.1).serve h r.2 from rfl, _root_.map_bind]
    exact same_leaves (hb x z m hz) fun r hr => ih r.1 (by simpa [m] using hp.2 r.1) r.2 hr
theorem below_leaves {P : α → Prop} {p : Prog O RO α} (hp : Leaves P p) {f f' : α → Prog O RO Prop}
    (h : ∀ a, P a → (f a).Below (f' a)) : (p >>= f).Below (p >>= f') := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact Prog.Below.right (sample d) fun b => ih b (hp b)
  | ask x k ih => exact Prog.Below.right (call x) fun r => ih r (hp r)
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (s : Crs (Z.setup C R))
abbrev Under (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := World (Z.setup C R) × (Cfg Q × Lives) × Tossed (Z.setup C R)
/-- The real game of `Joined` as a host. -/
def real (n : ℕ) (y : Engine.Move (rest Q Z C R).face) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y t.1)).serve (after Q Z C R).around t.2
def lowered (x : Move (joined Q Z C R n).onBoard) (u : Book Q Z C R n × Under Q Z C R) :
    Prog Oracle Oracle.Answer (x.Reply × Book Q Z C R n × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering Q Z C R n s x u.1).serve (real s n) u.2
/-- The state of the game over the board. -/
def raised (u : Book Q Z C R n × Under Q Z C R) : Config (joined Q Z C R n).onBoard := let g := u.2.2.1.1
  ⟨u.1.1, fun i => (g.state i, u.1.2 i), ((s, u.2.1), (g.prep, u.2.2.1.2), u.2.2.2), g.shared.2⟩
def Inv (u : Book Q Z C R n × Under Q Z C R) : Prop := Logs u.1 u.2.2.1.1.log ∧ u.2.2.1.1.key = 0
theorem below_real (x) (t : Under Q Z C R) : (below Q Z C R x).serve (real s n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call, real, Engine.answer, if_pos (show (rest Q Z C R).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
def outside : Top (rest Q Z C R).face → Bool | .base (.inr (none, .toss ..)) => false | .base _ => true | _ => false
theorem engine_real {y : Engine.Move (rest Q Z C R).face} (hy : ∀ x, y ≠ .base x) (w) (g : Cfg Q) (z : Store Z C R) :
    let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (real s n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$>
      (ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y w)).serve (around Q Z C R) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := around Q Z C R) (h' := (after Q Z C R).around) (mark := outside)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (cnt_mode (e := outside) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules n) s (cnt_real (fun _ _ => rfl) (rules n) s) y
      (fun x e => absurd e (hy x)) w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem open_iff {live} (i k x) : Open Q live (.step i k x) ↔ (asked x).elim True fun y => live y.1 y.2 := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _ | _ | _⟩ | _ | _ | _) | _ <;> rfl
/-- An honest step, on either side. -/
theorem step_real (hN : NoName) (bad i k x) (m : Machine) (o : Crs (Z.setup C R) × World (Z.setup C R)) (live coins) (z : Sh) (hz : z.1.2 = 0) :
    let χ (z : Sh) : (joined Q Z C R n).onBoard.Shared := ((o, (z.1.1, live), coins), z.2)
    ((((m.step i k x).via (pass Q Z C R)).via (joined Q Z C R n).route).serve ((joined Q Z C R n).onBoard.link bad i) (χ z)).Same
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
theorem move (hN : NoName) (x) {u : Book Q Z C R n × Under Q Z C R} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (lowered s x u).Same p ∧
    ((board Q Z C R n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .base x
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q Z C R y = true := by cases y <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_real (n := n) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), lowered, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (joined Q Z C R n).onBoard} (r : x.Reply)
      (h1 : lowering Q Z C R n s x (L, run) = pure (r, L, run))
      (h2 : (board Q Z C R n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (lowered s x ((L, run), w, (g, live), coins)) ∧ ((board Q Z C R n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> lowered s x ((L, run), w, (g, live), coins)) := by
    rw [h2, lowered, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [lowered, lowering, serve_map, below_real]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q Z C R n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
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
    have asks : ((joined Q Z C R n).onBoard.step i k x () (g.state i, run i)).serve ((joined Q Z C R n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          (((g.state i).step i k x |>.via (pass Q Z C R)).via (joined Q Z C R n).route).serve
            ((joined Q Z C R n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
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
theorem play (hN : NoName) (p : Prog (Move (joined Q Z C R n).onBoard) Move.Reply (Forgery τ)) (u) (hu : Inv u) :
    (p.serve (board Q Z C R n).answer (raised s u) >>= fun r => (board Q Z C R n).unanswered 4 r.1 r.2).Below
      (p.serve (lowered s) u >>= fun r => verdict r.1 r.2.2.2.1.1.log) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map ((protocol Q).verify () a.origin.key a.msg a.sig) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.wins a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q Z C R n).unanswered 4 a (raised s u)).Below (verdict a u.2.2.1.1.log)
    simp only [← bind_pure_comp, verdict, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind] at this ⊢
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
def begin (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) : Book Q Z C R n × Under Q Z C R :=
  ((⟨(), C.toList.map .corrupt⟩, fun _ => ∅), ⟨[], [], [], []⟩, (Cfg.start C Q 0, fun _ _ => False), [])
def input (C : Finset ℕ) : Unit × (ℕ → Option (Machine × Set ℕ)) := ((), fun j => (if j ∈ C then some Machine.init else none).map (·, ∅))
theorem inv_begin : Inv (begin Q Z C R n) := ⟨⟨fun i => by simp [begin, Log.Corrupt, Cfg.start], fun i k x o l e => by simp [begin, Cfg.start] at e,
  fun i k x o l e => by simp [begin] at e, nofun, fun i k t t' ⟨o, l, e⟩ => by simp [begin] at e⟩, rfl⟩
variable (B : Adversary (joined Q Z C R n).onBoard (Forgery τ))
omit s
theorem game_board : (board Q Z C R n).game C ((board Q Z C R n).unanswered 4) B = Engine.draws Engine.crs >>= fun s =>
    (B (input C)).serve (board Q Z C R n).answer (raised s (begin Q Z C R n)) >>= fun r => (board Q Z C R n).unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q Z C R n).unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
def whole : Prog Oracle Oracle.Answer Prop := Engine.draws Engine.crs >>= fun s =>
  (B (input C)).serve (lowered s) (begin Q Z C R n) >>= fun r => verdict r.1 r.2.2.2.1.1.log
theorem game_real : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((after Q Z C R).real (rules n)).play (lower B)) ((decide ·) <$> whole B) := by
  unfold whole
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1]
  erw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : Under Q Z C R => ((s, Engine.real (rules n) s), t)) (h := real s n)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) t.1.1 t.1.2 x t.2.1)).serve (after Q Z C R).around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [real, Functor.map_map])
    (lower B (((), fun i => if i ∈ C then some .init else none), s)) (Prog.Calls.none _ 0).law
    (begin Q Z C R n).2 trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> verdict r.1 r.2.2.2.1.1.log
  refine .trans this (.of_eq ?_)
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_true, Bool.and_true]
  erw [_root_.map_bind]; rfl
theorem pr_decide {O : Type} {RO : O → Type} (ν : (x : O) → PMF (RO x)) (p : Prog O RO Prop) :
    (Env.random ν).Pr p = (lazy ν ((decide ·) <$> p) (fun _ => none) true).toReal := by
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp [Env.Pr]
theorem chance_real {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (ρ) (A) (p : Prog K.Z K.V Bool)
    (h : Prog.Same ((K.real ρ).play A) p) : (K.real ρ).chance A = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (K.real ρ) A (h.lazy_eq (K.real ρ).ν fun _ => none)
theorem real_whole (A : Attacker Q Z C R) (p : Prog Oracle Oracle.Answer Prop)
    (h : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((after Q Z C R).real (rules n)).play A) ((decide ·) <$> p)) :
    forgery Q n A = (Env.random Oracle.law).Pr p := (chance_real _ _ _ _ h).trans (pr_decide ..).symm
theorem board_whole (hN : NoName) : (Env.random Oracle.law).Pr ((board Q Z C R n).game C ((board Q Z C R n).unanswered 4) B) ≤ (Env.random Oracle.law).Pr (whole B) :=
  game_board B ▸ (Prog.Below.right _ fun s => play s hN _ _ inv_begin).pr _
theorem onBoard (hN : NoName) : OnBoard := fun _ _ _ _ _ B => (board_whole B hN).trans (real_whole _ _ (game_real B)).ge
theorem acts_joined (i k x c m) : ((joined Q Z C R n).step i k x c m).Calls Sum.isRight 2 := by
  have h : ((m.1.step i k x).via (pass Q Z C R)).Calls Sum.isRight (1 * 2) :=
    Prog.Calls.via (o := Sum.isRight) (fun y => by rcases y with (_ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (acts_step x)
  refine .ite trivial ?_
  cases asked x with
  | none =>
    show Prog.Calls _ (@ite _ True (propDecidable _) _ _) _
    rw [if_pos trivial]; exact h.map
  | some y => exact ⟨Nat.zero_le _, fun _ => .ite h.map trivial⟩
theorem onWire (h : Forgeries) (hB : OnBoard) : OnWire := fun Q Z C R n f A hA => by
  have := ((h τ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) (.random Oracle.law) C 4 (2 ^ 72) (2 ^ 180) 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)).1 A
    ⟨fun w => (hA.1 w).of_le fun x => by cases x <;> exact id,
      fun w => (hA.2 w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, acts_joined⟩).2.1
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold wireForgery wireCost toHash
  unfold leftOpen at r ⊢
  unfold price at this
  exact this.trans (add_le_add (hB Q Z C R n _) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem wireToSigner (h : OnWire) (s : ToSigner) : WireToSigner := fun Q Z C R n f A ok hQ hA =>
  (h Q Z C R n f A hA).trans (add_le_add_left (s Q Z C R n _ ok hQ) _)
theorem lower_calls {c : Engine.Move (rest Q Z C R).face → Bool} {d : Move (joined Q Z C R n).onBoard → Bool}
    (h1 : ∀ z, c (.base (.inl (.oracle z))) = d (.oracle z)) (h2 : ∀ y x, ¬ isOracle Q y → ¬ x.isOracle → (c y).toNat ≤ (d x).toNat)
    {B : Adversary (joined Q Z C R n).onBoard (Forgery τ)} {k} (hB : ∀ i, Law.Calls d (B i) k) (i) : Law.Calls c (lower B i) k := by
  refine Law.calls_map.2 (serve_calls (fun x w => ?_) (hB _) _)
  rcases x with z | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨(h1 z).symm ▸ le_rfl, fun _ => trivial⟩
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 _ _ nofun nofun, fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h2 _ _ (by cases y <;> first | exact absurd rfl h | exact nofun) nofun, fun _ => trivial⟩]
    · trivial
  · exact ⟨h2 _ _ nofun nofun, fun _ => trivial⟩
theorem wireSecure (h : OnWire) (s : Secure) : WireSecure := fun Q Z C R n f A α k M ok hQ hα hA hk hM le => by
  have calls := sameCalls τ _ _ _ rounds (joined Q Z C R n) (suite f) A 2
  have := s Q Z C R n (lower (simulator 2 A)) α k (5 * M) ok hQ hα
    (lower_calls (d := Move.isOracle) (fun _ => rfl) (fun y x h _ => by simp [h]) fun w => (((calls k).1 _ _ _ hk w).of_le fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law)
    (lower_calls (d := (!Move.isOracle ·)) (fun _ => rfl) (fun y x h h' => by simp [h, h']) fun w => ((calls M).2 hM w).law) (by omega)
  have w := h Q Z C R n f A hA
  exact ⟨w.trans (add_le_add_left this.1 _), w.trans (add_le_add_left this.2 _)⟩
end MoulinUnaided.Joined
