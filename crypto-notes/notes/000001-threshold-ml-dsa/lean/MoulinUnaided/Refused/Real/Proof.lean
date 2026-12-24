import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Refused.Real.Statement
import MoulinUnaided.Proof.EngineWire.JoinLogs
import MoulinUnaided.Proof.EngineWire.JoinTop
import MoulinUnaided.Proof.EngineWire.JoinBoard
import MoulinUnaided.Proof.EngineWire.JoinParts
import MoulinUnaided.Proof.EngineWire.WholeLogs
import MoulinUnaided.Proof.EngineWire.WholeHost
import MoulinUnaided.Proof.EngineWire.WholeBoard
import MoulinUnaided.JoinedReal.Main
import MoulinUnaided.Refused.Joined.Proof
import MoulinUnaided.Refused.Engine.TransferWire
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function
open MoulinUnaided.Joined
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L : EngineWire.Limits}
variable {b : Book Q Γ L n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.winsBorn (f : Forgery τ) (p : (board Q Γ L n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q Γ L n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using p.1.1, fun _ _ => trivial⟩,
    new_bearing.2 fun x l t => new_bearing.1 p.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Rules Crs Face Mid Top Mode World inTop family below crs)
open EngineWire (Limits naming compile)
open EngineWire.Join (netMark)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L : Limits} {n : ℕ}
theorem total_monoBorn {A : Attacker Q Γ} {m q} {x y : ℝ} (h : x ≤ y) : Refused.total L n A m q x ≤ Refused.total L n A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs compile in
theorem toSchemeBorn (hC : EngineWire.Compiles) (hG : Gives) (hT : Refused.Translates) : Refused.ToScheme := fun Q Z C R Γ L n A m q ok hA => by
  have e := drawn_sameBorn (Q := Q) (R := R) hG ok
  have := EngineWire.sharedDrawnWith _ (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) (naming L _) (compile L A) (setup_ok ok) (EngineWire.names _ L (setup_ok ok)) (rules_ok n)
    (draw_right hG ok)
  refine (hC.ending (rest Q Z C R) (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) Γ L A m q (setup_ok ok) (rules_ok n) blind hA).trans (le_trans (add_le_add_left
    ((shared_eq (Refused.after Q Z C R) _ e ..).symm.trans_le this) _) ?_)
  exact total_monoBorn ((ideal_eq (Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok))
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Desk)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
def realBorn (L₀ : Limits) (n : ℕ) (y : EngineWire.Move (rest Q Z C R).face Γ) (t : Under Q Γ) : Prog Oracle Oracle.Answer (y.Reply × Under Q Γ) :=
  host L₀ (rules n) s (Refused.after Q Z C R) y t
def loweredBorn (x : Move (joined Q Γ L₀ n).onBoard) (u : Book Q Γ L₀ n × Under Q Γ) :
    Prog Oracle Oracle.Answer (x.Reply × Book Q Γ L₀ n × Under Q Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering Q Γ L₀ n s x u.1).serve (realBorn s L₀ n) u.2
theorem below_realBorn (x) (t : Under Q Γ) : (below Q Γ x).serve (realBorn s L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call]
  refine (host_base L₀ (rules n) s (Refused.after Q Z C R) (x := Sum.inl x) rfl t).trans ?_
  show _ <$> (rest Q Z C R).functionality layout (.inl x) t.2 = _
  simp only [Engine.Rest.functionality, Functor.map_map]
  exact Functor.map_map ..
theorem engine_realBorn {y : EngineWire.Move (rest Q Z C R).face Γ} (hy : ∀ x, y ≠ .base x) (w) (g : Cfg Q) (z : Store Z C R) :
    let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (realBorn s L₀ n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$>
      (network L₀ (rules n) s y w).serve (around Q Z C R) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := around Q Z C R) (h' := (Refused.after Q Z C R).around) (mark := outside)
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
theorem moveBorn (hN : NoName) (x) {u : Book Q Γ L₀ n × Under Q Γ} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (loweredBorn s x u).Same p ∧
    ((board Q Γ L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .base x
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q Γ y = true := by cases y <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_realBorn (n := n) (L₀ := L₀) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (joined Q Γ L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering Q Γ L₀ n s x (L, run) = pure (r, L, run))
      (h2 : (board Q Γ L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (loweredBorn s x ((L, run), w, (g, live), coins)) ∧ ((board Q Γ L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> loweredBorn s x ((L, run), w, (g, live), coins)) := by
    rw [h2, loweredBorn, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [loweredBorn, lowering, serve_map, below_realBorn]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q Γ L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    rw [if_neg h2, serve_map, below_realBorn]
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
    rw [loweredBorn, lowering, serve_map, below_realBorn, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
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
theorem playBorn (hN : NoName) (p : Prog (Move (joined Q Γ L₀ n).onBoard) Move.Reply (Forgery τ)) (u) (hu : Inv u) :
    (p.serve (board Q Γ L₀ n).answer (raised s u) >>= fun r => (board Q Γ L₀ n).bearing.unanswered 4 r.1 r.2).Below
      (p.serve (loweredBorn s) u >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map ((protocol Q).verify () a.origin.key a.msg a.sig) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.winsBorn a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q Γ L₀ n).bearing.unanswered 4 a (raised s u)).Below (verdictBorn a u.2.2.1.1.log)
    simp only [← bind_pure_comp, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind] at this ⊢
    exact this
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨p, h1, h2, h3⟩ := moveBorn s hN x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 r.2 hr
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Desk)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Γ L₀ n).onBoard (Forgery τ))
omit s
theorem game_boardBorn : (board Q Γ L₀ n).game C ((board Q Γ L₀ n).bearing.unanswered 4) B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q Γ L₀ n).answer (raised s (begin Q Γ L₀ n)) >>= fun r => (board Q Γ L₀ n).bearing.unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q Γ L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
def wholeBorn : Prog Oracle Oracle.Answer Prop := EngineWire.constants >>= fun s =>
  (B (input C)).serve (loweredBorn s) (begin Q Γ L₀ n) >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log
theorem real_wholeBorn : Refused.forgery L₀ n (lower B) = (Env.random Oracle.law).Pr (wholeBorn B) := by
  rw [Refused.forgery, chance_eq, wholeBorn]
  refine congrArg (Env.random Oracle.law).Pr (congrArg _ (funext fun s => ?_))
  show (lower B (((), fun i => if i ∈ C then some .init else none), s)).serve (realBorn s L₀ n) (begin Q Γ L₀ n).2 >>=
    (fun r => (· = true) <$> (decide ·) <$> verdictBorn r.1 r.2.2.1.1.log) = _
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_eq_true_eq, id_map']
  rfl
theorem board_wholeBorn (hN : NoName) : (Env.random Oracle.law).Pr ((board Q Γ L₀ n).game C ((board Q Γ L₀ n).bearing.unanswered 4) B) ≤ (Env.random Oracle.law).Pr (wholeBorn B) :=
  game_boardBorn B ▸ (Prog.Below.right _ fun s => playBorn s hN _ _ inv_begin).pr _
theorem onBoardBorn (hN : NoName) : Refused.OnBoard := fun _ _ _ _ _ _ _ B => (board_wholeBorn B hN).trans (real_wholeBorn B).ge
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Desk)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Γ L₀ n).onBoard (Forgery τ))
omit s
variable {f : Functions} {A : Adversary (Real (joined Q Γ L₀ n) (suite f)) (Forgery τ)} {m q : ℕ}
theorem onWireBorn (h : ForgeriesBorn) (hB : Refused.OnBoard) (hA : Bounded f A m q) :
    Refused.wireForgery f A ≤ Refused.forgery L₀ n (lower (simulator 2 A)) + Refused.wireCost f A := by
  have := ((h τ _ _ rounds (joined Q Γ L₀ n) (suite f) (board Q Γ L₀ n) (.random Oracle.law) C 4 (2 ^ 72) (2 ^ 180) 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)).1 A
    ⟨fun w => (hA.steps w).of_le fun x => by cases x <;> exact id,
      fun w => (hA.hashes w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, acts_joined⟩).2.1
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.wireCost Refused.toHash
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  exact this.trans (add_le_add (hB Q Z C R Γ L₀ n _) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem secureBorn (h : ForgeriesBorn) (hB : Refused.OnBoard) (hS : Refused.ToScheme) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure :=
    fun Q Z C R Γ L n f A m q α k M ok hQ hα hA hk hM le => by
  have calls := sameCalls τ _ _ _ rounds (joined Q Γ L n) (suite f) A 2
  have c := counted Q Z C R Γ L n (lower (simulator 2 A)) k (5 * M)
    (fun i => (lower_calls (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h => by
      cases y <;> first | exact absurd rfl h | exact le_rfl) ((calls k).1 _ _ _ hk) i).law)
    (fun i => (lower_calls (d := (!Move.isOracle ·)) (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h =>
      Bool.toNat_le _) ((calls M).2 hM) i).law)
  rw [show 2 * (5 * M) = 10 * M by omega] at c
  have s := hC Q C (reduce L n (lower (simulator 2 A))) α k (10 * M) ⟨hQ, hα, c.1, c.2, by omega⟩
  have w := (onWireBorn h hB hA).trans (add_le_add_left (hS Q Z C R Γ L n _ m q ok (bounded hA)) _)
  exact ⟨w.trans (add_le_add_left (total_monoBorn s.1) _), w.trans (add_le_add_left (total_monoBorn s.2) _)⟩
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin MoulinUnaided.Joined EngineWire
theorem toSchemeByPartsBorn (h : Refused.ToScheme) : Refused.ToSchemeByParts := fun Q Z C R Γ L n A m q ok hA => by
  have h2 : ∀ x, Prog.Same _ _ := (actAlike _ _ _ (Refused.after Q Z C R) (rules n) Γ L A).2
  have e : MoulinUnaided.Refused.forgery Q C (reduceParts L n A) = MoulinUnaided.Refused.forgery Q C (reduce L n (unparted A)) :=
    ((Prog.Same.right _ fun y => (((run_same _ h2 _).serve _ _).map _).serve _ _).left _).pr _
  have := h Q Z C R Γ L n (unparted A) m q ok hA.bounded
  unfold Refused.totalParts
  dsimp only
  rw [chance_parts, cost_parts, (terms_same _ _ _ h2).1, (terms_same _ _ _ h2).2, e]
  exact this
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function
open MoulinUnaided.Joined
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : EngineWire.Wider Γ} {L : EngineWire.Limits}
variable {b : Book Q Φ L n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.winsBorn (f : Forgery τ) (p : (board Q Φ L n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q Φ L n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using p.1.1, fun _ _ => trivial⟩,
    new_bearing.2 fun x l t => new_bearing.1 p.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
end MoulinUnaided.JoinedWhole
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules After Mid crs)
open EngineWire hiding Move Net Suite
open EngineWire.Join (netMark mark weight serve_weight)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L : Limits} {n : ℕ}
theorem total_monoBorn {A : Attacker Q Γ} {m q} {x y : ℝ} (h : x ≤ y) : Refused.total Φ L n A m q x ≤ Refused.total Φ L n A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
theorem toSchemeBorn (h : JoinedReal.Refused.ToSchemeByParts) : Refused.ToScheme := fun Q Z C R Γ Φ L n A m q ok hA => by
  have a := whole_pads Φ (rules n) L (Refused.after Q Z C R) A
  have b := h Q Z C R Γ L n _ m q ok (hA.drawing Φ)
  simp only [JoinedReal.Refused.totalParts, costParts, Refused.total, wholeCost, Refused.forgery, reduce] at b ⊢
  linarith
end MoulinUnaided.JoinedWhole
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Wider Asking)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L₀ : Limits} (s : Crs (Z.setup C R))
def realBorn (Φ : Wider Γ) (L₀ : Limits) (n : ℕ) (y : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ) (t : Under Q Γ) :
    Prog Oracle Oracle.Answer (Asking _ Γ y × Under Q Γ) :=
  host Φ L₀ (rules n) s (Refused.after Q Z C R) y t
def loweredBorn (x : Move (joined Q Φ L₀ n).onBoard) (u : Book Q Φ L₀ n × Under Q Γ) :
    Prog Oracle Oracle.Answer (x.Reply × Book Q Φ L₀ n × Under Q Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering Q Φ L₀ n s x u.1).serve (realBorn s Φ L₀ n) u.2
theorem below_realBorn (x) (t : Under Q Γ) : (below Q Γ x).serve (realBorn s Φ L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call]
  refine (host_base Φ L₀ (rules n) s (Refused.after Q Z C R) (x := Sum.inl x) rfl t).trans ?_
  show _ <$> (rest Q Z C R).functionality layout (.inl x) t.2 = _
  simp only [Engine.Rest.functionality, Functor.map_map]
  exact Functor.map_map ..
theorem engine_realBorn {y : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q) (z : Store Z C R) :
    let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (realBorn s Φ L₀ n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$>
      (network Φ L₀ (rules n) s y w).serve (around Q Z C R) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := around Q Z C R) (h' := (Refused.after Q Z C R).around) (mark := outside)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (calls_network (e := outside) Φ L₀ (rules n) s (fun _ _ => rfl) (fun _ _ => rfl) hy w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem moveBorn (hN : NoName) (x) {u : Book Q Φ L₀ n × Under Q Γ} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (loweredBorn s x u).Same p ∧
    ((board Q Φ L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .inl (.base x)
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q Γ y = true := by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_realBorn (n := n) (L₀ := L₀) (Φ := Φ) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (joined Q Φ L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering Q Φ L₀ n s x (L, run) = pure (r, L, run))
      (h2 : (board Q Φ L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (loweredBorn s x ((L, run), w, (g, live), coins)) ∧ ((board Q Φ L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> loweredBorn s x ((L, run), w, (g, live), coins)) := by
    rw [h2, loweredBorn, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [loweredBorn, lowering, serve_map, below_realBorn]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q Φ L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog Oracle Oracle.Answer _)) same
    rw [if_neg h2, serve_map, below_realBorn]
    have asks : ((joined Q Φ L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((joined Q Φ L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          (((g.state i).step i k x |>.via (pass Q Γ)).via (joined Q Φ L₀ n).route).serve
            ((joined Q Φ L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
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
    obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [loweredBorn, lowering, serve_map, below_realBorn, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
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
theorem playBorn (hN : NoName) (p : Prog (Move (joined Q Φ L₀ n).onBoard) Move.Reply (Forgery τ)) (u) (hu : Inv u) :
    (p.serve (board Q Φ L₀ n).answer (raised s u) >>= fun r => (board Q Φ L₀ n).bearing.unanswered 4 r.1 r.2).Below
      (p.serve (loweredBorn s) u >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map ((protocol Q).verify () a.origin.key a.msg a.sig) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.winsBorn a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q Φ L₀ n).bearing.unanswered 4 a (raised s u)).Below (verdictBorn a u.2.2.1.1.log)
    simp only [← bind_pure_comp, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind] at this ⊢
    exact this
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨p, h1, h2, h3⟩ := moveBorn s hN x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 r.2 hr
end MoulinUnaided.JoinedWhole
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Wider Asking)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Φ L₀ n).onBoard (Forgery τ))
omit s
theorem game_boardBorn : (board Q Φ L₀ n).game C ((board Q Φ L₀ n).bearing.unanswered 4) B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q Φ L₀ n).answer (raised s (begin Q Φ L₀ n)) >>= fun r => (board Q Φ L₀ n).bearing.unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q Φ L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
def wholeBorn : Prog Oracle Oracle.Answer Prop := EngineWire.constants >>= fun s =>
  (B (input C)).serve (loweredBorn s) (begin Q Φ L₀ n) >>= fun r => verdictBorn r.1 r.2.2.2.1.1.log
theorem real_wholeBorn : Refused.forgery Φ L₀ n (lower B) = (Env.random Oracle.law).Pr (wholeBorn B) := by
  rw [Refused.forgery, chance_eq, wholeBorn]
  refine congrArg (Env.random Oracle.law).Pr (congrArg _ (funext fun s => ?_))
  show (lower B (((), fun i => if i ∈ C then some .init else none), s)).serve (realBorn s Φ L₀ n) (begin Q Φ L₀ n).2 >>=
    (fun r => (· = true) <$> (decide ·) <$> verdictBorn r.1 r.2.2.1.1.log) = _
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_eq_true_eq, id_map']
  rfl
theorem board_wholeBorn (hN : NoName) : (Env.random Oracle.law).Pr ((board Q Φ L₀ n).game C ((board Q Φ L₀ n).bearing.unanswered 4) B) ≤ (Env.random Oracle.law).Pr (wholeBorn B) :=
  game_boardBorn B ▸ (Prog.Below.right _ fun s => playBorn s hN _ _ inv_begin).pr _
theorem onBoardBorn (hN : NoName) : Refused.OnBoard := fun _ _ _ _ _ _ _ _ B => (board_wholeBorn B hN).trans (real_wholeBorn B).ge
end MoulinUnaided.JoinedWhole
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Wider Asking)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (B : Adversary (joined Q Φ L₀ n).onBoard (Forgery τ))
omit s
variable {f : Functions} {A : Adversary (Real (joined Q Φ L₀ n) (suite f)) (Forgery τ)} {m q : ℕ}
theorem onWireBorn (h : ForgeriesBorn) (hB : Refused.OnBoard) (hA : Bounded f A m q) :
    Refused.wireForgery f A ≤ Refused.forgery Φ L₀ n (lower (simulator 2 A)) + Refused.wireCost f A := by
  have := ((h τ _ _ rounds (joined Q Φ L₀ n) (suite f) (board Q Φ L₀ n) (.random Oracle.law) C 4 (2 ^ 72) (2 ^ 180) 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)).1 A
    ⟨fun w => (hA.steps w).of_le fun x => by cases x <;> exact id,
      fun w => (hA.hashes w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, acts_joined⟩).2.1
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.wireCost Refused.toHash
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  exact this.trans (add_le_add (hB Q Z C R Γ Φ L₀ n _) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem secureBorn (h : ForgeriesBorn) (hB : Refused.OnBoard) (hS : Refused.ToScheme) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure :=
    fun Q Z C R Γ Φ L n f A m q α k M ok hQ hα hA hk hM le => by
  have calls := sameCalls τ _ _ _ rounds (joined Q Φ L n) (suite f) A 2
  have c := counted Q Z C R Γ Φ L n (lower (simulator 2 A)) k (5 * M)
    (fun i => (lower_calls (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h => by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl) ((calls k).1 _ _ _ hk) i))
    (fun i => (lower_calls (d := (!Move.isOracle ·)) (lowering_calls (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ y h =>
      Bool.toNat_le _) ((calls M).2 hM) i))
  rw [show 2 * (5 * M) = 10 * M by omega] at c
  have s := hC Q C (reduce Φ L n (lower (simulator 2 A))) α k (10 * M) ⟨hQ, hα, c.1, c.2, by omega⟩
  have w := (onWireBorn h hB hA).trans (add_le_add_left (hS Q Z C R Γ Φ L n _ m q ok (bounded hA)) _)
  exact ⟨w.trans (add_le_add_left (total_monoBorn s.1) _), w.trans (add_le_add_left (total_monoBorn s.2) _)⟩
end MoulinUnaided.JoinedWhole
end

section
namespace MoulinUnaided
theorem real_to_schemeBorn : JoinedReal.Refused.ToScheme := JoinedReal.toSchemeBorn engine_wire_compiles engine_gives joined_translatesBorn
theorem real_to_scheme_by_partsBorn : JoinedReal.Refused.ToSchemeByParts := JoinedReal.toSchemeByPartsBorn real_to_schemeBorn
theorem real_on_boardBorn : JoinedReal.Refused.OnBoard := JoinedReal.onBoardBorn Joined.noName
theorem real_secureBorn : JoinedReal.Refused.Secure :=
  JoinedReal.secureBorn Common.Channels.forgeriesBorn real_on_boardBorn real_to_schemeBorn (composesBorn Moulin.IdealSigner.secure_classical)
theorem whole_to_schemeBorn : JoinedWhole.Refused.ToScheme := JoinedWhole.toSchemeBorn real_to_scheme_by_partsBorn
theorem whole_on_boardBorn : JoinedWhole.Refused.OnBoard := JoinedWhole.onBoardBorn Joined.noName
theorem whole_secureBorn : JoinedWhole.Refused.Secure :=
  JoinedWhole.secureBorn Common.Channels.forgeriesBorn whole_on_boardBorn whole_to_schemeBorn (composesBorn Moulin.IdealSigner.secure_classical)
end MoulinUnaided
end

noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem realLarger : Refused.RealLarger := ⟨(by
    intro Q Z C R Γ L n f A; unfold JoinedReal.wireForgery JoinedReal.Refused.wireForgery
    exact (game_paired _ _ (unanswered_paired _ _) _).pr _),
  (by
    intro Q Z C R Γ Φ L n f A; unfold JoinedWhole.wireForgery JoinedWhole.Refused.wireForgery
    exact (game_paired _ _ (unanswered_paired _ _) _).pr _)⟩
end MoulinUnaided
end
