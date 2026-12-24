import Graupel.Moves.Proof.MirrorRoundsTurn
import Graupel.Moves.Proof.MirrorVaultWalk
/-! # Across resharing: steps in which front runs the party's own code -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
variable {E : Evaluator} {L : Line} {kem : Kem}
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x : Input' L kem} {z : Seed}
variable (s t i run x) in
/-- The results of both sides after a turn that is not round 5. -/
def Alongside (y y' : (Output ⊕ Reply kem.CT) × Core E L) : Prop := y'.1 = y.1 ∧ ∃ h h' X X',
  y.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X } ∧
  y'.2 = { coreR s t i x with held := h', runs := update (t.h.core i).runs run X' } ∧
  Turn s.g.marks i x.isLeft ((s.g.core i).runs run) ((t.h.core i).runs run) y.1 X X' ∧
  ((h = (s.g.core i).held ∧ h' = (t.h.core i).held) ∨ ¬ s.g.marks.holds i ∧ h = h') ∧
  ∀ o d view p v, X = .weighed o d view p v → (s.g.core i).runs run = X ∨ ∃ o d p b, (s.g.core i).runs run = .added o d p b
theorem alongside_put {y X X'} (turn : Turn s.g.marks i x.isLeft ((s.g.core i).runs run) ((t.h.core i).runs run) y X X')
    (n : ∀ o d view p v, X = .weighed o d view p v → ∃ o d p b, (s.g.core i).runs run = .added o d p b := by nofun) :
    Alongside s t i run x (y, (coreL s i x).put run X) (y, (coreR s t i x).put run X') :=
  ⟨rfl, _, _, X, X', rfl, rfl, turn, .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ e => .inr (n _ _ _ _ _ e)⟩
theorem alongside_same {y} (flat : Flat y) : Alongside s t i run x (y, coreL s i x) (y, coreR s t i x) :=
  ⟨rfl, _, _, _, _, by rw [update_eq_self]; rfl, by rw [update_eq_self]; rfl, .same flat, .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => .inl rfl⟩
variable (S : G.Starts Γ s t i run x z)
include S
theorem Starts.paired {p'} (right : G.work s t i run x z =
      let a := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (own p') (t.h.vault, t.m, t.b)
      ((a.1.1, a.1.2, t.h.notes), a.2))
    (pair : Pair (fun y => ∀ k, y = .key k → (G.scene s i run x z).Mild s.v k) (Alongside s t i run x) (fed z ((coreL s i x).step run x)) p')
    (weighed : ∀ o d p b, (s.g.core i).runs run = .added o d p b → ∀ o d view p v, (G.walk s i run x z).1.2.runs run = .weighed o d view p v →
      ∃ c, .inr (.view d c) ∈ (G.walk s i run x z).2.1.hashed ∧ view = G.F.hash (.inr (.view d c)) ∧ v = G.D.weights d c) :
    G.Ends Γ s t i run x z := by
  obtain ⟨a, w, γ, a1, ⟨e, h, h', X, X', c1, c2, turn, held, wg⟩, a3⟩ :=
    Scene.Lock.pair (S.set _) pair S.lock ⟨rfl, fun _ => .inl rfl⟩ (S.top _)
  refine S.turn (right.trans ?_) a3 c1 c2 turn held ((G.scene s i run x z).go_held (Scene.Soft.keepless pair.every.1) (lane s x))
    fun o d view p v q => (wg o d view p v q).imp_right fun ⟨_, _, _, _, u⟩ => weighed _ _ _ _ u o d view p v ?_
  · exact (congrArg (fun a : _ × _ => ((a.1.1, a.1.2, t.h.notes), a.2)) a1).trans (by rw [e])
  · rw [show (G.walk s i run x z).1.2 = _ from c1, ← q]; exact update_self ..
/-- A machine that keeps a share reads its coins under a key of a committee of the key, or of another sharing. -/
theorem Starts.home (h : (s.g.core i).held.isSome) : (¬ s.g.marks.holds i ∧ s.v.Outer (org s.v i)) ∨
    s.g.marks.holds i ∧ Covered (G.after s i run x z).2.g.log i.1 := by
  have := S.sane.holds i h
  split_ifs at this with c
  exacts [.inr ⟨c, covered_after (S.sane.holder i c).2⟩, .inl ⟨c, this⟩]
theorem Starts.held_map {β} (f : Secrets → β) (e : ∀ p : State E, f (G.fill (t.who i p) p).secrets = f p.secrets) :
    (s.g.core i).held.map (f ·.secrets) = (t.h.core i).held.map (f ·.secrets) := by
  rw [S.heldL]; split_ifs
  exacts [by rw [Option.map_map]; exact congrArg (Option.map · _) (funext e), rfl]
theorem Starts.role (q) : (coreL s i x).role q = (coreR s t i x).role q := by
  have a : (coreL s i x).held.map (·.secrets.handle) = (coreR s t i x).held.map (·.secrets.handle) := S.held_map (·.handle) fun _ => rfl
  have b : (coreL s i x).held.isNone = (coreR s t i x).held.isNone := by simpa using congrArg Option.isNone a
  simp only [Core.role, a, b, S.seatR, show (coreL s i x).seat = i from S.seatL]
theorem Starts.action : action (coreL s i x) x = action (coreR s t i x) x := by rw [coreL, S.core]; rfl
/-- Round 5, and each message that does not fit the stage. -/
theorem Starts.weighing {y : Msg kem.CT} (e : x = .inr (.inr y)) (right : G.work s t i run x z =
      let a := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (own (Prod.map .inr id <$> advance (coreR s t i x) run y))
        (t.h.vault, t.m, t.b)
      ((a.1.1, a.1.2, t.h.notes), a.2)) {o d p b k} (u : (t.h.core i).runs run = .added o d p b) (m : y = .bytes k) : G.Ends Γ s t i run x z := by
  subst e m
  obtain ⟨p', u'⟩ : ∃ p', (s.g.core i).runs run = .added o d p' b := ⟨_, by rw [S.stage, u]; rfl⟩
  have l : (coreL s i (.inr (.inr (.bytes k)))).runs run = .added o d p' b := u'
  have r : (coreR s t i (.inr (.inr (.bytes k)))).runs run = .added o d p b := u
  refine S.paired right ?_ fun _ _ _ _ _ o' d' view q v w => ?_
  · rw [fed_msg]
    refine Pair.map (T := fun a a' => Alongside s t i run _ (.inr a.1, a.2) (.inr a'.1, a'.2)) ?_ fun _ _ => id
    simp only [advance, l, r]
    exact pair_ite (fun _ => pair_bind (Scene.soft_digest _) fun _ => pair_bind (every_call nofun) fun _ => pair_map (Scene.soft_tags ..)
      fun _ => alongside_put (.weigh u' u) fun _ _ _ _ _ _ => ⟨_, _, _, _, u'⟩) fun _ => pair_pure (alongside_put .stop)
  · rw [walk_msg] at w ⊢
    simp only [advance, l] at w ⊢
    split_ifs at w ⊢
    · simp only [go_bind, go_map, Core.put, update_self] at w ⊢
      cases w
      exact ⟨k, ((G.scene s i run _ z).go_up _ _).1 (List.mem_cons_self ..), rfl, rfl⟩
    · simp [Core.put] at w
theorem Starts.refusing {y : Msg kem.CT} (e : x = .inr (.inr y)) (right : G.work s t i run x z =
      let a := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (own (Prod.map .inr id <$> advance (coreR s t i x) run y))
        (t.h.vault, t.m, t.b)
      ((a.1.1, a.1.2, t.h.notes), a.2)) (l : advance (coreL s i x) run y = pure (.refused, coreL s i x))
    (r : advance (coreR s t i x) run y = pure (.refused, coreR s t i x)) : G.Ends Γ s t i run x z := by
  subst e
  refine S.paired right (by rw [fed_msg, l, r]; exact pair_pure (alongside_same trivial)) fun _ _ _ _ u _ _ _ _ _ w => ?_
  rw [walk_msg, l] at w
  exact nomatch u.symm.trans w
variable (a : ¬ Thin (t.h.core i) t.h.marks x) (b : ¬ Lean (t.h.core i) t.h.marks run x)
include a b
theorem Starts.plain (pair : Pair (fun y => ∀ k, y = .key k → (G.scene s i run x z).Mild s.v k) (Alongside s t i run x)
      (fed z ((coreL s i x).step run x)) (fed z ((coreR s t i x).step run x)))
    (n : ∀ o d p b, (s.g.core i).runs run = .added o d p b → (G.walk s i run x z).1.2.runs run = (s.g.core i).runs run ∨
      ∃ o a n, (G.walk s i run x z).1.2.runs run = .greeted o a n) : G.Ends Γ s t i run x z :=
  S.paired (S.work_plain a b) pair fun _ _ _ _ u _ _ _ _ _ w => (n _ _ _ _ u).elim (fun e => nomatch (e.trans u).symm.trans w)
    fun ⟨_, _, _, e⟩ => nomatch e.symm.trans w
/-- Commands, and signing on a share of another sharing. -/
theorem Starts.commanded (n : ∀ y, Reshare.action (coreR s t i x) x ≠ some (.msg y)) : G.Ends Γ s t i run x z := by
  have refuse (l : (coreL s i x).step run x = pure (.inr .refused, coreL s i x)) (r : (coreR s t i x).step run x = pure (.inr .refused, coreR s t i x)) :
      G.Ends Γ s t i run x z := S.plain a b (by rw [l, r]; exact pair_pure (alongside_same trivial)) fun _ _ _ _ _ => .inl (by rw [walk, l]; rfl)
  have same := S.action
  rcases e : Reshare.action (coreR s t i x) x with _ | y | q | y
  · exact refuse (by simp only [Core.step, same, e]) (by simp only [Core.step, e])
  · cases k : (t.h.core i).held with
    | none =>
      have k' : (coreL s i x).held = none := S.heldL.trans (by rw [k]; exact ite_self _)
      exact refuse (by simp only [Core.step, same, e, k', Option.elim]) (by simp only [Core.step, e, show (coreR s t i x).held = none from k, Option.elim])
    | some p =>
      have out : ¬ s.g.marks.holds i := fun u => a ⟨⟨y, e⟩, Option.isSome_of_mem k, by rw [S.seat.1, S.rel.alike.marks]; exact u⟩
      have k' : (coreL s i x).held = some p := S.heldL.trans (by rw [if_neg out, k])
      have code (c : Core E L) (u : Reshare.action c x = some (.sign y)) (v : c.held = some p) : fed z (c.step run x) =
          (fun y => (.inl y.1, { c with held := some y.2 })) <$> (stepWith p run y z).via signing := by
        simp only [Core.step, u, v, Option.elim]
        rw [fed_map, fed_via z (fun x => by cases x <;> exact noDraw_call _), fed_step]
      refine S.plain a b ?_ fun _ _ _ _ _ => .inl (by rw [walk, code _ (same.trans e) k', go_map]; rfl)
      rw [code _ (same.trans e) k', code _ e k]
      refine pair_map (every_via (every_of_noDraw (Graupel.Falls.Mirror.noDraw_stepWith ..)) fun c _ => ?_) fun r =>
        ⟨rfl, _, _, _, _, by rw [update_eq_self]; rfl, by rw [update_eq_self]; rfl, .same trivial, .inr ⟨out, rfl⟩, fun _ _ _ _ _ _ => .inl rfl⟩
      cases c
      exacts [every_call nofun, every_call nofun, Scene.soft_key ((S.home (Option.isSome_of_mem k')).resolve_right fun u => out u.1).2]
  · by_cases ok : q.Admits
    swap; · exact refuse (by simp only [Core.step, same, e, if_neg ok]) (by simp only [Core.step, e, if_neg ok])
    cases k : (coreR s t i x).role q with
    | none => exact refuse (by simp only [Core.step, same, e, if_pos ok, S.role, k, Option.elim]) (by simp only [Core.step, e, if_pos ok, k, Option.elim])
    | some me =>
      have code (c : Core E L) (u : Reshare.action c x = some (.start q)) (v : c.role q = some me) : fed z (c.step run x) =
          Prod.map .inr id <$> (digestOf (q.task c.names) >>= fun tid => keys (.draw me z .nonce tid) >>= fun nonce =>
            whenever (q.Keyed me) (fun k => keys (.send run me z k tid (q.seat k))) >>= fun sent =>
              pure (.greeting nonce sent, c.put run (.greeted ⟨q, me, z⟩ tid nonce))) := by
        simp only [Core.step, u, v, if_pos ok, Option.elim, fed_map]
        refine congrArg _ (Eq.trans (dif_pos rfl) (Eq.trans ?_ (Every.fed (P := fun _ => True) ?_ z)))
        · rfl
        · refine every_bind (every_call trivial) fun _ => every_bind (every_call trivial) fun _ => every_bind ?_ fun _ => every_pure _
          exact Scene.every_whenever fun _ => every_call trivial
      have left : x.isLeft := by
        rcases x with _ | y | _
        exacts [rfl, (by cases y <;> cases e), nomatch e]
      have home (u : me.val < 128) : s.v.Outer (org s.v i) ∨ Covered (G.after s i run x z).2.g.log i.1 := by
        have k' := (S.role q).trans k
        refine (S.home ?_).imp (·.2) (·.2)
        unfold Core.role at k'; split_ifs at k' with c c' <;> cases k'
        · exact Option.isSome_map ▸ Option.isSome_of_mem c.2.2
        · simp [newNo] at u
      refine S.plain a b ?_ fun _ _ _ _ _ => .inr ?_
      · rw [code _ (same.trans e) ((S.role q).trans k), code _ e k]
        refine Pair.map (T := fun a a' => Alongside s t i run _ (.inr a.1, a.2) (.inr a'.1, a'.2)) ?_ fun _ _ => id
        exact pair_bind (Scene.soft_digest _) fun _ => pair_bind (Scene.soft_key fun u => (home u).imp_right (⟨·, nofun⟩)) fun _ =>
          pair_bind (Scene.every_whenever fun _ => Scene.soft_key home) fun _ => pair_pure (alongside_put (.greet left))
      · rw [walk, code _ (same.trans e) ((S.role q).trans k)]
        simp only [go_bind, go_map, go_pure, Prod.map, id, Core.put, update_self]
        exact ⟨_, _, _, rfl⟩
  · exact (n y e).elim
omit a b in
theorem Starts.outer {d me} (n : named ((t.h.core i).runs run) = some (d, me)) (u : s.g.marks.of i me d = false) :
    (s.g.core i).runs run = (t.h.core i).runs run := by
  have : s.g.marks.runs d ≠ some true := fun e => by simp [Marks.of, e] at u
  rw [S.stage]
  cases k : (t.h.core i).runs run <;> rw [k] at n <;> cases n <;> simp only [fillStage, if_neg this]
end World
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {y : Msg kem.CT} {z : Seed}
variable (S : G.Starts Γ s t i run (.inr (.inr y)) z) (b : ¬ Lean (t.h.core i) t.h.marks run (.inr (.inr y)))
include S b
theorem Starts.work_msg : G.work s t i run (.inr (.inr y)) z =
    let a := go (G.chore i (rolled s.g.log s.g.roll (.inr (.inr y))).1 (s.g.marks.holds i))
      (own (Prod.map .inr id <$> advance (coreR s t i (.inr (.inr y))) run y)) (t.h.vault, t.m, t.b)
    ((a.1.1, a.1.2, t.h.notes), a.2) := by rw [S.work_plain (fun u => nomatch u.1) b, fed_msg]
theorem Starts.unmarked {d me} (n : named ((t.h.core i).runs run) = some (d, me)) : s.g.marks.of i me d = false :=
  Bool.eq_false_iff.2 fun u => b ⟨⟨y, rfl⟩, _, n, by rw [S.seat.1, S.rel.alike.marks]; exact u⟩
theorem Starts.messaged (pair : Pair (fun c => ∀ k, c = .key k → (G.scene s i run (.inr (.inr y)) z).Mild s.v k)
      (fun a a' => Alongside s t i run (.inr (.inr y)) (.inr a.1, a.2) (.inr a'.1, a'.2))
      (advance (coreL s i (.inr (.inr y))) run y) (advance (coreR s t i (.inr (.inr y))) run y))
    (n : ∀ o d p b, (s.g.core i).runs run ≠ .added o d p b) : G.Ends Γ s t i run (.inr (.inr y)) z :=
  S.paired (S.work_msg b) (by rw [fed_msg]; exact pair.map fun _ _ => id) fun _ _ _ _ u => (n _ _ _ _ u).elim
end World
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {z : Seed}
/-- Round 2. -/
theorem Starts.joining {u k o a n} (S : G.Starts Γ s t i run (.inr (.inr (.greetings u k))) z) (e : (t.h.core i).runs run = .greeted o a n) :
    G.Ends Γ s t i run (.inr (.inr (.greetings u k))) z := by
  have e' : (s.g.core i).runs run = .greeted o a n := by rw [S.stage, e]; rfl
  refine S.messaged (fun ⟨_, _, q, _⟩ => by rw [e] at q; cases q) ?_ (by rw [e']; nofun)
  simp only [advance, show (coreL s i (.inr (.inr (.greetings u k)))).runs run = _ from e', show (coreR s t i (.inr (.inr (.greetings u k)))).runs run = _ from e]
  refine pair_ite (fun _ => pair_bind (Scene.soft_digest _) fun _ => pair_bind (every_each fun j => ?_) fun _ => pair_map (Scene.soft_tags ..)
    fun _ => alongside_put (.join e')) fun _ => pair_pure (alongside_put .stop)
  cases k j; exacts [trivial, Scene.soft_key trivial]
/-- Rounds 3, 4 and 6 of a run that moves another sharing. -/
theorem Starts.dealing' {k o d} (S : G.Starts Γ s t i run (.inr (.inr (.tags k))) z) (b : ¬ Lean (kem := kem) (t.h.core i) t.h.marks run (.inr (.inr (.tags k))))
    (e : (t.h.core i).runs run = .joined o d) : G.Ends Γ s t i run (.inr (.inr (.tags k))) z := by
  have u := S.unmarked b (d := d) (me := o.me) (by rw [e]; rfl)
  have e' : (s.g.core i).runs run = .joined o d := by rw [S.stage, e]; rfl
  refine S.messaged b ?_ (by rw [e']; nofun)
  simp only [advance, show (coreL s i (.inr (.inr (.tags k)))).runs run = _ from e', show (coreR s t i (.inr (.inr (.tags k)))).runs run = _ from e]
  refine pair_ite (fun _ => pair_pure (alongside_put .stop)) fun old => pair_bind (Scene.soft_heard ..) fun _ =>
    pair_ite (fun _ => ?_) fun _ => pair_pure (alongside_put .stop)
  have old : o.me.val < 128 := not_le.1 old
  have out : ¬ s.g.marks.holds i := fun h => by
    have := S.sane.dealer i run o d e' old S.honest h
    cases m : s.g.marks.runs d with
    | none => simp [Marks.of, m, h, old] at u
    | some v => simp only [Marks.of, m, Option.getD_some] at u; exact this (u ▸ m)
  obtain ⟨_, _, f⟩ := e' ▸ S.sane.stage i run
  have home := ((S.home ((S.sane.began i run _ f).2.2.2.1 old)).resolve_right fun h => out h.1).2
  rw [show (coreL s i (.inr (.inr (.tags k)))).held = (coreR s t i (.inr (.inr (.tags k)))).held from S.heldL.trans (if_neg out)]
  exact pair_bind (Scene.soft_key fun _ => .inl home) fun _ => pair_bind (Scene.every_whenever fun _ => Scene.soft_key (S.sane.inner ▸ u :
    (s.v.inner d).getD _ = false)) fun _ => pair_map (Scene.soft_tags ..) fun _ => alongside_put (.deal e' u)
theorem Starts.adding' {y k o d} (S : G.Starts Γ s t i run (.inr (.inr (.points y k))) z)
    (b : ¬ Lean (kem := kem) (t.h.core i) t.h.marks run (.inr (.inr (.points y k)))) (e : (t.h.core i).runs run = .joined o d) :
    G.Ends Γ s t i run (.inr (.inr (.points y k))) z := by
  have u := S.unmarked b (d := d) (me := o.me) (by rw [e]; rfl)
  have e' : (s.g.core i).runs run = .joined o d := by rw [S.stage, e]; rfl
  refine S.messaged b ?_ (by rw [e']; nofun)
  simp only [advance, show (coreL s i (.inr (.inr (.points y k)))).runs run = _ from e',
    show (coreR s t i (.inr (.inr (.points y k)))).runs run = _ from e]
  exact pair_ite (fun new => pair_bind (Scene.soft_heard ..) fun _ => pair_ite (fun _ => pair_bind (Scene.every_whenever fun _ =>
    Scene.soft_key (S.sane.inner ▸ u : (s.v.inner d).getD _ = false)) fun _ => pair_bind (Scene.soft_key fun a => (new.1.not_gt a).elim) fun _ =>
      pair_pure (alongside_put (.add e' u))) fun _ => pair_pure (alongside_put .stop)) fun _ => pair_pure (alongside_put .stop)
theorem Starts.listing' {k o d view p w} (S : G.Starts Γ s t i run (.inr (.inr (.tags k))) z)
    (b : ¬ Lean (kem := kem) (t.h.core i) t.h.marks run (.inr (.inr (.tags k)))) (e : (t.h.core i).runs run = .weighed o d view p w) :
    G.Ends Γ s t i run (.inr (.inr (.tags k))) z := by
  have u := S.unmarked b (d := d) (me := o.me) (by rw [e]; rfl)
  have e' : (s.g.core i).runs run = .weighed o d view p w := (S.outer (by rw [e]; rfl) u).trans e
  have m : s.g.marks.runs d = some false := by
    obtain ⟨v, m⟩ := Option.isSome_iff_exists.1 (S.sane.added i run d (by rw [e']; rfl))
    simp only [Marks.of, m, Option.getD_some] at u; exact u ▸ m
  refine S.messaged b ?_ (by rw [e']; nofun)
  simp only [advance, show (coreL s i (.inr (.inr (.tags k)))).runs run = _ from e', show (coreR s t i (.inr (.inr (.tags k)))).runs run = _ from e,
    show (coreL s i (.inr (.inr (.tags k)))).table = (coreR s t i (.inr (.inr (.tags k)))).table from congrArg (·.table) S.core]
  exact pair_bind (Scene.soft_heard ..) fun _ => pair_ite (fun _ => pair_pure (alongside_put (.list e' m))) fun _ => pair_pure (alongside_put .stop)
end World
end Graupel.Reshare.Moves.Mirror
