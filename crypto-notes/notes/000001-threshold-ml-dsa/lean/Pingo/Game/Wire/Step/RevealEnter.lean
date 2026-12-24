import Pingo.Game.Wire.Step.RevealBase
import Pingo.Game.Wire.Tables

/-! # Pingo: a signer names a content and binds itself to it -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

/-- The marks in the book end the piece. -/
theorem Job.marked {t : Mir Γ} (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (f : ¬ t.truth.bad)
    (T : Tabs X.g X.C X.p.key t L) (c : Change X.C J.enters s L h t L h) (B : Bound t J.Y J.j J.pid J.b J.ct) :
    X.Tri (M.change fun s => { s with entered := fun c => s.entered c ∨ c = J.ct, bound := fun c p => s.bound c p ∨ (c, p) = (J.ct, J.j) })
      t L fun _ s' L' => X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C J.enters s L h s' L' h ∧ Bound s' J.Y J.j J.pid J.b J.ct := by
  have c' := c.trans (Change.book (B := { t.book with
      entered := fun c => t.book.entered c ∨ c = J.ct, bound := fun c p => t.book.bound c p ∨ (c, p) = (J.ct, J.j) }) c.lawful
    (entered := fun _ => ⟨.inl, Or.imp_right fun e => ⟨J.pid, J.b, .inl (by rw [e])⟩⟩)
    (bound := fun _ _ => ⟨.inl, Or.imp_right fun e => .inr (by cases e; rfl)⟩))
  have K' := K.frame c' fun _ => .inl
  refine .change ⟨⟨f, T.alike rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl,
    H.names.frame c' (about := fun x v _ y e => ?_) (content := fun ct p b v _ => ?_) (bound := fun ct j v _ => ?_)⟩,
    S.frame H.names c', c', B⟩
  · rcases v with v | v <;> cases v
    · cases e
    · simp only [Ledger.about, B.1, Option.map_some, Option.mem_def, Option.some.injEq] at e
      subst e; exact K.owner
  · obtain ⟨rfl, -, -⟩ : ct = J.ct ∧ p = J.pid ∧ b = J.b := by simpa using v
    obtain ⟨m, u⟩ := K.turned
    refine ⟨⟨fun _ => by simp [B.1], fun _ => .inr rfl⟩, fun y e => ?_⟩
    cases B.1.symm.trans e
    exact ⟨_, m, _, _, _, u, K.content, K.note⟩
  · obtain ⟨rfl, rfl⟩ : ct = J.ct ∧ j = J.j := by simpa using v
    obtain ⟨n, r, a, e⟩ := K'.approved
    refine ⟨⟨fun _ => B.2, fun _ => .inr rfl⟩, fun _ y q => ?_⟩
    cases B.1.symm.trans q
    exact ⟨_, _, _, _, n, r, K.ready, K.content, a, e ▸ K.digests⟩
/-- The signer binds itself, once the content has its place. -/
theorem Job.binds {t : Mir Γ} (K : J.Known X h s L) (H : X.Held h s L) (f : ¬ t.truth.bad) (T : Tabs X.g X.C X.p.key t L)
    (c : Change X.C (· = .call (.content J.ct J.pid J.b)) s L h t L h) (pl : t.ledger.place J.ct = some (J.pid, J.b, J.Y))
    {k : Unit → M Γ Unit} {Q} (st : Steady (k ())) (next : ∀ t, ¬ t.truth.bad → Tabs X.g X.C X.p.key t L →
      Change X.C J.enters s L h t L h → Bound t J.Y J.j J.pid J.b J.ct → X.Tri (k ()) t L Q) :
    X.Tri (if ¬ s.book.bound J.ct J.j then M.inner X.C X.p.key X.part (.bind J.ct J.j) >>= k else k ()) t L Q := by
  split_ifs with e
  · exact next t f T (c.mono fun _ => .inl) ⟨pl, c.has ((H.names.bound _ _).1.1 e)⟩
  have ok : t.ledger.Allows X.C t.truth.tapes t.truth.pick (.bind J.ct J.j) := ⟨_, pl, K.honest H, fun x p m => by
    cases (K.frame c fun _ q => .inl (.inl q)).only x p m
    exact e ((H.names.bound _ _).1.2 (c.old m (by simp)))⟩
  refine .bind (.inner_sure ok trivial rfl (next _ f (T.on_unread (x := .bind J.ct J.j) trivial rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    ((c.mono fun _ => .inl).trans (.push () c.lawful ok Alters.same (.inr (.inr rfl)) List.suffix_rfl))
    ⟨ok.place pl, has_cons.2 (.inl rfl)⟩)) fun _ => st
theorem Job.enter (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) :
    X.Tri (M.enter X.C X.p.key X.part J.j J.pid J.ct J.b) s L fun _ s' L' =>
      X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C J.enters s L h s' L' h ∧ Bound s' J.Y J.j J.pid J.b J.ct := by
  refine .unbroken fun nb => ?_
  unfold M.enter
  refine .book_seq ?_
  dsimp only
  by_cases e : s.book.entered J.ct
  · rw [if_neg (not_not.2 e)]
    obtain ⟨y, pl⟩ := Option.ne_none_iff_exists'.1 ((H.names.content _).1.1 e)
    cases K.place H nb pl
    exact Job.binds K H H.fine H.tabs (.grow H.lawful List.suffix_rfl) pl inferInstance fun _ => Job.marked K H S
  rw [if_pos e]
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.content J.ct J.pid J.b) :=
    ⟨by_contra fun n => e ((H.names.content _).1.2 n), _, K.layout, K.lt⟩
  have c : Change X.C (· = .call (.content J.ct J.pid J.b)) s L h _ L h :=
    .push () H.lawful ok Alters.same (.inr rfl) List.suffix_rfl
  have st (k : Book Γ → Book Γ) : Steady (if ¬ s.book.bound J.ct J.j then
      M.inner X.C X.p.key X.part (.bind J.ct J.j) >>= fun _ => M.change k else M.change k) := by
    split; exacts [.seq (.inner ..) fun _ => .change _, .change _]
  refine .bind (.inner_sure ok trivial rfl (.bind (.again H.tabs.once fun t R => ?_) fun _ => st _))
    fun _ => .seq (.again ..) fun _ => st _
  refine Job.binds K H R.fine (H.tabs.on_content H.legal ok (by rfl) (by rfl) (by rfl) R) (c.trans (.quiet (R.quiet L) c.lawful)) ?_ inferInstance
    fun _ => Job.marked K H S
  rw [(R.quiet L).place]; simp [K.layout]
end Pingo.Game
