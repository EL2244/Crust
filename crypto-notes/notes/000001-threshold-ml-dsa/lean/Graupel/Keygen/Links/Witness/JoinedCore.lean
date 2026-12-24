import Graupel.Keygen.Links.Witness.JoinedSteps
import Graupel.Keygen.Links.Proof.Tracks
/-! # The relay is a path of the game in which the least party passes for all -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole Many
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Played (Walk)
open MoulinUnaided.EngineWire.Single (During walk_leaves)
open Moulin.Engine (Crs)
open Program (rules)
attribute [local irreducible] Program.layout Program.held
variable {T N R : ℕ} {J : Joint (Program.setup T N ∅ R)} {E : Evaluator} {F : Primitives E} {Q n : ℕ} {c : Coins} {k : Fin N × Fin N → Key}
  {X U β : Type} {RX : X → Type} {u : U} {h : Below J F Q RX U} {s : Crs (Program.setup T N ∅ R)}

variable (n h s) in
abbrev layered := MoulinUnaided.Played.atop (net n h s) (keeping J (fun _ => True) F Q)
theorem keeps_step {x b w v r w'} (d : During (named J) x) (m : net n h s x (w, v) r (w', v)) (agree : b.Agrees w) :
    ∃ b', layered n h s x (b, w, v) r (b', w', v) ∧ b'.Agrees w' ∧ b'.passed = b.passed := by
  suffices ∃ b', layered n h s x (b, w, v) r (b', w', v) ∧ b'.passed = b.passed by
    obtain ⟨b', p, e⟩ := this
    exact ⟨b', p, (walk_leaves (Walk.serve p) ((tracks T N ∅ R J _ E F Q ⟨0, 0⟩ n s).2 x b w agree) :), e⟩
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact d.elim | refine ⟨_, .ask r _ m (.ret _ _), ?_⟩
  · cases r <;> rfl
  · cases r <;> rfl
  · split <;> rfl
  · rfl
theorem path_kept (rows : Rows) (hs : Program.Sized T N ∅) (hQ : 0 < Q) (hn : N ≤ n) (q : Quiet c) (f : Feeds c k h u) (msg) : ∃ y,
    let s := Engine.Witness.Small.lone y; ∃ a v, Walk (layered n h s) (allRounds J F Q n msg ((), s))
      (.init J, Program.Fixed.start ⟨0, 0⟩ s, ((J.late.neN.default, []), []), u) a v ∧ v.2.2.2 = u ∧
      Walk h ((· = true) <$> ((Next J F Q).last a v.2.2.1).via fun y => .ask (.inl y) .ret) u True u := by
  obtain ⟨y, d, hd, bit, small, a, out, z, st, x, -, sum, -, ended, p, i, w, head, pass⟩ := opened_path rows hs hQ hn f
  refine ⟨y, ?_⟩
  intro s
  obtain ⟨_, p, b, rfl, agree, fresh⟩ := (p ((J.late.neN.default, []), [])).sim (h' := layered n h s)
    (I := fun w v => ∃ b, v = (b, w, ((J.late.neN.default, []), []), u) ∧ b.Agrees w ∧ b.passed = fun _ => none) (by
      rintro x w r w' _ ⟨b, rfl, agree, fresh⟩ ⟨d, m⟩
      obtain ⟨b', m, agree, e⟩ := keeps_step d m agree
      exact ⟨_, m, b', rfl, agree, e.trans fresh⟩) _ ⟨.init J, rfl, (tracks T N ∅ R J (fun _ => True) E F Q ⟨0, 0⟩ n s).1, rfl⟩
  obtain ⟨ns, ⟨run, hr, party, dg, -⟩, -⟩ := ended.2.2 0 i (Played.crowd_head head)
  have e₁ : b.runs[0]? = some (i, task) := by
    rw [agree.2.2.1, List.getElem?_map, show st.whole.2.2.1.runs[0]? = _ from hr, Option.map_some, party, dg]
  have e₂ : b.nonces 0 = some (named J).2 := agree.2.1 ▸ ns
  let b' : Record J := { b with passed := update b.passed (named J) (b.seen 0) }
  obtain ⟨r, y', _, m, rfl, last⟩ := last_rounds hs q f (closingReply :: b.seen 0) hd bit small sum (fun i j => if h : i.val < N ∧ j.val < N then
      b'.named (keyOf (named J) ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) (y₀ := entered T N F J.late x) (fun _ => ⟨rfl, le_rfl, fun _ => rfl⟩)
    ⟨rfl, fun _ => rfl⟩ (H := layered n h s) (I := fun y v => v = (b', w, ((named J, [(named J, y)]), []), u)) (by
      rintro x y r y' _ go rfl m
      refine ⟨_, ?_, rfl⟩
      rcases x with x | x | x | ⟨i, _ | _⟩ <;> first | exact go.elim | exact .ask _ _ (within_step f trivial m) (.ret _ _)) (by
      rintro i y r y' _ rfl m _ _ _ _
      refine ⟨_, some (some r), ?_, rfl, rfl⟩
      simp only [layered, MoulinUnaided.Played.atop, ordered, keeping, b', update_self]
      exact .ask _ _ (within_step f rfl m) (.ret _ _)) rfl msg
  obtain ⟨_, p⟩ := Played.walk_session (r := some ()) (c := (b', w, ((named J, [(named J, entered T N F J.late x)]), []), u)) p head (by
    simp only [layered, MoulinUnaided.Played.atop, keeping, e₁, e₂]
    refine .ask (some ()) _ (base_step (m' := (named J, [])) (.ret _ _)) (.ask (some ()) _ pass ?_)
    show Walk _ (.ret (_, ite _ _ _)) _ _ _
    rw [if_pos ⟨rfl, congrFun fresh _⟩]
    exact .ret _ _)
  exact ⟨r, _, Walk.bind (f := fun _ => lastRounds J F Q msg) p m, rfl, last ..⟩
theorem core (rows : Rows) : Core := fun T N R J E F Q n msg hs hQ hn X U β RX h u₀ u c k q serves p a pre => by
  let H : Below J F Q RX U := fun y a r b => Walk h (route J F Q y) a r b
  obtain ⟨y, r, ⟨b, w, v, u'⟩, m, rfl, last⟩ := path_kept (h := H) rows hs hQ hn q serves.feeds msg
  refine Eq.mpr (congrArg (fun g => Walk h (Prog.via g _) u₀ True _) (?_ : _ = route J F Q)) (Walk.via ?_)
  · funext y; rcases y with (_ | _ | _) | _ | _ <;> rfl
  let s : Crs (Program.setup T N ∅ R) := Engine.Witness.Small.lone y
  let start : Whole J.engine × (Next J F Q).σ := (Program.Fixed.start ⟨0, 0⟩ s, (J.late.neN.default, []), [])
  refine (walk_constants y).bind (Walk.bind (h := H) (a := ((), start.2)) (.ret _ _)
    (Walk.bind (Walk.serve (u := (start, u₀)) (u' := ((w, v), u')) (a := r) ?_) last))
  refine Walk.map Prod.fst (a := (r, b)) (Walk.serve (u := (.init J, start, u₀)) (u' := (b, (w, v), u')) (a := r) ?_)
  refine Walk.bind (a := a) (s' := (.init J, start, u')) ?_ (Walk.via ?_)
  · refine carry (fun t => (Record.init J, start, t)) pre ?_
    rintro (z | z) t r t' m
    exacts [m.elim, Walk.ask r (start, t') (Walk.ask r t' (Walk.ask r t' m (.ret _ _)) (.ret _ _)) (.ret _ _)]
  · refine carry (fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) m fun x t r t' m => ?_
    refine .ask r (t'.1, (t'.2.1, t'.2.2.1), t'.2.2.2) (Walk.via (carry (fun t => ((t.1, t.2.1), t.2.2)) m fun x t r t' m => ?_)) (.ret _ _)
    exact .ask r _ (to_hosted m) (.ret _ _)
end Graupel.Keygen.Links.Control
