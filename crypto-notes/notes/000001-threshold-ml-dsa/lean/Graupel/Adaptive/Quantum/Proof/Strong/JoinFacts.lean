import Graupel.Adaptive.Quantum.Proof.Strong.JoinCalm
/-! # The strong forms, the join: the steps that fix w and pick a challenge -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene Judge
open Graupel.Falls.Wide.Steady (eagerExtra gather points toss pieces message serve_message Agree Cache)
open Graupel.Release.Marks (Points)
attribute [local irreducible] each behind
set_option maxRecDepth 8000
variable {E : Evaluator} {α β : Type} {N : Sign.Name → Fin P4 → Prop} (P : Setting E)

/-! ## Oracle calls, and the steps after the rules' own step -/
theorem free_oracle (m : Memory E) (s : Store E) (v : Cache) (z : Query) : Free (Allowed N) (((eagerExtra P).reads m s v).oracle P m z) := by
  have still {α : Type} {p : Wide.Below α} (h : Free (Allowed N) p) : (only (Allowed N)).Still (fun _ _ => True) 0 p p :=
    fun _ _ _ => h.mono fun a _ => ⟨a, rfl, trivial⟩
  have a : Agree (only (Allowed N)) (fun _ _ => True) 0 ((eagerExtra P).reads m s v) ((eagerExtra P).reads m s v) m.keys :=
    ⟨fun _ => still (free_top _), fun _ _ => still (free_read ..), fun _ => still (free_elim (free_cell (.coin _)) fun _ => free_pure _),
      fun _ _ _ _ => still (free_ask ..), fun k x _ => still (free_cell (.prf k x)), fun _ x _ => by
        cases x; exacts [still (free_map (free_pad ..)), still (free_pure _), still (free_looked _)]⟩
  exact Only.mono (a.oracle P m (fun _ _ _ _ => id) z 0 () trivial) fun _ _ => trivial
theorem rest_only (x : Wide.Call E) (r : x.Reply × Memory E × Store E) (v : Cache) :
    Only (Allowed N) (fun a => a.1 = r.1 ∧ a.2.1 = r.2.1 ∧ Same r.2.2 a.2.2.1 ∧ a.2.2.1.seals = r.2.2.seals)
      ((eagerExtra P).after x r.2.1 r.2.2 >>= fun b =>
        (r.1, r.2.1, ·) <$> if x = .finish then Steady.gather (imitating P) r.2.1 Steady.points (b, v) else pure (b, v)) := by
  let K (s s' : Store E) := s'.seals = s.seals ∧ s'.stream = s.stream
  have tosses (L : List (Task × ByParty Digest)) : ∀ s, Only (Allowed N) (K s) (L.foldlM (fun s y => toss P r.2.1 y s) s) := by
    induction L with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons y L ih =>
      refine fun s => Only.bind (L := K s) ?_ fun s' e => (ih s').mono fun _ e' => ⟨e'.1.trans e.1, e'.2.trans e.2⟩
      show Only _ _ (toss P r.2.1 y s)
      unfold toss; split_ifs; swap; · exact ⟨rfl, rfl⟩
      exact (free_map (free_each fun _ => free_ite (free_behind (fun z => free_cell (.seal (.inr z))) _ _ _) (free_pure _))).bind fun _ _ =>
        Only.bind (p := below (.more ..)) (L := fun _ => True) ⟨trivial, fun _ => trivial⟩ fun _ _ => ⟨rfl, rfl⟩
  have gathers (L : List Falls.Gate.Edge) : ∀ a : Store E × Cache, Only (Allowed N) (fun b => K a.1 b.1) (Steady.gather (imitating P) r.2.1 L a) := by
    induction L with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons e L ih =>
      refine fun a => Only.bind (L := fun b => K a.1 b.1) ?_ fun b e => (ih b).mono fun _ e' => ⟨e'.1.trans e.1, e'.2.trans e.2⟩
      split_ifs; swap; · exact ⟨rfl, rfl⟩
      exact Only.map (L := fun b => K a.1 b.2) ((free_sample _).map fun _ _ => ⟨rfl, rfl⟩) fun _ => id
  refine Only.bind (L := K r.2.2) ?_ fun b e => Only.map (L := fun c => K b c.1) ?_ fun c u =>
    ⟨rfl, rfl, ⟨(u.1.trans e.1).symm ▸ .refl _, u.2.trans e.2⟩, u.1.trans e.1⟩
  · cases x <;> first | exact tosses _ _ | exact ⟨rfl, rfl⟩
  · split_ifs; exacts [gathers _ (b, v), ⟨rfl, rfl⟩]

/-! ## The views and the picks in the memory -/
section
variable {Z σ : Type} {R : Z → Type} (c : Wide.Code R E σ) (x : Wide.Call E) (e : ¬ x.isOra) (m : Memory E) (s : σ)
include e
theorem settled_step (n : ∀ W a, x ≠ .settle W a) : Leaves (fun r => r.2.1.settled = m.settled) (c.serve P x (m, s)) := by
  have note (m' : Memory E) (B a H μ l') : (c.note m' B a H μ l').settled = m'.settled := by unfold Code.note; split_ifs <;> rfl
  cases x
  case ora => exact absurd rfl e
  case settle => exact absurd rfl (n _ _)
  case bind j t =>
    show Memory.settled (Option.elim _ _ _) = _
    cases (m.slot j t).bind (·.B); · rfl
    simp only [Option.elim]; split_ifs <;> rfl
  all_goals simp only [Code.serve]
  all_goals repeat' first
    | exact rfl
    | exact note ..
    | refine leaves_map _ fun _ => ?_
    | refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
set_option maxHeartbeats 400000 in
/-- A part f of the record of attempts that only the steps ask and steer may change. -/
theorem tries_step {γ : Type} (f : Try E → γ) (a : (∀ y v, f { y with asked := v } = f y) ∨ ∀ j B x' I msg, x ≠ .ask j B x' I msg)
    (b : (∀ y v, f { y with steered := v } = f y) ∨ ∀ j B a o, x ≠ .steer j B a o) (h : ∀ y u v w z, f { y with
      fixed := u, sent := v, told := w, closed := z } = f y) :
    Leaves (fun r => (fun k B a => f (r.2.1.tries k B a)) = fun k B a => f (m.tries k B a)) (c.serve P x (m, s)) := by
  have note (m' : Memory E) (B a H μ l') : (c.note m' B a H μ l').tries = m'.tries := by unfold Code.note; split_ifs <;> rfl
  have put (m' : Memory E) (j B a y) (h : f y = f (m'.tries j B a)) : (fun k B' a' => f ((m'.put j B a y).tries k B' a')) =
      fun k B a => f (m'.tries k B a) := by
    funext k B' a'; rw [Memory.put_tries]; split_ifs with d; exacts [by obtain ⟨rfl, rfl, rfl⟩ := d; exact h, rfl]
  have many (j B I g) (h : ∀ y, f (g y) = f y) : (fun k B' a' => f ((m.many j B I g).tries k B' a')) = fun k B a => f (m.tries k B a) := by
    funext k B' a'; rw [Memory.many_tries]; split_ifs; exacts [h _, rfl]
  cases x
  case ora => exact absurd rfl e
  case bind j t =>
    show (fun k B a => f (Memory.tries (Option.elim _ _ _) k B a)) = _
    cases (m.slot j t).bind (·.B); · rfl
    simp only [Option.elim]; split_ifs <;> rfl
  case ask j B x I msg =>
    simp only [Code.serve]; split_ifs; swap; · rfl
    exact leaves_map _ fun μ => many j B I _ fun y => a.resolve_right (fun n => n _ _ _ _ _ rfl) y (some (⟨B, x, I, μ⟩, msg))
  case emit j W =>
    simp only [Code.serve]; split; swap; · rfl
    split_ifs; swap; · rfl
    exact leaves_map _ fun _ => many j W.toFixed W.I _ fun y => h y y.fixed true y.told y.closed
  case fix =>
    simp only [Code.serve]; split; swap; · rfl
    split_ifs; swap; · rfl
    exact leaves_map _ fun _ => put m _ _ _ _ (h ..)
  case steer =>
    simp only [Code.serve]; split; swap; · rfl
    split_ifs; swap; · rfl
    refine leaves_bind (leaves_true _) fun _ _ => ?_
    split_ifs; swap; · rfl
    refine leaves_bind (leaves_true _) fun _ _ => ?_
    split_ifs; swap; · rfl
    exact leaves_map _ fun _ => put { m with opener := _ } _ _ _ _ (b.resolve_right (fun n => n _ _ _ _ rfl) ..)
  case tell =>
    simp only [Code.serve]; split; swap; · rfl
    split_ifs; swap; · rfl
    exact leaves_map _ fun _ => put m _ _ _ _ (h ..)
  case close j B a' v' =>
    simp only [Code.serve]; split; swap; · rfl
    by_cases g : m.Free j ∧ (m.tries j B a').told ∧ (m.tries j B a').closed = none
    swap; · rw [if_neg g]; rfl
    rw [if_pos g]
    refine leaves_map _ fun _ => ?_
    dsimp only
    split_ifs; exacts [(note ..).symm ▸ put m _ _ _ _ (h ..), put m _ _ _ _ (h ..)]
  all_goals refine leaves_weak (p := fun r => r.2.1.tries = m.tries) ?_ fun r q => by rw [q]
  all_goals simp only [Code.serve]
  all_goals repeat' first
    | exact rfl
    | exact note ..
    | refine leaves_map _ fun _ => ?_
    | refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
end
/-- A corrupted party makes no new commitment to w. -/
theorem at_marked {m m' : Memory E} (st : Step P m m') {k B a u} (l : k ∈ m.book.marked) (e : m'.at' k B a = some u) :
    m.at' k B a = some u := by
  have other {j} (f : m.Free j) : k ≠ j := fun q => f.2 (q ▸ l)
  obtain ⟨s, y, f, h, e1, e2, e3, e4, rfl⟩ := Memory.at'_eq.1 e
  cases st
  case coin f' _ _ _ _ => exact Memory.at'_eq.2 ⟨s, y, f, h, e1, ((slot_cases e2).resolve_left fun q => other f' q.1).2, e3, e4, rfl⟩
  case reveal f' _ _ _ _ => exact Memory.at'_eq.2 ⟨s, y, f, h, e1, ((slot_cases e2).resolve_left fun q => other f' q.1).2, e3, e4, rfl⟩
  case toss f' _ => exact Memory.at'_eq.2 ⟨s, y, f, h, e1, ((slot_cases e2).resolve_left fun q => other f' q.1).2, e3, e4, rfl⟩
  case bind f' _ _ => exact Memory.at'_eq.2 ⟨s, y, f, h, by simpa [update_of_ne (other f')] using e1, e2, e3, e4, rfl⟩
  case fix f' _ => exact Memory.at'_eq.2 ⟨s, y, f, h, e1, e2, by rwa [Memory.put_tries, if_neg fun q => other f' q.1] at e3, e4, rfl⟩
  case ask => exact (at'_many (by intro; rfl)).symm.trans e
  case emit => exact (at'_many (by intro; rfl)).symm.trans e
  case steer => exact (at'_put (m := { m with opener := _ }) (by rfl)).symm.trans e
  case tell => exact (at'_put (by rfl)).symm.trans e
  case close => exact (at'_put (by rfl)).symm.trans e
  all_goals exact e
/-- What lies behind a commitment in the context of a corrupted party stays there. -/
theorem stays_on {gs} {m m' : Memory E} {s s' : Seals'} {f f' kp kp'} (k : Sealing P gs m s f kp) (k' : Sealing P gs m' s' f' kp')
    (st : Step P m m') (g : Good P m) (keep : Commit.Keeps s s') {i rid a c v} (l : i ∈ m.book.marked)
    (h : Stays gs s (.w rid a i) c v) : Stays gs s' (.w rid a i) c v := by
  have r := g.grows st
  have back' {B a' u} (e : m'.at' i B a' = some u) (q : Up.Stem.w rid a i = .w (B.rid P) a' i) (d : c = u.2.2) : m.opened u.2.1 :=
    k.own (at_marked P st l e) (q ▸ d ▸ h.1)
  refine ⟨fun w => ?_, ?_⟩
  · rcases k'.waits w with ⟨_, _, _, _, -, -, -, d, -⟩ | ⟨j, B, a', u, d1, d2, d3, d4⟩
    · cases d
    · cases (Up.Stem.w.inj d3).2.2
      exact d2 (r.opened _ (back' d1 d3 d4))
  by_cases ex : ∃ h y, s.stage h = .opened (.w rid a i) (c, y)
  · obtain ⟨h', y, e⟩ := ex
    rw [back_opened k'.apart (keep.opened _ _ _ e), ← h.2, back_opened k.apart e]
  rw [← h.2, back, back, dif_neg ex, dif_neg]
  rintro ⟨h', y, e⟩
  rcases by_contra fun n => nomatch (k'.new h' n).1.symm.trans e with ⟨j, t, z, a1, a2⟩ | ⟨j, B, a', u, b, rfl⟩
  · have := k'.coin a1 a2
    split_ifs at this
    · obtain ⟨_, q⟩ := this; cases q.symm.trans e
    · cases this.symm.trans e
  · have := (k'.w b).2
    split_ifs at this
    swap; · cases this.1.symm.trans e
    obtain ⟨_, q, -⟩ := this
    obtain ⟨q1, q2⟩ := Commit.Stage.opened.inj (e.symm.trans q)
    cases (Up.Stem.w.inj q1).2.2
    obtain ⟨y', q', -⟩ := (if_pos (back' b q1 (Prod.mk.inj q2).1)).mp (k.w (at_marked P st l b)).2
    exact ex ⟨_, y', by rw [q', q1, (Prod.mk.inj q2).1]⟩
end Graupel.Falls.Wide.Pointed
