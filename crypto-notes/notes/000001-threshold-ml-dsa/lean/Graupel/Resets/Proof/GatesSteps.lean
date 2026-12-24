import Graupel.Resets.Proof.GatesParts
/-! # Graupel under copies: openers from a table and from the box on commitments, in each request -/
noncomputable section
namespace Graupel.Resets.Wide.Entry
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq leaves_elim)
open Graupel.Falls.Wide.Entry (S WL WR HR HG vL vR RR reads_of readR box_ora readTop readSeal readG law_HG Opening seed seed_update
  law_opens law_lot law_each)
open Common hiding put put_self put_ne
open Classical Finset Function Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open scoped ENNReal
variable {E : Evaluator} {P : Setting E} {m m' : Memory E} {s : Gate.State} {w : WL × WR} {α : Type} (κ : Dealt)

/-- Equal replies and memories, and the relation for the new memory. -/
def After (P : Setting E) (m : Memory E) (a : α × Memory E × Unit) (b : α × Memory E × Gate.State) (w : WL × WR) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (Step P m a.2.1 → Link P a.2.1 b.2.2 w)
/-- Equal replies, where the state of the gate and the relation stay. -/
abbrev Stay (P : Setting E) (m : Memory E) (s : Gate.State) (a : α × Unit) (b : α × Gate.State) (w : WL × WR) : Prop :=
  a.1 = b.1 ∧ b.2 = s ∧ Link P m s w
theorem stay {β : Type} {p : Prog _ RL α} {p'} (f : α → β) (u : St P m s p p') (l : Link P m s w) :
    j.J w ((fun y => (f y, ())) <$> p) ((fun y => (f y, s)) <$> p') (Stay P m s) := j.map (u 0 w l) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
theorem j_oracle (z : Oracle) (l : Link P m s w) : j.J w ((plain P κ).oracle m () z) ((sealing P κ).oracle m s z) (Stay P m s) := by
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  any_goals first | exact stay id (st_up _) l | exact stay id (st_coin _) l | exact stay id (st_ask κ _ _ _ _) l | skip
  · exact stay (fun y : _ × _ × _ => (y.1, y.2.1)) (st_seal _) l
  · exact stay (fun y : _ × _ × _ => (y.1, y.2.2)) (st_seal _) l
theorem j_tests (stem L o) (l : List Party) : ∀ w, Link P m s w → j.J w ((plain P κ).tests stem L o l ())
    ((sealing P κ).tests stem L o l s) (Stay P m s) := by
  induction l with
  | nil => exact fun _ r => j.ret ⟨rfl, rfl, r⟩
  | cons k l ih =>
    refine fun _ r => j.bind (j_test κ _ _ _ r) fun a b w' ⟨e, e', r⟩ => ?_
    rw [e']; exact j.map (ih w' r) fun _ _ _ q => ⟨by rw [e, q.1], q.2⟩
/-- The opener of a commitment to w is fetched, unless it is known. -/
theorem j_fetch {i B a u h c} (e : m.at' i B a = some (u, h, c)) (l : Link P m s w) :
    j.J w ((m.opener h).elim ((plain P κ).unseal h u ()) fun o => pure (o, ()))
      ((m.opener h).elim ((sealing P κ).unseal h u s) fun o => pure (o, s))
      fun a b w => (∀ o' ∈ m.opener h, a.1 = o') ∧ a.1 = b.1 ∧ b.2 = s ∧ Shown P m h a.1 s w := by
  refine leaves_post (L := fun a : Opener × Unit => ∀ o' ∈ m.opener h, a.1 = o') ?_ (leaves_elim _ _)
  cases q : m.opener h with
  | some o => exact j.ret ⟨rfl, rfl, l.2.1, by dsimp only; rw [← q, update_eq_self]; exact l.2.2⟩
  | none =>
    obtain ⟨d1, d2, d3, -⟩ := at'_data e
    exact j_opens (z := ⟨u.j, u.s, .wOpener, ⟨u.B.rid P.toSetting, u.a, 0⟩⟩)
      (.inr ⟨i, B, a, _, e, rfl, by dsimp only at d1 d2 d3; rw [d1, d2, d3]⟩) q l fun _ => memo
theorem j_bare {x y h} (e : m.slot x = some y) (q : handle none y.no = some h) (n : ¬ m.opened h) (l : Link P m s w) :
    j.J w ((plain P κ).bare h x (P.tid x.task) ()) ((sealing P κ).bare h x (P.tid x.task) s)
      fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Shown P m h a.1 s w :=
  j_opens (z := ⟨x.party, x.string, .coinOpener, ⟨P.tid x.task, 0, 0⟩⟩) (.inl ⟨x, y, e, q, rfl⟩)
    (Option.not_isSome_iff_eq_none.1 fun o => n (l.1.seals.coin h (handle_eq q).1 o)) l fun _ => memo
/-- The openers that the left side masks were read when the party committed, and the late gate does not read them. -/
theorem j_emit {i b} {W : Content E} (e : m.bound (i, W.toFixed) = some b) (asked : (m.asked (i, W)).isSome) (l : Link P m s w) :
    j.J w ((plain P κ).emit i b.1 W ()) ((sealing P κ).emit i b.1 W s) fun a b w => a.1 = b.1 ∧ Link P m b.2 w := by
  obtain ⟨r, q⟩ := law_each (H := HL) (w := w.1)
    (f := fun a => if a ∈ W.I then read ⟨i, b.1, .wOpener, ⟨W.rid P, a, 0⟩⟩ else pure 0) fun a => by
      split_ifs with q
      · obtain ⟨-, u, e', -⟩ := (l.1.chain.asked asked).2.2 a q
        obtain ⟨n, d⟩ := (at'_data e').2.2.2.1
        obtain rfl : b = (u.1.s, n) := Option.some.inj (e.symm.trans d)
        obtain ⟨r, c, -⟩ := l.2.2.held _ _ (.inr ⟨i, _, a, u, e', rfl, rfl⟩)
        exact ⟨r, memo c⟩
      · exact ⟨0, rfl⟩
  have h := j.mapL (f := (·, ())) (post := fun a b w => a.1 = b.1 ∧ Link P m b.2 w) (j_gate (sending P i W r) l) fun _ _ _ u => u
  have q' : lawWith HL ((plain P κ).emit i b.1 W ()) w.1 = lawWith HL ((·, ()) <$> call (Sum.inl (sending P i W r))) w.1 := by
    simp only [plain]; rw [lawWith_seq, q, PMF.pure_bind]; rfl
  have q'' : Shifted.lateHost (fun z => table (R := Sealed) (.gate z)) (sending P i W r) s = (sealing P κ).emit i b.1 W s := by
    simp only [sealing, sending, Shifted.lateHost]
  rw [q''] at h
  exact fun F F' le => (congrArg (avg · F) q').trans_le (h F F' le)

/-! ## New commitments -/
theorem j_coin {x : Start} {h : Handle} (c : x.party ∈ P.honest x.task.signers ∧ P.n ≤ #x.task.signers) (e : m.slot x = none)
    (q : handle none m.starts = some h) (new : ¬ ∃ t ∈ m.tasks, t ≠ x.task ∧ P.tid t = P.tid x.task) (l : Link P m s w) :
    j.J w ((plain P κ).lot h x (P.tid x.task) ()) ((sealing P κ).lot h x (P.tid x.task) s) fun a b w => a.1 = b.1 ∧ b.2 = s ∧
      Link P { m with starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, a.1⟩), tasks := x.task :: m.tasks } s w := by
  have g := l.1
  let mem (v : Digest) : Memory E := { m with starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, v⟩), tasks := x.task :: m.tasks }
  have lot := j_lot 0 (z := ⟨x.party, x.string, .coinOpener, ⟨P.tid x.task, 0, 0⟩⟩) (h := h) (st := .coin (P.tid x.task) x.party) (v := none) id
    ((PMF.map_id _).trans (unif_same ..)) (fun _ _ => put_self ..) (handle_eq q).1.symm mem l (fun v => .coin v c.1 c.2 e q new)
    (fun v => .inl ⟨x, ⟨m.starts, v⟩, update_self x _ m.slot, q, rfl⟩) (fun v p h' o => ?_) (fun _ => rfl) (fun h' o => ?_) fun o => ?_
  · have := j.map (f := (·.1, ())) (f' := fun r => ((r.map (·.1)).getD 0, s))
      (post := fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P (mem a.1) s w) lot fun _ _ _ e => ⟨by rw [e.1]; rfl, rfl, e.2 _⟩
    rw [_root_.map_bind] at this
    exact this
  · rcases o with ⟨x', y, a, b, rfl⟩ | o
    · rcases upd_cases (f := m.slot) (z := x) a with ⟨rfl, rfl⟩ | ⟨-, a⟩
      exacts [.inr ⟨rfl, Option.some.inj (b.symm.trans q)⟩, .inl (.inl ⟨x', y, a, b, rfl⟩)]
    · exact .inl (.inr o)
  · rcases o with ⟨⟨_, _, t⟩, y, a, -, d⟩ | ⟨_, _, _, _, _, _, d⟩
    swap; · exact nomatch congrArg (·.u) d
    simp only [Falls.Sums.Place.mk.injEq, Context.mk.injEq, and_true, true_and] at d
    obtain ⟨rfl, rfl, d⟩ := d
    obtain rfl : t = x.task := by_contra fun n => new ⟨t, (g.slots.fit a).2.2.2, n, d.symm⟩
    exact nomatch e.symm.trans a
  · rcases o with ⟨x', y, a, b⟩ | ⟨k, B, a, u, b, d⟩
    · exact absurd ((handle_eq b).2.symm.trans (handle_eq q).2) (g.slots.fit a).2.2.1.ne
    · exact at'_kind b q d
theorem j_fix {i B} {a : Attempt} {b block} {h : Handle} (n : m.fixed (i, B, a) = none) (e1 : m.bound (i, B) = some b)
    (e2 : B.blocks[a.val / 7]? = some block) (e3 : handle (some a.position) (b.2 + a / 7) = some h) (l : Link P m s w) :
    j.J w ((plain P κ).fix h ⟨i, b.1, B, a, block⟩ ()) ((sealing P κ).fix h ⟨i, b.1, B, a, block⟩ s) fun r r' w => r.1 = r'.1 ∧ r'.2 = s ∧
      Link P { m with fixed := update m.fixed (i, B, a) (some (block, r.1)) } s w := by
  have g := l.1
  let mem (v : Digest × Rounded) : Memory E := { m with fixed := update m.fixed (i, B, a) (some (block, v)) }
  have st (v) : Step P m (mem v) := .fix v n e1 e2 e3
  have new (v) : (mem v).at' i B a = _ := Memory.at'_eq.2 ⟨b, (block, v), h, e1, update_self .., e3, rfl⟩
  have none : m.at' i B a = none := by simp [Memory.at', n]
  refine j.bind (st_veiled κ _ 0 w l) ?_
  rintro v _ w ⟨rfl, l⟩
  have lot := j_lot 0 (z := ⟨i, b.1, .wOpener, ⟨B.rid P, a, 0⟩⟩) (h := h) (st := .w (B.rid P) a i) (v := some (0, v)) id
    ((PMF.map_id _).trans (unif_same ..)) (fun _ _ => put_self ..) (handle_eq e3).1.symm mem l st
    (fun v => .inr ⟨i, B, a, _, new v, rfl, rfl⟩) (fun v p h' o => ?_) (fun _ => rfl) (fun h' o => ?_) fun o => ?_
  · have := j.map (f := fun c => ((c.1, c.2.2 + v), ()))
      (f' := fun r => let r := r.getD (0, Option.none); ((r.1, (r.2.getD (0 : Digest × Rounded)).2), s))
      (post := fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P (mem a.1) s w) lot fun _ _ _ e => ⟨by rw [e.1]; rfl, rfl, e.2 _⟩
    rw [_root_.map_bind] at this
    exact this
  · rcases o with o | ⟨k, B', a', u, b', rfl, rfl⟩
    · exact .inl (.inl o)
    · obtain ⟨b₁, f, h₁, d1, d2, d3⟩ := Memory.at'_eq.1 b'
      rcases upd_cases d2 with ⟨q, -⟩ | ⟨-, d2⟩
      · cases q; cases (new v).symm.trans b'; exact .inr ⟨rfl, rfl⟩
      · exact .inl (.inr ⟨k, B', a', u, Memory.at'_eq.2 ⟨b₁, f, h₁, d1, d2, d3⟩, rfl, rfl⟩)
  · rcases o with ⟨_, _, _, _, d⟩ | ⟨k, B', a', u, b', -, d⟩
    · exact nomatch congrArg (·.u) d
    simp only [Falls.Sums.Place.mk.injEq, Context.mk.injEq, and_true, true_and] at d
    obtain ⟨rfl, -, d, rfl⟩ := d
    obtain ⟨_, q⟩ := (at'_data b').2.2.2.1
    obtain rfl := g.slots.rid (Option.isSome_of_mem e1) (Option.isSome_of_mem q) d
    exact nomatch none.symm.trans b'
  · exact nomatch none.symm.trans (owns_back (g.step (st 0)).slots (g.step (st 0)).chain (g.grows (st 0)) (new 0) o)
end Graupel.Resets.Wide.Entry
