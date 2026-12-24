import Graupel.Adaptive.Whole.Proof.GatesSteps
import Graupel.Moves.Proof.GateParts
/-! # Across resharing: openers from a table and openers from the box on commitments: each request -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Entry
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide.Entry (law_each)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {P : Setting E} {m m' : Memory E L} {s : Gate.State} {U : Given L} {w : WL L × WR L} {α : Type}

/-! ## Owners -/
theorem owner_back (e1 : ∀ j s y', m'.slot j s = some y' → ∃ y, m.slot j s = some y ∧ y.t = y'.t ∧ y.no = y'.no)
    (e2 : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (p h) (o : Owner P m' p h) : Owner P m p h := o.imp
  (fun ⟨j, s, y', a, b, c⟩ => let ⟨y, d, t, n⟩ := e1 j s y' a; ⟨j, s, y, d, n ▸ b, t ▸ c⟩) fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, e2 _ _ _ _ b, c⟩
theorem slot_same (j s y') (e : m.slot j s = some y') : ∃ y, m.slot j s = some y ∧ y.t = y'.t ∧ y.no = y'.no := ⟨y', e, rfl, rfl⟩
theorem slot_set {j s y y'} (e : m.slot j s = some y) (t : y.t = y'.t) (n : y.no = y'.no) (k s' z)
    (h : (m.setSlot j s y').slot k s' = some z) : ∃ y, m.slot k s' = some y ∧ y.t = z.t ∧ y.no = z.no := by
  rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨y, e, t, n⟩, slot_same _ _ _ u]
theorem Link.keep (l : Link P m s w) (back : ∀ p h, Owner P m' p h → Owner P m p h) (e : m'.opener = m.opener) (st : Step P m m') :
    Link P m' s w := ⟨l.1.step st, l.2.1, l.2.2.keep (l.1.grows st) back e⟩
/-- After the opener of h was set. -/
theorem link_opened {h r} (g : Good P m) (e : w.1.2.1 = s) (c : Core P { m with opener := update m.opener h (some r) } (vL w.1) (vR w.2) w.2.2.1)
    (back : ∀ p h, Owner P m' p h → Owner P m p h) (o : m'.opener = update m.opener h (some r)) (st : Step P m m') : Link P m' s w :=
  ⟨g.step st, e, c.keep { g.grows st with } back o⟩
theorem owner_some (g : Good P m) {p h} (o : Owner P m p h) : m.owner P p = some h := by
  rcases o with ⟨j, s, y, a, b, rfl⟩ | ⟨j, B, a, u, b, rfl, rfl⟩
  · simp [Memory.owner, Option.filter, a, b]
  · obtain ⟨⟨y, c, d⟩, -⟩ := g.slots.bound (at'_data b).2.2.2.1
    simp [Memory.owner, Option.filter, c, d, b, (g.slots.toss c d).1]
theorem open_look (g : Good P m) {z : Place L} (n : m.owner P z = none) (e : z.j ∈ (m.book z.c).marked) : Open P m (.place z) := by
  rintro _ ⟨⟩
  exact ⟨fun h o => (nomatch n.symm.trans (owner_some g o)), fun _ => e⟩

/-! ## The requests -/
variable (κ : Dealt L)
/-- Equal replies, memories and given pads, and the relation for the new memory. -/
def After (P : Setting E) (m : Memory E L) (a : α × Memory E L × Given L) (b : α × Memory E L × Gate.State × Given L) (w : WL L × WR L) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2.2 ∧ (Step P m a.2.1 → Link P a.2.1 b.2.2.1 w)
theorem j_late (x : Gate.Call) (l : Link P m s w) : j.J w ((·, U) <$> call (Sum.inl (Sum.inl x)))
    ((fun r => (r.1, r.2, U)) <$> Gate.lateHost (fun z => table (.gate z)) x s) fun a b w => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Link P m b.2.1 w :=
  j.map (j_gate x l) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
theorem j_oracle (z : Oracle) (l : Link P m s w) :
    j.J w ((plain P κ).oracle m U z) ((sealing P κ).oracle m (s, U) z) (After P m) := by
  have still {α β : Type} {p : Prog _ (RL L) α} {p'} (f : α → β) (u : St P m s p p') :
      j.J w ((fun y => (f y, m, U)) <$> p) ((fun y => (f y, m, s, U)) <$> p') (After P m) :=
    j.map (u 0 w l) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, rfl, fun _ => e.2⟩
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, k, a⟩ | _ | _
  any_goals first | exact still id (st_up _) | skip
  · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (st_seal _)
  · exact j.map (j.map (post := fun a b w => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Link P m b.2.1 w) (st_coin _ 0 w l) fun _ _ _ e => ⟨e.1, rfl, e.2⟩)
      fun _ _ _ e => ⟨e.1, rfl, e.2.1, fun _ => e.2.2⟩
  · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (st_seal _)
  · have h := leaves_right (L := fun b => b.2 = s) (j_gate (.ask d i k a) l) (leaves_map _ fun _ => rfl)
    have e : (sealing P κ).oracle m (s, U) (.gate d i k a) =
        (fun r => (r.1, m, s, U)) <$> Gate.lateHost (fun z => table (.gate z)) (.ask d i k a) s := by
      simp only [Code.oracle, sealing, Functor.map_map]
    rw [e]; exact j.map h fun _ _ _ e => ⟨e.2.1, rfl, rfl, fun _ => e.1 ▸ e.2.2⟩
theorem j_shown (r x) (ok : ∀ i t u y, x = .coins i t u y → i ∈ (m.book r).marked) (l : Link P m s w) :
    j.J w ((plain P κ).shown P m U r x) ((sealing P κ).shown P m (s, U) r x) (After P m) := by
  rcases x with ⟨i, i', k', x⟩ | _ | ⟨i, t, u, x⟩
  · exact j.map (j.map (post := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w) (st_given _ _ 0 w l)
      fun _ _ _ e => ⟨congrArg (part k') e.1, rfl, rfl, e.2⟩) fun _ _ _ e => ⟨e.1, rfl, by rw [e.2.1, e.2.2.1], e.2.2.1 ▸ e.2.2.2.keep (fun _ _ => id) rfl⟩
  · exact j.map (j_late (.edge _) l) fun _ _ _ e => ⟨e.1, rfl, e.2.1, fun _ => e.2.2⟩
  · refine j.map (mid := fun a b w => a = b ∧ Link P m s w) ?_ fun _ _ _ e => ⟨e.1, rfl, rfl, e.2.keep (fun _ _ => id) rfl⟩
    cases u
    case coinOpener | wOpener =>
      dsimp only
      cases q : m.owner P _; exacts [st_look (open_look l.1 q (ok _ _ _ _ rfl)) 0 w l, j.ret ⟨rfl, l⟩]
    all_goals dsimp only; refine st_read r i t _ x ?_ 0 w l; exact ⟨nofun, nofun⟩
theorem j_tests (stem v o) (l : List Party) : ∀ w, Link P m s w → j.J w ((plain P κ).tests stem v o l U)
    ((sealing P κ).tests stem v o l (s, U)) fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w := by
  induction l with
  | nil => exact fun _ r => j.ret ⟨rfl, rfl, rfl, r⟩
  | cons k l ih =>
    refine fun _ r => j.bind (j_test _ _ _ r) fun a b w' ⟨e, e', e'', r⟩ => ?_
    rw [e', e'']; exact j.map (ih w' r) fun _ _ _ q => ⟨by rw [e, q.1], q.2⟩
/-- The opener of a commitment to w is fetched, unless it is known. -/
theorem j_fetch {i B a u h c} (e : m.at' i B a = some (u, h, c)) (l : Link P m s w) :
    j.J w ((m.opener h).elim ((plain P κ).unseal h u U) fun o => pure (o, U))
      ((m.opener h).elim ((sealing P κ).unseal h u (s, U)) fun o => pure (o, s, U)) fun a b w => (∀ o' ∈ m.opener h, a.1 = o') ∧
        a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ w.1.2.1 = s ∧ Core P { m with opener := update m.opener h (some a.1) } (vL w.1) (vR w.2) w.2.2.1 := by
  refine leaves_post (L := fun a : Opener × Given L => ∀ o' ∈ m.opener h, a.1 = o') ?_ (leaves_elim _ _)
  cases q : m.opener h with
  | some o => exact j.ret ⟨rfl, rfl, rfl, l.2.1, by dsimp only; rw [← q, update_eq_self]; exact l.2.2⟩
  | none =>
    obtain ⟨d1, d2, d3, -⟩ := at'_data e
    exact j_opens (z := ⟨u.B.t.c, u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩) (.inr ⟨i, B, a, _, e, rfl, by dsimp only at d1 d2 d3; rw [d1, d2, d3]⟩) q l
      fun _ => memo
theorem j_bare {i t y h} (e : m.slot i t = some y) (q : handle none y.no = some h) (n : ¬ m.opened h) (l : Link P m s w) :
    j.J w ((plain P κ).bare h (y.t.c, i) t (P.tid y.t) U) ((sealing P κ).bare h (y.t.c, i) t (P.tid y.t) (s, U))
      fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ w.1.2.1 = s ∧ Core P { m with opener := update m.opener h (some a.1) } (vL w.1) (vR w.2) w.2.2.1 :=
  j_opens (z := ⟨y.t.c, i, t, .coinOpener, ⟨P.tid y.t, 0, 0⟩⟩) (.inl ⟨i, t, y, e, q, rfl⟩)
    (Option.not_isSome_iff_eq_none.1 fun o => n ((l.1.seals.coin e q).1 o)) l fun _ => memo
theorem j_emit {i t} {W : Content E L} (b : m.bound i W.toFixed = some t) (all : ∀ a ∈ W.I, (m.tries i W.toFixed a).asked.map (·.1) = some W)
    (l : Link P m s w) : j.J w ((plain P κ).emit i t W U) ((sealing P κ).emit i t W (s, U))
      fun a b w => a.1 = b.1 ∧ a.2 = b.2.2 ∧ Link P m b.2.1 w := by
  obtain ⟨r, e⟩ := law_each (H := HL) (w := w.1) (f := fun a => if a ∈ W.I then table (.place ⟨W.t.c, i, t, .wOpener, ⟨W.rid P, a, 0⟩⟩) else pure (0 : Opener)) fun a => by
    split_ifs with q
    · obtain ⟨v, e, -⟩ := Option.map_eq_some_iff.1 (all a q)
      obtain ⟨-, -, -, ⟨u, e', -⟩, -⟩ := l.1.chain.asked e
      obtain rfl : u.1.s = t := Option.some.inj ((at'_data e').2.2.2.1.symm.trans b)
      obtain ⟨r, c, -⟩ := l.2.2.held _ _ (.inr ⟨i, _, a, u, e', rfl, rfl⟩)
      exact ⟨r, memo c⟩
    · exact ⟨0, rfl⟩
  have h := j_late (U := U) (.send (W.view P) i W.t.signers W.I r) l
  have q : (fun r => (r.1, r.2, U)) <$> Gate.lateHost (fun z => table (R := Sealed) (.gate z)) (.send (W.view P) i W.t.signers W.I r) s =
    (sealing P κ).emit i t W (s, U) := by simp only [sealing, Gate.lateHost]
  have q' : lawWith HL ((plain P κ).emit i t W U) w.1 =
      lawWith HL ((·, U) <$> call (Sum.inl (Sum.inl (.send (W.view P) i W.t.signers W.I r)))) w.1 := by
    simp only [plain]; rw [lawWith_seq, e, PMF.pure_bind]
  rw [q] at h
  exact fun F F' le => (congrArg (avg · F) q').trans_le (h F F' le)
theorem coin_new (g : Good P m) {h : Handle} (q : handle none m.next = some h) : ¬ m.Owns h := by
  rintro (⟨k, s', y, a, b⟩ | ⟨k, B, a, u, b, d⟩)
  · have := (g.slots.fit a).2.2.1; have := (handle_eq b).2; have := (handle_eq q).2; omega
  · exact at'_kind b q d
set_option maxHeartbeats 600000 in
theorem j_serve (x : Call E L) (ok : ∀ r i t u y, x = .read r (.coins i t u y) → i ∈ (m.book r).marked) (l : Link P m s w) :
    j.J w ((plain P κ).serve P x (m, U)) ((sealing P κ).serve P x (m, s, U)) (After P m) := by
  have no {α : Type} (a : α) {w} (l : Link P m s w) : j.J w (pure (a, m, U)) (pure (a, m, s, U)) (After P m) := j.ret ⟨rfl, rfl, rfl, fun _ => l⟩
  have g := l.1
  cases x
  case ora z => exact j_oracle κ z l
  case read r x => exact j_shown κ r x (fun _ _ _ _ e => ok _ _ _ _ _ (congrArg _ e)) l
  case give r x v =>
    rcases x with _ | _ | _
    exacts [j.ret ⟨rfl, rfl, rfl, l.keep (fun _ _ => id) rfl⟩, j.map (j.map (j_enter _ _ l) (post := fun a b w => a.1 = m ∧ b.1 = m ∧
      a.2 = b.2.2 ∧ Link P m b.2.1 w) fun _ _ _ e => ⟨rfl, rfl, e⟩) fun _ _ _ e => ⟨rfl, e.1.trans e.2.1.symm, e.2.2.1, fun _ => e.1 ▸ e.2.2.2⟩, no _ l]
  all_goals simp only [Code.serve]
  case coin i t task =>
    split; swap; · exact no _ l
    rename_i h q
    split_ifs with c; swap; · exact no _ l
    let mem (v : Digest) : Memory E L := { m.setSlot i t ⟨task, m.next, v, none, none⟩ with
      next := m.next + task.extra + 1, tasks := task :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ task ∧ P.tid t' = P.tid task) }
    have lot := j_lot (z := ⟨task.c, i, t, .coinOpener, ⟨P.tid task, 0, 0⟩⟩) (h := h) (st := .coin (P.tid task) i) (v := none) id
      ((PMF.map_id _).trans (unif_same ..)) (fun _ _ => Falls.put_self ..) (handle_eq q).1.symm mem l
      (fun v => .coin v q c.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 c.2.1)
      (fun v => .inl ⟨i, t, ⟨task, m.next, v, none, none⟩, (Memory.setSlot_slot ..).trans (if_pos ⟨rfl, rfl⟩), q, rfl⟩) (fun v p h' o => ?_)
      (fun _ => rfl) c.1.2 (fun h' o => by simpa [Memory.owner, c.2.2.1] using owner_some g o) (coin_new g q)
    · have := j.map (f := (·.1, U)) (f' := fun r => ((r.map (·.1)).getD 0, s, U))
        (post := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P (mem a.1) s w) lot fun _ _ _ e => ⟨by rw [e.1]; rfl, rfl, rfl, e.2⟩
      rw [_root_.map_bind] at this
      refine j.map this ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, rfl, e⟩; exact ⟨rfl, rfl, rfl, fun _ => e⟩
    rcases o with ⟨k, s', y, a, b, rfl⟩ | ⟨k, B, a, u, b, d⟩
    · rcases slot_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, a⟩
      exacts [.inr ⟨rfl, Option.some.inj (b.symm.trans q)⟩, .inl (.inl ⟨k, s', y, a, b, rfl⟩)]
    · obtain ⟨s', y, f', h', e1, e2, e3⟩ := Memory.at'_eq.1 b
      refine .inl (.inr ⟨k, B, a, u, Memory.at'_eq.2 ⟨s', y, f', h', e1, (slot_cases e2).elim (fun ⟨a, b, _⟩ => ?_) (·.2), e3⟩, d⟩)
      obtain ⟨⟨z, d, -⟩, -⟩ := g.slots.bound e1; simp [a, b, c.2.2.1] at d
  case reveal i t v =>
    split; swap; · exact no _ l
    rename_i y e
    split; swap; · exact no _ l
    rename_i h q
    split_ifs with c; swap; · exact no _ l
    refine j.bind (j_tests κ _ _ _ _ w l) fun _ _ w' ⟨_, e', e'', r⟩ => ?_
    rw [e', e'']
    refine j.bind (j_bare κ e q c.2.2.1 r) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, rfl, u⟩
    exact j.ret ⟨rfl, rfl, rfl, fun st => link_opened g u.1 u.2
      (owner_back (slot_set e rfl rfl) fun _ _ _ _ d => (at'_slot (y' := { y with l := some v }) e rfl).symm.trans d) rfl st⟩
  case toss i t o =>
    split; swap; · exact no _ l
    rename_i e
    split_ifs; swap; · exact no _ l
    refine j.bind (j_tests κ _ _ _ _ w l) ?_
    rintro ⟨a, U⟩ ⟨_, _⟩ w' ⟨rfl, rfl, rfl, r⟩
    split_ifs; swap; · exact no _ r
    refine j.bind (j.map (post := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w) (st_coin _ 0 w' r)
      fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩) ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ w' ⟨rfl, rfl, rfl, r⟩
    refine j.bind (Judge.Still.streams less st_up _ _ 0 w' r) ?_
    rintro a _ w' ⟨rfl, r⟩
    exact j.ret ⟨rfl, rfl, rfl, r.keep (owner_back (slot_set e rfl rfl) fun _ _ _ _ v => (at'_slot e (by rfl)).symm.trans v) rfl⟩
  case bind i t =>
    refine j.ret ⟨rfl, rfl, rfl, fun st => ?_⟩
    cases e : (m.slot i t).bind (·.B) with
    | none => exact l
    | some B =>
      simp only [e, Option.elim] at st ⊢
      split_ifs at st ⊢; swap; · exact l
      refine l.keep (owner_back slot_same fun k B' a u h => ?_) rfl st
      obtain ⟨s', y, f', h', e1, e2, e3, e4⟩ := Memory.at'_eq.1 h
      obtain ⟨s'', d⟩ := Option.isSome_iff_exists.1 (g.chain.fixed e3).1
      exact Memory.at'_eq.2 ⟨s', y, f', h', d.trans (((g.grows st).bound _ _ _ d).symm.trans e1), e2, e3, e4⟩
  case fix i B a =>
    split; swap; · exact no _ l
    rename_i u e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨t, e1, y, e2, b, e3, h, e4, rfl⟩ := e
    split_ifs with c; swap; · exact no _ l
    let mem (v : Digest) := m.put i B a { m.tries i B a with fixed := some (b, v) }
    have st (v) : Step P m (mem v) := .fix v e1 e2 e3 e4 c.1 c.2
    have new (v) : (mem v).at' i B a = _ := Memory.at'_eq.2 ⟨t, y, (b, v), h, e1, e2, by simp [mem, Memory.put_tries], e4, rfl⟩
    have none : m.at' i B a = none := by simp [Memory.at', c.2]
    have old {v k B' a' u} (e : (mem v).at' k B' a' = some u) : (k = i ∧ B' = B ∧ a' = a) ∨ m.at' k B' a' = some u := by
      obtain ⟨s', y', f', h', d1, d2, d3, d4⟩ := Memory.at'_eq.1 e
      rw [Memory.put_tries] at d3; split_ifs at d3 with q; exacts [.inl q, .inr (Memory.at'_eq.2 ⟨s', y', f', h', d1, d2, d3, d4⟩)]
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P (mem a.1.1) s w) ?_ (by
      rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, rfl, e⟩; exact ⟨rfl, rfl, rfl, fun _ => e⟩)
    refine j.bind (st_nonce _ _ 0 w l) ?_
    rintro n _ w ⟨rfl, l⟩
    refine j.bind (st_pad _ _ 0 w l) ?_
    rintro v _ w ⟨rfl, l⟩
    have lot := j_lot (z := ⟨B.t.c, i, t, .wOpener, ⟨B.rid P, a, 0⟩⟩) (h := h) (st := .w (B.rid P) a i)
      (v := some (0, round14 (Common.image P.T.A n + v.1))) id ((PMF.map_id _).trans (unif_same ..)) (fun _ _ => Falls.put_self ..)
      (handle_eq e4).1.symm mem l st (fun v => .inr ⟨i, B, a, _, new v, rfl, rfl⟩) (fun v p h' o => ?_) (fun _ => rfl) c.1.2 (fun h' o => ?_) ?_
    · have := j.map (f := fun c => ((c.1, c.2.2 + round14 (Common.image P.T.A n + v.1)), U))
        (f' := fun r => let r := r.getD (0, Option.none); ((r.1, (r.2.getD (0 : Digest × Rounded)).2), s, U))
        (post := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P (mem a.1.1) s w) lot fun _ _ _ e => ⟨by rw [e.1]; rfl, rfl, rfl, e.2⟩
      rw [_root_.map_bind] at this
      exact this
    · rcases o with o | ⟨k, B', a', u, b', rfl, rfl⟩
      · exact .inl (.inl o)
      · rcases old b' with ⟨rfl, rfl, rfl⟩ | o
        · cases (new v).symm.trans b'; exact .inr ⟨rfl, rfl⟩
        · exact .inl (.inr ⟨k, B', a', u, o, rfl, rfl⟩)
    · obtain ⟨⟨z, d, d'⟩, -⟩ := g.slots.bound e1
      simpa [Memory.owner, Option.filter, d, d', none, (g.slots.toss d d').1] using owner_some g o
    · have g' := g.step (st 0)
      rintro (⟨k, s', z, a, b⟩ | ⟨k, B', a', u, b, d⟩)
      · exact at'_kind (new 0) b rfl
      · obtain ⟨rfl, rfl, rfl⟩ := at'_inj g'.slots g'.chain ((g.grows (st 0)).at' b) (new 0) d; simp [none] at b
  case ask i B x I msg =>
    split_ifs; swap; · exact no _ l
    exact j.map (Judge.Still.digest less st_up _ _ 0 w l) fun μ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, rfl, e.2.keep (owner_back slot_same
      fun _ _ _ _ v => (at'_many (f := fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) fun _ => rfl).symm.trans v) rfl⟩
  case settle =>
    split_ifs; swap; · exact no _ l
    exact j.ret ⟨rfl, rfl, rfl, l.keep (fun _ _ => id) rfl⟩
  case bare i t =>
    split; swap; · exact no _ l
    rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
    split_ifs with c; swap; · exact no _ l
    refine j.map (j_bare κ e1 e2 c.2 l) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, rfl, u⟩
    exact ⟨rfl, rfl, rfl, fun st => link_opened g u.1 u.2 (fun _ _ => id) rfl st⟩
  case «unseal» i B a =>
    split; swap; · exact no _ l
    rename_i u h _ e
    by_cases c : ¬ m.opened h ∧ (i ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, i))
    swap; · rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    refine j.bind (j_fetch κ e l) ?_
    rintro ⟨r, U⟩ ⟨_, _⟩ w' ⟨k, rfl, rfl, rfl, u1, u2⟩
    have r' := link_opened g u1 u2 (fun _ _ => by exact id) (by rfl) (.unseal r e c.1 c.2 k)
    cases (m.tries i B a).asked
    · exact j.ret ⟨rfl, rfl, rfl, fun _ => r'⟩
    · rename_i V
      have := j.map (f := Prod.snd) (f' := Prod.snd) (post := fun a b w => a = b.2 ∧ Link P _ b.1 w)
        (j_late (U := U) (.free (V.1.view P) i a r) r') fun _ _ _ e => e.2
      rw [Functor.map_map] at this
      exact j.bind this fun _ _ _ e => j.ret ⟨rfl, rfl, e.1, fun _ => e.2⟩
  case emit i W =>
    split; swap; · exact no _ l
    rename_i t e
    split_ifs with c; swap; · exact no _ l
    exact j.map (j_emit κ e (fun a q => (c.2.2 a q).1) l) fun _ _ _ u => ⟨u.1 ▸ rfl, rfl, u.2.1,
      u.2.2.keep (owner_back slot_same fun _ _ _ _ v => (at'_many (m := m) (j := i) (B := W.toFixed) (I := W.I)
        (f := fun y => { y with sent := true }) fun _ => rfl).symm.trans v) rfl⟩
  case steer i B a o =>
    split; swap; · exact no _ l
    rename_i u h own W _ e _
    split_ifs with c; swap; · exact no _ l
    refine j.bind (j_tests κ _ _ _ _ w l) ?_
    rintro ⟨t, _⟩ ⟨_, _⟩ w' ⟨rfl, rfl, rfl, r⟩
    split_ifs; swap; · exact no _ r
    refine j.bind (j_fetch κ e r) ?_
    rintro ⟨v, _⟩ ⟨_, _⟩ w' ⟨k, rfl, rfl, rfl, u1, u2⟩
    have r' := link_opened g u1 u2 (fun _ _ => by exact id) (by rfl) (.fetch v e c.1 k)
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, rfl, fun _ => r'⟩
    exact j.map (Judge.Still.steer less st_up _ _ _ 0 w' r') fun _ _ _ q => ⟨q.1 ▸ rfl, q.1 ▸ rfl, rfl, fun st => link_opened g q.2.2.1 q.2.2.2
      (owner_back slot_same fun _ _ _ _ d => (at'_put (m := { m with opener := update m.opener h (some v) }) (by rfl)).symm.trans d) rfl st⟩
  case tell i B a =>
    split; swap; · exact no _ l
    rename_i y e
    split_ifs; swap; · exact no _ l
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w) ?_ (by
      rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, rfl, u⟩
      exact ⟨rfl, rfl, rfl, u.keep
        (owner_back slot_same fun _ _ _ _ d => (at'_put (m := m) (y := { m.tries i B a with told := true }) rfl).symm.trans d) rfl⟩)
    refine j.bind (st_value _ _ 0 w l) ?_
    rintro v _ w ⟨rfl, l⟩
    exact j.map (st_pad _ _ 0 w l) fun _ _ _ u => ⟨u.1 ▸ rfl, rfl, rfl, u.2⟩
  case close i B a v' =>
    split; swap; · exact no _ l
    rename_i y l' e _
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w) ?_
      fun _ _ _ u => ⟨u.1 ▸ rfl, rfl, by rw [u.2.1, u.2.2.1], fun st => u.2.2.1 ▸ u.2.2.2.keep ?_ ?_ st⟩
    · refine j.bind (st_response _ _ _ _ 0 w l) ?_
      rintro z _ w ⟨rfl, l⟩
      refine j.bind (st_pad _ _ 0 w l) ?_
      rintro p _ w ⟨rfl, l⟩
      refine j.bind (st_lock _ _ _ _ 0 w l) ?_
      rintro f _ w ⟨rfl, l⟩
      refine j.bind (st_pad _ _ 0 w l) ?_
      rintro p' _ w ⟨rfl, l⟩
      exact j.ret ⟨rfl, rfl, rfl, l⟩
    · have := owner_back (P := P) (m := m) (m' := m.put i B a { m.tries i B a with closed := some (v', l') }) slot_same
        fun _ _ _ _ d => (at'_put (by rfl)).symm.trans d
      dsimp only [Code.note]; split_ifs <;> exact this
    · dsimp only [Code.note]; split_ifs <;> rfl
  case mark =>
    split_ifs; swap; · exact no _ l
    exact j.ret ⟨rfl, rfl, rfl, l.keep (fun _ _ => id) rfl⟩
  case sync =>
    split; swap; · exact no _ l
    rename_i r i x _ _
    refine (Classical.em _).elim (fun c => ?_) fun c => by rw [if_neg c, if_neg c]; exact no _ l
    rw [if_pos c, if_pos c]
    refine j.ret ⟨rfl, by cases x <;> rfl, rfl, l.keep ?_ ?_⟩ <;> cases x <;> dsimp only [Code.note] <;> (try split_ifs) <;>
      first | rfl | exact fun _ _ => id
  case finish =>
    refine j.ret ⟨rfl, rfl, rfl, l.keep ?_ ?_⟩ <;> dsimp only <;> split_ifs <;> first | rfl | exact fun _ _ => id
end Graupel.Reshare.Moves.Wide.Entry
