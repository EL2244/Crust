import Coordinator.FMarkA
import Coordinator.MarkStmt
import Coordinator.DStands
import Coordinator.DWalk
/-! Notes of answers, at the coordinator. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {D D' N : PhaseCoord} {h h' : PartySlot} {i : Place} {k m lk : Nat} {a c : Bytes} {t t' : Pit} {L L' : Log}
  {hon : Place → Prop} {X : List Place}

/-- c is the open call of kind m, or a call without an answer. -/
def Kind (c : Bytes) (m lk : Nat) : Prop := (m = 1 ∧ ∃ r, c = 7 :: r) ∨ ∃ p r, (m = 2 ∧ c = 8 :: p :: 0 :: r) ∨ (m = 3 ∧ c = 8 :: p :: 1 :: r) ∨
  (m = 4 ∧ c = 8 :: p :: 2 :: lk :: r) ∨ (m = 5 ∧ c = 8 :: p :: 3 :: r) ∨ ∃ g, (m = 6 ∧ c = 11 :: p :: g :: 1 :: r) ∨ c = 11 :: p :: g :: 0 :: r
def Held (s : Sheet) (h : PartySlot) (c a : Bytes) : Prop := a = [] ∧ (c.head? = some 7 → h.late = true) ∨ h.named = true ∨
  Sized (s.S.length - 1) s.f s.n c a.length ∧ (c.head? = some 8 →
  (c[2]? = some 1 → ∃ e, h.ent 1 = some e ∧ e.length = 2 * s.n ∧ encP e = a.take (9 * s.n)) ∧
  (c[2]? = some 2 → ∃ e, h.ent 2 = some e ∧ e.length = s.part ∧ encP e = a.take (lenP s.part)))
def Brands (s : Sheet) (nm : Place → Bool × Bool) (g : Nat) (L : Log) : Prop := ∃ F : Nat → FP → FP, (∀ t, IsPoly (s.f + 1) (F t)) ∧
  ∀ y ∈ L, y.1 < s.S.length ∧ ((nm (s.at y.1)).1 = false → let z := ptP (s.at y.1)
    if y.2.2 = [] then y.2.1.head? = some 7 → (nm (s.at y.1)).2 = true else Sized (s.S.length - 1) s.f s.n y.2.1 y.2.2.length ∧ (g ≤ 6 → y.2.1.head? = some 8 →
      (y.2.1[2]? = some 1 → y.2.2.take (9 * s.n) = encP (tab (2 * s.n) (F · z))) ∧ (y.2.1[2]? = some 2 → ∃ v, y.2.2.take 9 = encP [F 6 z, v])))
def flags (D : PhaseCoord) (i : Place) : Bool × Bool := ((D.partySlot i).named, (D.partySlot i).late)
structure Notes (o : Ops) (s : Sheet) (t : Pit) (L L' : Log) : Prop where
  form : Form o s t
  fam : Fam s t.D
  live : t.D.over = false → t.D.void = false ∧ t.told.getD 2 0 = 0 ∧ (∀ y ∈ L, y.1 < s.S.length ∧ Held s (t.D.partySlot (s.at y.1)) y.2.1 y.2.2) ∧
    ∀ i ∈ s.S, ∀ c, (t.queue i).getLast? = some c → Kind c (t.D.partySlot i).opn (t.D.partySlot i).lk
  dead : t.D.over = true → t.told.getD 2 0 ≠ 0 ∧ Brands s (flags t.D) t.D.chalIx L'
  told : t.told = [] ∨ ∃ N, t.told = report s N ∧ Brands s (flags N) N.chalIx L'
theorem Held.mono (x : Held s h c a) (g : PartySlotGrow h h') : Held s h' c a :=
  have q : ∀ {k e}, h.ent k = some e → h'.ent k = some e := fun z => (g.ent _ (by rw [z]; nofun)).1.trans z
  x.imp (.imp_right fun y z => g.flags.2.1 (y z)) (.imp g.flags.1 (.imp_right fun y z =>
    ⟨fun v => let ⟨e, p, r⟩ := (y z).1 v; ⟨e, q p, r⟩, fun v => let ⟨e, p, r⟩ := (y z).2 v; ⟨e, q p, r⟩⟩))
theorem mk_read {n : Nat} {e : List FP} (z : valsRead n a = some e) : e.length = n ∧ encP e = a := by
  unfold valsRead at z
  split at z
  · next y => exact Option.some.inj z ▸ choose_spec y
  · cases z
attribute [local irreducible] valsRead content unlock slab in
theorem held_answer (x : Kind c m h.lk) : Held s (answer o s D h i m a) c a := by
  unfold answer
  dsimp only
  by_cases ne : a = []
  · refine .inl ⟨ne, fun z => ?_⟩
    rcases x with ⟨rfl, -⟩ | ⟨p, r, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, ⟨-, rfl⟩ | rfl⟩⟩
    · rw [if_pos ne, if_neg (by decide)]
    all_goals cases z
  refine .inr ?_
  rw [if_neg ne]
  rcases x with ⟨rfl, r, rfl⟩ | ⟨p, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨g, ⟨rfl, rfl⟩ | rfl⟩⟩
  · rw [if_pos rfl]
    split
    · next y => exact .inr ⟨y, nofun⟩
    · exact .inl rfl
  · rw [if_neg nofun, if_pos rfl]
    by_cases y : a.length = 16 ∨ a.length = 80
    · exact .inr ⟨y, fun _ => ⟨nofun, nofun⟩⟩
    · exact .inl (congrArg PartySlot.named (if_pos fun z => y z.1))
  · rw [if_neg nofun, if_neg nofun, if_pos rfl]
    split
    · next e z =>
      split
      · next y => exact .inr ⟨y, fun _ => ⟨fun _ => ⟨e, rfl, mk_read z⟩, nofun⟩⟩
      · exact .inl rfl
    · exact .inl rfl
  · rw [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl]
    split
    · next e z =>
      split
      · next y => exact .inr ⟨y, fun _ => ⟨nofun, fun _ => ⟨e, rfl, mk_read z⟩⟩⟩
      · exact .inl rfl
    · exact .inl rfl
  · rw [if_neg nofun, if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl]
    split
    · exact .inl rfl
    · next y => exact .inr ⟨Classical.not_not.1 y, fun _ => ⟨nofun, nofun⟩⟩
  · rw [if_neg nofun, if_neg nofun, if_neg nofun, if_neg nofun, if_neg nofun]
    split
    · next y => exact .inr ⟨y.1, nofun⟩
    · exact .inl rfl
  · exact .inr ⟨trivial, nofun⟩
theorem held_take (ov : D.over = false) (hi : i ∈ s.S) (x : Kind c (D.partySlot i).opn (D.partySlot i).lk) : Held s ((take o s D i a).partySlot i) c a := by
  by_cases nm : (D.partySlot i).named = true
  · rw [take_off (.inr (.inr (.inr nm)))]; exact .inr (.inl nm)
  by_cases op : (D.partySlot i).opn = 0
  · rw [op] at x
    rcases x with x | ⟨p, r, x | x | x | x | ⟨g, x | rfl⟩⟩
    iterate 6 cases x.1
    exact .inr (.inr ⟨trivial, nofun⟩)
  rw [tk_on ov hi rfl op (Bool.eq_false_iff.2 nm), put_self]
  exact held_answer x
theorem kind_call (l : 2 ≤ k ∧ k ≤ 7) (e : k ≤ 6 → m = k) : Kind (callOf s D i k) m (D.partySlot i).lk := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact .inr ⟨_, _, .inl ⟨e (by omega), rfl⟩⟩
  · exact .inr ⟨_, _, .inr (.inl ⟨e (by omega), rfl⟩)⟩
  · exact .inr ⟨_, _, .inr (.inr (.inl ⟨e (by omega), rfl⟩))⟩
  · exact .inr ⟨_, _, .inr (.inr (.inr (.inl ⟨e (by omega), rfl⟩)))⟩
  · exact .inr ⟨_, _, .inr (.inr (.inr (.inr ⟨_, .inl ⟨e (by omega), rfl⟩⟩)))⟩
  · exact .inr ⟨_, _, .inr (.inr (.inr (.inr ⟨_, .inr rfl⟩)))⟩
theorem brands_of (hs : SOk s) (w : Wf o s N) (f : Fam s N) (o1 : On s N 1) (o2 : On s N 2)
    (x : ∀ y ∈ L, y.1 < s.S.length ∧ Held s (N.partySlot (s.at y.1)) y.2.1 y.2.2) : Brands s (flags N) N.chalIx L := by
  have q := fun y m (a : y.2.2 ≠ []) (b : (N.partySlot (s.at y.1)).named = false) => ((x y m).2.resolve_left fun z => a z.1).resolve_left (by rw [b]; nofun)
  have q0 : ∀ y ∈ L, (N.partySlot (s.at y.1)).named = false → ∀ p : Prop, (y.2.2 ≠ [] → p) →
      if y.2.2 = [] then y.2.1.head? = some 7 → (N.partySlot (s.at y.1)).late = true else p := fun y m b p k => by
    split
    case isFalse a => exact k a
    next a =>
    rcases (x y m).2 with z | z | z
    · exact z.2
    · rw [b] at z; cases z
    · intro v
      obtain ⟨r, v⟩ := List.head?_eq_some_iff.1 v
      rw [v, a] at z
      exact absurd (show 0 = _ + 109 from z.1) (by omega)
  by_cases g : N.chalIx ≤ 6
  case neg => exact ⟨_, fun _ => IsPoly.zero _, fun y m => ⟨(x y m).1, fun b => q0 y m b _ fun a => ⟨(q y m a b).1, fun z => absurd z g⟩⟩⟩
  obtain ⟨⟨c1, e1⟩, c2, e2⟩ := (known_two hs.n.1 w g).imp Option.ne_none_iff_exists'.1 Option.ne_none_iff_exists'.1
  obtain ⟨g1, p1, rfl⟩ := f _ _ e1
  obtain ⟨g2, p2, rfl⟩ := f _ _ e2
  have n3 := hs.n.2.1
  refine ⟨fun t => if t = 6 then g2 0 else g1 t, fun t => by dsimp only; split; exact p2 _; exact p1 _,
    fun y m => ⟨(x y m).1, fun b => q0 y m b _ fun a => ⟨(q y m a b).1, fun _ z => ⟨fun v => ?_, fun v => ?_⟩⟩⟩⟩
  · obtain ⟨e, r1, r2, r3⟩ := ((q y m a b).2 z).1 v
    have u := o1 _ e1 _ ((at_mem hs).2 (x y m).1) b e r1
    rw [List.take_of_length_le (show e.length ≤ s.len 1 from Nat.le_of_eq r2)] at u
    rw [← r3, u]
    exact congrArg encP (tab_ext.2 fun t (l : t < 2 * s.n) => by dsimp only; rw [if_neg (by omega)])
  · obtain ⟨e, r1, r2, r3⟩ := ((q y m a b).2 z).2 v
    have u := o2 _ e2 _ ((at_mem hs).2 (x y m).1) b e r1
    have l : 11 ≤ s.part := Nat.le_add_right ..
    match e, r2, r3, u with
    | [], r2, _, _ | [_], r2, _, _ => exact absurd r2 (by simp only [List.length_cons, List.length_nil]; omega)
    | e0 :: v :: r, _, r3, u =>
      cases (List.cons.inj u).1
      refine ⟨v, ?_⟩
      rw [show y.2.2.take 9 = (y.2.2.take (lenP s.part)).take 9 by rw [List.take_take, Nat.min_eq_left (by unfold lenP; omega)], ← r3]
      exact (List.take_left' (length_le ..)).trans (List.append_nil _).symm
theorem notes_start {P} : Notes o s (.start s P) [] [] :=
  ⟨form_start, nofun, fun _ => ⟨rfl, rfl, nofun, fun i hi c e => by
    rw [show (Pit.start s P).queue i = [reqB s] from if_pos hi] at e; cases e; exact .inl ⟨rfl, _, rfl⟩⟩, nofun, .inl rfl⟩
theorem notes_take (hs : SOk s) (U : Setup) (x : Notes o s t L L') (hk : k < s.S.length) (ba : IsBytes a) :
    Notes o s { t with D := take o s t.D (s.at k) a, queue := upd t.queue (s.at k) [] } ((t.queue (s.at k)).getLast?.toList.map (k, ·, a) ++ L) L' := by
  have hi := (at_mem hs).2 hk
  obtain ⟨f, g, -⟩ := form_move (U := U) (hon := fun _ => False) (X := []) (r := { t with D := take o s t.D (s.at k) a }) hs x.form
    (.inr (.inl ⟨_, a, ⟨rfl, ⟨rfl, rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl⟩⟩, .inl ⟨id, ba, rfl⟩⟩))
  obtain ⟨h', y, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := s.at k) (a := a)
  have ov : (take o s t.D (s.at k) a).over = t.D.over := by rw [y]; rfl
  refine ⟨⟨f.wf, f.quiet, fun u n => (th_off _ _ fun e : u = s.at k => n (e ▸ hi)).trans (f.off u n), f.told, f.lates⟩, by rw [y]; exact x.fam, fun v => ?_,
    fun v => ?_, x.told⟩
  · obtain ⟨a1, a2, a3, a4⟩ := x.live (ov ▸ v)
    refine ⟨by rw [y]; exact a1, a2, fun z m => (List.mem_append.1 m).elim (fun m => ?_) fun m => (a3 z m).imp_right (·.mono (g.partySlot _)), fun u hu c e => ?_⟩
    · obtain ⟨c, p, rfl⟩ := List.mem_map.1 m
      exact ⟨hk, held_take (ov ▸ v) hi (a4 _ hi c (Option.mem_toList.1 p))⟩
    · dsimp only at e ⊢
      by_cases n : u = s.at k
      · rw [n, th_upd] at e; cases e
      · rw [th_off _ _ n] at e
        rw [y, put_ne n]
        exact a4 u hu c e
  · dsimp only at v ⊢
    rw [take_off (.inl (ov ▸ v))]
    exact x.dead (ov ▸ v)
theorem mk_waved (hs : SOk s) (f : Form o s t) (y : Octets) : ∃ late N lk, Waved o s X t (t.move o U s hon X (.next y)) late N lk := by
  generalize hl : decide (y.nat.headD 0 = 1) = late
  have how : t.D.over = true ∧ next o s t.D late = t.D ∨ t.D.over = false ∧ Acted s (mark s (think o s t.D) late) (next o s t.D late) late := by
    rw [next_eq]; split
    · next v => exact .inl ⟨v, rfl⟩
    · next v => exact .inr ⟨Bool.eq_false_iff.2 v, acted ((mid_facts f.wf f.quiet).2.2.2.2.1.trans (Bool.eq_false_iff.2 v))⟩
  have out : ∀ i, ((next o s t.D late).partySlot i).out ≠ 1 ∧ (((next o s t.D late).partySlot i).out = 4 → ((next o s t.D late).partySlot i).ent 2 = none) ∧
      (i ∉ s.S → ((next o s t.D late).partySlot i).out = 0) := fun i => how.elim (fun v => by rw [v.2, f.quiet i]; exact ⟨nofun, nofun, fun _ => rfl⟩)
    fun v => v.2.out (mid_facts f.wf f.quiet).2.2.2.1 i
  obtain ⟨lk, e⟩ := move_next (o := o) (U := U) (hon := hon) (X := X) hs t y (by rw [hl]; exact fun i => (out i).1)
  rw [hl] at e
  refine ⟨late, next o s t.D late, lk, ?_⟩
  rw [e]
  exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, ⟨rfl, rfl, fun z => ⟨(Bool.and_eq_true_iff.1 z).1, fun v =>
    (of_decide_eq_true (Bool.and_eq_true_iff.1 z).2).resolve_right (by rw [v]; nofun)⟩⟩, how, fun i => (out i).2⟩
theorem notes_wave (hs : SOk s) (x : Notes o s t L L') (y : Octets) :
    Notes o s (t.move o U s hon X (.next y)) L (if t.told.getD 2 0 = 0 then L else L') := by
  obtain ⟨late, N, lk, e⟩ := mk_waved (U := U) (hon := hon) (X := X) hs x.form y
  generalize t.move o U s hon X (.next y) = r at e
  obtain ⟨f, g, -⟩ := form_move (U := U) (hon := hon) hs x.form (.inr (.inr ⟨_, _, _, e⟩))
  obtain ⟨wN, gN, -⟩ := e.mid hs x.form
  have gl : r.D.over = N.over ∧ r.D.chalIx = N.chalIx ∧ r.D.void = N.void ∧ r.D.C = N.C := by rw [e.D.1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have nm : (flags r.D) = (flags N) := funext fun i => by
    obtain ⟨_, _, z, -⟩ := act_dialed (s := s) (D := N) lk i
    rw [flags, e.D.1, z]; rfl
  have tl : r.told.getD 2 0 = N.over.toNat := by rw [e.D.2.2]; exact report_head.2.2.1
  have fin : ∀ Z, Fam s N → Brands s (flags N) N.chalIx Z → (N.over = false → N.void = false ∧ t.D.over = false ∧
      ∀ i ∈ s.S, ∀ c, (r.queue i).getLast? = some c → Kind c (r.D.partySlot i).opn (r.D.partySlot i).lk) → Notes o s r L Z := fun Z a b d =>
    ⟨f, fun k c z => a k c (gl.2.2.2 ▸ z), fun v => have v := gl.1.symm.trans v
      ⟨gl.2.2.1.trans (d v).1, by rw [tl, v]; rfl, fun z m => ((x.live (d v).2.1).2.2.1 z m).imp_right (·.mono (g.partySlot _)), (d v).2.2⟩,
      fun v => ⟨by rw [tl, ← gl.1, v]; nofun, by rw [nm, gl.2.1]; exact b⟩, .inr ⟨N, e.D.2.2, b⟩⟩
  rcases e.how with ⟨v, rfl⟩ | ⟨ov, ac⟩
  · rw [if_neg (x.dead v).1]
    exact fin _ x.fam (x.dead v).2 fun z => nomatch v.symm.trans z
  obtain ⟨a1, a2, a3, a4⟩ := x.live ov
  obtain ⟨b1, b2, b3⟩ := think_on hs.n.1 x.form.wf a1 x.fam
  have li := lite_act (K := fun _ => False) ac
  obtain ⟨-, -, -, qE, -, -, -, aE⟩ := mid_facts (late := late) x.form.wf x.form.quiet
  rw [if_pos a2]
  refine fin _ (li.fam b1) (brands_of hs wN (li.fam b1) (b2.lite li (.inl rfl) id) (b3.lite li (.inr rfl) id)
    fun z m => (a3 z m).imp_right (·.mono (gN.partySlot _))) fun v => ⟨?_, ov, fun i hi c z => ?_⟩
  · refine Bool.eq_false_iff.2 fun z => nomatch v.symm.trans (ac.ends (.inl (.inl ?_)))
    rw [ac.same.1] at z
    exact z
  obtain ⟨_, _, si, sy, -⟩ := act_dialed (s := s) (D := N) lk i
  rw [← e.D.1] at si
  rw [e.queue, if_pos hi] at z
  have go : 2 ≤ (N.partySlot i).out ∧ (N.partySlot i).out ≤ 7 → ((N.partySlot i).out ≤ 6 → (N.partySlot i).opn = (N.partySlot i).out) →
      Kind c (r.D.partySlot i).opn (r.D.partySlot i).lk := fun p q => by
    rw [wk_some (by omega), List.getLast?_concat] at z
    cases z
    exact kind_call p fun u => by rw [si]; exact q u
  have tn := ac.turn i hi
  have q0 := qE i
  have q1 := (aE i).1
  generalize N.partySlot i = h' at tn si sy z go
  cases tn with
  | stay =>
    rw [q0] at z sy
    rw [si, sy nofun]
    dsimp only
    rw [q1.1, q1.2.2.2.2.1]
    exact a4 i hi c ((congrArg List.getLast? (List.append_nil _)).symm.trans z)
  | ring => exact go ((act_two _).imp_right fun u => Nat.le_trans u (by decide)) fun _ => rfl
  | ask => exact go ⟨by show 2 ≤ 6; decide, by show 6 ≤ 7; decide⟩ fun _ => rfl
  | give => exact go ⟨by show 2 ≤ 7; decide, Nat.le_refl 7⟩ fun u => absurd (show 7 ≤ 6 from u) (by decide)
  | shut u => cases v.symm.trans u
end Threshold.Moulin.Out.F
