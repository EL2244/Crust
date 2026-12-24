import Twins.RunsLogs
/-! Order. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' : L T}
theorem Keys.mono {ev} (k : S.Keys D) (h : Free ev D') (s : D <:+ D') : S.Keys D' :=
  ⟨k.inj, fun d => run_mono (h.get_mono s) (k.key d), fun _ hp => s.subset (k.cst hp)⟩
theorem parse_cell (k : S.Keys D) {e c} (h : S.cell e = some c) : S.parse c = some e := by
  have x : ∃ e, S.cell e = some c := ⟨e, h⟩
  unfold parse; rw [dif_pos x, k.inj _ _ _ x.choose_spec h]
theorem cell_parse {e c} (h : S.parse c = some e) : S.cell e = some c := by
  unfold parse at h; split_ifs at h with x
  cases h; exact x.choose_spec
theorem cls_parse {e c} (h : S.parse c = some e) : S.cls c = e.cls := by simp [cls, h]
theorem cls_free (e : Ent T) : e.cls ≠ .free := by cases e <;> simp [Ent.cls]
theorem freeClash (h : Free S.Ev D) : Free S.Clash D := h.mono fun _ _ _ e => .inl e
theorem freeLate (h : Free S.Ev D) : Free S.LatePair D := h.mono fun _ _ _ e => .inr (.inr (.inl e))
theorem uniq (h : Free S.Clash D) {p q} (a : p ∈ D) (b : q ∈ D) (f : S.cls p.1 ≠ .free) (c : S.cls p.1 = S.cls q.1)
    (g : S.dg p.2 = S.dg q.2) : p = q := by
  rcases h.tri a b with e | e | e
  · exact e
  · exact absurd (.inl ⟨p, e, c ▸ f, c, g⟩) (h.at (c := q.1) (v := q.2) b)
  · exact absurd (.inl ⟨q, e, f, c.symm, g.symm⟩) (h.at (c := p.1) (v := p.2) a)
theorem find_some {x e v} (h : S.find D x = some (e, v)) :
    ∃ c, (c, v) ∈ D ∧ S.parse c = some e ∧ x = (e.cls, S.dg v) := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    unfold find at h; split_ifs at h with i
    · obtain ⟨e', a, b⟩ := Option.map_eq_some_iff.1 h
      cases b; exact ⟨p.1, List.mem_cons_self, a, by rw [← i, cls_parse a]⟩
    · obtain ⟨c, a, b⟩ := ih h; exact ⟨c, List.mem_cons_of_mem _ a, b⟩
theorem find_mem (h : Free S.Clash D) {c v e} (m : (c, v) ∈ D) (p : S.parse c = some e) :
    S.find D (e.cls, S.dg v) = some (e, v) := by
  induction D with
  | nil => cases m
  | cons q D ih =>
    unfold find; split_ifs with i
    · obtain ⟨i1, i2⟩ := Prod.mk.inj i
      have := uniq h m List.mem_cons_self (cls_parse p ▸ cls_free e) (by rw [cls_parse p, i1]) i2.symm
      subst this; simp [p]
    · refine ih h.tail ((List.mem_cons.1 m).resolve_left fun e => i ?_)
      subst e; rw [cls_parse p]

/-- f' answers as f on a set X of names that is closed under look-ups -/
structure Agree (S : Sys T) (f f' : Look T) (X : Name T → Prop) : Prop where
  eq : ∀ x, X x → f' x = f x
  cl : ∀ x e v, X x → f x = some (e, v) → x.1 = e.cls ∧ ∀ y, S.Arm f e y → X y
namespace Agree
variable {f f' : Look T} {X : Name T → Prop} (A : S.Agree f f' X)
include A
theorem cap {d r} (h : X (.root d, r)) : cap f' d r = cap f d r := by unfold Sys.cap; rw [A.eq _ h]
theorem padName {m g} (h : X (.fc, g)) : S.padName f' m g = S.padName f m g := by
  unfold Sys.padName; rw [A.eq _ h]
theorem pm {d n p m} (h : ∀ y, S.Arm f (.step d n p m) y → X y) : pm f' d n p = pm f d n p := by
  cases n with
  | zero => rfl
  | succ n => simp only [Sys.pm]; rw [A.eq _ (h _ (.inl ⟨n, rfl, rfl⟩))]
theorem tree {d bs g} (h : X (.node d bs.length, g)) : S.tree f' d bs g = S.tree f d bs g := by
  induction bs generalizing g with
  | nil => unfold Sys.tree; rw [A.eq (.node d 0, g) h]
  | cons b bs ih =>
    unfold Sys.tree; rw [A.eq (.node d (bs.length + 1), g) h]
    split
    · rename_i e
      obtain ⟨c, k⟩ := A.cl _ _ _ h e
      simp only [Ent.cls, List.length_cons, Cls.node.injEq, Nat.add_right_cancel_iff] at c
      obtain ⟨rfl, rfl⟩ := c
      exact ih (k _ (by cases b <;> simp [Arm]))
    · rfl
theorem chn {B d} {s s' : ℕ → T.G → T.M → B}
    (hs : ∀ n p m, (∀ y, S.Arm f (.step d n p m) y → X y) → s' n p m = s n p m) {n g}
    (h : ∀ k, n = k + 1 → X (.step d k, g)) : chn f' d s' n g = chn f d s n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    unfold Sys.chn; rw [A.eq _ (h n rfl)]
    split
    · rename_i e
      obtain ⟨c, k⟩ := A.cl _ _ _ (h n rfl) e
      simp only [Ent.cls, Cls.step.injEq] at c
      obtain ⟨rfl, rfl⟩ := c
      rw [hs _ _ _ k, ih fun j e => k _ (.inl ⟨j, e, rfl⟩)]
    · rfl
theorem sideP (d n p m) (h : ∀ y, S.Arm f (.step (.inl d) n p m) y → X y) :
    S.sideP f' d n p m = S.sideP f d n p m := by
  unfold Sys.sideP
  congr 1
  · split_ifs with e
    · rw [A.eq _ (h _ (.inr (.inl ⟨e, .inl rfl⟩)))]
    · rfl
  · funext x
    split_ifs with e
    · cases r : S.rt d n m with
      | none => rfl
      | some r' =>
        simp only [Option.bind_some, A.cap (h _ (.inr (.inr ⟨r', r, .inl rfl⟩)))]
        cases g : (Sys.cap f d r')[x.1]? with
        | none => rfl
        | some g' =>
          simp only [Option.map_some, Option.getD_some]
          exact A.tree (h _ (.inr (.inr ⟨r', r, .inr ⟨g', List.mem_of_getElem? g, by rw [e]⟩⟩)))
    · rfl
theorem sideH (d n p m) (h : ∀ y, S.Arm f (.step (.inl d) n p m) y → X y) :
    S.sideH f' n p m = S.sideH f n p m := by
  unfold Sys.sideH
  split_ifs with e
  · split
    · rename_i x; rw [A.eq _ (h _ (.inr (.inl ⟨e, .inr ⟨_, x, rfl⟩⟩)))]
    · rfl
  · rfl
theorem sideF (d n p m) (h : ∀ y, S.Arm f (.step (.inr d) n p m) y → X y) :
    S.sideF f' d n p m = S.sideF f d n p m := by
  unfold Sys.sideF
  congr 1
  · rw [A.pm h]
    refine List.map_congr_left fun k hk => ?_
    unfold kidRd
    rw [A.chn (A.sideH _) fun j e => h _ (.inr (.inl ⟨k, hk, by cases e; rfl⟩))]
  · cases r : S.pd d n m with
    | none => rfl
    | some g =>
      simp only [Option.bind_some, A.padName (h _ (.inr (.inr ⟨g, r, .inl rfl⟩)))]
      cases a : S.padName f m g with
      | none => rfl
      | some a' => simp only [Option.bind_some, A.eq _ (h _ (.inr (.inr ⟨g, r, .inr ⟨a', a, rfl⟩⟩)))]
theorem arm {e} (h : ∀ y, S.Arm f e y → X y) : S.Arm f' e = S.Arm f e := by
  funext x
  cases e with
  | step d n p m =>
    cases d with
    | inl d =>
      simp only [Arm]; congr 2
      refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
      rw [A.cap (h _ (.inr (.inr ⟨r, hr, .inl rfl⟩)))]
    | inr d =>
      simp only [Arm]; rw [A.pm h]; congr 2
      refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
      rw [A.padName (h _ (.inr (.inr ⟨r, hr, .inl rfl⟩)))]
  | _ => rfl
theorem bad {e} (h : ∀ y, S.Arm f e y → X y) : S.Bad f' e = S.Bad f e := by
  funext v
  cases e with
  | step d n p m =>
    cases d with
    | inl d => simp only [Bad]; rw [A.chn (A.sideP d) fun j e => h _ (.inl ⟨j, e, rfl⟩), A.sideP _ _ _ _ h]
    | inr d => simp only [Bad]; rw [A.chn (A.sideF d) fun j e => h _ (.inl ⟨j, e, rfl⟩), A.sideF _ _ _ _ h]
  | _ => rfl
end Agree

/-- no entry names its own class -/
theorem arm_ne {f e x} (h : S.Arm f e x) : x.1 ≠ e.cls := by
  cases e with
  | step d n p m =>
    cases d with
    | inl d => rcases h with ⟨k, rfl, rfl⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ <;> simp [Ent.cls]
    | inr d => rcases h with ⟨k, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ <;> simp [Ent.cls]
  | node d i l r => rcases h with rfl | rfl <;> simp [Ent.cls]
  | _ => exact h.elim
theorem closed {x e v} (h : S.find D x = some (e, v)) : x.1 = e.cls ∧ ∀ y, S.Arm (S.find D) e y → S.Armed D y := by
  obtain ⟨c, a, b, rfl⟩ := find_some h
  exact ⟨rfl, fun y hy => ⟨_, a, e, b, hy⟩⟩
theorem Agree.armed {X} (A : S.Agree (S.find D) (S.find D') X) (s : D ⊆ D') (i : ∀ x, S.Armed D x → X x) {x}
    (h : S.Armed D x) : S.Armed D' x := by
  obtain ⟨p, a, e, b, c⟩ := h
  exact ⟨p, s a, e, b, by rw [A.arm fun y hy => i _ ⟨p, a, e, b, hy⟩]; exact c⟩
theorem agree_ext (h : Free S.Clash D') (s : D <:+ D') : S.Agree (S.find D) (S.find D') (S.Armed D) := by
  obtain ⟨E, rfl⟩ := s
  induction E with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ _ => closed⟩
  | cons p E ih =>
    refine ⟨fun x hx => ?_, fun _ _ _ _ => closed⟩
    rw [← (ih h.tail).eq x hx]
    refine if_neg fun e => h.2.1 (.inr (.inl ?_))
    rw [e]; exact (ih h.tail).armed (List.subset_append_right _ _) (fun _ => id) hx
theorem armed_mono (h : Free S.Clash D') (s : D <:+ D') {x} (a : S.Armed D x) : S.Armed D' x :=
  (agree_ext h s).armed s.subset (fun _ => id) a
/-- look-ups from a logged entry give on any later log what they gave at its call -/
theorem agree_at (h : Free S.Clash D) {c v e} (m : (c, v) ∈ D) (p : S.parse c = some e) :
    S.Agree (S.find (older D c)) (S.find D) fun x => S.Armed (older D c) x ∨ S.Arm (S.find (older D c)) e x := by
  have s := older_cons (h.get m)
  have A : S.Agree (S.find (older D c)) (S.find ((c, v) :: older D c))
      fun x => S.Armed (older D c) x ∨ S.Arm (S.find (older D c)) e x := by
    refine ⟨fun x hx => if_neg fun i => ?_, fun _ _ _ _ a => ⟨(closed a).1, fun y hy => .inl ((closed a).2 y hy)⟩⟩
    rcases hx with hx | hx
    · exact h.at m (.inr (.inl (i ▸ hx)))
    · exact arm_ne hx (by rw [← i, cls_parse p])
  refine ⟨fun x hx => ?_, A.cl⟩
  rw [← A.eq x hx]
  refine (agree_ext h s).eq x ?_
  rcases hx with hx | hx
  · exact A.armed (List.subset_cons_self _ _) (fun _ => .inl) hx
  · exact ⟨_, List.mem_cons_self, e, p, by rw [A.arm fun _ => .inr]; exact hx⟩
theorem named_older (h : Free S.Clash D) {c v e c' v' e'} (m : (c, v) ∈ D) (p : S.parse c = some e)
    (m' : (c', v') ∈ D) (p' : S.parse c' = some e') (a : S.Arm (S.find D) e (e'.cls, S.dg v')) :
    (c', v') ∈ older D c := by
  have A := agree_at h m p
  rw [A.arm fun _ => .inr] at a
  have := A.eq _ (.inr a)
  rw [find_mem h m' p'] at this
  obtain ⟨c'', x, y, -⟩ := find_some this.symm
  rwa [Option.some.inj ((cell_parse p').symm.trans (cell_parse y))]
/-- no coin is bad for the reading on the present log -/
theorem not_bad (h : Free S.Ev D) {c v e} (m : (c, v) ∈ D) (p : S.parse c = some e) : ¬ S.Bad (S.find D) e v := by
  rw [(agree_at (freeClash h) m p).bad fun _ => .inr]
  exact fun b => h.at m (.inr (.inl ⟨e, p, b⟩))
theorem rec_older (H : S.Sound) (h : Free S.LatePair D) {z v i R} (m : (z, v) ∈ D) (p : S.parse z = some (.rcd i R))
    (t : ∀ q ∈ S.pairs i R, ∃ w ∈ get D q.1, S.ok q.2 w) : ∀ q ∈ S.pairs i R, (get (older D z) q.1).isSome := by
  cases l : (S.pairs i R).find? fun q => get (older D z) q.1 = none with
  | none => intro q hq; simpa [Option.isSome_iff_ne_none] using List.find?_eq_none.1 l q hq
  | some q =>
    exfalso
    have q1 := List.mem_of_find?_eq_some l
    have q2 : get (older D z) q.1 = none := by simpa using List.find?_some l
    obtain ⟨w, a, b⟩ := t q q1
    rcases h.tri m (get_mem a) with e | e | e
    · exact H.norec i R q q1 (by cases e; exact cell_parse p)
    · refine h.at (get_mem a) ⟨_, e, q.2, ?_, b⟩
      simp only [late, p]
      rw [← h.older_eq (older_suffix D q.1) e]; exact l
    · exact get_none q2 w e
end LazyTwins.Sys
