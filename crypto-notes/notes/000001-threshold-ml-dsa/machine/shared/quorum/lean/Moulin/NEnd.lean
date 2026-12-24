import Moulin.Heard
import Moulin.JSim
import Model.PH.Names
/-! The last calls in the game and in the model. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {L u : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow}
  {t : RWorld K} {b b' : BK} {gs : List (Option SP)} {fs : List (Id × File)} {R : Option SP → Lang.Store → Prop}

theorem cut_get {v : Bytes} : ∀ {l : List Bytes} {i : Nat}, l[i]? = some v → (∀ a ∈ l, a.length = 64) → (l.flatten.drop (64 * i)).take 64 = v
  | a :: l, 0, e, h => by cases e; exact List.take_left' (h _ List.mem_cons_self)
  | a :: l, i + 1, e, h => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h _ List.mem_cons_self)]
    exact cut_get e fun a m => h a (List.mem_cons_of_mem _ m)
theorem keyTo_file {p : Party} {x : File} (h : FileOk W p x) {l : Fin 128} (lt : l.val < (comAt W p.1).N) (ne : l ≠ p.2) :
    keyTo (fileSec W p x) l = x.pk (oldId l) := by
  rw [keyTo, fileSec, ← List.drop_drop, List.drop_left' (by rw [length_body, h.share.1, h.share.2]; rfl), List.flatMap_def]
  refine cut_get (by simp [lt, ne]) fun a m => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
  split
  · next c => exact (h.pk j c.1 c.2).1
  · exact List.length_replicate
/-- The stored share that the game loads, and its disk in the model. -/
structure Loads (W : Num → Com) (U : Setup) (t : RWorld K) (b : BK) (p : Id) (inp : Bytes) (x : File) (d : RDisk) : Prop where
  hon : Honest W p
  ok : FileOk W (party p) x
  name : bytesOf x.name = inp.take 64 ∧ yAt inp 0 = x.name
  find : (t.disk (party p)).find? (·.name = x.name) = some d
  box : DiskBox U b (party p) d x
theorem loads (h : Rel U E W Ω R w s t b gs fs u) (hW : ∀ d, (W d).Fit) {p : Id} {inp : Bytes} (bi : IsBytes inp) {z : Bytes × Bytes}
    (h2 : w.input W p .batch 0 inp = some z) : ∃ x d, Loads W U t b p inp x d ∧ z = (filePub W (party p) x, fileSec W (party p) x) := by
  have hon : Honest W p := by
    obtain ⟨y, a, -⟩ := Option.map_eq_some_iff.1 h2
    have m := (List.mem_filter.1 (List.mem_of_find?_eq_some a)).1
    have e := List.find?_some a
    rw [h.files.1] at m
    obtain ⟨v, v1, rfl⟩ := List.mem_map.1 m
    exact of_decide_eq_true e ▸ (h.files.2 v v1).1
  obtain ⟨file, f0, f1, f2, -⟩ := st_input_given [] hW hon h.files.1 h2
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (f2.2 (.inl rfl))
  have fd := (f1 x rfl).1
  have nm := List.find?_some fd
  replace nm : bytesOf x.name = inp.take 64 := of_decide_eq_true nm
  have l := congrArg List.length nm
  rw [length_bytesOf, List.length_take] at l
  obtain ⟨d, d1, d2⟩ := st_find_zip (R := fun d (v : Id × File) => DiskBox U b (party p) d v.2) (y := (p, x))
    (p := fun d : RDisk => decide (d.name = x.name)) (fun d v r k => decide_eq_true (by rw [← r.same.1, of_decide_eq_true k]; exact nm))
    (fun d r => decide_eq_true r.same.1) (h.disk p hon).1 (h.disk p hon).2 fd
  exact ⟨x, d, ⟨hon, (h.files.2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some fd)).1).2,
    ⟨nm, bytesOf_inj ((bytes_yAt bi (by omega)).trans nm.symm)⟩, d1, d2⟩, (Option.some.inj f0).symm⟩
theorem Loads.ask {p inp x d y} {Q : RAns K → BK → Prop} (h : Loads W (setup W hW) t b p inp x d) (g : Good Ω b')
    (k : Yields L Ω (hearOn agrees (cmtOf (W p.1) p.1) p.1 (oldId (party p).2) x.name d.pk y) b' Q) : ∃ a b'',
      Gives Ω ((rctrl (setup W hW) L.cap E L.n false t (.hear (party p) x.name y)).via (boxP codec L.k L.r) b') ((a, t), b'') ∧
      Grows b' b'' ∧ Good Ω b'' ∧ Q a b'' := by
  obtain ⟨_, b'', h1, h2, h3, a, rfl, h4⟩ := (k.map (f := (·, t)) (Q := fun r b' => ∃ a, r = (a, t) ∧ Q a b') fun a _ _ q => ⟨a, rfl, q⟩).run g
  have cm : (setup W hW).com (party p).1 = cmtOf (W p.1) p.1 := st_com_at p.1
  have pv := st_party_val hW h.hon.1
  have hp : (party p).2.val < (cmtOf (W p.1) p.1).N ∧ (cmtOf (W p.1) p.1).cor (party p).2 = false :=
    ⟨pv.symm ▸ h.hon.1, decide_eq_false (pv.symm ▸ h.hon.2)⟩
  refine ⟨a, b'', ?_, h2, h3, h4⟩
  show Gives Ω ((rstep (setup W hW) L.cap E L.n false t (.hear (party p) x.name y)).via _ b') _
  simp only [rstep, rhear, rhearBy, h.find, cm, if_pos hp]
  exact h1
theorem Loads.keys {p inp x d} (h : Loads W (setup W hW) t b p inp x d) (g : Ext b b') :
    ∀ l ∈ fellows (cmtOf (W p.1) p.1) (oldId (party p).2), At b' (d.pk l) (x.pk l) := fun l hl => by
  obtain ⟨j, rfl, a, c⟩ := SR.fellow hl
  exact (h.box.pk j ((st_com_at (hW := hW) p.1).symm ▸ a) c).ext g

/-- The store holds the two calls that give the fingerprint v of the key k. -/
def Asked (b : BK) (k : Bytes) (name : Y) (i j : Place) (v : Bytes) : Prop := ∃ x y : Big,
  look b.1.ro (.key k (.run name (lo i j) (hi i j))) = some x ∧ look b.1.ro (.key (x.take 64) (.rkHash name (lo i j) (hi i j))) = some y ∧
    v = y.take 64
theorem Asked.ext {k name i j v} (h : Asked b k name i j v) (g : Ext b b') : Asked b' k name i j v :=
  let ⟨x, y, a, c, d⟩ := h; ⟨x, y, g.ro _ _ a, g.ro _ _ c, d⟩
theorem Asked.coll {k k' name i j v v'} (h : Asked b k name i j v) (h' : Asked b k' name j i v') (z : v = v') (ne : k ≠ k') :
    Coll b.1.ro := by
  obtain ⟨x, y, a, c, d⟩ := h
  obtain ⟨x', y', a', c', d'⟩ := h'
  by_cases e : x.take 64 = x'.take 64
  · exact ⟨_, _, _, _, a, a', fun z => ne (by injection z), y_of_take e⟩
  · exact ⟨_, _, _, _, c, c', fun z => e (by injection z), y_of_take (d.symm.trans (z.trans d'))⟩
theorem y_fps (E : Env) {pk : Place → Nat} {ks : Place → Bytes} (name : Y) (me : Place) : ∀ (G : List Place) {b : BK}, (∀ l ∈ G, At b (pk l) (ks l)) →
    Yields L Ω (RO.each (fun l => (RO.runHash (pk l) name me l).map (·.take 64)) G) b fun v b' =>
      v.length = G.length ∧ ∀ e ∈ G.zip v, Asked b' (ks e.1) name me e.1 e.2
  | [], _, _ => .ret ⟨rfl, nofun⟩
  | l :: G, _, h => Yields.bind (P := fun v b' => Asked b' (ks l) name me l v)
      (Yields.map (P := fun v b' => Asked b' (ks l) name me l (v.take 64))
        ((y_derive (E := E) (h l List.mem_cons_self) _).bind fun _ _ _ z =>
          (y_eval z.1 _).mono fun v _ g e => ⟨_, v, g.ext.ro _ _ z.2, e.2, rfl⟩) fun _ _ _ q => q)
      fun _ _ g q => (y_fps E name me G fun a m => (h a (List.mem_cons_of_mem _ m)).ext g.ext).map fun _ _ g' r =>
        ⟨congrArg (· + 1) r.1, List.forall_mem_cons.2 ⟨q.ext g'.ext, r.2⟩⟩
theorem y_row (E : Env) {pk : Place → Nat} {ks : Place → Bytes} (c : Cmt) (d : Nat) (name : Y) {me l : Fin 128} (lt : l.val < c.N) (ne : l ≠ me)
    (h : ∀ l ∈ fellows c (oldId me), At b (pk l) (ks l)) : Yields L Ω (hearOn agrees c d (oldId me) name pk .row) b fun a b' =>
      a ≠ .quiet ∧ Asked b' (ks (oldId l)) name (oldId me) (oldId l) (fpIn c me l a) :=
  (y_fps E name _ _ h).bind fun _ _ g1 q => (y_ro _).map (Q := fun _ _ => True) (fun _ _ _ _ => trivial) |>.bind fun _ _ g2 _ =>
    (y_ro _).map (Q := fun _ _ => True) (fun _ _ _ _ => trivial) |>.bind fun _ _ g3 _ =>
    (v_notes (E := E) (fun a m => (h a m).ext ((g1.trans g2).trans g3).ext) _ _ _).map fun _ _ g4 _ =>
      ⟨nofun, (q.2 _ (SR.cut_zip (SR.mem_fellows lt ne) q.1 fun e m => by
        obtain ⟨_, _, _, _, z⟩ := q.2 e m; rw [z]; simp [Big.take, tab])).ext ((g2.trans g3).trans g4).ext⟩
theorem read_show {c : Com} {me : Nat} {inp : Bytes} {y : Hear} (k : inp[65]? = some 3) (h : hearRead c me inp = some y) :
    ∃ st sl, y = .show st sl ∧ inp.getD 131 0 = st.i.val := by
  unfold hearRead at h
  simp only [k] at h
  split at h
  · cases h
  obtain ⟨st, a, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨st, _, rfl, ?_⟩
  unfold claimRead at a
  split at a
  case isFalse => cases a
  next z =>
  have e := congrArg (·[65]?) (choose_spec z).2.2
  rw [Option.some.inj a] at e
  simp only [encClaim, List.append_assoc, List.cons_append, List.getElem?_cons_succ, List.getElem?_take, List.getElem?_drop] at e
  rw [List.getElem?_append_right (Nat.le_of_eq (length_bytesOf _)), length_bytesOf] at e
  split at e
  · rw [List.getD_eq_getElem?_getD, ← e]; rfl
  · cases e
end Threshold.Moulin
