import Coordinator.CRows
import Model.PH.KeysR
/-! A batch holds the keys of the newest stored share of its name. -/
namespace Threshold.Moulin.Out
open Skel E2E E2E.RO Fields Spec Classical
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {L u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K}
  {b b' : BK} {gs : List (Option SP)} {fs : List (Id × File)} {R : Option SP → Lang.Store → Prop}

def Keyed (W : Num → Com) (U : Setup) (o : Ops) (w : World Lang.Store) (gs : List (Option SP)) (fs : List (Id × File)) (hs : List Nat) : Prop :=
  ∀ h ∈ hs, ∀ Q P, w.procs[h]? = some Q → gs.getD h none = some P → P.hd.kind = .batch → ∃ x, fileAt fs Q.who Q.task.inp = some x ∧
    P.name = some x.name ∧ ∀ j : Fin 128, j.val < (W Q.who.1).N → j.val ≠ Q.who.2 → oldId j ∈ (U.par P.hd).places →
      (after U o P Q.calls).pk (oldId j) = x.pk (oldId j)
/-- The numbers in the model of the first 128 processes of hs. -/
def numbers (hs : List Nat) (s : Shadow) : List Nat := (hs.take 128).filterMap fun h => (s.ix.getD h none).map (·.1)
theorem coll_ext (c : Coll b.1.ro) (g : Ext b b') : Coll b'.1.ro :=
  let ⟨x, y, z, v, a, d, e⟩ := c; ⟨x, y, z, v, g.ro _ _ a, g.ro _ _ d, e⟩
theorem y_stamp (E : Env) {k : Nat} {x : Bytes} (a : At b k x) : Yields L Ω (stamp k) b fun v b' => Asked b' x (fun _ => 0) 0 0 v :=
  Yields.map (P := fun v b' => Asked b' x (fun _ => 0) 0 0 (v.take 64))
    ((y_derive (E := E) a _).bind fun _ _ _ z => (y_eval z.1 _).mono fun v _ g e => ⟨_, v, g.ext.ro _ _ z.2, e.2, rfl⟩) fun _ _ _ q => q
theorem y_unlike (E : Env) : ∀ (l : List (Nat × Nat)) {b : BK}, (∀ e ∈ l, ∃ x y, At b e.1 x ∧ At b e.2 y) →
    Yields L Ω (RO.each (fun x : Nat × Nat => (stamp x.1).bind fun a => (stamp x.2).map fun b => decide (a ≠ b)) l) b fun v b' =>
      v.any id = true ∨ Coll b'.1.ro ∨ ∀ e ∈ l, ∀ x y, At b e.1 x → At b e.2 y → x = y
  | [], _, _ => .ret (.inr (.inr nofun))
  | e :: l, b, h => by
    obtain ⟨x, y, a, c⟩ := h e List.mem_cons_self
    refine Yields.bind (P := fun v b' => v = true ∨ Coll b'.1.ro ∨ x = y) ((y_stamp E a).bind fun v _ g p => (y_stamp E (c.ext g.ext)).map
      fun v' _ g' p' => ?_) fun v b₁ g p => (y_unlike E l fun e m => let ⟨x, y, a, c⟩ := h e (List.mem_cons_of_mem _ m); ⟨x, y, a.ext g.ext, c.ext g.ext⟩).map
      fun r _ g' q => ?_
    · by_cases z : v = v'
      · exact .inr (Classical.or_iff_not_imp_right.2 ((p.ext g'.ext).coll p' z))
      · exact .inl (decide_eq_true z)
    · rw [List.any_cons, Bool.or_eq_true]
      rcases p with p | p | p
      · exact .inl (.inl p)
      · exact .inr (.inl (coll_ext p g'.ext))
      · refine q.imp .inr (Or.imp_right fun q => List.forall_mem_cons.2 ⟨fun x' y' a' c' => ?_, fun e m x y a c => q e m x y (a.ext g.ext) (c.ext g.ext)⟩)
        rw [← a'.val, ← c'.val, a.val, c.val, p]
theorem task_batch {e me d d' c c' file inp h hd name} (k : taskOf e me d d' c c' file inp h = some (hd, name)) (kb : hd.kind = .batch) :
    e = .batch ∧ ∃ x, file = some x ∧ name = some x.name := by
  unfold taskOf at k
  dsimp only at k
  split at k
  · split at k <;> cases k; cases kb
  · obtain ⟨x, a, c⟩ := Option.bind_eq_some_iff.1 k
    split at c <;> cases c
    exact ⟨rfl, x, a, rfl⟩
  · obtain ⟨x, a, c⟩ := Option.bind_eq_some_iff.1 k
    split at c <;> cases c; cases kb
  · obtain ⟨x, a, c⟩ := Option.bind_eq_some_iff.1 k
    split at c <;> cases c; cases kb
  · cases k
/-- A process of the game, in the model. -/
theorem in_model (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {n : Nat} {Q P} (hQ : w.procs[n]? = some Q) (hP : gs.getD n none = some P) :
    Honest W Q.who ∧ Started (setup W hW) W Ω b Q P ∧ ∃ x rp, s.ix.getD n none = some x ∧ t.procs[x.1]? = some rp ∧ rp.p = party Q.who ∧ rp.hd = P.hd ∧
      rp.name = P.name ∧ rp.i = P.i ∧ (P.hd.kind = .batch → ∀ j ∈ ((setup W hW).par P.hd).places, j ≠ P.i →
        At b (rp.pk j) ((after (setup W hW) (opsOf Ω E) P Q.calls).pk j)) := by
  obtain ⟨hon, k⟩ := h.procs n Q hQ
  rw [hP] at k
  obtain ⟨x, ex, k⟩ := k
  obtain ⟨rp, r1, r2⟩ := k.box
  obtain ⟨a1, a2, a3, a4, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P k.started.inv
  exact ⟨hon, k.started, x, rp, ex, r1, r2.same.1.trans (a1.trans k.started.who.1), r2.same.2.1.trans a2, r2.same.2.2.1.trans a3,
    r2.same.2.2.2.1.trans a4, fun kb j m ne => r2.pk j (a2.symm ▸ m) (a4.symm ▸ ne) (.inr (SR.no_places (by rw [a2]; exact kb) _ _))⟩
theorem disk_file (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {p : Id} (hon : Honest W p) {d} (m : d ∈ t.disk (party p)) :
    ∃ x, (p, x) ∈ fs ∧ DiskBox (setup W hW) b (party p) d x := by
  obtain ⟨k1, k2⟩ := h.disk p hon
  obtain ⟨n, hn⟩ := List.getElem?_of_mem m
  obtain ⟨y, n2⟩ : ∃ y, (fs.filter (·.1 = p))[n]? = some y := ⟨_, List.getElem?_eq_getElem (k1 ▸ st_lt_of_get hn)⟩
  have z := List.mem_filter.1 (List.mem_of_getElem? n2)
  exact ⟨y.2, of_decide_eq_true z.2 ▸ z.1, k2 (d, y) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hn, n2⟩))⟩
/-- The end of the model wins, two answers collide, or ev fails and the keys are those of the stored shares. -/
theorem keys_gives (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (g : Ext b b') (gd : Good Ω b') {β : Type} (ev : Env → β → RWorld K → Prop)
    {l : β → List Nat} {y : β} {hs : List Nat} (e : l y = numbers hs s) : ∃ v b'',
    Gives Ω ((orUnkeyed (setup W hW) ev l E y t).via (boxP codec L.k L.r) b') (v, b'') ∧ Ext b' b'' ∧
      (v = true ∨ Coll b''.1.ro ∨ ¬ ev E y t ∧ Keyed W (setup W hW) (opsOf Ω E) w gs fs (hs.take 128)) := by
  unfold orUnkeyed
  split
  · exact ⟨true, b', rfl, .refl _, .inl rfl⟩
  next nv =>
  split
  case isFalse => exact ⟨true, b', rfl, .refl _, .inl rfl⟩
  next od =>
  rw [e, List.take_of_length_le (l := numbers hs s) (Nat.le_trans (List.length_filterMap_le ..) (List.length_take_le ..))]
  obtain ⟨v, b'', g1, g2, -, q⟩ := ((y_unlike (L := L) (Ω := Ω) E ((numbers hs s).flatMap (duos (setup W hW) t)) (b := b') fun z m => by
    obtain ⟨n, m1, m2⟩ := List.mem_flatMap.1 m
    obtain ⟨k, -, m3⟩ := List.mem_filterMap.1 m1
    obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.1 m3
    have lt : k < w.procs.length := h.size.2.1 ▸ Classical.byContradiction fun c => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at x1; cases x1
    have hQ := List.getElem?_eq_getElem lt
    cases hP : gs.getD k none with
    | none => have := (h.procs k _ hQ).2; rw [hP] at this; rw [this.1] at x1; cases x1
    | some P =>
      obtain ⟨hon, -, x', rp, a1, a2, a3, a4, -, a6, a7⟩ := in_model h hQ hP
      cases x1.symm.trans a1
      obtain ⟨rp', d, j, c1, c2, -, c4, c5, c6, c7, c8, rfl⟩ := SR.mem_duos m2
      cases a2.symm.trans c1
      rw [a3] at c2 c5 c6
      obtain ⟨f, -, bx⟩ := disk_file h hon c2
      exact ⟨_, _, (a7 (a4 ▸ c4) _ (a4 ▸ c7) (a6 ▸ c8)).ext g, (bx.pk j c5 c6).ext g⟩).map (f := (·.any id))
    (Q := fun v b'' => v = true ∨ Coll b''.1.ro ∨ ∀ e ∈ (numbers hs s).flatMap (duos (setup W hW) t), ∀ x y, At b' e.1 x → At b' e.2 y → x = y)
    fun _ _ _ q => q).run gd
  refine ⟨v, b'', g1, g2.ext, q.imp_right (Or.imp_right fun q => ⟨nv, fun k mk Q P hQ hP kb => ?_⟩)⟩
  obtain ⟨hon, st, x, rp, a1, a2, a3, a4, a5, a6, a7⟩ := in_model h hQ hP
  obtain ⟨file, _, t1, -, t3⟩ := st.task
  obtain ⟨eb, f, rfl, nm⟩ := task_batch t1 kb
  have fa : fileAt fs Q.who Q.task.inp = fileAt fs Q.who (bytesOf f.name) := by
    unfold fileAt; rw [← (t3 f rfl).1, List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  obtain ⟨d0, d1, d2⟩ := od rp (List.mem_of_getElem? a2) (a4 ▸ kb)
  obtain ⟨f0, f1, f2⟩ := disk_file h hon (a3 ▸ d1)
  cases fe : fileAt fs Q.who (bytesOf f.name) with
  | none =>
    refine absurd (decide_eq_true ⟨rfl, ?_⟩) (List.find?_eq_none.1 (Option.map_eq_none_iff.1 fe) _ f1)
    rw [← f2.same.1, Option.some.inj (d2.trans (a5.trans nm)), List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  | some z =>
    obtain ⟨en, d, ld⟩ := cr_loads h fe
    refine ⟨z, fa.trans fe, en ▸ nm, fun j j1 j2 j3 => ?_⟩
    have pv := st_party_val hW hon.1
    have n1 : j ≠ (party Q.who).2 := fun c => j2 (c ▸ pv)
    have n2 : oldId j ≠ P.i := by rw [st.who.2, eb, if_neg nofun, st.who.1]; exact fun c => n1 (SR.old_one c)
    have l1 : j.val < ((setup W hW).com (party Q.who).1).N := (st_com_at (hW := hW) Q.who.1).symm ▸ j1
    refine q (rp.pk (oldId j), d.pk (oldId j)) (List.mem_flatMap.2 ⟨x.1, List.mem_filterMap.2 ⟨k, mk, by rw [a1]; rfl⟩, ?_⟩) _ _
      ((a7 kb _ j3 n2).ext g) ((ld.box.pk j l1 n1).ext g)
    have fd : (t.disk rp.p).find? (some ·.name = rp.name) = some d := by
      rw [a3, a5, nm, ← en, ← ld.find]
      simp only [Option.some.injEq]
    unfold duos
    rw [a2, Option.bind_some, fd]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨a3.symm ▸ SR.mem_fellows l1 n1, decide_eq_true ⟨a4 ▸ kb, a4 ▸ j3, a6 ▸ n2⟩⟩)
end Threshold.Moulin.Out
