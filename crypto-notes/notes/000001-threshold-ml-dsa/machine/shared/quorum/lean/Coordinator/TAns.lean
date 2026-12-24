import Coordinator.TableStmt
import Coordinator.CRest
import Coordinator.KKeys
import Model.PH.HeldR
/-! Rows, tests and stored shares in the game and in the model. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Fields Spec Classical
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {L u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K}
  {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {R : Option SP → Lang.Store → Prop} {c : Copies} {o : Ops} {O : Lang.Oracle}
/-- The answer of party l from its stored share of the name. -/
noncomputable def heardBy (o : Ops) (W : Num → Com) (fs : List (Id × File)) (d : Num) (nm : Y) (l : Fin 128) (y : Hear) : RAns K :=
  (fileAt fs (d, l.val) (bytesOf nm)).elim .quiet fun x => disputeCall o (cmtOf (W d) d) d (oldId l) x y
theorem tt_hear (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (d : Num) (nm : Y) (l : Fin 128) (y : Hear) {b₁ : BK} (g : Ext b b₁) (gd : Good Ω b₁) :
    ∃ b₂, Gives Ω ((rctrl (setup W hW) L.cap E L.n false t (.hear (d.val, l) nm y)).via (boxP codec L.k L.r) b₁)
      ((heardBy (opsOf Ω E) W fs d nm l y, t), b₂) ∧ Ext b₁ b₂ ∧ Good Ω b₂ := by
  unfold heardBy
  cases e : fileAt fs (d, l.val) (bytesOf nm) with
  | some x =>
    obtain ⟨en, k, a⟩ := cr_loads h e
    obtain ⟨_, b₂, g1, g2, g3, rfl⟩ := a.ask (L := L) (E := E) gd (hear_on (E := E) _ _ _ x (a.keys g) y)
    rw [cr_party, en] at g1
    exact ⟨b₂, g1, g2.ext, g3⟩
  | none =>
    refine ⟨b₁, ?_, .refl _, gd⟩
    show Gives Ω ((rstep (setup W hW) L.cap E L.n false t (.hear (d.val, l) nm y)).via _ b₁) _
    simp only [rstep, rhear, rhearBy]
    split
    · next k fd =>
      rw [if_neg]
      · rfl
      intro c
      rw [st_com_at] at c
      have hon : Honest W (d, l.val) := ⟨c.1, of_decide_eq_false c.2⟩
      obtain ⟨k1, k2⟩ := h.disk _ hon
      rw [cr_party] at k1 k2
      obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some fd)
      have n2 := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get hn : n < (fs.filter (·.1 = (d, l.val))).length)
      have r := k2 (k, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hn, n2⟩))
      have m := List.mem_filter.1 (List.mem_of_getElem? n2)
      refine List.find?_eq_none.1 (Option.map_eq_none_iff.1 e) _ m.1 (decide_eq_true ⟨of_decide_eq_true m.2, ?_⟩)
      have en := List.find?_some fd
      rw [← r.same.1, of_decide_eq_true en, List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
    · rfl
theorem tt_old (l : Fin 128) : pl l.val = oldId l := Fin.ext (pl_val l.isLt)
theorem tt_ans {d : Num} {nm : Y} {l : Fin 128} {k : Nat} {r : Bytes} {y : Option Hear} (e : hearRead (W d) l (bytesOf nm ++ l.val :: k :: r) = y) :
    ansAt o W fs (d, l.val) (bytesOf nm ++ l.val :: k :: r) = y.elim [] fun y => outOf (heardBy o W fs d nm l y) := by
  have f : fileAt fs (d, l.val) (bytesOf nm ++ l.val :: k :: r) = fileAt fs (d, l.val) (bytesOf nm) := by
    unfold fileAt
    rw [List.take_left' (length_bytesOf _), List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  unfold ansAt heardBy
  rw [f]
  cases fileAt fs (d, l.val) (bytesOf nm) with
  | none => cases y <;> rfl
  | some x => rw [Option.elim, hear_at l.isLt k r e, tt_old]; cases y <;> rfl
theorem tt_held {d : Num} {nm dg : Y} {l i : Fin 128} {sl : Bytes} (e : ansAt o W fs (d, l.val) (bytesOf nm ++ l.val :: 4 :: i.val :: (bytesOf dg ++ sl)) = [1]) :
    heardBy o W fs d nm l (.held (oldId i) dg fun u => cut sl (32 * u.val) 32) = .said [[1]] := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := l.val) 4 (i.val :: (bytesOf dg ++ sl))
  have n := length_bytesOf dg
  by_cases z : (i.val :: (bytesOf dg ++ sl)).length = 65 + 32 * (W d).N
  case neg =>
    rw [tt_ans (y := none) (by simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, if_neg z])] at e
    cases e
  have k : ∀ v, cut (i.val :: (bytesOf dg ++ sl)) (65 + v) 32 = cut sl v 32 := fun v => by
    rw [cut, cut, show 65 + v = 64 + v + 1 by omega, List.drop_succ_cons, ← List.drop_drop, List.drop_left' n]
  have y : yAt (i.val :: (bytesOf dg ++ sl)) 1 = dg := (Hon.yAt_drop ..).trans (Hon.yAt_bytes ..)
  rw [tt_ans (y := some (.held (oldId i) dg fun u => cut sl (32 * u.val) 32)) (by
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, z, if_true, Nat.add_sub_cancel, k, y, List.getD_cons_zero, tt_old]), Option.elim] at e
  unfold heardBy at e ⊢
  cases f : fileAt fs (d, l.val) (bytesOf nm) with
  | none => rw [f] at e; cases e
  | some x =>
    simp only [f, Option.elim, disputeCall] at e ⊢
    split at e
    · next m => rw [if_pos m, (List.cons.inj e).1]
    · cases e
theorem tt_hash (T : Tied O o) (nm : Y) (i : Fin 128) {r : Bytes} (br : IsBytes r) {g : Nat} (l : r.length = 64 * g) :
    Lang.stream O .cshake ([71, 0, 0, 2] ++ bytesOf nm ++ i.val :: r) 64 = bytesOf (pubH o (.rowd nm (oldId i) (tab g fun v => cut r (64 * v) 64))) := by
  have k : Wf (.pub (.rowd nm (oldId i) (tab g fun v => cut r (64 * v) 64))) := fun z hz => by
    obtain ⟨v, m, rfl⟩ := List.mem_map.1 hz
    have := List.mem_range.1 m
    exact ⟨by rw [cut, List.length_take, List.length_drop]; omega, Hon.ib_cut br _ _⟩
  rw [pubH, ← JPf.Tied.y T k rfl]
  refine congrArg (fun z => Lang.stream O .cshake z 64) ?_
  simp only [input, encPub, cs_flat, List.take_of_length_le (Nat.le_of_eq l), List.cons_append, List.nil_append,
    show Moulin.le 2 0 = [0, 0] from rfl]
  rfl
theorem tt_row (d : Num) (nm : Y) (i : Fin 128) : ansAt o W fs (d, i.val) (bytesOf nm ++ [i.val, 0]) = outOf (heardBy o W fs d nm i .row) := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := i.val) 0 []
  rw [tt_ans (y := some .row) (by simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, if_true]), Option.elim]
theorem tt_fp {d : Num} (hN : (W d).N ≤ 128) {nm : Y} {i l : Fin 128} (hi : i.val < (W d).N) (lt : l.val < (W d).N) (li : l ≠ i) :
    fpFor (outOf (heardBy o W fs d nm i .row)) i l = fpIn (cmtOf (W d) d) i l (heardBy o W fs d nm i .row) := by
  unfold heardBy
  cases fileAt fs (d, i.val) (bytesOf nm) with
  | none => exact congrArg (List.take 64) List.drop_nil
  | some x =>
    have fl : ∀ j, ((Spec.runHash o (x.pk j) x.name (oldId i) j).take 64).length = 64 := fun _ => Hon.length_take _ _
    obtain ⟨a, e⟩ := List.getElem?_eq_some_iff.1 ((fel_facts (d := d) hN hi).2 l lt fun z => li (Fin.ext z))
    simp only [tt_old] at a e
    have k := Hon.lh_at fl [] [] (e ▸ List.getElem_mem a)
    have k' := fun rest => Hon.lh_cut fl [] rest a
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add, e] at k k'
    rw [Option.elim, Hon.lh_row, List.append_nil]
    exact (k' _).trans k.symm
theorem tt_take {N i j : Nat} (hi : i < N) (hj : j < N) (ne : j ≠ i) (r : Bytes) : fpFor (r.take (64 * (N - 1))) i j = fpFor r i j := by
  rw [fpFor, fpFor, Terms.cut, Terms.cut, List.drop_take, List.take_take, Nat.min_eq_left (by split <;> omega)]
theorem tt_file (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {p : Id} (hon : Honest W p) {n : Nat} {x} (e : (w.files.filter (·.1 = p))[n]? = some x) :
    ∃ k z, (t.disk (party p))[n]? = some k ∧ DiskBox (setup W hW) b (party p) k z ∧ FileOk W (party p) z ∧
      x.2.1.take 64 = bytesOf z.name ∧ x.2.2 = fileSec W (party p) z := by
  rw [h.files.1, List.filter_map, List.getElem?_map] at e
  replace e : ∃ y, (fs.filter (·.1 = p))[n]? = some y ∧ _ := Option.map_eq_some_iff.1 e
  obtain ⟨y, e, rfl⟩ := e
  obtain ⟨k1, k2⟩ := h.disk p hon
  have g := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get e : n < (t.disk (party p)).length)
  obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getElem? e)
  obtain rfl : y.1 = p := of_dec m2
  exact ⟨_, y.2, g, k2 (_, y) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨g, e⟩)), (h.files.2 y m1).2,
    by simp only [filePub, List.append_assoc]; exact List.take_left' (length_bytesOf _), rfl⟩
theorem tt_bad {d : Num} {i : Fin 128} (lt : i.val < (W d).N) : ((setup W hW).com d.val).bad i = false ↔ Honest W (d, i.val) := by
  rw [show (setup W hW).com d.val = cmtOf (W d) d from st_com_at d, Cmt.bad, decide_eq_true (show i.val < (cmtOf (W d) d).N from lt), Bool.true_and]
  exact ⟨fun z => ⟨lt, of_decide_eq_false z⟩, fun z => decide_eq_false z.2⟩
theorem tt_fin (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {b₁ : BK} (g : Ext b b₁) (gd : Good Ω b₁) {y : Copy} {d : Num} (ed : y.d = d.val) (v v' : Bool) :
    ∃ z b₂, Gives Ω ((finHeld (setup W hW) E (y, v, v') t).via (boxP codec L.k L.r) b₁) (z, b₂) ∧
      (v = true ∧ pubH (opsOf Ω E) (.rowd y.name (oldId y.i) y.fps) = y.dg ∨ v' = true ∨
        (∃ e ∈ RO.twins (setup W hW) y t, ∃ x x', At b e.1 x ∧ At b e.2 x' ∧ x ≠ x') → z = true ∨ Coll b₂.1.ro) := by
  have k : Yields L Ω (finHeld (setup W hW) E (y, v, v') t) b₁ fun z b₂ => v = true ∧ pubH (opsOf Ω E) (.rowd y.name (oldId y.i) y.fps) = y.dg ∨ v' = true ∨
      (∃ e ∈ RO.twins (setup W hW) y t, ∃ x x', At b e.1 x ∧ At b e.2 x' ∧ x ≠ x') → z = true ∨ Coll b₂.1.ro := by
    refine Yields.bind (v_hashP (E := E) _) fun q b' g' eq => Yields.map (P := fun u b₂ => u = true ∨ Coll b₂.1.ro ∨
      ∀ e ∈ RO.twins (setup W hW) y t, ∀ x x', At b' e.1 x → At b' e.2 x' → x = x') ((y_unlike E _ fun e m => ?_).map fun _ _ _ q => q) fun u _ _ p c => ?_
    · obtain ⟨-, k, a1, k', a2, ⟨-, c1, c2, c3, c4⟩, rfl⟩ := mem_twins m
      dsimp only at a1 a2 c1 c2 c3 c4
      rw [ed] at a1 a2 c1 c3 c4
      have hon := (tt_bad (st_com_at (hW := hW) d ▸ c4 :)).1 c3
      obtain ⟨_, -, x1⟩ := disk_file h hon (cr_party .. ▸ a1)
      obtain ⟨_, -, x2⟩ := disk_file h hon (cr_party .. ▸ a2)
      rw [cr_party] at x1 x2
      exact ⟨_, _, ((x1.pk _ c1 c2).ext g).ext g'.ext, ((x2.pk _ c1 c2).ext g).ext g'.ext⟩
    dsimp only
    rcases c with ⟨rfl, c⟩ | rfl | ⟨e, m, x, x', c1, c2, ne⟩
    · exact .inl (by rw [decide_eq_true (eq.trans c)]; rfl)
    · exact .inl (by rw [Bool.or_true]; rfl)
    · exact p.imp (fun p => by rw [p, Bool.or_true]) fun p => p.resolve_right fun p => ne (p e m x x' ((c1.ext g).ext g'.ext) ((c2.ext g).ext g'.ext))
  exact let ⟨z, b₂, a, _, _, q⟩ := k.run gd; ⟨z, b₂, a, q⟩
end Threshold.Moulin.Out.C
