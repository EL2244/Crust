import Coordinator.CHall
import Moulin.NTop
import Model.PH.RowsR
import Honest.LHear
import Honest.BOut
/-! The stored shares of a name in the game, and their rows in the model. -/
namespace Threshold.Moulin.Out
open Skel E2E E2E.RO Fields Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {R : Option SP → Lang.Store → Prop}

/-- The newest stored share of p with the name at the start of a, and the answer that the specification gives from it. -/
noncomputable def fileAt (fs : List (Id × File)) (p : Id) (a : Bytes) : Option File :=
  (fs.find? fun x => x.1 = p ∧ bytesOf x.2.name = a.take 64).map (·.2)
noncomputable def ansAt (o : Ops) (W : Num → Com) (fs : List (Id × File)) (p : Id) (a : Bytes) : Bytes :=
  (fileAt fs p a).elim [] fun x => outOf (hear o (W p.1) (p.1.val, Fin.ofNat 128 p.2) x a)
theorem cr_find {p : Id} {a : Bytes} {x : File} (e : fileAt fs p a = some x) :
    (fs.filter (·.1 = p)).find? (fun v => bytesOf v.2.name = a.take 64) = some (p, x) := by
  obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 e
  have k0 := List.find?_some y1
  have k : y.1 = p := (of_decide_eq_true k0).1
  subst k
  rw [List.find?_filter]
  refine Eq.trans ?_ y1
  congr 1; funext v; simp only [decide_eq_true_eq, Bool.decide_and]
theorem input_eq (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (p : Id) (a : Bytes) :
    w.input W p .batch 0 a = (fileAt fs p a).map fun x => (filePub W (party p) x, fileSec W (party p) x) := by
  have nm : ∀ (q : Party) (x : File), (filePub W q x).take 64 = bytesOf x.name := fun q x => by
    simp only [filePub, List.append_assoc]; exact List.take_left' (length_bytesOf _)
  simp only [World.input, fileAt]
  rw [h.files.1]
  generalize fs = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons]
    by_cases c : bytesOf y.2.name = a.take 64
    · rw [List.filter_cons_of_pos (by simp only [nm, c, decide_true])]
      by_cases e : y.1 = p
      · rw [List.find?_cons_of_pos (by simp only [e, decide_true]), List.find?_cons_of_pos (by simp only [e, c, and_self, decide_true]), ← e]; rfl
      · rw [List.find?_cons_of_neg (by simp only [e, decide_false]; nofun), List.find?_cons_of_neg (by simp only [e, false_and, decide_false]; nofun), ih]
    · rw [List.filter_cons_of_neg (by simp only [nm, c, decide_false]; nofun),
        List.find?_cons_of_neg (by simp only [c, and_false, decide_false]; nofun), ih]
theorem fileAt_ok (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {p a x} (e : fileAt fs p a = some x) :
    Honest W p ∧ FileOk W (party p) x ∧ bytesOf x.name = a.take 64 :=
  have fd := cr_find e
  have k := h.files.2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some fd)).1
  have n := List.find?_some fd
  ⟨k.1, k.2, of_decide_eq_true n⟩
theorem cr_flat {l : List Bytes} (h : ∀ z ∈ l, IsBytes z) : IsBytes l.flatten := fun x hx =>
  let ⟨z, a, c⟩ := List.mem_flatten.1 hx; h z a x c
theorem cr_map {α : Type} {l : List α} {f : α → Big} {n : Nat} : IsBytes (l.map fun a => (f a).take n).flatten :=
  cr_flat fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; exact (Hon.octs_take _ _).2
theorem cr_two {a c : Bytes} (ha : IsBytes a) (hc : IsBytes c) : IsBytes (outOf (.said [a, c])) :=
  cr_flat (List.forall_mem_cons.2 ⟨ha, List.forall_mem_cons.2 ⟨hc, nofun⟩⟩)
theorem cr_one {v : Nat} (hv : v < 256) : IsBytes (outOf (.said [[v]])) :=
  cr_flat (List.forall_mem_cons.2 ⟨Hon.ib_cons hv Hon.ib_nil, nofun⟩)
theorem disputeCall_bytes (o : Ops) (c : Cmt) (d : Nat) (me : Place) (x : File) (hk : ∀ l ∈ fellows c me, IsBytes (x.pk l)) (y : Hear) :
    IsBytes (outOf (disputeCall o c d me x y)) := by
  cases y <;> simp only [disputeCall]
  · exact cr_two cr_map cr_map
  · split
    · rw [Hon.lh_out]; exact cr_map
    · exact Hon.ib_nil
  · split
    · exact Hon.ib_nil
    · split
      · exact cr_two (Hon.ib_cons (by decide) Hon.ib_nil) cr_map
      · exact cr_one (by decide)
  · split
    · next z => rw [Hon.lh_out]; exact cr_flat (List.forall_mem_cons.2 ⟨hk _ z.1.2.2.1, nofun⟩)
    · exact Hon.ib_nil
  · split
    · exact cr_one (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide))
    · exact Hon.ib_nil
theorem hearAt_gives (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω R w s t b gs fs u)
    (p : Id) {a : Bytes} (ba : IsBytes a) : Gives (oracleOf Ω E pad) (hearAt code W w p a) (ansAt (opsOf Ω E) W fs p a, (), false) ∧
      IsBytes (ansAt (opsOf Ω E) W fs p a) := by
  unfold hearAt answerOn ansAt
  rw [input_eq h]
  cases e : fileAt fs p a with
  | none => exact ⟨rfl, Hon.ib_nil⟩
  | some x =>
    obtain ⟨hon, ok, nm⟩ := fileAt_ok h e
    obtain ⟨a1, -, a3, a4⟩ := hR.hear W _ _ hW (tied Ω hE hp) p.1 (party p).2 x a ((st_party_val hW hon.1).symm ▸ hon.1) ok nm ba
    unfold Lang.marks at a1 a3 a4
    rw [replies_noLeak] at a3
    refine ⟨?_, ?_⟩
    · have g := (Lang.events_gives (oracleOf Ω E pad) (code .hear) [[], [], a, filePub W (party p) x, fileSec W (party p) x, []]).map
        fun l => (heard l, (), decide (wrong l))
      have z : ¬ wrong (Lang.trace (oracleOf Ω E pad) (code .hear) [[], [], a, filePub W (party p) x, fileSec W (party p) x, []]) := fun c =>
        c.elim (fun c => Bool.false_ne_true ((any_fault (fault_noLeak a1)).symm.trans c)) fun c => c (orderly_noLeak a4)
      have y : heard (Lang.trace (oracleOf Ω E pad) (code .hear) [[], [], a, filePub W (party p) x, fileSec W (party p) x, []]) =
          outOf (hear (opsOf Ω E) (W p.1) (p.1.val, Fin.ofNat 128 p.2) x a) := congrArg (fun r => (r.headD ([], [])).1) a3
      rw [decide_eq_false z, y] at g
      exact g
    · show IsBytes (outOf (hear ..))
      unfold hear
      split
      · refine disputeCall_bytes _ _ _ _ _ (fun l hl => ?_) _
        obtain ⟨j, rfl, c1, c2⟩ := SR.fellow hl
        exact (ok.pk j ((comAt_val W p.1).symm ▸ c1) c2).2
      · exact Hon.ib_nil
theorem hearAt_budget {C : Nat} (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (p : Id) (a : Bytes) :
    (hearAt code W w p a).Budget (fun _ => 1) C := by
  unfold hearAt answerOn
  split
  · obtain ⟨n, h1, h2⟩ := hC .hear
    exact Orc.budget_map ((Lang.events_budget _ _ h2).mono h1) _
  · trivial

theorem cr_loads (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {p : Id} {nm : Y} {x} (e : fileAt fs p (bytesOf nm) = some x) :
    x.name = nm ∧ ∃ d, Loads W (setup W hW) t b p (bytesOf nm) x d := by
  obtain ⟨hon, ok, en⟩ := fileAt_ok h e
  have e1 : x.name = nm := bytesOf_inj (en.trans (List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))))
  obtain ⟨d, d1, d2⟩ := st_find_zip (R := fun d (v : Id × File) => DiskBox (setup W hW) b (party p) d v.2) (y := (p, x))
    (p := fun d : RDisk => decide (d.name = x.name)) (fun d v r k => decide_eq_true (by rw [← r.same.1, of_decide_eq_true k]; exact en))
    (fun d r => decide_eq_true r.same.1) (h.disk p hon).1 (h.disk p hon).2 (cr_find e)
  exact ⟨e1, d, hon, ok, ⟨en, by have := Hon.yAt_bytes nm []; rw [List.append_nil] at this; rw [this, e1]⟩, d1, d2⟩
theorem cr_rows (E : Env) {pk : Place → Nat} {ks : Place → Bytes} (c : Cmt) (d : Nat) (name : Y) {me : Fin 128}
    (h : ∀ l ∈ fellows c (oldId me), At b (pk l) (ks l)) : Yields L Ω (hearOn agrees c d (oldId me) name pk .row) b fun a b' =>
      a ≠ .quiet ∧ ∀ l : Fin 128, l.val < c.N → l ≠ me → Asked b' (ks (oldId l)) name (oldId me) (oldId l) (fpIn c me l a) :=
  (y_fps E name _ _ h).bind fun _ _ g1 q => (y_ro _).map (Q := fun _ _ => True) (fun _ _ _ _ => trivial) |>.bind fun _ _ g2 _ =>
    (y_ro _).map (Q := fun _ _ => True) (fun _ _ _ _ => trivial) |>.bind fun _ _ g3 _ =>
    (v_notes (E := E) (fun a m => (h a m).ext ((g1.trans g2).trans g3).ext) _ _ _).map fun _ _ g4 _ =>
      ⟨nofun, fun l lt ne => (q.2 _ (SR.cut_zip (SR.mem_fellows lt ne) q.1 fun e m => by
        obtain ⟨_, _, _, _, z⟩ := q.2 e m; rw [z]; simp [Big.take, tab])).ext ((g2.trans g3).trans g4).ext⟩
/-- The row of a party with a stored share has come, and the store holds the calls behind its fingerprints. -/
def Rowed (W : Num → Com) (fs : List (Id × File)) (d : Num) (nm : Y) (b : BK) (r : Fin 128 × RAns K) : Prop :=
  ∀ x, fileAt fs (d, r.1.val) (bytesOf nm) = some x → r.2 ≠ .quiet ∧ ∀ l : Fin 128, l.val < (W d).N → l ≠ r.1 →
    Asked b (x.pk (oldId l)) nm (oldId r.1) (oldId l) (fpIn (cmtOf (W d) d) r.1 l r.2)
theorem cr_party (d : Num) (l : Fin 128) : party (d, l.val) = (d.val, l) := Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt l.isLt))
theorem cr_row (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (d : Num) (nm : Y) (l : Fin 128) {b₁ : BK} (g : Ext b b₁) (gd : Good Ω b₁) : ∃ a b₂,
    Gives Ω ((rctrl (setup W hW) L.cap E L.n false t (.hear (d.val, l) nm .row)).via (boxP codec L.k L.r) b₁) ((a, t), b₂) ∧ Ext b₁ b₂ ∧
      Good Ω b₂ ∧ Rowed W fs d nm b₂ (l, a) := by
  cases e : fileAt fs (d, l.val) (bytesOf nm) with
  | some x =>
    obtain ⟨en, k, a⟩ := cr_loads h e
    obtain ⟨r, b₂, g1, g2, g3, q⟩ := a.ask (L := L) (E := E) gd (cr_rows E _ _ _ (a.keys g))
    rw [cr_party, en] at g1 q
    exact ⟨r, b₂, g1, g2.ext, g3, fun y z => by cases e.symm.trans z; exact q⟩
  | none =>
    refine ⟨.quiet, b₁, ?_, .refl _, gd, fun y z => nomatch e.symm.trans z⟩
    show Gives Ω ((rstep (setup W hW) L.cap E L.n false t (.hear (d.val, l) nm .row)).via _ b₁) _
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
theorem cr_all (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (d : Num) (nm : Y) : ∀ (G : List (Fin 128)) {b₁ : BK}, Ext b b₁ → Good Ω b₁ → ∃ r b₂,
    Gives Ω (playR codec L (setup W hW) E (rowsAt d.val nm G) t b₁) ((r, t), b₂) ∧ Ext b₁ b₂ ∧ r.map (·.1) = G ∧ ∀ y ∈ r, Rowed W fs d nm b₂ y
  | [], b₁, _, _ => ⟨[], b₁, rfl, .refl _, rfl, nofun⟩
  | l :: G, b₁, g, gd => by
    obtain ⟨a, b₂, g1, g2, g3, q⟩ := cr_row (L := L) h d nm l g gd
    obtain ⟨r, b₃, k1, k2, k3, k4⟩ := cr_all h d nm G (g.trans g2) g3
    exact ⟨(l, a) :: r, b₃, st_play_ask g1 (st_play_map k1 _), g2.trans k2, congrArg (l :: ·) k3,
      List.forall_mem_cons.2 ⟨fun x z => ⟨(q x z).1, fun j j1 j2 => ((q x z).2 j j1 j2).ext k2⟩, k4⟩⟩
/-- The rows differ, two answers collide, or the stored shares have one key for each pair. -/
theorem rows_gives (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (d : Num) (nm : Y) : ∃ v b',
    Gives Ω (playR codec L (setup W hW) E (pleadAll (setup W hW) (d.val, nm)) t b) ((v, t), b') ∧ Ext b b' ∧ (v = true ∨ Coll b'.1.ro ∨
      Filed (opsOf Ω E) (fun k => ansAt (opsOf Ω E) W fs (d, k)) (W d) d nm fun k => fileAt fs (d, k) (bytesOf nm)) := by
  obtain ⟨r, b', g1, g2, g3, q⟩ := cr_all (L := L) h d nm (List.finRange 128) (.refl b) h.good
  refine ⟨_, b', st_play_map g1 _, g2, Classical.or_iff_not_imp_left.2 fun nv => Classical.or_iff_not_imp_left.2 fun nc => ?_⟩
  have N : (W d).N ≤ 128 := (hW d).2.2.2.1
  have old : ∀ l (c : l < 128), (Fin.ofNat 256 l : Place) = oldId ⟨l, c⟩ := fun l c => Fin.ext (Nat.mod_eq_of_lt (by omega))
  refine ⟨hW d, fun k z => ?_, fun k x e => ?_, fun k l x y e e' ne => ?_⟩
  · show (fileAt fs (d, k) (bytesOf nm ++ z)).elim _ _ = _
    unfold fileAt
    rw [List.take_left' (length_bytesOf _), List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  · obtain ⟨hon, ok, -⟩ := fileAt_ok h e
    refine ⟨hon.1, hon.2, (cr_loads h e).1, fun l l1 l2 => ?_⟩
    rw [old l (by omega)]
    exact (ok.pk _ ((comAt_val W d).symm ▸ l1) fun c => l2 ((congrArg Fin.val c).trans (st_party_val hW hon.1))).1
  · have k1 : k < (W d).N := (fileAt_ok h e).1.1
    have l1 : l < (W d).N := (fileAt_ok h e').1.1
    have mem : ∀ j : Fin 128, ∃ a, (j, a) ∈ r := fun j => by
      obtain ⟨z, z1, rfl⟩ := List.mem_map.1 (g3 ▸ List.mem_finRange j); exact ⟨z.2, z1⟩
    obtain ⟨a, ma⟩ := mem ⟨k, by omega⟩
    obtain ⟨c, mc⟩ := mem ⟨l, by omega⟩
    have n1 : (⟨k, by omega⟩ : Fin 128) ≠ ⟨l, by omega⟩ := fun z => ne (congrArg Fin.val z)
    obtain ⟨a1, a2⟩ := q _ ma x e
    obtain ⟨c1, c2⟩ := q _ mc y e'
    rw [old l (by omega), old k (by omega)]
    refine Classical.byContradiction fun df => nc ((a2 _ l1 n1.symm).coll (c2 _ k1 n1) (Classical.byContradiction fun z => nv ?_) df)
    refine decide_eq_true ⟨_, ma, _, mc, n1, a1, c1, ?_⟩
    rw [show (setup W hW).com (d.val, nm).1 = cmtOf (W d) d from st_com_at d]
    exact z
end Threshold.Moulin.Out
