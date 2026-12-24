import Honest.SFirst
import Model.SR.LocalB
import Model.SR.FrB
/-! The views of the processes are those of one run of the engine. The coordinator reads no seeds. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
theorem find_key {α β γ : Type} [DecidableEq β] (l : List (α × β)) (x : β) (k : α) (h : ∀ c ∈ l, c.2 = x → c.1 = k) (F : α × β → γ) :
    (l.find? fun c => decide (c.2 = x)).map F = if ∃ c ∈ l, c.2 = x then some (F (k, x)) else none := by
  split
  · rename_i e
    cases hf : l.find? fun c => decide (c.2 = x) with
    | none =>
      obtain ⟨c, hc, e⟩ := e
      exact absurd (decide_eq_true e) (List.find?_eq_none.1 hf c hc)
    | some c =>
      have m := List.mem_of_find?_eq_some hf
      have p : c.2 = x := of_decide_eq_true (List.find?_some (p := fun c : α × β => decide (c.2 = x)) hf)
      obtain ⟨a, b⟩ := c
      cases h _ m p; cases p; rfl
  · rename_i e
    rw [List.find?_eq_none.2 fun c hc p => e ⟨c, hc, of_decide_eq_true p⟩]; rfl
/-- The key of the stream (l, a, b) at place i, and its calls. -/
def keyTo (o : Ops) (U : Setup) (C : Crew) (i : Place) (l : Lab) (j : Place) : Bytes :=
  if l = .late then C.pk o U i j else derive o (C.pk o U i j) (.run (C.rid o U) (lo i j) (hi i j))
def callsOf (o : Ops) (U : Setup) (C : Crew) (i : Place) : List (Bytes × Lab × Place × Place) :=
  (C.rk o U i).flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
      padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
    if i ∈ (U.par C.hd).S then ((U.par C.hd).S.filter (· ≠ i)).map fun j => (C.pk o U i j, .late, lo i j, hi i j) else []
theorem mem_calls {i : Place} {c : Bytes × Lab × Place × Place} : c ∈ callsOf o U C i ↔
    (∃ j ∈ partners (U.par C.hd) i, c.1 = derive o (C.pk o U i j) (.run (C.rid o U) (lo i j) (hi i j)) ∧ c.2 ∈ SR.lanesL i j) ∨
    (i ∈ (U.par C.hd).S ∧ ∃ j ∈ (U.par C.hd).S, j ≠ i ∧ c = (C.pk o U i j, .late, lo i j, hi i j)) := by
  unfold callsOf Crew.rk SR.lanesL
  rw [List.mem_append, List.flatMap_map, List.mem_flatMap]
  refine or_congr (exists_congr fun j => and_congr_right fun _ => ?_) ?_
  · obtain ⟨k, x⟩ := c
    simp only [Function.comp, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨l, hl, ⟨e, e'⟩ | ⟨e, e'⟩⟩ | ⟨l, hl, e, e'⟩)
      · exact ⟨e, .inl ⟨l, hl, .inl e'⟩⟩
      · exact ⟨e, .inl ⟨l, hl, .inr e'⟩⟩
      · exact ⟨e.symm, .inr ⟨l, hl, e'⟩⟩
    · rintro ⟨e, ⟨l, hl, e' | e'⟩ | ⟨l, hl, e'⟩⟩
      · exact .inl ⟨l, hl, .inl ⟨e, e'⟩⟩
      · exact .inl ⟨l, hl, .inr ⟨e, e'⟩⟩
      · exact .inr ⟨l, hl, e.symm, e'⟩
  · split
    · rename_i h
      rw [List.mem_map]
      constructor
      · rintro ⟨j, hj, e⟩
        exact ⟨h, j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2, e.symm⟩
      · rintro ⟨_, j, hj, ne, e⟩
        exact ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, e.symm⟩
    · rename_i h
      exact ⟨fun m => (nomatch m), fun m => absurd m.1 h⟩
theorem calls_key {i : Place} {l : Lab} {a b : Place} (c : Bytes × Lab × Place × Place) (hc : c ∈ callsOf o U C i) (e : c.2 = (l, a, b)) :
    c.1 = keyTo o U C i l (SR.otherL i (l, a, b)) := by
  rcases mem_calls.1 hc with ⟨j, hj, e1, m⟩ | ⟨_, j, _, ne, rfl⟩
  · rw [e] at m
    have nl : l ≠ .late := by
      rintro rfl
      rcases SR.mem_lanes.1 m with ⟨h, _⟩ | ⟨h, _⟩
      · exact SR.labelsL.2.2.2.1 h
      · exact SR.labelsL.2.2.2.2 h
    rw [SR.other_lanes (SR.partner_neL hj) m, e1, keyTo, if_neg nl]
  · cases e
    rw [SR.other_lohi ne, keyTo, if_pos rfl]
theorem calls_used {i : Place} {l : Lab} {a b : Place} : (∃ c ∈ callsOf o U C i, c.2 = (l, a, b)) ↔ SR.Used (U.par C.hd) i l a b := by
  unfold SR.Used
  constructor
  · rintro ⟨c, hc, e⟩
    rcases mem_calls.1 hc with ⟨j, hj, _, m⟩ | ⟨h, j, hj, ne, rfl⟩
    · rw [e] at m; exact .inl ⟨j, hj, SR.mem_lanes.1 m⟩
    · cases e; exact .inr ⟨rfl, h, j, hj, ne, rfl, rfl⟩
  · rintro (⟨j, hj, m⟩ | ⟨rfl, h, j, hj, ne, rfl, rfl⟩)
    · exact ⟨(_, l, a, b), mem_calls.2 (.inl ⟨j, hj, rfl, SR.mem_lanes.2 m⟩), rfl⟩
    · exact ⟨_, mem_calls.2 (.inr ⟨h, j, hj, ne, rfl⟩), rfl⟩
/-- The answer that place i reads for the stream (l, a, b). -/
def oneOf (o : Ops) (U : Setup) (C : Crew) (i : Place) (m : Bool) (l : Lab) (a b : Place) : Option Big :=
  ((callsOf o U C i).find? fun c => decide (c.2 = (l, a, b))).map fun c =>
    o.ro (.key c.1 (if l = .late then .late (C.rid o U) a b m else .strm l a b m))
theorem one_eq (i : Place) (m : Bool) (l : Lab) (a b : Place) : oneOf o U C i m l a b = if SR.Used (U.par C.hd) i l a b then
    some (o.ro (.key (keyTo o U C i l (SR.otherL i (l, a, b))) (if l = .late then .late (C.rid o U) a b m else .strm l a b m))) else none := by
  unfold oneOf
  rw [find_key _ _ _ calls_key]
  by_cases h : SR.Used (U.par C.hd) i l a b
  · rw [if_pos h, if_pos (calls_used.2 h)]
  · rw [if_neg h, if_neg fun e => h (calls_used.1 e)]
theorem strm_p (i : Place) (l : Lab) (a b : Place) (n : Nat) : (C.strm o U i).p l a b n =
    match oneOf o U C i false l a b with | some x => if h : n < 2 ^ 22 then x.2.1 ⟨n, h⟩ else 0 | none => 0 := rfl
theorem strm_q (i : Place) (l : Lab) (a b : Place) (n : Nat) : (C.strm o U i).q l a b n =
    match oneOf o U C i true l a b with | some x => if h : n < 2 ^ 22 then x.2.2.1 ⟨n, h⟩ else 0 | none => 0 := rfl
theorem mem_partners {R : Par} {i j : Place} (hi : i ∈ R.places) (hD : ∀ x ∈ R.D, x ∈ R.places) :
    j ∈ partners R i ↔ j ∈ R.places ∧ j ≠ i ∧ (i ∈ R.D ∨ R.pk ∨ j ∈ R.D) := by
  unfold partners
  rw [List.mem_filter]
  split
  · rename_i h
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact ⟨fun x => ⟨x.1, x.2, h.elim .inl fun p => .inr (.inl p)⟩, fun x => ⟨x.1, x.2.1⟩⟩
  · rename_i h
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact ⟨fun x => ⟨hD _ x.1, x.2, .inr (.inr x.1)⟩, fun x => ⟨x.2.2.elim (fun d => absurd (.inl d) h)
      fun d => d.elim (fun p => absurd (.inr p) h) id, x.2.1⟩⟩
theorem d_places (R : Par) : ∀ x ∈ R.D, x ∈ R.places := fun x hx => by
  unfold Par.D at hx
  refine List.mem_append_left _ ?_
  split at hx
  · exact hx
  · exact List.mem_of_mem_take hx
theorem lo_comm (i j : Place) : lo i j = lo j i ∧ hi i j = hi j i := by
  unfold lo hi
  by_cases h : i < j
  · have : ¬ j < i := Nat.lt_asymm h
    simp [h, this]
  · by_cases h' : j < i
    · simp [h, h']
    · have : i = j := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h))
      simp [this]
theorem used_ends {R : Par} {i : Place} {l : Lab} {a b : Place} (hi : i ∈ R.places) (h : SR.Used R i l a b) :
    a ≠ b ∧ a ∈ R.places ∧ b ∈ R.places := by
  have k : ∀ j, j ∈ R.places → j ≠ i → (a = i ∧ b = j) ∨ (a = j ∧ b = i) → a ≠ b ∧ a ∈ R.places ∧ b ∈ R.places := by
    rintro j hj ne (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Ne.symm ne, hi, hj⟩
    · exact ⟨ne, hj, hi⟩
  rcases h with ⟨j, hj, h⟩ | ⟨_, _, j, hj, ne, e1, e2⟩
  · have m := (mem_partners hi (d_places R)).1 hj
    rcases h with ⟨_, h⟩ | ⟨_, e1, e2⟩
    · exact k j m.1 m.2.1 h
    · exact k j m.1 m.2.1 (by rw [e1, e2]; exact SR.lohiL i j)
  · exact k j (List.mem_append_left _ hj) ne (by rw [e1, e2]; exact SR.lohiL i j)
theorem used_symm {R : Par} {i j : Place} {l : Lab} {a b : Place} (hi : i ∈ R.places) (hj : j ∈ R.places) (ne : j ≠ i)
    (e : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) (h : SR.Used R i l a b) : SR.Used R j l a b := by
  have same : ∀ j', j' ≠ i → (a = i ∧ b = j') ∨ (a = j' ∧ b = i) → j' = j := by
    rintro j' n' (⟨x, y⟩ | ⟨x, y⟩) <;> rcases e with ⟨z, w⟩ | ⟨z, w⟩
    · exact y.symm.trans w
    · exact absurd (z.symm.trans x) ne
    · exact absurd (x.symm.trans z) n'
    · exact x.symm.trans z
  rcases h with ⟨j', hj', h⟩ | ⟨rfl, hs, j', hj', n', e1, e2⟩
  · have m := (mem_partners hi (d_places R)).1 hj'
    have q : j' = j := same j' m.2.1 (h.elim (·.2) fun h => by rw [h.2.1, h.2.2]; exact SR.lohiL i j')
    subst q
    refine .inl ⟨i, (mem_partners hj (d_places R)).2 ⟨hi, Ne.symm ne, ?_⟩, ?_⟩
    · rcases m.2.2 with x | x | x
      · exact .inr (.inr x)
      · exact .inr (.inl x)
      · exact .inl x
    · rcases h with ⟨x, y⟩ | ⟨x, y, z⟩
      · exact .inl ⟨x, y.symm⟩
      · exact .inr ⟨x, y.trans (lo_comm _ _).1, z.trans (lo_comm _ _).2⟩
  · have q : j' = j := same j' n' (by rw [e1, e2]; exact SR.lohiL i j')
    subst q
    exact .inr ⟨rfl, hj', i, hs, Ne.symm ne, e1.trans (lo_comm _ _).1, e2.trans (lo_comm _ _).2⟩
/-- Both ends read one answer. -/
theorem one_symm (g : C.Good o U) {i a : Place} (hi : i ∈ (U.par C.hd).places) (ha : a ∈ (U.par C.hd).places) (ne : a ≠ i) (m : Bool) (l : Lab) :
    oneOf o U C i m l a i = oneOf o U C a m l a i := by
  rw [one_eq, one_eq]
  have k : keyTo o U C i l (SR.otherL i (l, a, i)) = keyTo o U C a l (SR.otherL a (l, a, i)) := by
    have e1 : SR.otherL i (l, a, i) = a := by simp [SR.otherL, ne]
    have e2 : SR.otherL a (l, a, i) = i := by simp [SR.otherL]
    rw [e1, e2, keyTo, keyTo, pk_symm g hi ha ne, (lo_comm i a).1, (lo_comm i a).2]
  rw [k]
  by_cases h : SR.Used (U.par C.hd) i l a i
  · rw [if_pos h, if_pos (used_symm hi ha ne (.inr ⟨rfl, rfl⟩) h)]
  · rw [if_neg h, if_neg fun h' => h (used_symm ha hi (Ne.symm ne) (.inl ⟨rfl, rfl⟩) h')]
theorem one_none {i a b : Place} (hi : i ∈ (U.par C.hd).places) (h : a = b ∨ a ∉ (U.par C.hd).places) (m : Bool) (l : Lab) :
    oneOf o U C i m l a b = none := by
  rw [one_eq, if_neg]
  intro u
  have := used_ends hi u
  exact h.elim this.1 fun n => n this.2.1
theorem mix_eq {F : Type} [Lean.Grind.Field F] {pl : List Place} {i : Place} (hi : i ∈ pl) (alt alt' : Place → Alt) (t t' : Ix → F)
    (kn z : Lab → Place → Place → Nat → F) (st : Place → Lab → Place → Place → Nat → F) (h0 : t = fun _ => 0) (hk : kn = st i)
    (ht : ∀ k l a b n, t' (k, l, a, b, n) = if a ∈ pl then st a l a b n else 0) (far : ∀ a l b c n, ¬ n < 2 ^ 22 → st a l b c n = 0)
    (self : ∀ l n, st i l i i n = 0) (out : ∀ l a n, a ∉ pl → st i l a i n = 0)
    (sym : ∀ l a n, a ∈ pl → a ≠ i → st i l a i n = st a l a i n) :
    mix (fun j => decide (j ≠ i)) (fun _ => true) alt i t kn = mix (fun _ => false) (fun _ => true) alt' i t' z := by
  funext l a b n
  subst h0 hk
  have rd : rdS t' (.inl ()) l a b n = if a ∈ pl then st a l a b n else 0 := by
    unfold rdS
    by_cases hn : n < 2 ^ 22
    · rw [dif_pos hn, ht]
    · rw [dif_neg hn, far _ _ _ _ _ hn, ite_self]
  have r0 : ∀ k, rdS (fun _ => (0 : F)) k l a b n = 0 := fun k => by unfold rdS; split <;> rfl
  have e : mix (fun _ => false) (fun _ => true) alt' i t' z l a b n = if a ≠ i ∧ b ≠ i then 0 else rdS t' (.inl ()) l a b n := rfl
  rw [e, rd]
  unfold mix
  simp only [r0]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp [hi, self]
    · simp [hi, hb]
  · by_cases hb : b = i
    · subst hb
      by_cases hp : a ∈ pl
      · simp [ha, hp, sym l a n hp ha]
      · simp [ha, hp, out l a n hp]
    · simp [ha, hb]
/-- The streams of a process are those of the run, under any blocks. -/
theorem view_s (g : C.Good o U) {i : Place} (hi : i ∈ (U.par C.hd).places) {ω : Om} (h1 : ω.1 = zeroOm.1) (h2 : ω.2.1 = zeroOm.2.1) :
    (view (alone (U.par C.hd) i).C ω i (C.join o U i)).s = (vw (C.om o U) i).s := by
  unfold vw view
  simp only []
  congr 1
  · refine mix_eq hi _ _ _ _ _ _ (fun a => (C.strm o U a).p) h1 rfl (fun k l a b n => ?_) (fun a l b c n hn => ?_) (fun l n => ?_)
      (fun l a n ha => ?_) fun l a n ha ne => ?_
    · show (if a ∉ _ then _ else _) = _
      by_cases h : a ∈ (U.par C.hd).places
      · rw [if_neg (not_not_intro h), if_pos h]; rfl
      · rw [if_pos h, if_neg h]
    · rw [strm_p]; split
      · rw [dif_neg hn]
      · rfl
    · rw [strm_p, one_none hi (.inl rfl)]
    · rw [strm_p, one_none hi (.inr ha)]
    · rw [strm_p, strm_p, one_symm g hi ha ne]
  · refine mix_eq hi _ _ _ _ _ _ (fun a => (C.strm o U a).q) h2 rfl (fun k l a b n => rfl) (fun a l b c n hn => ?_) (fun l n => ?_)
      (fun l a n ha => ?_) fun l a n ha ne => ?_
    · rw [strm_q]; split
      · rw [dif_neg hn]
      · rfl
    · rw [strm_q, one_none hi (.inl rfl)]
    · rw [strm_q, one_none hi (.inr ha)]
    · rw [strm_q, strm_q, one_symm g hi ha ne]
theorem blocks_zero (i : Place) : (C.blocks o U i).1 = zeroOm.1 ∧ (C.blocks o U i).2.1 = zeroOm.2.1 := by
  unfold Crew.blocks; split <;> exact ⟨rfl, rfl⟩
theorem view_eq (g : C.Good o U) {i : Place} (hi : i ∈ (U.par C.hd).places) :
    view (alone (U.par C.hd) i).C (C.blocks o U i) i (C.join o U i) = vw (C.om o U) i := by
  have a := view_s g hi (blocks_zero (o := o) (U := U) (C := C) i).1 (blocks_zero i).2
  have e : ∀ u v : View, u.s = v.s → u.blk = v.blk → u = v := fun ⟨_, _⟩ ⟨_, _⟩ x y => by cases x; cases y; rfl
  exact e _ _ a rfl
theorem vw_blk (i : Place) : (vw (C.om o U) i).blk = (vw (C.blocks o U i) i).blk := rfl
/-- Blocks are read in a batch after the first reply only, and by conv. -/
theorem send_blk {R : Par} (ok : R.Ok) {v v' : View} (h : v.s = v'.s) (key : Vec) (i : Place) {tr : List Reply} (hb : R.kind ≠ .batch ∨ tr = []) :
    R.send v key i tr = R.send v' key i tr := SR.Fr.send_blk R h key i tr fun x => hb.elim (· x.1) x.2
theorem out_blk {R : Par} {v v' : View} (h : v.s = v'.s) (i : Place) (tr : List Reply) : R.out v i tr = R.out v' i tr := SR.Fr.out_blk R h i tr
theorem strips_get {β : Type} (f : Msg → β) (hf : ∀ m, f (strip m) = f m) (h : List Msgs) (n : Nat) (i : Place) :
    f ((strips h).getD n .nil i) = f (h.getD n .nil i) := by
  unfold strips
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h[n]? with
  | none => rfl
  | some m => exact hf _
theorem strips_last {β : Type} (f : Msg → β) (hf : ∀ m, f (strip m) = f m) (h : List Msgs) (i : Place) :
    f ((strips h).getLastD .nil i) = f (h.getLastD .nil i) := by
  unfold strips
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
  cases h.getLast? with
  | none => rfl
  | some m => exact hf _
theorem deal_strips (h : List Msgs) : deal (strips h) = deal h := by
  funext i
  cases h <;> rfl
theorem strips_len (h : List Msgs) : (strips h).length = h.length := List.length_map ..
section
variable (R : Par) (A : Mat) (cs : List Common) (h : List Msgs) (sd : Side)
theorem opened_strips : opened R cs (strips h) = opened R cs h := by
  funext n j g
  unfold opened off
  rw [deal_strips]
  simp only [strips_get (fun m => m.give) (fun _ => rfl)]
theorem ypub_strips : ypub R cs (strips h) = ypub R cs h := by
  funext a n
  unfold ypub
  rw [opened_strips]
  simp only [strips_get (fun m => m.tell) (fun _ => rfl)]
theorem com_strips : com R A cs (strips h) sd = com R A cs h sd := by
  unfold com wpubs
  simp only [strips_len, opened_strips, ypub_strips, strips_last (fun m => m.sum) (fun _ => rfl), strips_last (fun m => m.ent) (fun _ => rfl)]
theorem prv_strips : prv R cs (strips h) sd = prv R cs h sd := by
  funext j
  have e : valS R cs (strips h) = valS R cs h := by funext n u g; unfold valS; rw [opened_strips]
  unfold prv
  simp only [strips_len, opened_strips, deal_strips, e, strips_last (fun m => m.plain) (fun _ => rfl), strips_last (fun m => m.kept) (fun _ => rfl)]
/-- The side values other than the Words enter as they are. -/
theorem com_side (sd' : Side) (e : sd'.wd = sd.wd) : com R A cs h sd' = { com R A cs h sd with aux := sd'.aux (h.length - 1) } := by
  unfold com; simp only [e]
theorem prv_side (sd' : Side) (j : Place) : prv R cs h sd' j = { prv R cs h sd j with ok := sd'.ok (h.length - 1) j } := rfl
end
end
end Threshold.Moulin.Hon
