import Refine.SeedEngineFirm.Proof.Honest.Rows.Grids
/-! # The rows of vectors modulo p -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range)
open Prove (Rows Book Grid)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem bang bang_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {mg : ℕ → Bytes} {check : Option ℕ}
  {w w' v v' : Making} {s : List Fs} {d r : ℕ} {l : Load} {f g : ℕ → Fs}

/-- The step for one dot. -/
def dotStep (c : Scene) (l : Load) (lin : List Fs) : (ℕ × ℕ × ℕ) × Dot → Rowing (List (ℕ × ℕ × ℕ × Fs)) := fun (a, d) => do
  let s := step c.P a.1; let f := (c.factor l a.2.1).s
  if c.Shared l a.1 d then return [(a.2.2, s.count.val, ← c.inputs d, f)] else
    let reads ← s.inner.mapM c.inputs
    modify fun w => { w with book.grids := w.book.grids ++ [c.grid d (((lin.drop a.2.2).take s.count.val).map (· * Ring.inverse f)) none reads] }
    return []
/-- A dot with inputs leaves their number for later. -/
def Later (x : Member) (H : Mem) (vs : Slice (Array U8 64#usize)) (check : Option ℕ) (l : Load) (s : List Fs) (y : (ℕ × ℕ × ℕ) × Dot) (u : List (ℕ × ℕ × ℕ × Fs)) : Prop :=
  if (shade x H vs check).Shared l y.1.1 y.2 then ∃ a, u = [(y.1.2.2, cnt x.plan y.1.1, a, (factorOf x.plan l x.me y.1.2.1).s)] ∧ Made x.mem.points s (y.2, a)
  else u = []
/-- The dots of a vector, the lanes that have rows of their own, and the inputs that join these rows. -/
def dotsOf (P : Plan) (l : Load) : List ((ℕ × ℕ × ℕ) × Dot) := (l.places P).filterMap fun a => (step P a.1).dot.map (a, ·)
def freeOf (c : Scene) (l : Load) : List ℕ := (List.range l.count).filter fun i =>
  ∀ y ∈ dotsOf c.P l, c.Shared l y.1.1 y.2 ∨ i < y.1.2.2 ∨ y.1.2.2 + (step c.P y.1.1).count.val ≤ i
def spends (free : List ℕ) (y : ℕ × ℕ × ℕ × Fs) : List (ℕ × ℕ × Fs) :=
  (List.range y.2.1).map fun i => (if y.1 + i ∈ free then free.idxOf (y.1 + i) else 0, y.2.2.1 + i, y.2.2.2)
theorem short_eq (c : Scene) (lin : List Fs) : c.shortRows l lin = (dotsOf c.P l).mapM (dotStep c l lin) >>= fun later => modify fun w => { w with
    book.p := cat w.book.p (block ((freeOf c l).map fun i => ([], inP (lin.getD i 0))) [])
    book.spent := w.book.spent ++ (later.flatten.flatMap (spends (freeOf c l))).map fun e => (w.book.p.lin.length + e.1, e.2) } := by
  simp only [← foldl_block, spends, List.map_flatMap, List.map_map, Scene.shortRows, rowsOn_eq]
  rfl
theorem Frame.trans {a b c : Making} (h : Frame a b) (h' : Frame b c) : Frame a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem short_spread (M : ℕ → ℕ → Fs) (i) : spread (flatS (deg x.plan)) l.count (cnt x.plan) (factorOf x.plan l x.me) (l.places x.plan) M i =
    ((l.places x.plan).map fun a => (factorOf x.plan l x.me a.2.1).s * inRange (cnt x.plan) M a i).sum := by simp [spread, flatS, laneS]
section
variable (C : Ctx aes k x G H vs d) (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hl : l ∈ loads x.plan r) (sd : l.senders.testBit x.me) (e : l.ring = .Short)
  (T : Thrice x G H l) (h : ∀ i, f i + g i + spread (flatS (deg x.plan)) l.count (cnt x.plan) (factorOf x.plan l x.me) (l.places x.plan)
    (fun p n => (dotOf (flatS (deg x.plan)) x.mem.points (step x.plan p)).getD n 0) i = 0)
include C h1 h2 hl e
theorem short_fits {a} (ha : a ∈ l.places x.plan) : a.2.2 + cnt x.plan a.1 ≤ l.count := by
  rcases load_run C.L.firm C.L.run h1 h2 hl with ⟨s, most, B, -⟩ | ⟨p, hp, -, a1, -, -, a2, h⟩
  · rw [Load.places, B.carry] at ha
    simpa [B.count, e, wordCount, cnt] using (B.places a ha).2.2.2.2.2
  · obtain rfl : a = (p, (step x.plan p).slot.val, 0) := by rcases h with h | h <;> simpa [Load.places, h.2.1] using ha
    simp [a2, ← a1, e, wordCount, cnt]
omit e in
theorem unshared {a d} (ha : a ∈ l.places x.plan) (q : (step x.plan a.1).dot = some d) (n : ¬ (shade x H vs check).Shared l a.1 d) :
    l.slots.2 ≤ 1 ∨ ∃ a ∈ l.places x.plan, (step x.plan a.1).packed = none := by
  cases i : (step x.plan a.1).inner with
  | none => exact .inl (not_lt.1 fun c => n ⟨i, .inl c⟩)
  | some u => exact .inr ⟨a, ha, ((C.rowed _ (step_mem (load_places C.L.firm C.L.run h1 h2 hl ha).2.1)).2 d q u i).1⟩
include sd T h
theorem dot_step (I : Inv x w v s) {y} (hy : y.1 ∈ l.places x.plan ∧ (step x.plan y.1.1).dot = some y.2) {a b}
    (e1 : Gets (dotStep (hold aes k x G vs mg check) l ((List.range l.count).map f) y) w a w')
    (e2 : Gets (dotStep (shade x H vs check) l ((List.range l.count).map g) y) v b v') :
    a = b ∧ Frame w w' ∧ Frame v v' ∧ ∃ t, Inv x w' v' (s ++ t) ∧ Later x H vs check l (s ++ t) y a := by
  obtain ⟨u, d⟩ := y
  obtain ⟨hu, q⟩ := hy
  dsimp only at hu q
  have lt := (load_places C.L.firm C.L.run h1 h2 hl hu).2.1
  obtain ⟨fx, -, -, T⟩ := T u hu
  have side (a : Wire) (ha : a.val ∈ dotWires (step x.plan u.1)) : Side x G H a := by
    obtain ⟨c1, -, c2, c3⟩ := e ▸ T _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha)))
    exact ⟨c1 ▸ Lane.un_add (A := laneS) c2 c3, c2.2.trans c3.2.symm⟩
  have ⟨_, _, _, _, _, _, _, _, sd', si, _⟩ := C.L.firm.steps _ lt
  obtain ⟨⟨-, ok, cols, -⟩, cn, -⟩ := sd' d q
  rw [fx.form.1, e, if_neg (by simp)] at cols
  have sl := side d.left.wire (by simp [dotWires, q])
  unfold dotStep at e1 e2
  unfold Later
  by_cases c : (shade x H vs check).Shared l u.1 d
  · simp only [show (hold aes k x G vs mg check).Shared l u.1 d from c, c, if_true] at e1 e2 ⊢
    obtain ⟨a1, w1, p1, p2⟩ := gets_bind e1
    obtain ⟨b1, v1, q1, q2⟩ := gets_bind e2
    obtain ⟨rfl, rfl⟩ := gets_pure p2
    obtain ⟨rfl, rfl⟩ := gets_pure q2
    obtain ⟨rfl, f1, f2, t, i, m⟩ := inputs_pair I ok cols sl (side d.right.wire (by simp [dotWires, q, show (step x.plan u.1).inner = none from c.1])) p1 q1
    exact ⟨rfl, f1, f2, t, i, _, rfl, m⟩
  simp only [show ¬ (hold aes k x G vs mg check).Shared l u.1 d from c, c, if_false] at e1 e2 ⊢
  obtain ⟨a1, w1, p1, p2⟩ := gets_bind e1
  obtain ⟨b1, v1, q1, q2⟩ := gets_bind e2
  obtain ⟨_, w2, p2, p3⟩ := gets_bind p2
  obtain ⟨_, v2, q2, q3⟩ := gets_bind q2
  obtain ⟨rfl, rfl⟩ := gets_pure p3
  obtain ⟨rfl, rfl⟩ := gets_pure q3
  obtain rfl := gets_modify p2
  obtain rfl := gets_modify q2
  obtain ⟨ap, un⟩ := alone C.L.firm C.L.run h1 h2 hl sd (unshared C h1 h2 hl hu q c)
  have fit := short_fits C h1 h2 hl e hu
  have len (f : ℕ → Fs) (z) : (((((List.range l.count).map f).drop u.2.2).take (step x.plan u.1).count.val).map (· * z)).length = lanes d := by
    simp [lanes, ← cn]; exact Nat.le_sub_of_add_le' fit
  have zero (n) (hn : n < lanes d) : (dotOf (flatS (deg x.plan)) x.mem.points (step x.plan u.1)).getD n 0 +
      ((((((List.range l.count).map f).drop u.2.2).take (step x.plan u.1).count.val).map (· * Ring.inverse (factorOf x.plan l x.me u.2.1).s)).getD n 0 +
       (((((List.range l.count).map g).drop u.2.2).take (step x.plan u.1).count.val).map (· * Ring.inverse (factorOf x.plan l x.me u.2.1).s)).getD n 0) = 0 := by
    have hn' : n < cnt x.plan u.1 := hn.trans_eq cn.symm
    have := h (u.2.2 + n)
    rw [short_spread, sum_apart ap hu hn'] at this
    have i := Ring.mul_inverse_cancel _ (un u hu)
    simp only [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_take_of_lt (show n < (step x.plan u.1).count.val from hn'),
      List.getElem?_drop, List.getElem?_range (show u.2.2 + n < l.count by omega), Option.map_some, Option.getD_some]
    linear_combination this * Ring.inverse (factorOf x.plan l x.me u.2.1).s - (dotOf (flatS (deg x.plan)) x.mem.points (step x.plan u.1)).getD n 0 * i
  simp only [hold, shade] at p1 q1
  simp only [dotOf, q, Option.elim] at zero
  cases z : (step x.plan u.1).inner with
  | none =>
    rw [z] at p1 q1 zero
    obtain ⟨rfl, rfl⟩ := gets_pure p1
    obtain ⟨rfl, rfl⟩ := gets_pure q1
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, [], (List.append_nil s).symm ▸
      grid_pair I ok cols sl (len ..) (len ..) (.inl ⟨rfl, side _ (by simp [dotWires, q, z]), rfl⟩) zero, rfl⟩
  | some ψ =>
    rw [z] at p1 q1 zero
    obtain ⟨a2, p4, rfl⟩ := gets_map p1
    obtain ⟨b2, q4, rfl⟩ := gets_map q1
    obtain ⟨-, -, ⟨-, ok', cols', -⟩, -⟩ := si ψ z
    obtain ⟨rfl, f1, f2, t, i, m1, m2⟩ := inputs_pair I ok' (by simpa using cols') (side _ (by simp [dotWires, q, z])) (side _ (by simp [dotWires, q, z])) p4 q4
    have eq := ((C.rowed _ (step_mem lt)).2 d q ψ z).2
    refine ⟨rfl, f1, f2, t, grid_pair i ok cols sl (len ..) (len ..) (.inr ⟨_, rfl, eq ▸ m1, fun c' hc b hb o ho => ?_⟩) zero, rfl⟩
    obtain ⟨o1, L, μ, q', -⟩ := (online_of C.L.firm C.L.run).early _ (step_mem lt) ψ z
    obtain rfl := Option.some.inj (q.symm.trans q')
    rw [eq, show ψ.rows.val * ψ.cols.val * ψ.outer.val = lanes ψ from rfl, m2]
    simp only [Full.outerDot] at hc hb ho ⊢
    obtain rfl : c' = 0 := by simpa using hc
    simp [sideLane, Batch.entryOf, dotLanes, o1, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt ho), hb, flatS, laneS]
theorem dot_steps (D : List ((ℕ × ℕ × ℕ) × Dot)) (hD : ∀ y ∈ D, y.1 ∈ l.places x.plan ∧ (step x.plan y.1.1).dot = some y.2) (I : Inv x w v s) {a b}
    (e1 : Gets (D.mapM (dotStep (hold aes k x G vs mg check) l ((List.range l.count).map f))) w a w')
    (e2 : Gets (D.mapM (dotStep (shade x H vs check) l ((List.range l.count).map g))) v b v') :
    a = b ∧ Frame w w' ∧ Frame v v' ∧ ∃ t, Inv x w' v' (s ++ t) ∧ List.Forall₂ (Later x H vs check l (s ++ t)) D a := by
  induction D generalizing w v s a b with
  | nil =>
    obtain ⟨rfl, rfl⟩ := gets_pure e1
    obtain ⟨rfl, rfl⟩ := gets_pure e2
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, [], by simpa using I, .nil⟩
  | cons y D ih =>
    rw [List.mapM_cons] at e1 e2
    obtain ⟨a1, w1, p1, p2⟩ := gets_bind e1
    obtain ⟨b1, v1, q1, q2⟩ := gets_bind e2
    obtain ⟨a2, w2, p4, p3⟩ := gets_bind p2
    obtain ⟨b2, v2, q4, q3⟩ := gets_bind q2
    obtain ⟨rfl, rfl⟩ := gets_pure p3
    obtain ⟨rfl, rfl⟩ := gets_pure q3
    clear p2 q2
    obtain ⟨rfl, f1, f2, t, i, m⟩ := dot_step C h1 h2 hl sd e T h I (hD y (by simp)) p1 q1
    obtain ⟨rfl, f3, f4, t', i', m'⟩ := ih (fun z hz => hD z (by simp [hz])) i p4 q4
    refine ⟨rfl, f1.trans f3, f2.trans f4, t ++ t', List.append_assoc .. ▸ i', List.append_assoc .. ▸ .cons ?_ m'⟩
    unfold Later at m ⊢
    split <;> simp only [*, if_true, if_false] at m
    exacts [m.imp fun _ c => ⟨c.1, c.2.more _⟩, m]
theorem short_rows (I : Inv x w v s) (e1 : Gets ((hold aes k x G vs mg check).shortRows l ((List.range l.count).map f)) w () w')
    (e2 : Gets ((shade x H vs check).shortRows l ((List.range l.count).map g)) v () v') :
    (∃ s, Inv x w' v' s) ∧ (w'.rest = w.rest ∧ w'.ends = w.ends) ∧ v'.rest = v.rest ∧ v'.ends = v.ends := by
  rw [short_eq] at e1 e2
  obtain ⟨a, w1, p1, p2⟩ := gets_bind e1
  obtain ⟨b, v1, q1, q2⟩ := gets_bind e2
  have mem {y} : y ∈ dotsOf x.plan l ↔ y.1 ∈ l.places x.plan ∧ (step x.plan y.1.1).dot = some y.2 := List.mem_filterMap.trans
    ⟨fun ⟨a, ha, q⟩ => by obtain ⟨d, z, rfl⟩ := Option.map_eq_some_iff.1 q; exact ⟨ha, z⟩, fun ⟨a, q⟩ => ⟨y.1, a, by simp [q]⟩⟩
  obtain ⟨rfl, f1, f2, t, ⟨P, i⟩, m⟩ := dot_steps C h1 h2 hl sd e T h _ (fun _ => mem.1) I p1 q1
  obtain rfl := gets_modify p2
  obtain rfl := gets_modify q2
  refine ⟨⟨s ++ t, ?_, i⟩, f1.2.2, f2.2.2⟩
  generalize s ++ t = s at *
  rw [show freeOf (hold aes k x G vs mg check) l = freeOf (shade x H vs check) l from rfl]
  have fr {i} : i ∈ freeOf (shade x H vs check) l ↔ i < l.count ∧ ∀ y ∈ dotsOf x.plan l,
    (shade x H vs check).Shared l y.1.1 y.2 ∨ i < y.1.2.2 ∨ y.1.2.2 + cnt x.plan y.1.1 ≤ i := by simp only [freeOf, List.mem_filter, List.mem_range, decide_eq_true_eq]; rfl
  have nd : (freeOf (shade x H vs check) l).Nodup := List.nodup_range.filter _
  generalize freeOf (shade x H vs check) l = free at *
  have cn {y} (hy : y ∈ dotsOf x.plan l) : cnt x.plan y.1.1 = lanes y.2 := ((T _ (mem.1 hy).1).1.dot _ (mem.1 hy).2).2.1
  have shared {y} (hy : y ∈ dotsOf x.plan l) (c : (shade x H vs check).Shared l y.1.1 y.2) {n} (hn : n < cnt x.plan y.1.1) : y.1.2.2 + n ∈ free := by
    refine fr.2 ⟨by have := short_fits C h1 h2 hl e (mem.1 hy).1; omega, fun z hz => or_iff_not_imp_left.2 fun c' => ?_⟩
    have ap := (alone C.L.firm C.L.run h1 h2 hl sd (unshared C h1 h2 hl (mem.1 hz).1 (mem.1 hz).2 c')).1
    have ne : y.1 ≠ z.1 := fun q => c' (by
      obtain rfl : y = z := Prod.ext q (Option.some.inj ((mem.1 hy).2.symm.trans (q ▸ (mem.1 hz).2)))
      exact c)
    obtain ⟨a, ha, ea⟩ := List.getElem_of_mem (mem.1 hy).1
    obtain ⟨b, hb, eb⟩ := List.getElem_of_mem (mem.1 hz).1
    have := List.pairwise_iff_getElem.1 ap
    rcases lt_trichotomy a b with c | rfl | c
    · have := this a b ha hb c; rw [ea, eb] at this; omega
    · exact absurd (ea.symm.trans eb) ne
    · have := this b a hb ha c; rw [ea, eb] at this; omega
  have each {u} (hu : u ∈ a.flatten.flatMap (spends free)) : u.1 < free.length ∧ u.2.1 < s.length := by
    obtain ⟨z, hz, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨L, hL, hz⟩ := List.mem_flatten.1 hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
    have hj' := m.length_eq ▸ hj
    have q := (List.forall₂_iff_get.1 m).2 j hj' hj
    have hy : _ ∈ dotsOf x.plan l := List.get_mem _ ⟨j, hj'⟩
    unfold Later at q
    split at q
    swap
    · simp [show a[j] = [] from q] at hz
    obtain ⟨b, q, mm⟩ := q
    obtain rfl := List.mem_singleton.1 ((show a[j] = _ from q) ▸ hz)
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
    have hn := List.mem_range.1 hn
    have := shared hy ‹_› hn
    exact ⟨(if_pos this).trans_lt (List.idxOf_lt_length_of_mem this), by have := mm.1; have := cn hy; dsimp only at *; omega⟩
  refine P.spend (good_block (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))) (fun u hu => ?_) fun q h3 h4 => ?_)
    fun u hu => (each hu).2
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
    simpa using (each hz).1
  have hq : q < free.length := by simpa using h3
  obtain ⟨lt, out⟩ := fr.1 (List.getElem_mem hq)
  have total (L : List (ℕ × ℕ × Fs)) : (((spentOf L s).filter (·.1 = q)).map (·.2)).sum = inP (L.map fun u => if u.1 = q then s.getD u.2.1 0 * u.2.2 else 0).sum := by
    induction L with
    | nil => exact (map_zero (AdjoinRoot.of _)).symm
    | cons u L ih =>
      rw [List.map_cons, List.sum_cons, inP, map_add, ← inP, ← inP, ← ih, spentOf, List.map_cons, List.filter_cons]
      by_cases c : u.1 = q <;> simp [c, spentOf, inP]
  have key : ((a.flatten.flatMap (spends free)).map fun u => if u.1 = q then s.getD u.2.1 0 * u.2.2 else 0).sum = ((l.places x.plan).map fun a =>
      (factorOf x.plan l x.me a.2.1).s * inRange (cnt x.plan) (fun p n => (dotOf (flatS (deg x.plan)) x.mem.points (step x.plan p)).getD n 0) a free[q]).sum := by
    rw [List.flatten_eq_flatMap, List.flatMap_assoc, List.map_flatMap, sum_flat, ← map_of_rel ((List.forall₂_and_left _ _).2 ⟨fun y hy => hy, m⟩)
      (f := fun y => (factorOf x.plan l x.me y.1.2.1).s * inRange (cnt x.plan) (fun p n => (dotOf (flatS (deg x.plan)) x.mem.points (step x.plan p)).getD n 0) y.1 free[q])
      fun y u ⟨hy, c⟩ => ?_, dotsOf, List.filterMap_eq_flatMap_toList, List.map_flatMap, sum_flat]
    · refine congrArg _ (List.map_congr_left fun u _ => ?_)
      cases z : (step x.plan u.1).dot <;> simp [inRange, dotOf, z]
    unfold Later at c
    split at c <;> rename_i sh
    swap
    · rw [c, inRange, if_neg (by have := (out y hy).resolve_left sh; omega)]; simp
    obtain ⟨b, rfl, mm⟩ := c
    simp only [id, List.flatMap_cons, List.flatMap_nil, List.append_nil, spends, List.map_map, ← Finset.sum_range_list, Function.comp]
    rw [Finset.sum_congr rfl (g := fun n => if free[q] = y.1.2.2 + n then s.getD (b + n) 0 * (factorOf x.plan l x.me y.1.2.1).s else 0) fun n hn => by
      have := shared hy sh (Finset.mem_range.1 hn)
      rw [if_pos this]
      exact if_congr ⟨fun c => by simp [← c], fun c => by rw [← c, nd.idxOf_getElem]⟩ rfl rfl, inRange]
    split <;> rename_i c
    · rw [Finset.sum_eq_single_of_mem (free[q] - y.1.2.2) (Finset.mem_range.2 c.2) (fun n _ ne => if_neg (by omega)), if_pos (by omega), mul_comm]
      simp only [dotOf, (mem.1 hy).2, show (step x.plan y.1.1).inner = none from sh.1, Option.elim]
      exact congrArg (· * _) (by
        have := congrArg (·.getD (free[q] - y.1.2.2) 0) mm.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (cn hy ▸ c.2), List.getElem?_drop] at this ⊢
        exact this.symm)
    · rw [mul_zero, Finset.sum_eq_zero fun n hn => if_neg (by have := Finset.mem_range.1 hn; omega)]
  have := h free[q]
  rw [short_spread, ← key] at this
  rw [total]
  simp only [List.getElem_map, plus, List.zipWith_nil_left, List.map_nil, List.sum_nil, zero_add, List.getD_eq_getElem?_getD (l := List.map _ _),
    List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, inP, ← map_add, this, map_zero]
end

end Refine.SeedEngineFirm.Honest.Rows
