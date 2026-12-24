import Proof.Port.Touching
import Proof.Routine.Acts
import Proof.Top.SoundCall
import NistP.Edge.Layers
/-! # A call on copies of the strings behind pointers -/
namespace PQ.Port
open NistP.Edge PQ.Top

/-- One more object. -/
def Ext (m m1 : Mem) : Prop := m1.size = m.size + 1 ∧ ∀ b, b < m.size → m1[b]? = m[b]?

variable {m m1 : Mem}

theorem Ext.cell (h : Ext m m1) {b} (hb : b < m.size) (o) : m1.cell b o = m.cell b o := by simp only [Mem.cell, h.2 b hb]
theorem Ext.read (h : Ext m m1) {p : Ptr} (hb : p.blk < m.size) (n) : m1.read p n = m.read p n := by simp only [Mem.read, h.cell hb]
theorem Ext.ok (h : Ext m m1) {p n a} (k : m.ok p n a = true) : m1.ok p n a = true := by
  have := (Mem.ok_iff ..).1 k
  refine (Mem.ok_iff ..).2 ⟨by have := h.1; omega, ?_⟩
  simpa only [Mem.extent, Mem.aligned, h.2 _ this.1] using this.2
theorem Ext.room (h : Ext m m1) {p n a} (k : m.room p n a = true) : m1.room p n a = true := by
  have := (Mem.room_iff ..).1 k
  exact (Mem.room_iff ..).2 ⟨h.ok this.1, by simpa only [Mem.opened, h.2 _ (Ly.ok_facts this.1).1] using this.2⟩
theorem Ext.loaded {P : Program} (h : Ext m m1) (k : P.Loaded m) : P.Loaded m1 := fun g d e => by
  rw [h.2 g (Array.getElem?_eq_some_iff.1 (k g d e)).1, k g d e]
theorem Ext.write (h : Ext m m1) {p : Ptr} (e : p.blk = m.size) (l) : Ext m (m1.write p l) :=
  ⟨by rw [Mem.size_write, h.1], fun b hb => by rw [Mem.getElem?_write, ← h.2 b hb]; cases m1[b]? <;> simp [show b ≠ p.blk by omega]⟩

abbrev Pair := Param × Val
def IsBuffer (y : Pair) : Prop := ∃ n a i o j pub p, y = (.buffer n a i o j pub, .ptr p)
def area : Pair → PQ.Area
  | (.buffer n a _ o j _, .ptr p) => ⟨p, n, a, !(o ++ j).isEmpty⟩
  | _ => ⟨⟨0, 0, 0, 0⟩, 0, 0, false⟩
def bufferP : Param → Bool
  | .buffer .. => true
  | _ => false

theorem areas_of (m : Mem) : ∀ {Z : List Pair}, (∀ y ∈ Z, IsBuffer y) → Z.mapM (fun x => x.1.areas m x.2) = some (Z.map fun y => [area y])
  | [], _ => rfl
  | y :: Z, h => by
    obtain ⟨n, a, i, o, j, pub, p, rfl⟩ := h y (List.mem_cons_self ..)
    rw [List.mapM_cons, areas_of m fun y k => h y (List.mem_cons_of_mem _ k)]; rfl

theorem buffers_of : ∀ {Z : List Pair} {l}, (∀ y ∈ Z, bufferP y.1 = true) → Z.mapM (fun x => x.1.areas m x.2) = some l → ∀ y ∈ Z, IsBuffer y
  | [], _, _, _ => fun _ k => nomatch k
  | y :: Z, l, h, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, r, hr, -⟩ := e
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · obtain ⟨x, v⟩ := z
      have := h _ (List.mem_cons_self ..)
      cases x <;> simp only [bufferP, reduceCtorEq] at this
      obtain ⟨q, rfl, -⟩ := areas_buffer ha
      exact ⟨_, _, _, _, _, _, _, rfl⟩
    · exact buffers_of (fun y k => h y (List.mem_cons_of_mem _ k)) hr z hz

theorem flat_single (Z : List Pair) : (Z.map fun y => [area y]).flatten = Z.map area := by induction Z <;> simp [*]

/-- The arguments of a call, split as the signature is. -/
structure Cut (A M B : List Param) (m : Mem) (args as ms bs : List Val) (lm : List (List PQ.Area)) : Prop where
  eq : args = as ++ (ms ++ bs)
  la : as.length = A.length
  lm' : ms.length = M.length
  lb : bs.length = B.length
  ba : ∀ y ∈ A.zip as, IsBuffer y
  bb : ∀ y ∈ B.zip bs, IsBuffer y
  mid : (M.zip ms).mapM (fun x : Pair => x.1.areas m x.2) = some lm
  ok : ∀ a ∈ (A.zip as).map area ++ (lm.flatten ++ (B.zip bs).map area), m.ok a.at' a.size a.align = true ∧ (a.written = true → m.room a.at' a.size a.align = true)
  apart : ((A.zip as).map area ++ (lm.flatten ++ (B.zip bs).map area)).Pairwise
    fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true

theorem zip3 {A M B : List Param} {as ms bs : List Val} (la : as.length = A.length) (lm : ms.length = M.length) :
    (A ++ (M ++ B)).zip (as ++ (ms ++ bs)) = A.zip as ++ (M.zip ms ++ B.zip bs) := by
  rw [List.zip_append la.symm, List.zip_append lm.symm]

theorem cut_of {g : Sig} {A M B args} (e : g.params = A ++ (M ++ B)) (ha : A.all bufferP = true) (hb : B.all bufferP = true) (h : g.Fits m args) :
    ∃ as ms bs lm, Cut A M B m args as ms bs lm := by
  obtain ⟨len, l, hl, ok, ap⟩ := h
  rw [e] at len hl
  simp only [List.length_append] at len
  have eq : args = args.take A.length ++ ((args.drop A.length).take M.length ++ (args.drop A.length).drop M.length) := by
    rw [List.take_append_drop, List.take_append_drop]
  generalize args.take A.length = as, (args.drop A.length).take M.length = ms, (args.drop A.length).drop M.length = bs,
    (by simp; omega : (args.take A.length).length = A.length) = la, (by simp; omega : ((args.drop A.length).take M.length).length = M.length) = lm at eq
  subst eq
  rw [zip3 la lm] at hl
  simp only [List.mapM_append, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩ := hl
  have ba := buffers_of (fun y k => List.all_eq_true.1 ha _ (List.of_mem_zip k).1) hx
  have bb := buffers_of (fun y k => List.all_eq_true.1 hb _ (List.of_mem_zip k).1) hz
  rw [areas_of m ba] at hx; rw [areas_of m bb] at hz
  cases hx; cases hz
  simp only [List.flatten_append, flat_single, widen, Bool.false_eq_true, ite_false] at ok ap
  exact ⟨as, ms, bs, y, rfl, la, lm, by simp at len; omega, ba, bb, hy, ok, ap⟩

def silent : Param → Bool
  | .buffer _ _ _ o j _ => o.isEmpty && j.isEmpty
  | _ => true

theorem in_same (h : Ext m m1) : ∀ {Z : List Pair}, (∀ y ∈ Z, IsBuffer y) → (∀ y ∈ Z, (area y).at'.blk < m.size) → Z.flatMap (inOf m1) = Z.flatMap (inOf m)
  | [], _, _ => rfl
  | y :: Z, b, k => by
    rw [List.flatMap_cons, List.flatMap_cons, in_same h (fun y z => b y (List.mem_cons_of_mem _ z)) fun y z => k y (List.mem_cons_of_mem _ z)]
    obtain ⟨n, a, i, o, j, pub, p, rfl⟩ := b y (List.mem_cons_self ..)
    have : p.blk < m.size := k _ (List.mem_cons_self ..)
    congr 1
    exact List.map_congr_left fun s _ => h.read (p := plus p s.1) this _

theorem out_same {m m1 : Mem} : ∀ {Z : List Pair}, (∀ y ∈ Z, IsBuffer y) → (∀ y ∈ Z, ∀ o, m1.cell (area y).at'.blk o = m.cell (area y).at'.blk o) →
    Z.flatMap (outOf m1) = Z.flatMap (outOf m)
  | [], _, _ => rfl
  | y :: Z, b, k => by
    rw [List.flatMap_cons, List.flatMap_cons, out_same (fun y z => b y (List.mem_cons_of_mem _ z)) fun y z => k y (List.mem_cons_of_mem _ z)]
    obtain ⟨n, a, i, o, j, pub, p, rfl⟩ := b y (List.mem_cons_self ..)
    have := k _ (List.mem_cons_self ..)
    congr 1
    exact List.map_congr_left fun s _ => List.map_congr_left fun t _ => this _

theorem out_silent (m : Mem) {M : List Param} (ms : List Val) (h : M.all silent = true) : (M.zip ms).flatMap (outOf m) = [] :=
  List.flatMap_eq_nil_iff.2 fun ⟨a, v⟩ k => by
    have := List.all_eq_true.1 h a (List.of_mem_zip k).1
    cases a <;> cases v <;> try rfl
    simp only [silent, Bool.and_eq_true, List.isEmpty_iff] at this
    simp [outOf, this.1]

/-- What is claimed after the call. -/
def After (μ : Meaning) (m : Mem) (args : List Val) (ins : List Bytes) (v : Val) (m' : Mem) : Prop :=
  ((∃ outs, μ.post ins outs ∧ μ.sig.outCells m' args v = outs.map cells ∧
    if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨ v = .int 0 ∧ μ.fails ins ∧ μ.sig.Spared args m m') ∧
  m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ plainCell (m'.cell b o)

theorem relocate {P X Λ f} {shown : Nat → List Val → List Bytes → List Event} {μ : Meaning} {g : Sig} {A M M' B args as ms bs lm ms' ins}
    (callee : ServesWith P X Λ f { μ with sig := g } fun n a s l => l = shown n a s)
    (e : μ.sig.params = A ++ (M ++ B)) (e' : g.params = A ++ (M' ++ B)) (st : g.status = μ.sig.status) (pub : g.inPublic = μ.sig.inPublic)
    (nf : ∀ i, ¬μ.fails i) (sm : M.all silent = true) (sm' : M'.all silent = true) (c : Cut A M B m args as ms bs lm) (x : Ext m m1) (ld : P.Loaded m)
    (pl : μ.sig.Plain m args) (hi : μ.sig.inCells m args = ins.map cells) (pre : μ.pre ins)
    (lm2 : ms'.length = M'.length) (bm : ∀ y ∈ M'.zip ms', IsBuffer y)
    (okm : ∀ y ∈ M'.zip ms', m1.ok (area y).at' (area y).size (area y).align = true ∧
      (∀ k, k < (area y).size → plainCell (m1.cell (area y).at'.blk ((area y).at'.off + k))) ∧
      ∀ z ∈ A.zip as ++ B.zip bs, (area z).written = true → (area z).at'.apart (area z).size (area y).at' (area y).size = true)
    (inm : (M'.zip ms').flatMap (inOf m1) = (M.zip ms).flatMap (inOf m)) :
    ∃ v m2, Ev P X Λ (.call f (as ++ (ms' ++ bs))) #[] m1 (.ok [v]) #[] m2 (shown (m.size + 1) (as ++ (ms' ++ bs)) (μ.seen ins)) ∧
      m2.size = m1.size ∧ (∀ b, form m2 b = form m1 b) ∧ (μ.sig.status = true → ∃ n, v = .int n) ∧ (μ.sig.status = false → v = .unset) ∧
      ∀ m3 : Mem, m3.size = m2.size → (∀ b, b < m.size → m3[b]? = m2[b]?) → After μ m args ins v (m3.shrink m.size) := by
  have z := zip3 (B := B) (bs := bs) c.la c.lm'
  have z' := zip3 (B := B) (bs := bs) c.la lm2
  have oka : ∀ y ∈ A.zip as ++ B.zip bs, m.ok (area y).at' (area y).size (area y).align = true ∧
      ((area y).written = true → m.room (area y).at' (area y).size (area y).align = true) := fun y k =>
    c.ok _ (by rcases List.mem_append.1 k with k | k <;> simp only [List.mem_append, List.mem_map] <;> first | exact .inl ⟨y, k, rfl⟩ | exact .inr (.inr ⟨y, k, rfl⟩))
  have lt : ∀ y ∈ A.zip as ++ B.zip bs, (area y).at'.blk < m.size := fun y k => (Ly.ok_facts (oka y k).1).1
  have unw : ∀ y ∈ M'.zip ms', (area y).written = false := fun y k => by
    obtain ⟨n, a, i, o, j, pub, p, rfl⟩ := bm y k
    have := List.all_eq_true.1 sm' _ (List.of_mem_zip k).1
    simp only [silent, Bool.and_eq_true, List.isEmpty_iff] at this
    simp [area, this.1, this.2]
  have all : ∀ y ∈ g.params.zip (as ++ (ms' ++ bs)), IsBuffer y := by
    rw [e', z']; intro y k
    simp only [List.mem_append] at k
    exact k.elim (c.ba y) fun k => k.elim (bm y) (c.bb y)
  have fit : g.Fits m1 (as ++ (ms' ++ bs)) := by
    refine ⟨by simp [e', c.la, lm2, c.lb], _, areas_of m1 all, ?_, ?_⟩ <;> rw [flat_single, e', z']
    · intro a k0
      obtain ⟨y, k, rfl⟩ := List.mem_map.1 k0
      show m1.ok (area y).at' _ _ = true ∧ (_ → m1.room (area y).at' _ _ = true)
      rcases (List.mem_append.1 k).imp_right List.mem_append.1 with k | k | k
      · exact ⟨x.ok (oka y (List.mem_append_left _ k)).1, fun w => x.room ((oka y (List.mem_append_left _ k)).2 w)⟩
      · exact ⟨(okm y k).1, fun w => by rw [unw y k] at w; cases w⟩
      · exact ⟨x.ok (oka y (List.mem_append_right _ k)).1, fun w => x.room ((oka y (List.mem_append_right _ k)).2 w)⟩
    · have ap := c.apart
      simp only [List.map_append, List.pairwise_append, List.mem_append] at ap ⊢
      refine ⟨ap.1, ⟨List.pairwise_of_forall_mem_list fun a ha b hb w => ?_, ap.2.1.2.1, fun a ha b hb w => ?_⟩, fun a ha b hb w => ?_⟩
      · obtain ⟨y, k, rfl⟩ := List.mem_map.1 ha; obtain ⟨y', k', rfl⟩ := List.mem_map.1 hb
        simp [unw y k, unw y' k'] at w
      · obtain ⟨y, k, rfl⟩ := List.mem_map.1 ha; obtain ⟨y', k', rfl⟩ := List.mem_map.1 hb
        exact apart_symm ((okm y k).2.2 y' (List.mem_append_right _ k') (by simpa [unw y k] using w))
      · rcases hb with hb | hb
        · obtain ⟨y, k, rfl⟩ := List.mem_map.1 ha; obtain ⟨y', k', rfl⟩ := List.mem_map.1 hb
          exact (okm y' k').2.2 y (List.mem_append_left _ k) (by simpa [unw y' k'] using w)
        · exact ap.2.2 a ha b (.inr hb) w
  have old : ∀ y ∈ A.zip as ++ B.zip bs, y ∈ μ.sig.params.zip args := fun y k => by
    rw [e, c.eq, z]; simp only [List.mem_append] at k ⊢; exact k.imp_right .inr
  have pl' : g.Plain m1 (as ++ (ms' ++ bs)) := fun n a i o j pub p k t ht => by
    rw [e', z'] at k
    by_cases q : (Param.buffer n a i o j pub, Val.ptr p) ∈ M'.zip ms'
    · exact (okm _ q).2.1 t ht
    · have k : (Param.buffer n a i o j pub, Val.ptr p) ∈ A.zip as ++ B.zip bs := by simp only [List.mem_append] at k ⊢; exact k.imp_right (·.resolve_left q)
      rw [x.cell (b := p.blk) (lt _ k)]; exact pl n a i o j pub p (old _ k) t ht
  have hi' : g.inCells m1 (as ++ (ms' ++ bs)) = ins.map cells := by
    rw [← hi]
    show (g.params.zip _).flatMap (inOf m1) = (μ.sig.params.zip _).flatMap (inOf m)
    rw [e, e', c.eq, z, z']
    simp only [List.flatMap_append, inm, in_same x c.ba fun y k => lt y (List.mem_append_left _ k), in_same x c.bb fun y k => lt y (List.mem_append_right _ k)]
  obtain ⟨v, m2, l, ev, rfl, res, sz, fm, fr⟩ := callee m1 _ ins (x.loaded ld) fit pl' hi' pre
  refine ⟨v, m2, by simpa only [x.1, Meaning.seen, pub] using ev, sz, fm, fun s => ?_, fun s => ?_, fun m3 s3 k3 => ?_⟩
  · rcases res with ⟨_, _, _, r⟩ | r
    · rw [show g.status = true from st ▸ s] at r; exact r.imp fun _ h => h.2
    · exact ⟨0, r.1⟩
  · rcases res with ⟨_, _, _, r⟩ | r
    · rw [show g.status = false from st ▸ s] at r; exact r
    · exact (nf _ r.2.1).elim
  have get : ∀ b, (m3.shrink m.size)[b]? = if b < m.size then m2[b]? else none := fun b => by
    have := x.1
    simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
    by_cases hb : b < m.size
    · rw [ite_eq_left (by omega), ite_eq_left hb, Nat.zero_add, k3 b hb]
    · rw [ite_eq_right (by omega), ite_eq_right hb]
  have cell : ∀ b, b < m.size → ∀ o, Mem.cell (m3.shrink m.size) b o = m2.cell b o := fun b hb o => by simp only [Mem.cell, get, hb, ite_true]
  refine ⟨.inl ?_, by have := x.1; simp; omega, fun b => ?_, fun b o => ?_⟩
  · obtain ⟨outs, a, b, d⟩ := res.resolve_right fun r => nf _ r.2.1
    refine ⟨outs, a, ?_, st ▸ d⟩
    rw [← b]
    show (μ.sig.params.zip _).flatMap (outOf _) ++ _ = (g.params.zip _).flatMap (outOf m2) ++ _
    rw [e, e', c.eq, z, z', st]
    simp only [List.flatMap_append, out_silent _ _ sm, out_silent _ _ sm', out_same c.ba fun y k => cell _ (lt y (List.mem_append_left _ k)),
      out_same c.bb fun y k => cell _ (lt y (List.mem_append_right _ k))]
  · by_cases hb : b < m.size
    · have := fm b; simp only [form, x.2 b hb] at this ⊢; rw [get, ite_eq_left hb, this]
    · simp only [form]; rw [get, ite_eq_right hb, Array.getElem?_eq_none (by omega)]
  · by_cases hb : b < m.size
    · rw [cell b hb, ← x.cell hb]
      refine (fr b o).imp_right fun ⟨⟨n, a, i, l, j, pub, p, s, k, hs, r⟩, w⟩ => ⟨⟨n, a, i, l, j, pub, p, s, ?_, hs, r⟩, w⟩
      rw [show (Meaning.mk g μ.pre μ.post μ.shows μ.fails μ.hashes).sig.params = _ from e', z'] at k
      by_cases q : (Param.buffer n a i l j pub, Val.ptr p) ∈ M'.zip ms'
      · have := unw _ q
        simp only [area, Bool.not_eq_false', List.isEmpty_iff] at this
        rw [this] at hs; cases hs
      · exact old _ (by simp only [List.mem_append] at k ⊢; exact k.imp_right (·.resolve_left q))
    · exact .inl (by simp only [Mem.cell]; rw [get, ite_eq_right hb, Array.getElem?_eq_none (by omega)])

end PQ.Port
