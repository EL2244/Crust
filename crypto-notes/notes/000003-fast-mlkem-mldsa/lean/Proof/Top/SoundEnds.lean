import Proof.Top.SoundJoin
/-! # The start and the end of a function -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

/-! ## Lists -/

def before {α : Type} (c : α → Nat) : List α → Nat → Nat
  | a :: l, i + 1 => c a + before c l i
  | _, _ => 0

theorem flat_get {α β : Type} {F : α → List β} : ∀ {l : List α} {i a t}, l[i]? = some a → t < (F a).length →
    (l.flatMap F)[before (fun x => (F x).length) l i + t]? = (F a)[t]?
  | b :: l, 0, a, t, h, k => by cases h; simp [before, List.getElem?_append_left k]
  | b :: l, i + 1, a, t, h, k => by
    rw [before, List.flatMap_cons, List.getElem?_append_right (by omega), ← flat_get (l := l) (i := i) h k]
    congr 1; omega

theorem before_congr {α β : Type} {c : α → Nat} {d : β → Nat} : ∀ {l : List α} {r : List β}, l.length = r.length →
    (∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → c a = d b) → ∀ i, before c l i = before d r i
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, _, 0 => rfl
  | a :: l, b :: r, h, k, i + 1 => by
    rw [before, before, k 0 a b rfl rfl, before_congr (by simpa using h) fun i => k (i + 1)]

theorem flat_length {α β : Type} {F : α → List β} : ∀ l : List α, (l.flatMap F).length = before (fun x => (F x).length) l l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, flat_length l]; rfl

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r →
    ∀ (i : Nat) a, l[i]? = some a → ∃ b, r[i]? = some b ∧ f a = some b
  | [], _, _, _, _, h => nomatch h
  | x :: l, r, e, i, a, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, h1, t, h2, rfl⟩ := e
    cases i with
    | zero => cases h; exact ⟨b, rfl, h1⟩
    | succ i => exact mapM_get h2 i a h

theorem flatMap_eq {α β γ : Type} {F : α → List γ} {G : β → List γ} : ∀ {l : List α} {r : List β}, l.length = r.length →
    (∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → F a = G b) → l.flatMap F = r.flatMap G
  | [], [], _, _ => rfl
  | a :: l, b :: r, h, k => by
    rw [List.flatMap_cons, List.flatMap_cons, k 0 a b rfl rfl, flatMap_eq (by simpa using h) fun i => k (i + 1)]

theorem apart_symm {p q : Ptr} {n k} (h : p.apart n q k = true) : q.apart k p n = true := by
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h ⊢; omega

theorem free_eq {a} (h : isFree a = true) : a = .free := by
  unfold isFree at h; split at h
  · rfl
  · cases h

/-! ## Arguments -/

def count : Param → Nat
  | .word _ => 1
  | .buffer _ _ l _ _ _ => l.length
  | _ => 0

def shapeOf : Param → Nat × Bool
  | .buffer n _ _ o j _ => (n, !(o ++ j).isEmpty)
  | _ => (0, false)

def ptrOf : Option Val → Ptr
  | some (.ptr p) => p
  | _ => ⟨0, 0, 0, 0⟩

/-- The context of a call with signature `g`, which instantiates the lengths of `g0`. -/
def ctxOf (g0 g : Sig) (size : Nat) (args : List Val) : Ctx where
  size := size
  ptr j := ptrOf args[j]?
  far a := ((List.range g0.params.length).find? fun j => isFree (g0.params.getD j default) && before count g0.params j == a).map
    fun j => (ptrOf args[j]?, (shapeOf (g.params.getD j default)).1)
  shape j := shapeOf (g0.params.getD j default)

def varFor (j n : Nat) : Param → V
  | .word _ => .sym [.seg ⟨n, 0, 8⟩]
  | .const v => .k v
  | a => if isFree a then .far n else .ptr ⟨.arg j, 0, (shapeOf a).1, 0, true, none⟩

def ObjFor (n : Nat) (o : Obj) : Param → Prop
  | .word _ | .const _ => o = ⟨1, false, 0, []⟩
  | a@(.buffer size al ins outs junk _) => if isFree a then o = ⟨1, false, 0, []⟩ else
      0 < size ∧ 0 < al ∧ (∀ x ∈ ins, x.1 ≤ x.2 ∧ x.2 ≤ size) ∧ o = ⟨al, !(outs ++ junk).isEmpty, size, lay [.junk size] ins n⟩
  | _ => False

theorem start_spec : ∀ {l j s s'}, start l j s = some s' → s'.top = s.top ∧ s'.next = s.next + before count l l.length ∧
    (∀ i, i < j → s'.objs.get i = s.objs.get i) ∧ ∃ w, s'.vars = s.vars ++ w ∧ w.length = l.length ∧
      ∀ (i : Nat) a, l[i]? = some a → w[i]? = some (varFor (j + i) (s.next + before count l i) a) ∧
        ∃ o, s'.objs.get (j + i) = some o ∧ ObjFor (s.next + before count l i) o a
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl, fun _ _ => rfl, [], by simp, rfl, fun _ _ e => nomatch e⟩
  | a :: l, j, s, s', h => by
    have key : ∀ o, ObjFor s.next o a → start l (j + 1)
        { s with vars := s.vars ++ [varFor j s.next a], objs := s.objs.set j o, next := s.next + count a } = some s' →
        s'.top = s.top ∧ s'.next = s.next + before count (a :: l) (a :: l).length ∧
        (∀ i, i < j → s'.objs.get i = s.objs.get i) ∧ ∃ w, s'.vars = s.vars ++ w ∧ w.length = (a :: l).length ∧
          ∀ (i : Nat) b, (a :: l)[i]? = some b → w[i]? = some (varFor (j + i) (s.next + before count (a :: l) i) b) ∧
            ∃ o, s'.objs.get (j + i) = some o ∧ ObjFor (s.next + before count (a :: l) i) o b := fun o ho h => by
      obtain ⟨h1, h2, h3, w, h4, h5, h6⟩ := start_spec h
      refine ⟨h1, by rw [h2]; simp [before]; omega, fun i hi => ?_, varFor j s.next a :: w, by simp [h4], by simp [h5], fun i b hb => ?_⟩
      · rw [h3 i (by omega), Trie.get_set, ite_eq_right (by omega)]
      · cases i with
        | zero => cases hb; exact ⟨rfl, o, by rw [Nat.add_zero, h3 j (by omega), Trie.get_set, ite_eq_left rfl], ho⟩
        | succ i =>
          have := h6 i b hb
          simp only [Nat.add_assoc, Nat.add_comm 1 i] at this
          exact this
    cases a with
    | word => exact key _ rfl h
    | const => exact key _ rfl h
    | pointers => cases h
    | buffer size al ins outs junk pub =>
      simp only [start] at h
      cases f : isFree (.buffer size al ins outs junk pub) <;> simp only [f, Bool.cond_true, Bool.cond_false] at h
      · obtain ⟨c, h⟩ := bif_some h
        simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at c
        refine key _ (by simp only [ObjFor, f]; exact ⟨c.1.1, c.1.2, c.2, rfl⟩) ?_
        simp only [varFor, f]; exact h
      · refine key ⟨1, false, 0, []⟩ (by simp [ObjFor, f]) ?_
        simp only [varFor, f]
        cases free_eq f; exact h

theorem lay_is {Γ : Ctx} {σ : List Bytes} {c : Nat → Cell} {size : Nat} : ∀ {ins : List Span} {l : Str} {n}, l.len = size →
    (∀ i, i < size → l.Is Γ σ i (c i)) → (∀ x ∈ ins, x.1 ≤ x.2 ∧ x.2 ≤ size) →
    (∀ (t : Nat) x, ins[t]? = some x → n + t < σ.length ∧ ∀ i, i < x.2 - x.1 → c (x.1 + i) = .byte ⟨(σ.getD (n + t) []).getD i 0⟩) →
    (lay l ins n).len = size ∧ ∀ i, i < size → (lay l ins n).Is Γ σ i (c i)
  | [], _, _, h1, h2, _, _ => ⟨h1, h2⟩
  | x :: r, l, n, h1, h2, h3, h4 => by
    have hx := h3 x (List.mem_cons_self ..)
    have hl : x.1 + Str.len [Piece.seg ⟨n, 0, x.2 - x.1⟩] ≤ l.len := by simp only [Str.len, Piece.len]; omega
    rw [lay]
    refine lay_is (ins := r) (by rw [len_put hl, h1]) (fun i hi => Is_put hl ?_) (fun y hy => h3 y (List.mem_cons_of_mem _ hy)) fun t y hy => ?_
    · split
      · rename_i k
        simp only [Str.len, Piece.len] at k
        have := h4 0 x rfl
        simp only [Str.Is, Piece.len, show i - x.1 < x.2 - x.1 by omega, ite_true]
        refine ⟨this.1, ?_⟩
        have := this.2 (i - x.1) (by omega)
        rw [show x.1 + (i - x.1) = i by omega] at this
        simpa [Piece.byte] using this
      · exact h2 i hi
    · have := h4 (t + 1) y hy
      rwa [Nat.add_comm t 1, ← Nat.add_assoc] at this

/-- What `Fits` says, argument by argument. -/
theorem fits_get {g : Sig} {m args} (h : g.Fits m args) : args.length = g.params.length ∧ ∃ A : Nat → List PQ.Area,
    (∀ (i : Nat) a, g.params[i]? = some a → ∃ x, args[i]? = some x ∧ a.areas m x = some (A i) ∧
      ∀ b ∈ A i, m.ok b.at' b.size b.align = true ∧ (b.written = true → m.room b.at' b.size b.align = true)) ∧
    ∀ i j, i < args.length → j < args.length → i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a.written = true → a.at'.apart a.size b.at' b.size = true := by
  obtain ⟨hl, l, h1, h2, h3⟩ := h
  have get : ∀ (i : Nat) a, g.params[i]? = some a → ∃ x b, args[i]? = some x ∧ l[i]? = some b ∧ a.areas m x = some b := fun i a ha => by
    have hi : i < args.length := hl ▸ (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨b, k1, k2⟩ := mapM_get h1 i (a, args[i]) (by simp [List.getElem?_zip_eq_some, ha])
    exact ⟨_, b, by simp, k1, k2⟩
  refine ⟨hl, fun i => l.getD i [], fun i a ha => ?_, fun i j hi hj ne a ha b hb w => ?_⟩
  · obtain ⟨x, b, k1, k2, k3⟩ := get i a ha
    simp only [List.getD_eq_getElem?_getD, k2, Option.getD_some]
    exact ⟨x, k1, k3, fun c hc => h2 c (List.mem_flatten.2 ⟨b, List.mem_of_getElem? k2, hc⟩)⟩
  · obtain ⟨_, u, _, k1, _⟩ := get i g.params[i] (by simp)
    obtain ⟨_, v, _, k2, _⟩ := get j g.params[j] (by simp)
    simp only [List.getD_eq_getElem?_getD, k1, k2, Option.getD_some] at ha hb
    have pw := List.pairwise_iff_getElem.1 (List.pairwise_flatten.1 h3).2
    obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.1 k1
    obtain ⟨j1, rfl⟩ := List.getElem?_eq_some_iff.1 k2
    rcases Nat.lt_or_gt_of_ne ne with c | c
    · exact pw i j i1 j1 c a ha b hb (by simp [w])
    · exact apart_symm (pw j i j1 i1 c b hb a ha (by simp [w]))

theorem like_get {g0 g : Sig} (h : Like g0 g) {i : Nat} {a} (e : g0.params[i]? = some a) :
    ∃ b, g.params[i]? = some b ∧ if isFree a then ∃ n, b = .input n else b = a := by
  have hi : i < g.params.length := h.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  exact ⟨g.params[i], by simp, h.2.2 (a, g.params[i]) (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, e]))⟩

theorem areas_buffer {m n a i o j p x A} (h : Param.areas m (.buffer n a i o j p) x = some A) :
    ∃ q, x = .ptr q ∧ A = [⟨q, n, a, !(o ++ j).isEmpty⟩] := by
  cases x <;> simp only [Param.areas, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem cells_get {b : Bytes} {i : Nat} (h : i < b.length) : (cells b)[i]? = some (.byte ⟨b.getD i 0⟩) := by
  simp [cells, List.getD_eq_getElem?_getD, h]

theorem read_get {m : Mem} {p n i} (h : i < n) : (m.read p n)[i]? = some (m.cell p.blk (p.off + i)) := by
  simp [Mem.read, h]

theorem encode_word (n : Nat) : (encode 8 (.int n)).getD [] = cells (word n) := by
  simp only [encode, Option.getD_some, cells, word, List.map_map]
  rfl

theorem cells_inj {a b : Bytes} (h : cells a = cells b) : a = b :=
  (List.map_inj_right fun _ _ e => by cases e; rfl).1 h

def inOf (m : Mem) : Param × Val → List (List Cell)
  | (.word _, v) => [(encode 8 v).getD []]
  | (.buffer _ _ l _ _ _, .ptr p) => l.map (spanCells m p)
  | (.pointers _ _ l _ first n s, .ptr p) =>
    l.map (spanCells m p) ++ (List.range n).map fun j => spanCells m (pointerAt m (plus p first) j) s
  | _ => []

theorem inCells_eq (g : Sig) (m args) : g.inCells m args = (g.params.zip args).flatMap (inOf m) := rfl

theorem sizes_of {g : Sig} {m args} {ins : List Bytes} (fits : g.Fits m args) (hi : g.inCells m args = ins.map cells) :
    ins.map (·.length) = g.inSizes := by
  obtain ⟨len, A, hA, -⟩ := fits_get fits
  have : ins.map (·.length) = (g.inCells m args).map (·.length) := by rw [hi]; simp [cells]
  rw [this, inCells_eq, List.map_flatMap]
  refine flatMap_eq (by simp [len]) fun i a b ha hb => ?_
  obtain ⟨b', x⟩ := a
  obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 ha
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans k1)
  obtain ⟨y, k3, k4, -⟩ := hA i b hb
  cases k2.symm.trans k3
  cases b <;> cases x <;> simp only [Param.areas, reduceCtorEq] at k4 <;>
    simp [inOf, spanCells, encode, Function.comp_def, List.map_const']

theorem start_sound {E : Env} {P} {g0 g : Sig} {m args ins s n} (like : Like g0 g) (hn : E.nArg = g0.params.length)
    (ld : P.Loaded m) (fits : g.Fits m args) (pl : g.Plain m args) (hi : g.inCells m args = ins.map cells)
    (e : start g0.params 0 ⟨[], .nil, g0.params.length, 0, 1, []⟩ = some s) :
    ins.map (·.length) = g.inSizes ∧ s.top = E.nArg ∧ Rel E P (ctxOf g0 g m.size args) m ins { s with vars := s.vars ++ List.replicate n .void }
      (args.toArray ++ Array.replicate n .unset) m := by
  obtain ⟨top, next, -, w, hw, wl, spec⟩ := start_spec e
  simp only [List.nil_append, Nat.zero_add] at top next hw spec
  obtain ⟨len, A, hA, sep⟩ := fits_get fits
  have len0 : args.length = g0.params.length := len.trans like.2.1
  -- each argument
  have each : ∀ (i : Nat) a, g0.params[i]? = some a → ∃ b x, g.params[i]? = some b ∧ args[i]? = some x ∧ b.areas m x = some (A i) ∧
      (∀ c ∈ A i, m.ok c.at' c.size c.align = true ∧ (c.written = true → m.room c.at' c.size c.align = true)) ∧
      (if isFree a then ∃ n, b = .input n else b = a) ∧ (inOf m (b, x)).length = count a := fun i a ha => by
    obtain ⟨b, h1, h2⟩ := like_get like ha
    obtain ⟨x, h3, h4, h5⟩ := hA i b h1
    refine ⟨b, x, h1, h3, h4, h5, h2, ?_⟩
    split at h2
    · obtain ⟨k, rfl⟩ := h2
      obtain ⟨q, rfl, -⟩ := areas_buffer h4
      cases free_eq ‹_›; rfl
    · subst h2
      obtain ⟨-, o, -, ho⟩ := spec i b ha
      cases b with
      | word => rfl
      | const => cases x <;> rfl
      | pointers => exact ho.elim
      | buffer => obtain ⟨q, rfl, -⟩ := areas_buffer h4; simp [inOf, count]
  have offs : ∀ i, before count g0.params i = before (fun x => (inOf m x).length) (g.params.zip args) i :=
    before_congr (by simp [len, like.2.1]) fun i a b ha hb => by
      obtain ⟨c, x, h1, h2, -, -, -, h3⟩ := each i a ha
      obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 hb
      cases h1.symm.trans k1; cases h2.symm.trans k2; exact h3.symm
  have str : ∀ (i : Nat) b x t c, g.params[i]? = some b → args[i]? = some x → (inOf m (b, x))[t]? = some c →
      ∃ y, ins[before count g0.params i + t]? = some y ∧ c = cells y := fun i b x t c h1 h2 h3 => by
    have := flat_get (F := inOf m) (l := g.params.zip args) (i := i) (a := (b, x)) (t := t) (List.getElem?_zip_eq_some.2 ⟨h1, h2⟩)
      (List.getElem?_eq_some_iff.1 h3).1
    rw [← inCells_eq, hi, ← offs, h3, List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨y, k1, k2⟩ := this
    exact ⟨y, k1, k2.symm⟩
  have getD : ∀ {j : Nat}, j < E.nArg → g0.params[j]? = some (g0.params.getD j default) := fun h => by
    simp [List.getD_eq_getElem?_getD, hn ▸ h]
  -- a buffer of fixed size
  have buf : ∀ j, j < E.nArg → (0 < (shapeOf (g0.params.getD j default)).1 ∨ (shapeOf (g0.params.getD j default)).2 = true) →
      ∃ size al i o k pub q, g0.params.getD j default = .buffer size al i o k pub ∧ isFree (.buffer size al i o k pub) = false ∧
        g.params[j]? = some (.buffer size al i o k pub) ∧ args[j]? = some (.ptr q) ∧ A j = [⟨q, size, al, !(o ++ k).isEmpty⟩] ∧
        m.ok q size al = true ∧ ((!(o ++ k).isEmpty) = true → m.room q size al = true) := fun j hj z => by
    obtain ⟨b, x, h1, h2, h3, h4, h5, -⟩ := each j _ (getD hj)
    generalize g0.params.getD j default = a at *
    cases f : isFree a
    · simp only [f, Bool.false_eq_true, ite_false] at h5
      subst h5
      cases b with
      | buffer size al i o k pub =>
        obtain ⟨q, rfl, h6⟩ := areas_buffer h3
        exact ⟨_, _, _, _, _, _, q, rfl, f, h1, h2, h6, h4 ⟨q, size, al, _⟩ (by rw [h6]; exact List.mem_singleton_self _)⟩
      | _ => simp [shapeOf] at z
    · cases free_eq f; simp [shapeOf, Param.free] at z
  have far : ∀ a p k, (ctxOf g0 g m.size args).far a = some (p, k) → ∃ j, j < E.nArg ∧ isFree (g0.params.getD j default) = true ∧
      before count g0.params j = a ∧ g.params[j]? = some (.input k) ∧ args[j]? = some (.ptr p) ∧ A j = [⟨p, k, 1, false⟩] ∧
      m.ok p k 1 = true := fun a p k h => by
    obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.1 h
    have hj : j < E.nArg := hn ▸ List.mem_range.1 (List.mem_of_find?_eq_some h1)
    have := List.find?_some h1
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨b, x, k1, k2, k3, k4, k5, -⟩ := each j _ (getD hj)
    rw [ite_eq_left this.1] at k5
    obtain ⟨u, rfl⟩ := k5
    obtain ⟨q, rfl, k6⟩ := areas_buffer k3
    simp only [k2, ptrOf, List.getD_eq_getElem?_getD, k1, Option.getD_some, Param.input, shapeOf, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨j, hj, this.1, this.2, k1, k2, k6, (k4 ⟨q, u, 1, _⟩ (by rw [k6]; exact List.mem_singleton_self _)).1⟩
  refine ⟨sizes_of fits hi, top.trans hn.symm, ⟨⟨rfl, ld, fun j hj z => ?_, fun i j hi hj ne wi z => ?_, fun a p k h => ?_⟩, ?_, ⟨by simp [hw, wl, len0], fun j a ha => ?_⟩,
    ⟨by simp [top, hn], by simp [top, hn, ctxOf]⟩, fun j hj => ?_, fun i hi => ?_, fun a p k h => ?_, fun _ _ => ⟨rfl, fun _ => .inl rfl⟩, fun _ _ _ _ _ => rfl⟩⟩
  · obtain ⟨size, al, i, o, k, pub, q, h1, -, -, h2, -, h3, h4⟩ := buf j hj (.inl z)
    simp only [ctxOf, h1, h2, ptrOf, shapeOf]
    have := (Mem.ok_iff ..).1 h3
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun w => ((Mem.room_iff ..).1 (h4 w)).2⟩
  · obtain ⟨size, al, _, o, k, pub, q, h1, -, -, h2, h3, -⟩ := buf i hi (.inr wi)
    obtain ⟨size', al', _, o', k', pub', q', k1, -, -, k2, k3, -⟩ := buf j hj (.inl z)
    simp only [ctxOf, h1, h2, k1, k2, ptrOf, shapeOf] at wi ⊢
    exact sep i j (by omega) (by omega) ne _ (h3 ▸ List.mem_singleton_self _) _ (k3 ▸ List.mem_singleton_self _) wi
  · obtain ⟨j, hj, f, -, -, -, k3, k4⟩ := far a p k h
    refine ⟨k4, fun i hi wi => ?_⟩
    obtain ⟨size, al, _, o, k, pub, q, h1, nf, -, h2, h3, -⟩ := buf i hi (.inr wi)
    simp only [ctxOf, h1, h2, ptrOf, shapeOf] at wi ⊢
    exact sep i j (by omega) (by omega) (by rintro rfl; rw [h1, nf] at f; cases f) _ (h3 ▸ List.mem_singleton_self _) _
      (k3 ▸ List.mem_singleton_self _) wi
  · show s.next = _
    rw [next, offs, ← List.length_map (f := cells), ← hi, inCells_eq, flat_length]
    simp [len, like.2.1]
  · simp only [hw] at ha
    by_cases hj : j < w.length
    · rw [List.getElem?_append_left hj] at ha
      have hj' : j < E.nArg := by omega
      obtain ⟨b, x, h1, h2, h3, h4, h5, -⟩ := each j _ (getD hj')
      have sp := spec j _ (getD hj')
      cases ha.symm.trans sp.1
      have hx : (args.toArray ++ Array.replicate n Val.unset).getD j .unset = x := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (show j < args.toArray.size by simp; omega), h2]
      rw [hx]
      have fr : isFree (g0.params.getD j default) = true → ((ctxOf g0 g m.size args).far (before count g0.params j)).isSome = true := fun f => by
        simp only [ctxOf, Option.isSome_map, List.find?_isSome]
        exact ⟨j, List.mem_range.2 (by omega), by simp [-List.getD_eq_getElem?_getD, f]⟩
      obtain ⟨-, o, -, ho⟩ := sp
      cases f : isFree (g0.params.getD j default)
      · generalize g0.params.getD j default = a at *
        simp only [f, Bool.false_eq_true, ite_false] at h5
        subst h5
        cases b with
        | word =>
          cases x <;> simp only [Param.areas, reduceCtorEq] at h3
          rename_i u
          split at h3
          · obtain ⟨y, k1, k2⟩ := str j _ _ 0 _ h1 h2 rfl
            rw [encode_word] at k2
            cases cells_inj k2
            obtain ⟨k3, k4⟩ := List.getElem?_eq_some_iff.1 k1
            have := V.Is.mono (ρ := ins.drop (before count g0.params j + 1))
              (fresh_is (Γ := ctxOf g0 g m.size args) (σ := ins.take (before count g0.params j)) (b := word u) (by simp [word]))
            rw [little_word ‹_›, List.length_take, Nat.min_eq_left (by omega), ← k4, List.append_assoc] at this
            simp only [Nat.add_zero, List.singleton_append, ← List.drop_eq_getElem_cons, List.take_append_drop] at this
            exact this
          · cases h3
        | const =>
          cases x <;> simp only [Param.areas, reduceCtorEq] at h3
          split at h3
          · subst_vars; rfl
          · cases h3
        | pointers => exact ho.elim
        | buffer =>
          obtain ⟨q, rfl, h6⟩ := areas_buffer h3
          simp only [varFor, f, Bool.false_eq_true, ite_false]
          refine ⟨by simp [Ctx.place, ctxOf, h2, ptrOf, shift], fun _ e => (nomatch e), .inr ?_⟩
          simp only [Ctx.blk, ctxOf, h2, ptrOf]
          exact ((Mem.ok_iff ..).1 (h4 _ (h6 ▸ List.mem_singleton_self _)).1).1
      · obtain ⟨⟨p, k⟩, hp⟩ := Option.isSome_iff_exists.1 (fr f)
        obtain ⟨j', hj'', f', same, -, k2, -⟩ := far _ p k hp
        have : j' = j := by
          have mono : ∀ {l : List Param} {a b : Nat}, a < b → l[a]? = some .free → before count l a < before count l b := by
            intro l
            induction l with
            | nil => intro _ _ _ e; cases e
            | cons c l ih =>
              intro a b h e
              obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
              cases a with
              | zero => cases e; simp [before, count, Param.free]; omega
              | succ a => have := ih (by omega : a < b) e; simp only [before]; omega
          rcases Nat.lt_trichotomy j' j with c | c | c
          · have := mono c (free_eq f' ▸ getD hj''); omega
          · exact c
          · have := mono c (free_eq f ▸ getD hj'); omega
        subst this
        cases h2.symm.trans k2
        rw [free_eq f]
        exact ⟨by simp [Ctx.link, hp], fr f⟩
    · rw [List.getElem?_append_right (by omega)] at ha
      cases (List.mem_replicate.1 (List.mem_of_getElem? ha)).2
      show _ = _
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (show args.toArray.size ≤ j by simp; omega),
        Array.getElem?_replicate]
      split <;> rfl
  · obtain ⟨-, o, h1, ho⟩ := spec j _ (getD hj)
    refine ⟨o, h1, ?_⟩
    by_cases z : 0 < (shapeOf (g0.params.getD j default)).1 ∨ (shapeOf (g0.params.getD j default)).2 = true
    · obtain ⟨size, al, i, ou, k, pub, q, k1, nf, k2, k3, -, k4, k5⟩ := buf j hj z
      simp only [k1, ObjFor, nf, Bool.false_eq_true, ite_false] at ho
      obtain ⟨z1, z2, z3, rfl⟩ := ho
      have ok := (Mem.ok_iff ..).1 k4
      have := lay_is (Γ := ctxOf g0 g m.size args) (σ := ins) (c := fun i => m.cell q.blk (q.off + i)) (l := [.junk size])
        (n := before count g0.params j) (by simp [Str.len, Piece.len]) (fun i hi => by
          simp only [Str.Is, Piece.len, hi, ite_true]
          exact pl _ _ _ _ _ _ q (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨k2, k3⟩)) i hi) z3 fun t x hx => by
          obtain ⟨y, y1, y2⟩ := str j _ _ t (spanCells m q x) k2 k3 (by simp [inOf, hx])
          refine ⟨(List.getElem?_eq_some_iff.1 y1).1, fun u hu => ?_⟩
          have hl : y.length = x.2 - x.1 := by simpa [spanCells, cells] using (congrArg List.length y2).symm
          have := congrArg (·[u]?) y2
          simp only [spanCells, read_get hu, cells_get (hl ▸ hu), plus, Option.some.injEq] at this
          simp only [List.getD_eq_getElem?_getD (l := ins), y1, Option.getD_some, ← Nat.add_assoc, this]
      refine ⟨by simp only [ctxOf, k1, shapeOf], this.1, fun _ => ?_⟩
      have b1 : (ctxOf g0 g m.size args).blk (.arg j) = q.blk := by simp [Ctx.blk, ctxOf, k3, ptrOf]
      have b2 : (ctxOf g0 g m.size args).off (.arg j) = q.off := by simp [Ctx.off, ctxOf, k3, ptrOf]
      refine ⟨this.1, b1 ▸ ok.1, ?_, ?_, fun w => b1 ▸ ((Mem.room_iff ..).1 (k5 w)).2, ?_⟩ <;> rw [b1, b2]
      · show q.off + size ≤ _; omega
      · exact ⟨z2, ok.2.2.2.2⟩
      · exact this.2
    · have : o = ⟨1, false, 0, []⟩ := by
        generalize g0.params.getD j default = a at *
        cases a with
        | buffer =>
          simp only [ObjFor] at ho
          split at ho
          · exact ho
          · exact absurd (.inl ho.1) z
        | pointers => exact ho.elim
        | _ => exact ho
      subst this
      simp only [not_or, Nat.not_lt, Nat.le_zero, Bool.not_eq_true] at z
      exact ⟨Prod.ext z.1.symm z.2.symm, rfl, fun c => absurd c (Nat.lt_irrefl _)⟩
  · exact absurd hi (by show ¬ _ < s.top; omega)
  · obtain ⟨j, -, -, rfl, k1, k2, -⟩ := far a p k h
    obtain ⟨y, y1, y2⟩ := str j _ _ 0 _ k1 k2 rfl
    exact ⟨y, y1, y2⟩

theorem covers_sound {size : Nat} {l : List Span} : ∀ {n at'}, covers size l n at' = true → ∀ i, at' ≤ i → i < size → ∃ x ∈ l, x.1 ≤ i ∧ i < x.2
  | 0, _, h, _, _, _ => by simp only [covers, Nat.ble_eq] at h; omega
  | n + 1, at', h, i, h1, h2 => by
    simp only [covers, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rename_i x e
        have := List.find?_some e
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
        by_cases c : i < x.2
        · exact ⟨x, List.mem_of_find?_eq_some e, by omega, c⟩
        · exact covers_sound h i (by omega) h2
      · cases h

def outOf (m : Mem) : Param × Val → List (List Cell)
  | (.buffer _ _ _ l _ _, .ptr p) => l.map (spanCells m p)
  | _ => []

/-- The bytes of a part of an object are in memory. -/
theorem read_data {Γ : Ctx} {σ m r o} (L : Lies Γ σ m r o) {q : Ptr} {a n : Nat} (b1 : q.blk = Γ.blk r) (b2 : q.off = Γ.off r + a)
    (h : a + n ≤ o.size) (d : (o.l.mid a n).all Piece.data = true) : m.read q n = cells ((o.l.mid a n).bytes σ) := by
  have hl : (o.l.mid a n).len = n := len_mid (L.len ▸ h)
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < n
  · obtain ⟨x, h1, h2⟩ := Is_data d (hl.symm ▸ c) (Is_mid c (L.cells (a + i) (by omega)))
    rw [read_get c, cells_get (by simp [Str.bytes, hl, c]), bytes_at (hl.symm ▸ c), h1, b1, b2, Nat.add_assoc, h2]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [cells, Str.bytes, hl]; omega)]

theorem results_sound {σ : List Bytes} {m : Mem} {t : S} : ∀ {l0 : List Param} {l : List (Param × Val)} {j r}, results t l0 j = some r →
    l0.length = l.length → (∀ (i : Nat) a b, l0[i]? = some a → l[i]? = some b → match a with
      | .buffer size _ _ outs _ _ => ∀ o, t.objs.get (j + i) = some o → (∀ x ∈ outs, (x.1 ≤ x.2 ∧ x.2 ≤ size) ∧
          (o.l.mid x.1 (x.2 - x.1)).all Piece.data = true) → outOf m b = outs.map fun x => cells ((o.l.mid x.1 (x.2 - x.1)).bytes σ)
      | _ => outOf m b = []) → l.flatMap (outOf m) = (r.map (·.bytes σ)).map cells
  | [], [], _, _, h, _, _ => by cases h; rfl
  | a :: l0, b :: l, j, r, h, hl, k => by
    have ih := fun r h => results_sound (σ := σ) (m := m) (t := t) (l0 := l0) (l := l) (j := j + 1) (r := r) h (by simpa using hl)
      fun i a b h1 h2 => by have := k (i + 1) a b h1 h2; rwa [Nat.add_comm i 1, ← Nat.add_assoc] at this
    have k0 := k 0 a b rfl rfl
    rw [List.flatMap_cons]
    cases a with
    | buffer size al ins outs junk pub =>
      simp only [results] at h
      split at h
      · rename_i o u e1 e2
        obtain ⟨c, h⟩ := bif_some h
        cases h
        simp only [Bool.and_eq_true, List.all_map, Function.comp_def] at c
        rw [ih u e2, k0 o e1 fun x hx => ⟨by simpa using List.all_eq_true.1 c.2 x hx, List.all_eq_true.1 c.1 x hx⟩]
        simp [Function.comp_def]
      · cases h
    | _ => rw [k0, ih r h]; rfl

theorem spared_get {t : S} : ∀ {l : List Param} {j0 j n al i o}, spared t l j0 = true → l[j]? = some (.buffer n al i o [] false) → o ≠ [] →
    j0 + j ∉ t.dirty ∨ ∃ ob, t.objs.get (j0 + j) = some ob ∧ ob.l = [.const 0 n]
  | a :: l, j0, 0, n, al, i, x :: o, h, e, _ => by
    cases e
    simp only [spared, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine h.1.imp (fun y z => by simp at y; exact y z) fun y => ?_
    split at y
    · exact ⟨_, ‹_›, of_decide_eq_true y⟩
    · cases y
  | _ :: _, _, 0, _, _, _, [], _, _, ne => absurd rfl ne
  | a :: l, j0, j + 1, _, _, _, _, h, e, ne => by
    have : spared t l (j0 + 1) = true := by
      unfold spared at h; split at h
      · cases ‹_ :: _ = []›
      · rename_i q; cases q; exact (Bool.and_eq_true _ _ ▸ h).2
      · rename_i q; cases q; exact h
    have := spared_get this (j := j) e ne
    rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

theorem finish_sound {E : Env} {P M ω} {g0 g : Sig} {m args σ t a x v m' p Φ} (like : Like g0 g) (hn : E.nArg = g0.params.length)
    (fits : g.Fits m args) (full : g0.params.all filled = true) (top : t.top = E.nArg)
    (h : Rel E P (ctxOf g0 g m.size args) m σ t v m') (e : V.Is (ctxOf g0 g m.size args) σ a x) (c : Calm M ω (finish g0 a t) σ p Φ) :
    ((∃ outs, Φ 0 outs p ∧ g.outCells m' args x = outs.map cells ∧
      if g.status then ∃ n, n < 2 ^ 64 ∧ x = .int n else x = .unset) ∨ x = .int 0 ∧ Φ 1 [] p ∧ g.Spared args m m') ∧ m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
      ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o) := by
  obtain ⟨len, A, hA, -⟩ := fits_get fits
  have size : m'.size = m.size := by have := h.size.2; simp only [top, ctxOf] at this; omega
  have rest : m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
      ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o) := by
    refine ⟨size, fun b => ?_, fun b o => ?_⟩ <;> by_cases hb : b < m.size
    · exact (h.frame b hb).1
    · simp [form, Array.getElem?_eq_none (show m.size ≤ b by omega), Array.getElem?_eq_none (show m'.size ≤ b by omega)]
    · refine ((h.frame b hb).2 o).imp_right fun ⟨⟨j, hj, w, h1, h2, h3⟩, pl⟩ => ⟨?_, pl⟩
      have ha : g0.params[j]? = some (g0.params.getD j default) := by simp [List.getD_eq_getElem?_getD, hn ▸ hj]
      obtain ⟨c, k1, k2⟩ := like_get like ha
      obtain ⟨y, k3, k4, -⟩ := hA j c k1
      have fl := List.all_eq_true.1 full _ (List.mem_of_getElem? ha)
      simp only [ctxOf] at w h1 h2 h3
      generalize g0.params.getD j default = a at *
      split at k2
      · cases free_eq ‹_›; cases w
      · subst k2
        cases c with
        | buffer size al ins outs junk pub =>
          obtain ⟨q, rfl, -⟩ := areas_buffer k4
          simp only [k3, ptrOf, shapeOf, Bool.not_eq_true'] at w h1 h2 h3
          simp only [filled, w, Bool.false_or] at fl
          obtain ⟨s, s1, s2, s3⟩ := covers_sound fl (o - q.off) (Nat.zero_le _) (by omega)
          exact ⟨_, _, _, _, _, _, q, s, List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨k1, k3⟩), s1, h1, by omega, by omega⟩
        | _ => cases w
    · exact .inl (by simp [Mem.cell, Array.getElem?_eq_none (show m.size ≤ b by omega), Array.getElem?_eq_none (show m'.size ≤ b by omega)])
  unfold finish at c
  refine ⟨?_, rest⟩
  cases r : results t g0.params 0 <;> simp only [r, orStuck] at c
  · cases d : decide (a = .k 0) && spared t g0.params 0 <;> simp only [d, Bool.cond_true, Bool.cond_false] at c
    · exact c.elim
    simp only [Bool.and_eq_true] at d
    cases of_decide_eq_true d.1
    refine .inr ⟨e, c, fun n al i o q hq ne k hk => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
    obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 hj
    have lt : j < g0.params.length := like.2.1 ▸ (List.getElem?_eq_some_iff.1 k1).1
    obtain ⟨b, k3, k4⟩ := like_get like (List.getElem?_eq_getElem lt)
    cases k1.symm.trans k3
    split at k4
    · obtain ⟨_, k4⟩ := k4; cases k4; exact absurd rfl ne
    have g0j : g0.params[j]? = some (.buffer n al i o [] false) := by
      rw [List.getElem?_eq_getElem lt]; exact congrArg some k4.symm
    have sh : (ctxOf g0 g m.size args).shape j = (n, !(o ++ []).isEmpty) := by
      simp only [ctxOf, List.getD_eq_getElem?_getD, g0j, Option.getD_some, shapeOf]
    have pt : (ctxOf g0 g m.size args).ptr j = q := by simp only [ctxOf, k2, ptrOf]
    rcases spared_get d.2 g0j ne with y | ⟨ob, y1, y2⟩
    · have := h.clean j (hn ▸ lt) (by simpa using y) k (by rw [sh]; exact hk)
      rw [pt] at this; exact .inl this
    · obtain ⟨o', g1, g2, -, g4⟩ := h.args j (hn ▸ lt)
      rw [Nat.zero_add] at y1
      cases y1.symm.trans g1
      have sz : ob.size = n := (congrArg Prod.fst g2).trans (congrArg Prod.fst sh)
      have := (g4 (by omega)).cells k (by omega)
      simp only [y2, Str.Is, Piece.len, hk, ite_true, Piece.Is, Piece.byte, Ctx.blk, Ctx.off, pt] at this
      exact .inr (by rw [this]; simp)
  rename_i l
  refine .inl ?_
  have outs : (g.params.zip args).flatMap (outOf m') = (l.map (·.bytes σ)).map cells :=
    results_sound r (by simp [len, like.2.1]) fun i a b h1 h2 => by
      obtain ⟨b, y⟩ := b
      obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 h2
      obtain ⟨c, k3, k4⟩ := like_get like h1
      cases k1.symm.trans k3
      obtain ⟨z, k5, k6, -⟩ := hA i b k1
      cases k2.symm.trans k5
      split at k4
      · obtain ⟨n, rfl⟩ := k4
        cases free_eq ‹_›
        obtain ⟨q, rfl, -⟩ := areas_buffer k6
        exact fun _ _ _ => rfl
      · subst k4
        cases b with
        | buffer size al ins outs junk pub =>
          obtain ⟨q, rfl, -⟩ := areas_buffer k6
          intro o ho hx
          obtain ⟨o', g1, g2, g3, g4⟩ := h.args i (hn ▸ (List.getElem?_eq_some_iff.1 h1).1)
          rw [Nat.zero_add] at ho
          cases ho.symm.trans g1
          simp only [ctxOf, List.getD_eq_getElem?_getD, h1, Option.getD_some, shapeOf, Prod.mk.injEq] at g2
          refine List.map_congr_left fun s hs => ?_
          obtain ⟨⟨s1, s2⟩, s3⟩ := hx s hs
          by_cases z : 0 < o.size
          · exact read_data (g4 z) (by simp [plus, Ctx.blk, ctxOf, k2, ptrOf]) (by simp [plus, Ctx.off, ctxOf, k2, ptrOf]) (by omega) s3
          · have e1 : s.2 - s.1 = 0 := by omega
            have : (o.l.mid s.1 0).len = 0 := len_mid (by omega)
            simp [spanCells, Str.bytes, this, e1, Mem.read, cells]
        | _ => rfl
  have oc : g.outCells m' args x = (g.params.zip args).flatMap (outOf m') ++ if g.status then [(encode 8 x).getD []] else [] := rfl
  rw [oc, outs, like.1]
  cases st : g0.status <;> simp only [st, Bool.cond_true, Bool.cond_false] at c
  · cases d : decide (a = .void) <;> simp only [d, Bool.cond_true, Bool.cond_false] at c
    · exact c.elim
    · cases of_decide_eq_true d
      exact ⟨_, c, by simp, e⟩
  · cases d : a.str <;> simp only [d] at c
    · exact c.elim
    · obtain ⟨h1, h2, h3, h4⟩ := V.str_is e d
      refine ⟨_, c, by simp [h1, (fit_is 8 h2 h4).2.2.1], _, Nat.lt_of_lt_of_le (nat_lt _) ?_, h1⟩
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h3) (by decide)

end PQ.Top
