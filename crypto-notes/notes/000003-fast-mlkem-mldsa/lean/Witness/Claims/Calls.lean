import TCB.Portable
import Proof.Top.BigAgree
import Proof.Top.Actual
import Witness.Top.Witness
/-! # Valid calls, and functions that do nothing -/
namespace PQ
open NistP.Edge Top
open Spec.Keccak (little real)

variable {P : Program} {X : Outside} {Λ : Leak} {f : String} {μ : Meaning} {api : String → Meaning → Prop}
  {claim : Perm → String → Meaning → Prop}

/-- Some memory, arguments and inputs satisfy the hypotheses of the contract. -/
def Meaning.Valid (μ : Meaning) (P : Program) : Prop :=
  ∃ g m args ins, Like μ.sig g ∧ P.Loaded m ∧ g.Fits m args ∧ g.Plain m args ∧ g.inCells m args = ins.map cells ∧ μ.pre ins

def Served (api : String → Meaning → Prop) (P : Program) (X : Outside) (Λ : Leak) : Prop :=
  ∀ f μ, api f μ → ∀ g, Like μ.sig g → Serves P X Λ f { μ with sig := g }

/-- No call changes memory. -/
def Silent (P : Program) (X : Outside) (Λ : Leak) (f : String) : Prop :=
  ∀ args m v m' l, Ev P X Λ (.call f args) #[] m (.ok [v]) #[] m' l → m' = m

/-- Some call returns `n`. -/
def Gives (P : Program) (X : Outside) (Λ : Leak) (f : String) (n : Nat) : Prop :=
  ∃ args m m' l, Ev P X Λ (.call f args) #[] m (.ok [.int n]) #[] m' l

/-- The body is empty or returns a constant. -/
def Idle (F : Func) : Prop := F.body = .unset ∨ ∃ k, F.body = .ret (.num k)

/-! ## Calls described by the contents of their arguments -/

/-- Contents for each parameter. -/
def Ready : List Param → List (List Cell) → Prop
  | [], [] => True
  | .word _ :: l, x :: c => (∃ b : Bytes, b.length = 8 ∧ x = cells b) ∧ Ready l c
  | .const _ :: l, _ :: c => Ready l c
  | .buffer n a _ _ _ _ :: l, x :: c => (0 < a ∧ x.length = n ∧ ∀ y ∈ x, plainCell y) ∧ Ready l c
  | _, _ => False

def view (x : List Cell) (s : Span) : List Cell := (List.range (s.2 - s.1)).map fun i => x.getD (s.1 + i) .unset

def given : List Param → List (List Cell) → List (List Cell)
  | .word _ :: l, x :: c => x :: given l c
  | .buffer _ _ i _ _ _ :: l, x :: c => i.map (view x) ++ given l c
  | _ :: l, _ :: c => given l c
  | _, _ => []

def results : List Param → List (List Cell) → List (List Cell)
  | .buffer _ _ _ o _ _ :: l, x :: c => o.map (view x) ++ results l c
  | _ :: l, _ :: c => results l c
  | _, _ => []

/-- The arguments are these words, and pointers to whole blocks. -/
def Tight (m : Mem) : List Param → List Val → List (List Cell) → Prop
  | [], [], [] => True
  | .word _ :: l, v :: a, x :: c => ((∃ b : Bytes, b.length = 8 ∧ x = cells b) ∧ (encode 8 v).getD [] = x) ∧ Tight m l a c
  | .const _ :: l, _ :: a, _ :: c => Tight m l a c
  | .buffer n al _ _ _ _ :: l, .ptr p :: a, _ :: c => (0 < al ∧ p.blk < m.size ∧ p.off = 0 ∧ m.extent p.blk = n) ∧ Tight m l a c
  | _, _, _ => False

def contents (m : Mem) : List Param → List Val → List (List Cell) → List (List Cell)
  | .buffer n _ _ _ _ _ :: l, .ptr p :: a, _ :: c => m.read p n :: contents m l a c
  | _ :: l, _ :: a, x :: c => x :: contents m l a c
  | _, _, _ => []

theorem span_view {m : Mem} {p : Ptr} {n} (h : p.off = 0) (e : m.extent p.blk = n) (s : Span) : spanCells m p s = view (m.read p n) s :=
  List.map_congr_left fun i _ => by
    simp only [plus, h, Nat.zero_add, Mem.read, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases k : s.1 + i < n
    · simp [k]
    · rw [List.getElem?_eq_none (by simpa using k)]
      simp only [Mem.cell, Mem.extent] at e ⊢
      cases b : m[p.blk]? with
      | none => rfl
      | some x => simp only [b, Option.map_some, Option.getD_some] at e; simp [Array.getElem?_eq_none (show x.cells.size ≤ s.1 + i by omega)]

theorem Tight.move {m m' : Mem} (s : m.size ≤ m'.size) (e : ∀ b, b < m.size → m'.extent b = m.extent b) :
    ∀ {l a c}, Tight m l a c → Tight m' l a c
  | [], [], [], _ => trivial
  | .word _ :: _, _ :: _, _ :: _, h => ⟨h.1, h.2.move s e⟩
  | .const _ :: l, _ :: a, _ :: c, h => Tight.move (l := l) (a := a) (c := c) s e h
  | .buffer .. :: _, .ptr _ :: _, _ :: _, ⟨⟨a, b, c, d⟩, h⟩ => ⟨⟨a, by omega, c, (e _ b).trans d⟩, h.move s e⟩

theorem Tight.same {m m' : Mem} (e : ∀ b o, b < m.size → m'.cell b o = m.cell b o) :
    ∀ {l a c}, Tight m l a c → contents m' l a c = contents m l a c
  | [], [], [], _ => rfl
  | .word _ :: _, _ :: _, _ :: _, h => congrArg _ (h.2.same e)
  | .const _ :: l, _ :: a, x :: c, h => congrArg (x :: ·) (Tight.same e (show Tight m l a c from h))
  | .buffer .. :: _, .ptr _ :: _, _ :: _, ⟨⟨_, b, _⟩, h⟩ => by
    simp only [contents, h.same e]; exact congrArg (· :: _) (List.map_congr_left fun _ _ => e _ _ b)

theorem Tight.sees {m : Mem} {g : Sig} : ∀ {l a c}, Tight m l a c →
    Sig.inCells { g with params := l } m a = given l (contents m l a c) ∧
    ∀ v, Sig.outCells { g with params := l } m a v = results l (contents m l a c) ++ if g.status then [(encode 8 v).getD []] else []
  | [], [], [], _ => ⟨rfl, fun _ => rfl⟩
  | .word _ :: _, _ :: _, _ :: _, h => by
    have := h.2.sees (g := g); simp only [Sig.inCells, Sig.outCells] at this ⊢
    simpa [contents, given, results, h.1.2] using this
  | .const _ :: l, _ :: a, _ :: c, h => by
    have := Tight.sees (g := g) (show Tight m l a c from h); simp only [Sig.inCells, Sig.outCells] at this ⊢
    simpa [contents, given, results] using this
  | .buffer .. :: _, .ptr _ :: _, _ :: _, ⟨⟨_, _, b, d⟩, h⟩ => by
    have := h.sees (g := g); simp only [Sig.inCells, Sig.outCells] at this ⊢
    simp only [List.zip_cons_cons, List.flatMap_cons, contents, given, results, this.1, List.append_assoc, this.2,
      funext (span_view b d), implies_true, and_self]

theorem Tight.ready {m : Mem} : ∀ {l a c}, Tight m l a c →
    (∀ n al i o j pub p, (Param.buffer n al i o j pub, Val.ptr p) ∈ l.zip a → ∀ k, k < n → plainCell (m.cell p.blk (p.off + k))) →
    Ready l (contents m l a c)
  | [], [], [], _, _ => trivial
  | .word _ :: _, _ :: _, _ :: _, h, k => ⟨h.1.1, h.2.ready fun _ _ _ _ _ _ _ q => k _ _ _ _ _ _ _ (List.mem_cons_of_mem _ q)⟩
  | .const _ :: l, _ :: a, _ :: c, h, k =>
    Tight.ready (l := l) (a := a) (c := c) h fun _ _ _ _ _ _ _ q => k _ _ _ _ _ _ _ (List.mem_cons_of_mem _ q)
  | .buffer .. :: _, .ptr _ :: _, _ :: _, h, k =>
    ⟨⟨h.1.1, by simp [Mem.read], fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact k _ _ _ _ _ _ _ List.mem_cons_self i (List.mem_range.1 hi)⟩,
      h.2.ready fun _ _ _ _ _ _ _ q => k _ _ _ _ _ _ _ (List.mem_cons_of_mem _ q)⟩

theorem placed (m0 : Mem) : ∀ (l : List Param) (c : List (List Cell)), Ready l c →
    ∃ (m : Mem) (args : List Val) (A : List (List Area)), args.length = l.length ∧ m0.size ≤ m.size ∧ (∀ b, b < m0.size → m[b]? = m0[b]?) ∧
      (∀ b o, m0.size ≤ b → plainCell (m.cell b o)) ∧ (∀ m', (l.zip args).mapM (fun x => x.1.areas m' x.2) = some A) ∧
      (∀ a ∈ A.flatten, a.at'.blk < m.size ∧ m.room a.at' a.size a.align = true) ∧ A.flatten.Pairwise (fun a b => a.at'.blk ≠ b.at'.blk) ∧
      (∀ p, .ptr p ∈ args → m0.size ≤ p.blk) ∧ Tight m l args c ∧ contents m l args c = c
  | [], [], _ => ⟨m0, [], [], rfl, Nat.le_refl _, fun _ _ => rfl, fun b o h => .inl (by simp [Mem.cell, Array.getElem?_eq_none h]),
      fun _ => rfl, by simp, by simp, by simp, trivial, rfl⟩
  | .const v :: l, x :: c, ok => by
    obtain ⟨m, args, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := placed m0 l c ok
    exact ⟨m, .int v :: args, [] :: A, by simp [h1], h2, h3, h4, fun m' => by rw [List.zip_cons_cons, List.mapM_cons, h5]; simp [Param.areas],
      h6, h7, by simpa using h8, h9, congrArg _ h10⟩
  | .word _ :: l, x :: c, ⟨⟨b, hb, e⟩, ok⟩ => by
    obtain ⟨m, args, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := placed m0 l c ok
    have := word_of_little hb
    exact ⟨m, .int (little b) :: args, [] :: A, by simp [h1], h2, h3, h4,
      fun m' => by rw [List.zip_cons_cons, List.mapM_cons, h5]; simp [Param.areas, this.1],
      h6, h7, by simpa using h8, ⟨⟨⟨b, hb, e⟩, by rw [encode_word, this.2, e]⟩, h9⟩, congrArg _ h10⟩
  | .buffer n al i o j pub :: l, x :: c, ⟨⟨al0, len, pl⟩, ok⟩ => by
    obtain ⟨m, args, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := placed m0 l c ok
    let p : Ptr := ⟨m.size, 0, n, 0⟩
    let m1 : Mem := m.push ⟨x.toArray, true, al, none, 0⟩
    have old : ∀ b, b < m.size → m1[b]? = m[b]? := fun b hb => by simp only [m1, Array.getElem?_push, ite_eq_right (show b ≠ m.size by omega)]
    refine ⟨m1, .ptr p :: args, [⟨p, n, al, !(o ++ j).isEmpty⟩] :: A, by simp [h1], by simp only [m1, Array.size_push]; omega,
      fun b hb => (old b (by omega)).trans (h3 b hb), fun b k hb => ?_, fun m' => ?_, fun a ha => ?_, ?_, fun q hq => ?_,
      ⟨⟨al0, by simp [p, m1], rfl, by simp [p, m1, Mem.extent_push, len]⟩,
        h9.move (by simp [m1]) fun b hb => by simp only [Mem.extent, old b hb]⟩, ?_⟩
    · rw [Mem.cell_push]; split
      · cases e : x[k]? with
        | none => exact .inl (by simp [e])
        | some y => simpa [e] using pl y (List.mem_of_getElem? e)
      · exact h4 b k hb
    · rw [List.zip_cons_cons, List.mapM_cons, h5]; rfl
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨by simp [p, m1], by simp [Mem.room, Mem.ok, p, m1, Block.aligned, len]⟩
      · have := h6 a ha
        exact ⟨by simp only [m1, Array.size_push]; omega, (form_ok (by simp only [form, old _ this.1])).2.trans this.2⟩
    · exact List.pairwise_cons.2 ⟨fun b hb => by have := (h6 b hb).1; simp only [p]; omega, h7⟩
    · rcases List.mem_cons.1 hq with e | hq
      · cases e; exact h2
      · exact h8 q hq
    · rw [contents, h9.same fun b o hb => by simp only [Mem.cell, old b hb], h10]
      refine congrArg (· :: _) (List.ext_getElem (by simp [Mem.read, len]) fun k a b => ?_)
      simp [Mem.read, p, m1, Mem.cell, b]

theorem Ready.call (P : Program) {g : Sig} {c} (ok : Ready g.params c) : ∃ m args, P.Loaded m ∧ g.Fits m args ∧ g.Plain m args ∧
    Tight m g.params args c ∧ contents m g.params args c = c := by
  let m0 : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩ : Block)).toArray
  obtain ⟨m, args, A, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := placed m0 g.params c ok
  refine ⟨m, args, fun k d e => ?_, ⟨h1, A, h5 m, fun a ha => ⟨((Mem.room_iff ..).1 (h6 a ha).2).1, fun _ => (h6 a ha).2⟩,
    h7.imp fun h _ => by simp [Ptr.apart, h]⟩, fun _ _ _ _ _ _ p hp k _ => h4 _ _ (h8 p (List.of_mem_zip hp).2), h9⟩
  rw [h3 k (by simpa [m0] using (List.getElem?_eq_some_iff.1 e).1)]; simp [m0, e]

theorem Meaning.Valid.of (P : Program) {g : Sig} {c ins} (like : Like μ.sig g) (ok : Ready g.params c)
    (hi : given g.params c = ins.map cells) (pre : μ.pre ins) : μ.Valid P :=
  let ⟨m, args, a, b, d, t, e⟩ := ok.call P
  ⟨g, m, args, ins, like, a, b, d, (t.sees (g := g)).1.trans (e.symm ▸ hi), pre⟩

/-- The outcome of a call on the contents `c`: the value `v` and the contents `c'`. -/
theorem Serves.run (h : Serves P X Λ f μ) {c ins} (ok : Ready μ.sig.params c) (hi : given μ.sig.params c = ins.map cells) (pre : μ.pre ins) :
    ∃ (v : Val) (c' : List (List Cell)), (∀ n, v = .int n → Gives P X Λ f n) ∧ (Silent P X Λ f → c' = c) ∧ Ready μ.sig.params c' ∧
      ((∃ outs : List Bytes, results μ.sig.params c' = outs.map cells ∧
        if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n ∧ μ.post ins (outs ++ [word n]) else μ.post ins outs) ∨
        v = .int 0 ∧ μ.fails ins) := by
  obtain ⟨m, args, a, b, d, t, e⟩ := ok.call P
  obtain ⟨v, m', l, ev, -, r, sz, fm, ce⟩ := h m args ins a b d ((t.sees (g := μ.sig)).1.trans (e.symm ▸ hi)) pre
  have t' : Tight m' _ _ _ := t.move (Nat.le_of_eq sz.symm) fun b _ => by
    have := fm b; simp only [form, Mem.extent] at this ⊢
    cases x : m'[b]? <;> cases y : m[b]? <;> simp_all
  refine ⟨v, contents m' _ args c, fun n q => ⟨args, m, m', l, q ▸ ev⟩, fun s => by rw [s _ _ _ _ _ ev, e],
    t'.ready fun _ _ _ _ _ _ p hp k hk => (ce _ _).elim (fun q => q ▸ d _ _ _ _ _ _ p hp k hk) (·.2), r.imp ?_ fun x => ⟨x.1, x.2.1⟩⟩
  rintro ⟨outs, post, o, s⟩
  rw [(t'.sees (g := μ.sig)).2] at o
  split at s
  · obtain ⟨n, lt, rfl⟩ := s
    simp only [*, ite_true, encode_word] at o ⊢
    obtain ⟨o1, o2, rfl, e1, e2⟩ := List.map_eq_append_iff.1 o.symm
    obtain ⟨w, rfl, e3⟩ := List.map_eq_singleton_iff.1 e2
    cases (List.map_inj_right fun _ _ q => by simpa using q).1 e3
    exact ⟨o1, e1.symm, n, lt, rfl, post⟩
  · simp only [*, Bool.false_eq_true, ite_false, List.append_nil] at o ⊢
    exact ⟨outs, o, post⟩

/-! ## Contents -/

theorem cells_inj {a b : Bytes} (h : cells a = cells b) : a = b := (List.map_inj_right fun _ _ q => by simpa using q).1 h

theorem view_whole {x : List Cell} {n} (h : x.length = n) : view x (0, n) = x :=
  List.ext_getElem (by simp [view, h]) fun i _ b => by simp [view, b]

theorem plain_cells (b : Bytes) : ∀ y ∈ cells b, plainCell y := fun _ h => let ⟨_, _, e⟩ := List.mem_map.1 h; .inr ⟨_, e.symm⟩

/-- Uninitialised memory. -/
def blank (n : Nat) : List Cell := List.replicate n .unset

theorem plain_blank (n : Nat) : ∀ y ∈ blank n, plainCell y := fun _ h => .inl (List.eq_of_mem_replicate h)

theorem blank_ne {n : Nat} (h : 0 < n) (b : Bytes) : view (blank n) (0, n) ≠ cells b := fun e => by
  rw [blank, view_whole List.length_replicate] at e
  obtain ⟨_, _, q⟩ := List.mem_map.1 (e ▸ List.mem_replicate.2 ⟨by omega, rfl⟩ : Cell.unset ∈ cells b)
  cases q

theorem little_word {n : Nat} (h : n < 2 ^ 64) : little (word n) = n := by
  simp only [word, little, List.range, List.range.loop, List.map, List.foldr, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem like_self {g : Sig} (h : g.params.all (!isFree ·) = true) : Like g g :=
  ⟨rfl, rfl, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := List.all_eq_true.1 h _ (List.of_mem_zip hx).1
    simp_all⟩

theorem like_refl (g : Sig) : Like g g :=
  ⟨rfl, rfl, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zip]
    split
    · rename_i h; unfold isFree at h; split at h
      · exact ⟨0, ‹_›⟩
      · cases h
    · rfl⟩

theorem length_cells (b : Bytes) : (cells b).length = b.length := List.length_map _
theorem length_blank (n : Nat) : (blank n).length = n := List.length_replicate

theorem Ready.length : ∀ {l c}, Ready l c → c.length = l.length
  | [], [], _ => rfl
  | .word _ :: _, _ :: _, h | .buffer .. :: _, _ :: _, h => congrArg (· + 1) h.2.length
  | .const _ :: l, _ :: c, h => congrArg (· + 1) (Ready.length (l := l) (c := c) h)

theorem Ready.count {g : Sig} : ∀ {l c}, Ready l c → (results l c).length = (Sig.outSizes { g with params := l, status := false }).length
  | [], [], _ => rfl
  | .word _ :: _, _ :: _, h => h.2.count (g := g)
  | .const _ :: l, _ :: c, h => Ready.count (g := g) (l := l) (c := c) h
  | .buffer .. :: _, _ :: _, h => by simpa [results, Sig.outSizes] using h.2.count (g := g)

theorem untouched {n a i j pub l c} {outs : List Bytes} (pos : 0 < n) :
    results (.buffer n a i [(0, n)] j pub :: l) (blank n :: c) ≠ outs.map cells := fun h => by
  cases outs with
  | nil => cases h
  | cons b _ => exact blank_ne pos b (List.cons.inj h).1

/-- A call whose first argument is an uninitialised output cannot succeed without writing. -/
theorem writes (h : Serves P X Λ f μ) {n a pub l c ins} (e : μ.sig.params = .buffer n a [] [(0, n)] [] pub :: l) (pos : 0 < n)
    (ok : Ready μ.sig.params (blank n :: c)) (hi : given μ.sig.params (blank n :: c) = ins.map cells) (pre : μ.pre ins) (good : ¬μ.fails ins) :
    μ.Valid P ∧ ¬Silent P X Λ f ∧ (μ.sig.status = true → ∃ outs n, outs.length = (Sig.outSizes { μ.sig with status := false }).length ∧ 
      little (word n) = n ∧ μ.post ins (outs ++ [word n]) ∧ Gives P X Λ f n) := by
  obtain ⟨v, c', g, s, ok', ⟨w, r, post⟩ | ⟨-, bad⟩⟩ := h.run ok hi pre
  · refine ⟨.of P (like_refl _) ok hi pre, fun q => ?_, fun st => ?_⟩
    · rw [s q, e] at r; exact untouched pos r
    · rw [ite_eq_left st] at post
      obtain ⟨n, lt, rfl, p⟩ := post; exact ⟨w, n, by rw [← ok'.count, r, List.length_map], little_word lt, p, g n rfl⟩
  · exact (good bad).elim

/-- Inputs without results make the call return 0. -/
theorem refuses (h : Serves P X Λ f μ) {c ins} (ok : Ready μ.sig.params c) (hi : given μ.sig.params c = ins.map cells) (pre : μ.pre ins)
    (bad : ∀ outs, ¬μ.post ins outs) : Gives P X Λ f 0 := by
  obtain ⟨v, c', g, -, -, ⟨w, -, post⟩ | ⟨e, -⟩⟩ := h.run ok hi pre
  · split at post
    · obtain ⟨_, _, _, p⟩ := post; exact (bad _ p).elim
    · exact (bad _ post).elim
  · exact g 0 e

theorem last (o : List Bytes) (b : Bytes) : (o ++ [b]).getLast! = b := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some]

/-- A buffer of `n` bytes whose spans hold `o`. -/
def Holds (n : Nat) (l : List Span) (x : List Cell) (o : List Bytes) : Prop :=
  x.length = n ∧ (∀ y ∈ x, plainCell y) ∧ l.map (view x) = o.map cells ∧ o.length = l.length

theorem Holds.same {n l x o o'} (a : Holds n l x o) (b : Holds n l x o') : o = o' :=
  (List.map_inj_right fun _ _ => cells_inj).1 (a.2.2.1.symm.trans b.2.2.1)

theorem held {n a l j r al pub c} {o : List Bytes} (ok : Ready [.buffer n a [] l j false, .input r al pub] c)
    (e : results [.buffer n a [] l j false, .input r al pub] c = o.map cells) :
    ∃ x y, c = [x, y] ∧ Holds n l x o := by
  match c, ok, e with
  | [x, y], ok, e =>
    have e : l.map (view x) = o.map cells := (List.append_nil _).symm.trans e
    exact ⟨x, y, rfl, ok.1.2.1, ok.1.2.2, e, by simpa using (congrArg List.length e).symm⟩

/-! ## From the claims to served functions -/

theorem Steady.serves (h : Steady P X Λ f μ) : Serves P X Λ f μ := fun m args ins a b c d e =>
  let ⟨_, h⟩ := h; let ⟨v, m', l, ev, _, r⟩ := h m args ins a b c d e; ⟨v, m', l, ev, trivial, r⟩

/-- Consistent contracts are satisfied by external functions that are undefined where there is no contract. -/
theorem Consistent.silent {R} (h : Consistent R) :
    ∃ X Λ, (∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ) ∧ ∀ f, (∀ μ, ¬R f μ) → ∀ a m, X f a m = none := by
  classical
  obtain ⟨-, X, Λ, h⟩ := h
  refine ⟨fun f => if ∃ μ, R f μ then X f else fun _ _ => none, Λ, fun f μ r => ⟨?_, (h f μ r).2⟩, fun f n a m => by simp [n]⟩
  have := (h f μ r).1
  simpa only [Obeys, show ∃ μ, R f μ from ⟨μ, r⟩, ite_true] using this

theorem Build.Proved.served {B : Build} (h : B.Proved claim) : ∃ X Λ, Served (claim Spec.Keccak.real) (linked B.text) X Λ ∧
    ∀ f, f ∉ reserved → (∀ p ∈ B.asm, p.labels.lookup f = none) → ∀ a m, X f a m = none := by
  obtain ⟨_, _, R, b, -, c, h⟩ := h
  obtain ⟨X, Λ, o, s⟩ := (c Spec.Keccak.real).silent
  refine ⟨X, Λ, fun f μ a g l => (h.steady Spec.Keccak.real o a g l).serves, fun f r n => s f fun μ q => ?_⟩
  rcases b f μ q with ⟨-, -, p, hp, -, _, e, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · cases (n p hp).symm.trans e
  all_goals simp [reserved] at r

theorem Port.compared : Consistent Port.compares :=
  obeyed (fun _ _ ⟨_, _, e⟩ => e ▸ ⟨fun i _ _ => ⟨[word (if i[0]! = i[1]! then 0 else 1)], rfl, by
      show little (word _) = 0 ↔ _; split <;> simp only [*, little_word, Nat.reducePow, Nat.reduceLT, Nat.succ_ne_self]⟩, rfl⟩)
    fun _ _ _ _ _ _ ⟨_, n, a⟩ ⟨_, k, b⟩ x y => by
      subst a b
      cases (x.const (i := 2) rfl).symm.trans (y.const (i := 2) rfl); rfl

theorem Port.Linked.served (h : Port.Linked P api) : ∃ X Λ, Served api P X Λ ∧ ∀ f, f ≠ "memcmp" → ∀ a m, X f a m = none :=
  let ⟨X, Λ, o, s⟩ := Port.compared.silent
  ⟨X, Λ, fun f μ a g l => (h X Λ o f μ a g l).serves, fun f r => s f fun _ q => r q.1⟩

/-- The function writes to memory, or returns both 0 and 1. -/
def Active (P : Program) (X : Outside) (Λ : Leak) (f : String) : Prop := ¬Silent P X Λ f ∨ Gives P X Λ f 0 ∧ Gives P X Λ f 1

theorem Active.defined (h : Active P X Λ f) (e : P.funcs.lookup f = none) (n : ∀ a m, X f a m = none) : False := by
  have : ∀ {args m v m' l}, ¬Ev P X Λ (.call f args) #[] m (.ok [v]) #[] m' l := fun k => by
    cases k <;> simp_all
  exact h.elim (· fun _ _ _ _ _ k => (this k).elim) fun ⟨⟨_, _, _, _, k⟩, _⟩ => this k

theorem Active.busy {F} (h : Active P X Λ f) (e : P.funcs.lookup f = some F) (i : Idle F) : False := by
  obtain ⟨w, this⟩ : ∃ w, ∀ {args m v m' l}, Ev P X Λ (.call f args) #[] m (.ok [v]) #[] m' l → v = w ∧ m' = m := by
    have num (k v m) : Ev P X Λ (.code (.num k)) v m (.ok [.int k]) v m ([] ++ []) := .op (e := .ok _) rfl .nil rfl
    rcases i with i | ⟨k, i⟩
    · refine ⟨.unset, fun {_ m _ _ _} q => ?_⟩
      cases q with
      | outside q => cases q.symm.trans e
      | inside q _ _ b r =>
        cases q.symm.trans e
        obtain ⟨rfl, -, rfl, -⟩ := (Ev.op (c := .unset) (e := .ok _) rfl .nil rfl).det (i ▸ b)
        cases r; exact ⟨rfl, Mem.shrink_size m⟩
    · refine ⟨.int k, fun {_ m _ _ _} q => ?_⟩
      cases q with
      | outside q => cases q.symm.trans e
      | inside q _ _ b r =>
        cases q.symm.trans e
        obtain ⟨rfl, -, rfl, -⟩ := (Ev.op (c := .ret (.num k)) (e := .error _) rfl (.cons (num k _ _) .nil) rfl).det (i ▸ b)
        cases r; exact ⟨rfl, Mem.shrink_size m⟩
  rcases h with h | ⟨⟨_, _, _, _, a⟩, _, _, _, _, b⟩
  · exact h fun _ _ _ _ _ k => (this k).2
  · cases (this a).1.trans (this b).1.symm

/-- Every function of a served `api` is active, and its name is not reserved. -/
def Demanding (api : String → Meaning → Prop) : Prop :=
  ∀ f μ, api f μ → (f ∉ reserved ∧ standins.lookup f = none) ∧ ∀ P X Λ, Served api P X Λ → Active P X Λ f

theorem lookup_linked (h : standins.lookup f = none) : (linked P).funcs.lookup f = P.funcs.lookup f := by
  simp [linked, List.lookup_append, h]

/-- A build fails if one function of `claim` is idle, or is defined neither in C nor in assembly. -/
theorem Demanding.build (d : Demanding (claim real)) (a : claim real f μ) {B : Build}
    (h : (∃ F, B.text.funcs.lookup f = some F ∧ Idle F) ∨ B.text.funcs.lookup f = none ∧ ∀ p ∈ B.asm, p.labels.lookup f = none) :
    ¬B.Proved claim := fun k => by
  obtain ⟨X, Λ, s, n⟩ := k.served
  obtain ⟨⟨r, e⟩, act⟩ := d f μ a
  rcases h with ⟨F, h, i⟩ | h
  · exact (act _ X Λ s).busy ((lookup_linked e).trans h) i
  · exact (act _ X Λ s).defined ((lookup_linked e).trans h.1) (n f r h.2)

theorem Demanding.linked (d : Demanding api) (a : api f μ) (h : (∃ F, P.funcs.lookup f = some F ∧ Idle F) ∨ P.funcs.lookup f = none) :
    ¬Port.Linked P api := fun k => by
  obtain ⟨X, Λ, s, n⟩ := k.served
  obtain ⟨⟨r, -⟩, act⟩ := d f μ a
  rcases h with ⟨F, h, i⟩ | h
  · exact (act _ X Λ s).busy h i
  · exact (act _ X Λ s).defined h (n f fun e => r (by simp [e, reserved]))

theorem Demanding.port (d : Demanding (claim real)) (a : claim real f μ)
    (h : (∃ F, P.funcs.lookup f = some F ∧ Idle F) ∨ P.funcs.lookup f = none) : ¬Port.Proved P claim := fun k => d.linked a h k.1

/-- A name with a prefix that no reserved name or stand-in has. -/
theorem unreserved {a : String} (h : ∀ s ∈ reserved ++ standins.map (·.1), ¬a.toList <+: s.toList) (t : String) :
    a ++ t ∉ reserved ∧ standins.lookup (a ++ t) = none := by
  have : ∀ s ∈ reserved ++ standins.map (·.1), a ++ t ≠ s := fun s m e => h s m ⟨t.toList, by rw [← e, String.toList_append]⟩
  exact ⟨fun m => this _ (List.mem_append_left _ m) rfl,
    List.lookup_eq_none_iff.2 fun p m => bne_iff_ne.2 (this _ (List.mem_append_right _ (List.mem_map_of_mem m)))⟩

end PQ
