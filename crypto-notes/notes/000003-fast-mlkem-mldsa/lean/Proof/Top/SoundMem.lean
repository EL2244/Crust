import Proof.Top.SoundStr
/-! # Memory -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {E : Env} {P : Program} {Γ : Ctx} {m0 m : Mem} {σ ρ : List Bytes} {s : S} {v : Array Val}

theorem form_eq {m m' : Mem} {b : Nat} (h : form m' b = form m b) :
    m'.extent b = m.extent b ∧ m'.opened b = m.opened b ∧ ∀ o al, m'.aligned b o al = m.aligned b o al := by
  simp only [form, Mem.extent, Mem.opened, Mem.aligned] at h ⊢
  cases e : m'[b]? <;> cases e' : m[b]? <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · simp
  · simp only [Option.getD_some, Block.aligned, h.1, h.2.1, h.2.2.1, h.2.2.2.1, true_and, implies_true]

/-- The object stays valid if its block keeps its form and its cells. -/
theorem Lies.keep {m' : Mem} {r o} (h : Lies Γ σ m r o) (size : Γ.blk r < m'.size) (f : form m' (Γ.blk r) = form m (Γ.blk r))
    (c : ∀ i, i < o.size → m'.cell (Γ.blk r) (Γ.off r + i) = m.cell (Γ.blk r) (Γ.off r + i)) : Lies Γ σ m' r o :=
  ⟨h.len, size, (form_eq f).1 ▸ h.room, ⟨h.align.1, ((form_eq f).2.2 _ _).trans h.align.2⟩, fun x => (form_eq f).2.1.trans (h.out x),
    fun i hi => c i hi ▸ h.cells i hi⟩

theorem Lies.mono {r o} (h : Lies Γ σ m r o) : Lies Γ (σ ++ ρ) m r o := { h with cells := fun i hi => (h.cells i hi).mono }

theorem Rel.extend (h : Rel E P Γ m0 σ s v m) : Rel E P Γ m0 (σ ++ ρ) { s with next := s.next + ρ.length } v m where
  ok := h.ok
  next := by simp [h.next]
  vars := ⟨h.vars.1, fun x a e => (h.vars.2 x a e).mono⟩
  size := h.size
  args j hj := let ⟨o, a, b, c, d⟩ := h.args j hj; ⟨o, a, b, c, fun z => (d z).mono⟩
  locs i hi := let ⟨o, a, b, c⟩ := h.locs i hi; ⟨o, a, b, c.mono⟩
  far a p n e := let ⟨b, x, y⟩ := h.far a p n e
    ⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1]; exact x, y⟩
  frame := h.frame
  clean := h.clean

theorem Rel.clock (h : Rel E P Γ m0 σ s v m) (c : Nat) : Rel E P Γ m0 σ { s with clock := c } v m :=
  ⟨h.ok, h.next, h.vars, h.size, h.args, h.locs, h.far, h.frame, h.clean⟩

theorem Rel.out_opened (h : Rel E P Γ m0 σ s v m) {b o} (k : Γ.Out E.nArg b o) : m0.opened b = true := by
  obtain ⟨j, hj, w, rfl, a, c⟩ := k
  exact (h.ok.bounds j hj (by omega)).2.2.2.2 w

theorem Rel.loaded (h : Rel E P Γ m0 σ s v m) : P.Loaded m := fun g d hd => by
  have e := h.ok.loaded g d hd
  have lt : g < Γ.size := h.ok.size ▸ (Array.getElem?_eq_some_iff.1 e).1
  obtain ⟨f, c⟩ := h.frame g lt
  have c' : ∀ o, m.cell g o = m0.cell g o := fun o => (c o).resolve_right fun k => by
    have := h.out_opened k.1
    simp [Mem.opened, e] at this
  simp only [form, e, Option.map_some] at f
  obtain ⟨x, hx, f⟩ := Option.map_eq_some_iff.1 f
  simp only [Prod.mk.injEq] at f
  rw [hx]
  obtain ⟨cs, w, al, ad, pa⟩ := x
  obtain ⟨f1, rfl, rfl, rfl, f5⟩ := f
  obtain rfl : pa = 0 := by simpa using f5
  congr 2
  refine Array.ext f1 fun i h1 h2 => ?_
  have := c' i
  simp only [Mem.cell, hx, e, Option.bind_some, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

abbrev Globs (E : Env) (P : Program) : Prop := ∀ g o, E.globs.get g = some o → (globsOf P.data 0).get g = some o

theorem globs_spec : ∀ {l : List (Nat × List Init)} {k g o}, (globsOf l k).get g = some o →
    ∃ d x, k ≤ g ∧ l[g - k]? = some d ∧ initPieces d.2 = some x ∧ 0 < d.1 ∧ o = ⟨d.1, false, x.len, x⟩
  | [], _, _, _, h => by simp [globsOf] at h
  | d :: r, k, g, o, h => by
    have tail : (globsOf r (k + 1)).get g = some o → ∃ d' x, k ≤ g ∧ (d :: r)[g - k]? = some d' ∧ initPieces d'.2 = some x ∧ 0 < d'.1 ∧
        o = ⟨d'.1, false, x.len, x⟩ := fun h => by
      obtain ⟨d', x, a, b, c⟩ := globs_spec h
      exact ⟨d', x, by omega, by rw [show g - k = g - (k + 1) + 1 by omega]; exact b, c⟩
    simp only [globsOf] at h
    split at h
    · rename_i x hx
      rw [Bool.cond_eq_ite] at h
      split at h
      · rw [Trie.get_set] at h
        split at h
        · rename_i z e; cases h; subst e; exact ⟨d, x, Nat.le_refl _, by simp, hx, by simpa using z, rfl⟩
        · exact tail h
      · exact tail h
    · exact tail h

theorem init_spec : ∀ {l : List Init} {x}, initPieces l = some x →
    (l.flatMap Init.cells).length = x.len ∧ ∀ i, x.Is Γ σ i ((l.flatMap Init.cells).getD i .unset)
  | [], _, h => by cases h; exact ⟨rfl, fun _ => trivial⟩
  | a :: r, x, h => by
    have key : ∀ (p : Piece), a.cells.length = p.len → (∀ i, i < p.len → p.Is Γ σ i (a.cells.getD i .unset)) →
        (initPieces r).map (cons p) = some x → ((a :: r).flatMap Init.cells).length = x.len ∧
          ∀ i, x.Is Γ σ i (((a :: r).flatMap Init.cells).getD i .unset) := fun p hl hp h => by
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨i1, i2⟩ := init_spec hy
      refine ⟨by rw [List.flatMap_cons, List.length_append, len_cons, hl, i1], fun i => Is_cons ?_⟩
      simp only [Str.Is, List.flatMap_cons, List.getD_eq_getElem?_getD] at hp i2 ⊢
      split
      · rw [List.getElem?_append_left (by omega)]; exact hp i ‹_›
      · rw [List.getElem?_append_right (by omega), hl]; exact i2 _
    cases a with
    | pad n => exact key (.junk n) (by simp [Init.cells, Piece.len]) (fun i hi => .inl (by
        simp only [Init.cells, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl)) h
    | val n w =>
      cases w <;> simp only [initPieces, reduceCtorEq] at h
      rename_i y
      refine key (.const (y % 256 ^ n) n) (by simp [Init.cells, encode, Piece.len]) (fun i hi => ?_) h
      have hi : i < n := hi
      simp only [Init.cells, encode_cells, Option.getD_some, cells, Piece.Is, Piece.byte, byte_mod _ _ _ hi, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem glob_lies (hg : Globs E P) (ld : P.Loaded m) {g o} (e : E.globs.get g = some o) :
    Lies Γ σ m (.glob g) o ∧ m.opened g = false ∧ m.extent g = o.size ∧ g < P.data.length := by
  obtain ⟨d, x, _, hd, hx, z, rfl⟩ := globs_spec (hg g o e)
  have b := ld g d hd
  obtain ⟨i1, i2⟩ := init_spec (Γ := Γ) (σ := σ) hx
  have ex : m.extent g = x.len := by simp only [Mem.extent, b, Option.map_some, Option.getD_some, List.size_toArray, i1]
  refine ⟨⟨rfl, (Array.getElem?_eq_some_iff.1 b).1, by simp only [Ctx.off, Ctx.blk, ex]; omega, ⟨z, ?_⟩, nofun, fun i _ => ?_⟩,
    by simp [Mem.opened, b], ex, (List.getElem?_eq_some_iff.1 hd).1⟩
  · simp [Ctx.off, Ctx.blk, Mem.aligned, b, Block.aligned]
  · have := i2 i
    simp only [Ctx.off, Ctx.blk, Mem.cell, b, Option.bind_some, Nat.zero_add, List.getElem?_toArray]
    rwa [List.getD_eq_getElem?_getD] at this

theorem objOf_arg {j o} (e : objOf E s (.arg j) = some o) : j < E.nArg ∧ s.objs.get j = some o := by
  simp only [objOf, Bool.cond_eq_ite, Nat.blt_eq] at e; split at e
  · exact ⟨‹_›, e⟩
  · cases e

theorem objOf_loc {i o} (e : objOf E s (.loc i) = some o) : E.nArg + i < s.top ∧ s.objs.get (E.nArg + i) = some o := by
  simp only [objOf, Bool.cond_eq_ite, Nat.blt_eq] at e; split at e
  · exact ⟨‹_›, e⟩
  · cases e

theorem Rel.shape (h : Rel E P Γ m0 σ s v m) {j o} (e : objOf E s (.arg j) = some o) :
    j < E.nArg ∧ (Γ.shape j).1 = o.size ∧ (Γ.shape j).2 = o.out ∧ (0 < o.size → Lies Γ σ m (.arg j) o) := by
  obtain ⟨hj, e⟩ := objOf_arg e
  obtain ⟨o', a, b, _, d⟩ := h.args j hj
  cases a.symm.trans e
  exact ⟨hj, by rw [← b], by rw [← b], d⟩

theorem Rel.lies (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {r o} (e : objOf E s r = some o) (z : 0 < o.size) : Lies Γ σ m r o := by
  cases r with
  | arg j => exact (h.shape e).2.2.2 z
  | glob g => exact (glob_lies hg h.loaded e).1
  | loc i =>
    obtain ⟨hi, e⟩ := objOf_loc e
    obtain ⟨o', a, _, d⟩ := h.locs i hi
    cases a.symm.trans e; exact d

theorem access_spec {p : Place} {n al o} (e : access E s p n al = some o) : objOf E s p.r = some o ∧ 0 < o.size ∧ p.lo ≤ p.off ∧
    p.off + reach p.ix + n ≤ p.hi ∧ p.hi ≤ o.size ∧ (al = 1 ∨ p.ix = none ∧ o.align % al = 0 ∧ p.off % al = 0) := by
  unfold access at e
  split at e
  · rw [Bool.cond_eq_ite] at e
    split at e <;> cases e
    rename_i a k
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Option.isNone_iff_eq_none, and_assoc] at k
    exact ⟨a, k⟩
  · cases e

theorem place_spec (p : Place) : (Γ.place σ p).blk = Γ.blk p.r ∧ (Γ.place σ p).off = Γ.off p.r + p.off + shift σ p.ix := by
  unfold Ctx.place; split
  · rename_i j a _; rw [a]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem shift_le {p : Place} (k : p.Known Γ σ) : shift σ p.ix ≤ reach p.ix := by
  cases e : p.ix with
  | none => exact Nat.le_refl _
  | some x => exact Nat.mul_le_mul_left _ (k.1 x e).2

theorem writable_spec {p : Place} {o} (w : writable p o = true) : o.out = true ∧ p.ix = none ∧ ∀ g, p.r ≠ .glob g := by
  simp only [writable, Bool.and_eq_true, Option.isNone_iff_eq_none] at w
  exact ⟨w.1.1, w.1.2, fun g e => by simp [e] at w⟩

/-- The bounds of the pointer are at least as wide as those of the place. -/
theorem place_bounds (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {p : Place} {n al o} (e : access E s p n al = some o) :
    (Γ.place σ p).lo ≤ Γ.off p.r + p.lo ∧ Γ.off p.r + p.hi ≤ (Γ.place σ p).hi ∧ (Γ.place σ p).hi ≤ m.extent (Γ.blk p.r) := by
  obtain ⟨a, z, _, _, hi, _⟩ := access_spec e
  have room := (h.lies hg a z).room
  unfold Ctx.place; split
  · rename_i j r _
    rw [r] at a room ⊢
    obtain ⟨hj, s1, _⟩ := h.shape a
    obtain ⟨b1, b2, b3, b4, _⟩ := h.ok.bounds j hj (by omega)
    have := (form_eq (h.frame _ b1).1).1
    simp only [Ctx.off, Ctx.blk]; omega
  · exact ⟨Nat.le_refl _, Nat.le_refl _, by simp only; omega⟩

/-- An access that the symbolic executor allows is valid. -/
theorem access_ok (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {p : Place} {n al o} (k : p.Known Γ σ) (e : access E s p n al = some o) :
    objOf E s p.r = some o ∧ Lies Γ σ m p.r o ∧ p.off + reach p.ix + n ≤ o.size ∧ shift σ p.ix ≤ reach p.ix ∧
      m.ok (Γ.place σ p) n al = true ∧ (Γ.place σ p).blk = Γ.blk p.r ∧ (Γ.place σ p).off = Γ.off p.r + p.off + shift σ p.ix ∧
      (writable p o = true → m.room (Γ.place σ p) n al = true) := by
  obtain ⟨b1, b2, b3⟩ := place_bounds (σ := σ) hg h e
  obtain ⟨a, z, lo, hi, _, al'⟩ := access_spec e
  have L := h.lies hg a z
  have sh := shift_le k
  obtain ⟨p1, p2⟩ := place_spec (Γ := Γ) (σ := σ) p
  have ok : m.ok (Γ.place σ p) n al = true := by
    rw [Mem.ok_iff, p1, p2]
    refine ⟨L.blk, by omega, by omega, b3, ?_⟩
    rcases al' with rfl | ⟨x, y, w⟩
    · exact Mem.aligned_one _ _ _ L.blk
    · refine Mem.aligned_of _ L.align.2 rfl y ?_
      rw [x]; simp only [shift, Nat.add_zero]
      rw [Nat.add_mod, w, Nat.add_zero, Nat.mod_mod]
  exact ⟨a, L, by omega, sh, ok, p1, p2, fun w => (Mem.room_iff ..).2 ⟨ok, p1 ▸ L.out (writable_spec w).1⟩⟩

/-- An object that may be written shares no byte with another. -/
theorem Rel.sep (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {r r' o o'} (e : objOf E s r = some o) (e' : objOf E s r' = some o')
    (z : 0 < o.size) (z' : 0 < o'.size) (w : o.out = true) (ne : r ≠ r') :
    Γ.blk r ≠ Γ.blk r' ∨ Γ.off r + o.size ≤ Γ.off r' ∨ Γ.off r' + o'.size ≤ Γ.off r := by
  have old : ∀ {j x}, objOf E s (.arg j) = some x → 0 < x.size → Γ.blk (.arg j) < Γ.size := fun a b =>
    (h.ok.bounds _ (h.shape a).1 (by rw [(h.shape a).2.1]; exact b)).1
  have glob : ∀ {g x}, r' = .glob g → objOf E s (.glob g) = some x → Γ.blk r ≠ Γ.blk (.glob g) := fun _ a =>
    Mem.ne_of_opened ((h.lies hg e z).out w) (glob_lies (Γ := Γ) (σ := σ) hg h.loaded a).2.1
  cases r' with
  | glob g => exact .inl (glob rfl e')
  | arg j => cases r with
    | glob g =>
      have := (glob_lies (Γ := Γ) (σ := σ) hg h.loaded e)
      have := (this.1.out w).symm.trans this.2.1
      cases this
    | loc i => have := old e' z'; exact .inl (by simp only [Ctx.blk] at *; omega)
    | arg i =>
      obtain ⟨a1, a2, a3, _⟩ := h.shape e
      obtain ⟨b1, b2, _⟩ := h.shape e'
      have := h.ok.apart i j a1 b1 (fun x => ne (x ▸ rfl)) (a3.trans w) (by omega)
      simpa only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, a2, b2, or_assoc, Ctx.blk, Ctx.off] using this
  | loc j => cases r with
    | glob g =>
      have := (glob_lies (Γ := Γ) (σ := σ) hg h.loaded e)
      have := (this.1.out w).symm.trans this.2.1
      cases this
    | loc i => exact .inl fun x => ne (by simp only [Ctx.blk] at x; rw [show i = j by omega])
    | arg i => have := old e z; exact .inl (by simp only [Ctx.blk] at *; omega)

/-- Ranges that the symbolic executor finds disjoint are disjoint, if the first is written. -/
theorem apart_ok (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {p q : Place} {n k al al' o o'} (kp : p.Known Γ σ) (kq : q.Known Γ σ)
    (e : access E s p n al = some o) (e' : access E s q k al' = some o') (w : writable p o = true)
    (a : apart p n q k = true ∨ apart q k p n = true) : (Γ.place σ p).apart n (Γ.place σ q) k = true := by
  obtain ⟨a1, _, a2, a3, _, a4, a5, _⟩ := access_ok hg h kp e
  obtain ⟨b1, _, b2, b3, _, b4, b5, _⟩ := access_ok hg h kq e'
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, a4, a5, b4, b5, or_assoc]
  by_cases ne : p.r = q.r
  · simp only [apart, ne, Bool.or_eq_true, Nat.ble_eq, ne_eq, not_true, decide_false, Bool.false_eq_true, false_or] at a
    rw [ne]; omega
  · have := h.sep hg a1 b1 (access_spec e).2.1 (access_spec e').2.1 (writable_spec w).1 ne
    omega

/-- The memory changes inside one object that may be written. -/
theorem write_ok (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {p : Place} {al o} {x : Str} {m' : Mem} (k : p.Known Γ σ)
    (e : access E s p x.len al = some o) (w : writable p o = true)
    (size : m'.size = m.size) (forms : ∀ b, form m' b = form m b)
    (inside : ∀ i, i < x.len → x.Is Γ σ i (m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i)) ∧
      ((∃ j, p.r = .loc j) ∨ m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i) = m.cell (Γ.blk p.r) (Γ.off p.r + p.off + i) ∨
        plainCell (m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i))))
    (outside : ∀ b i, ¬(b = Γ.blk p.r ∧ Γ.off p.r + p.off ≤ i ∧ i < Γ.off p.r + p.off + x.len) → m'.cell b i = m.cell b i) :
    Rel E P Γ m0 σ (write E s p o x) v m' := by
  obtain ⟨a, L, le, _⟩ := access_ok hg h k e
  obtain ⟨wo, _, ng⟩ := writable_spec w
  have z := (access_spec e).2.1
  have le' : p.off + x.len ≤ o.l.len := by rw [L.len]; omega
  have own : Lies Γ σ m' p.r { o with l := o.l.put p.off x } :=
    ⟨(len_put le').trans L.len, size ▸ L.blk, (form_eq (forms _)).1 ▸ L.room, ⟨L.align.1, ((form_eq (forms _)).2.2 _ _).trans L.align.2⟩,
      fun y => (form_eq (forms _)).2.1.trans (L.out y), fun i hi => Is_put le' (by
        split
        · have := (inside (i - p.off) (by omega)).1
          rwa [show Γ.off p.r + p.off + (i - p.off) = Γ.off p.r + i by omega] at this
        · rw [outside _ _ (by omega)]; exact L.cells i hi)⟩
  have other : ∀ {r o'}, objOf E s r = some o' → 0 < o'.size → p.r ≠ r → Lies Γ σ m' r o' := fun {r o'} b z' ne =>
    (h.lies hg b z').keep (size ▸ (h.lies hg b z').blk) (forms _) fun i hi => outside _ _ (by
      have := h.sep hg a b z z' wo ne
      omega)
  refine ⟨h.ok, h.next, h.vars, ⟨h.size.1, size.trans h.size.2⟩, fun j hj => ?_, fun i hi => ?_, h.far,
    fun b hb => ⟨(forms b).trans (h.frame b hb).1, fun i => ?_⟩, fun j hj nd i hi => ?_⟩
  · obtain ⟨o', b1, b2, b3, _⟩ := h.args j hj
    have ob : objOf E s (.arg j) = some o' := by simp only [objOf, Bool.cond_eq_ite, Nat.blt_eq, hj, ite_true, b1]
    simp only [write, Trie.get_set]
    by_cases ne : p.r = .arg j
    · rw [ne] at a own; cases a.symm.trans ob
      exact ⟨{ o with l := o.l.put p.off x }, by simp [ne, slot], b2, own.len, fun _ => own⟩
    · refine ⟨o', ?_, b2, b3, fun z' => other ob z' ne⟩
      rw [ite_eq_right]; exact b1
      cases hr : p.r with
      | arg i => simp only [slot]; intro y; exact ne (by rw [hr]; congr 1; omega)
      | glob g => exact absurd hr (ng g)
      | loc i => simp only [slot]; omega
  · obtain ⟨o', b1, b2, b3⟩ := h.locs i hi
    have hi' : E.nArg + i < s.top := hi
    have ob : objOf E s (.loc i) = some o' := by simp only [objOf, Bool.cond_eq_ite, Nat.blt_eq, hi', ite_true, b1]
    simp only [write, Trie.get_set]
    by_cases ne : p.r = .loc i
    · rw [ne] at a own; cases a.symm.trans ob
      exact ⟨{ o with l := o.l.put p.off x }, by simp [ne, slot], b2, own⟩
    · refine ⟨o', ?_, b2, ?_⟩
      · rw [ite_eq_right]; exact b1
        cases hr : p.r with
        | arg j => have := (objOf_arg (hr ▸ a)).1; simp only [slot]; omega
        | glob g => exact absurd hr (ng g)
        | loc j => simp only [slot]; intro y; exact ne (by rw [hr]; congr 1; omega)
      · rcases Nat.eq_zero_or_pos o'.size with z' | z'
        · exact b3.keep (size ▸ b3.blk) (forms _) fun i hi => by omega
        · exact other ob z' ne
  · by_cases c : b = Γ.blk p.r ∧ Γ.off p.r + p.off ≤ i ∧ i < Γ.off p.r + p.off + x.len
    · obtain ⟨rfl, c1, c2⟩ := c
      have := (inside (i - (Γ.off p.r + p.off)) (by omega)).2
      rw [show Γ.off p.r + p.off + (i - (Γ.off p.r + p.off)) = i by omega] at this
      rcases this with ⟨j, y⟩ | y | y
      · rw [y] at hb; simp only [Ctx.blk] at hb; omega
      · rw [y]; exact (h.frame _ hb).2 i
      · refine .inr ⟨?_, y⟩
        cases hr : p.r with
        | arg j =>
          rw [hr] at a c1 c2
          obtain ⟨s1, s2, s3, _⟩ := h.shape a
          simp only [Ctx.off] at c1 c2
          exact ⟨j, s1, s3.trans wo, rfl, by omega, by omega⟩
        | glob g => exact absurd hr (ng g)
        | loc j => rw [hr] at hb; simp only [Ctx.blk] at hb; omega
    · rw [outside _ _ c]; exact (h.frame b hb).2 i
  · have ne : p.r ≠ .arg j ∧ j ∉ s.dirty := by
      simp only [write] at nd
      cases hr : p.r with
      | arg u =>
        simp only [hr] at nd
        cases e : s.dirty.elem u <;> simp only [e, Bool.cond_true, Bool.cond_false, List.mem_cons, not_or] at nd
        · exact ⟨fun y => nd.1 (by cases y; rfl), nd.2⟩
        · exact ⟨fun y => nd (by cases y; exact List.mem_of_elem_eq_true e), nd⟩
      | glob g => simp only [hr] at nd; exact ⟨nofun, nd⟩
      | loc u => simp only [hr] at nd; exact ⟨nofun, nd⟩
    obtain ⟨o', b1, b2, -, -⟩ := h.args j hj
    have ob : objOf E s (.arg j) = some o' := by simp only [objOf, Bool.cond_eq_ite, Nat.blt_eq, hj, ite_true, b1]
    have hs : o'.size = (Γ.shape j).1 := congrArg Prod.fst b2
    rw [outside, h.clean j hj ne.2 i hi]
    have := h.sep hg a ob z (by omega) wo ne.1
    simp only [Ctx.blk, Ctx.off] at this ⊢
    omega

theorem accessBy_bounds {st} {p : Place} {n al o} (e : accessBy E s st p n al = some o) :
    ∃ lo hi, access E s { p with lo, hi } n al = some o ∧ (st = true → lo = p.lo ∧ hi = p.hi) := by
  cases st
  · simp only [accessBy, cond_false] at e
    split at e
    · exact ⟨_, _, e, nofun⟩
    · cases e
  · exact ⟨_, _, e, fun _ => ⟨rfl, rfl⟩⟩

theorem apartBy_ok (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {st st'} {p q : Place} {n k al al' o o'} (kp : p.Known Γ σ)
    (kq : q.Known Γ σ) (e : accessBy E s st p n al = some o) (e' : accessBy E s st' q k al' = some o') (w : writable p o = true)
    (a : apart p n q k = true ∨ apart q k p n = true) : (Γ.place σ p).apart n (Γ.place σ q) k = true := by
  obtain ⟨lo, hi, e, _⟩ := accessBy_bounds e
  obtain ⟨lo', hi', e', _⟩ := accessBy_bounds e'
  have := apart_ok hg h (p := { p with lo, hi }) (q := { q with lo := lo', hi := hi' }) kp kq e e' w a
  simp only [Ptr.apart, (place_spec _).1, (place_spec _).2] at this ⊢
  exact this

theorem writeBy_ok (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {st} {p : Place} {al o} {x : Str} {m' : Mem} (k : p.Known Γ σ)
    (e : accessBy E s st p x.len al = some o) (w : writable p o = true)
    (size : m'.size = m.size) (forms : ∀ b, form m' b = form m b)
    (inside : ∀ i, i < x.len → x.Is Γ σ i (m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i)) ∧
      ((∃ j, p.r = .loc j) ∨ m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i) = m.cell (Γ.blk p.r) (Γ.off p.r + p.off + i) ∨
        plainCell (m'.cell (Γ.blk p.r) (Γ.off p.r + p.off + i))))
    (outside : ∀ b i, ¬(b = Γ.blk p.r ∧ Γ.off p.r + p.off ≤ i ∧ i < Γ.off p.r + p.off + x.len) → m'.cell b i = m.cell b i) :
    Rel E P Γ m0 σ (write E s p o x) v m' :=
  let ⟨lo, hi, e, _⟩ := accessBy_bounds e
  write_ok hg h (p := { p with lo, hi }) k e w size forms inside outside

theorem setVar_spec {x a s'} (e : setVar s x a = some s') : x < s.vars.length ∧ s' = { s with vars := s.vars.set x a } := by
  simp only [setVar, Bool.cond_eq_ite, Nat.blt_eq] at e
  split at e <;> cases e
  exact ⟨‹_›, rfl⟩

theorem vars_set {l : List V} {x a w} (h : v.size = l.length ∧ ∀ (x : Nat) (a : V), l[x]? = some a → a.Is Γ σ (v.getD x .unset))
    (hx : x < l.length) (e : V.Is Γ σ a w) : (v.setIfInBounds x w).size = (l.set x a).length ∧
      ∀ (y : Nat) (b : V), (l.set x a)[y]? = some b → b.Is Γ σ ((v.setIfInBounds x w).getD y .unset) := by
  refine ⟨by simp [h.1], fun y b hb => ?_⟩
  rw [List.getElem?_set] at hb
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> rename_i c
  · simp only [c, ite_true, c ▸ hx, Option.some.injEq] at hb
    subst hb; rw [ite_eq_left (h.1 ▸ hx)]; exact e
  · rw [ite_eq_right c] at hb
    have := h.2 y b hb
    rwa [Array.getD_eq_getD_getElem?] at this

theorem form_push (x : Block) {b} (h : b < m.size) : form (m.push x) b = form m b := by
  simp only [form, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt h)]

theorem Lies.push {r o} (h : Lies Γ σ m r o) (x : Block) : Lies Γ σ (m.push x) r o :=
  h.keep (by have := h.blk; simp only [Array.size_push]; omega) (form_push x h.blk) fun _ _ => by
    rw [Mem.cell_push, ite_eq_right (Nat.ne_of_lt h.blk)]

theorem Rel.birth (h : Rel E P Γ m0 σ s v m) {x n al s'} (z : 0 < al)
    (e : setVar s x (.ptr ⟨.loc (s.top - E.nArg), 0, n, 0, false, none⟩) = some s') :
    x < v.size ∧ Rel E P Γ m0 σ { s' with objs := s.objs.set s.top ⟨al, true, n, [.junk n]⟩, top := s.top + 1 }
      (v.setIfInBounds x (.ptr ⟨m.size, 0, n, 0⟩)) (m.push ⟨.replicate n .unset, true, al, none, 0⟩) := by
  obtain ⟨hx, rfl⟩ := setVar_spec e
  obtain ⟨s1, s2⟩ := h.size
  refine ⟨h.vars.1 ▸ hx, h.ok, h.next, vars_set h.vars hx ⟨?_, nofun, .inl ⟨_, rfl⟩⟩, ⟨by simp only; omega, by simp only [Array.size_push]; omega⟩,
    fun j hj => ?_, fun i hi => ?_, h.far, fun b hb => ?_, fun j hj nd i hi => ?_⟩
  · simp [Ctx.place, Ctx.blk, Ctx.off, shift, s2]
  · obtain ⟨o, a, b, c, d⟩ := h.args j hj
    exact ⟨o, by simp only [Trie.get_set]; rw [ite_eq_right (by omega)]; exact a, b, c, fun z => (d z).push _⟩
  · simp only [Trie.get_set] at hi ⊢
    by_cases c : E.nArg + i = s.top
    · have bl : Γ.blk (.loc i) = m.size := by simp only [Ctx.blk]; omega
      refine ⟨⟨al, true, n, [.junk n]⟩, by rw [ite_eq_left (by omega)], rfl, by simp [Str.len, Piece.len], by simp [bl], ?_, ⟨z, ?_⟩, fun _ => ?_, fun k hk => ?_⟩
      · simp [bl, Mem.extent_push, Ctx.off]
      · simp [bl, Mem.aligned_push, Ctx.off, Block.aligned]
      · simp [bl, Mem.opened_push]
      · have hk : k < n := hk
        simp only [Str.Is, Piece.len, hk, ite_true, Piece.Is, bl, Mem.cell_push]
        exact .inl (by simp only [Array.getElem?_replicate]; split <;> rfl)
    · obtain ⟨o, a, b, d⟩ := h.locs i (by omega)
      exact ⟨o, by rw [ite_eq_right (by omega)]; exact a, b, d.push _⟩
  · have : b < m.size := by omega
    simp only [form_push _ this, Mem.cell_push, ite_eq_right (Nat.ne_of_lt this)]
    exact h.frame b hb
  · have := (h.ok.bounds j hj (by omega)).1
    rw [Mem.cell_push, ite_eq_right (by have := h.size.2; omega)]
    exact h.clean j hj nd i hi

theorem far_old (ok : Γ.Ok E P m0) {a} (e : (Γ.far a).isSome = true) : ∃ p, Γ.link σ (.far a) = .ptr p ∧ p.blk < Γ.size := by
  obtain ⟨⟨p, n⟩, hp⟩ := Option.isSome_iff_exists.1 e
  exact ⟨p, by simp [Ctx.link, hp], ok.size ▸ ((Mem.ok_iff ..).1 (ok.far a p n hp).1).1⟩

theorem V.Is.outlive {a : V} {x b} (ok : Γ.Ok E P m0) (e : a.Is Γ σ x) (hb : E.nArg ≤ b) :
    (a.outlive E b).Is Γ σ (x.outlive (Γ.size + (b - E.nArg))) := by
  have stay : ∀ {p : Ptr}, p.blk < Γ.size + (b - E.nArg) → (Val.ptr p).outlive (Γ.size + (b - E.nArg)) = .ptr p := fun h => by
    simp [Val.outlive, Val.before, h]
  cases a with
  | k n => cases e; rfl
  | sym l => obtain ⟨rfl, e⟩ := e; exact ⟨rfl, e⟩
  | fn f => cases e; rfl
  | void => cases e; rfl
  | top => trivial
  | far a =>
    obtain ⟨rfl, e⟩ := e
    obtain ⟨p, h1, h2⟩ := far_old (σ := σ) ok e
    exact ⟨by rw [h1, stay (by omega)], e⟩
  | ptr p =>
    obtain ⟨rfl, k⟩ := e
    have bl := (place_spec (Γ := Γ) (σ := σ) p).1
    obtain ⟨r, lo, hi, off, wh, ix⟩ := p
    cases r with
    | loc i =>
      simp only [V.outlive, Bool.cond_eq_ite, Nat.blt_eq, Ctx.blk] at bl ⊢
      split
      · exact ⟨stay (by omega), k⟩
      · simp only [V.Is, Val.outlive, Val.before, decide_eq_true_eq]; rw [ite_eq_right (by omega)]
    | arg j | glob j =>
      have := k.2.resolve_left nofun
      exact ⟨stay (by rw [bl]; omega), k⟩

theorem shrink_get {k b : Nat} (h : b < k) : (m.shrink k)[b]? = m[b]? := by
  simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  split
  · simp
  · rw [Array.getElem?_eq_none (by omega)]

theorem Lies.shrink {r o k} (h : Lies Γ σ m r o) (hk : Γ.blk r < k) : Lies Γ σ (m.shrink k) r o :=
  h.keep (by have := h.blk; simp only [Array.size_shrink]; omega) (by simp only [form, shrink_get hk]) fun _ _ => by
    simp only [Mem.cell, shrink_get hk]

/-- The objects from number `b` on are freed, and the variables are replaced. -/
theorem Rel.pop (h : Rel E P Γ m0 σ s v m) {b} (hb : E.nArg ≤ b) (le : b ≤ s.top) {l : List V} {w : Array Val}
    (vars : w.size = l.length ∧ ∀ (x : Nat) (a : V), l[x]? = some a → a.Is Γ σ (w.getD x .unset)) :
    Rel E P Γ m0 σ { s with vars := l, top := b } w (m.shrink (Γ.size + (b - E.nArg))) := by
  have := h.size.2
  refine ⟨h.ok, h.next, vars, ⟨hb, by simp only [Array.size_shrink]; omega⟩, fun j hj => ?_, fun i hi => ?_, h.far, fun c hc => ?_, fun j hj nd i hi => ?_⟩
  · obtain ⟨o, a, b, c, d⟩ := h.args j hj
    refine ⟨o, a, b, c, fun z => (d z).shrink ?_⟩
    have := (h.ok.bounds j hj (by rw [← b]; exact z)).1
    simp only [Ctx.blk]; omega
  · have hi : E.nArg + i < b := hi
    obtain ⟨o, a, b, c⟩ := h.locs i (by omega)
    exact ⟨o, a, b, c.shrink (by simp only [Ctx.blk]; omega)⟩
  · have e : (m.shrink (Γ.size + (b - E.nArg)))[c]? = m[c]? := shrink_get (by omega)
    have := h.frame c hc
    simp only [form, Mem.cell, e] at this ⊢
    exact this
  · have lt := (h.ok.bounds j hj (by omega)).1
    have e : (m.shrink (Γ.size + (b - E.nArg)))[(Γ.ptr j).blk]? = m[(Γ.ptr j).blk]? := shrink_get (by omega)
    have := h.clean j hj nd i hi
    simp only [Mem.cell, e] at this ⊢
    exact this

theorem Rel.vars' (h : Rel E P Γ m0 σ s v m) {l : List V} {w : Array Val}
    (vars : w.size = l.length ∧ ∀ (x : Nat) (a : V), l[x]? = some a → a.Is Γ σ (w.getD x .unset)) :
    Rel E P Γ m0 σ { s with vars := l } w m :=
  ⟨h.ok, h.next, vars, h.size, h.args, h.locs, h.far, h.frame, h.clean⟩

end PQ.Top
