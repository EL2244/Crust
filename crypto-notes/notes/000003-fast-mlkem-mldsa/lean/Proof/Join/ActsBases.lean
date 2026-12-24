import Proof.Join.ActsSig
import Isa.Sym.MemSound
/-! # The addresses of the regions of a contract in a frame -/
namespace PQ.Join
open Isa Isa.Core Isa.X86
open Top hiding Place Area
open NistP.Edge (Ptr Cell encode)

def Inside (n : Nat) (s : Span) : Prop := s.1 ≤ s.2 ∧ s.2 ≤ n ∧ s.1 % 8 = 0 ∧ (s.2 % 8 = 0 ∨ s.2 = n)

/-- `wordwise`; `k` has the position of the list of pointers and the start of its span. -/
structure Wise (g : Sig) (k : Nat × Nat) : Prop where
  few : g.params.length ≤ if g.a64 then 8 else 6
  stack : g.stack ≤ 512 ∧ g.stack % 8 = 0
  buffer : ∀ {i : Nat} {n a l o j pub}, g.params[i]? = some (.buffer n a l o j pub) → ∀ s ∈ l ++ o ++ j, Inside n s
  pointers : ∀ {i : Nat} {n a l pub first c x}, g.params[i]? = some (.pointers n a l pub first c x) →
    k = (i, x.1) ∧ first % 8 = 0 ∧ first + 8 * c ≤ n ∧ (∀ s ∈ l, Inside n s) ∧ Inside x.2 x

theorem one_of {α : Type} {P : α → Bool} : ∀ {l : List α}, (l.filter P).length ≤ 1 → ∀ {i j : Nat} {a b}, l[i]? = some a → l[j]? = some b →
    P a = true → P b = true → i = j
  | x :: l, h, i, j, a, b, hi, hj, pa, pb => by
    have no : P x = true → ∀ {j : Nat} {b}, l[j]? = some b → P b = true → False := fun px _ b e pb => by
      rw [List.filter_cons_of_pos px, List.length_cons] at h
      have := List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? e, pb⟩); omega
    cases i <;> cases j
    · rfl
    · cases hi; exact (no pa hj pb).elim
    · cases hj; exact (no pb hi pa).elim
    · exact congrArg (· + 1) (one_of (Nat.le_trans ((List.sublist_cons_self x l).filter P).length_le h) hi hj pa pb)

theorem wise {g : Sig} (h : g.wordwise = true) : ∃ k, Wise g k := by
  simp only [Sig.wordwise, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have : ∃ k, ∀ {i : Nat} {n a l pub first c x}, g.params[i]? = some (.pointers n a l pub first c x) → k = (i, x.1) := by
    by_cases e : ∃ (i : Nat) (n a l pub first c x : _), g.params[i]? = some (.pointers n a l pub first c x)
    · obtain ⟨i, _, _, _, _, _, _, x, e⟩ := e
      exact ⟨(i, x.1), fun e' => by cases one_of h4 e e' rfl rfl; cases e.symm.trans e'; rfl⟩
    · exact ⟨(0, 0), fun e' => (e ⟨_, _, _, _, _, _, _, _, e'⟩).elim⟩
  obtain ⟨k, hk⟩ := this
  refine ⟨k, h1, ⟨h2, h3⟩, fun e s hs => ?_, fun e => ?_⟩ <;> have := h5 _ (List.mem_of_getElem? e) <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, and_assoc] at this
  · exact this.2 s hs
  · exact ⟨hk e, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, Nat.le_refl _, this.2.2.2.2.2.2.1, .inr rfl⟩

def address (ρ : Frame) : NistP.Edge.Event → Nat
  | .touch b o _ => ρ.block b + o
  | _ => 0

def located (ρ : Frame) (A : List (List NistP.Edge.Event)) (i j : Nat) : Nat := ((A[i]?.bind (·[j]?)).map (address ρ)).getD 0

def bases (ρ : Frame) (g : Sig) (k : Nat × Nat) (nD : Nat) (A : List (List NistP.Edge.Event)) (b : Nat) : W :=
  if b < nD then ρ.env.sym (.data b) else if b = nD then ρ.sp - .ofNat 64 g.stack else
    .ofNat 64 (if b < nD + 16 then located ρ A (b - nD - 1) 0 else located ρ A k.1 (b - nD - 15) - k.2)

inductive Listed (g : Sig) (nD : Nat) : Region → Prop
  | stack : Listed g nD ⟨nD, 0, g.stack, true⟩
  | link : g.a64 = false → Listed g nD ⟨nD, g.stack, g.stack + 8, false⟩
  | buffer {i : Nat} {n a l o j pub} : g.params[i]? = some (.buffer n a l o j pub) → Listed g nD ⟨nD + 1 + i, 0, n, !(o ++ j).isEmpty⟩
  | list {i : Nat} {n a l pub first c x} : g.params[i]? = some (.pointers n a l pub first c x) → Listed g nD ⟨nD + 1 + i, 0, n, false⟩
  | behind {i : Nat} {n a l pub first c x j} : g.params[i]? = some (.pointers n a l pub first c x) → j < c → Listed g nD ⟨nD + 16 + j, x.1, x.2, false⟩

theorem listed {g : Sig} {nD r} (h : r ∈ g.regions nD) : Listed g nD r := by
  simp only [Sig.regions, List.mem_append, List.mem_flatMap, List.mem_ite_nil_left, List.mem_singleton] at h
  rcases h with (⟨-, rfl⟩ | ⟨e, rfl⟩) | ⟨⟨a, i⟩, e, h⟩
  · exact .stack
  · exact .link (by simpa using e)
  · have e := List.mem_zipIdx_iff_getElem?.1 e
    cases a <;> simp only [List.not_mem_nil, List.mem_ite_nil_left, List.mem_cons, List.mem_map, List.mem_range] at h
    · obtain ⟨-, rfl | ⟨⟨⟩⟩⟩ := h; exact .buffer e
    · rcases h with rfl | ⟨j, hj, rfl⟩
      · exact .list e
      · exact .behind e hj

theorem Listed.mem {g : Sig} {nD r} (h : Listed g nD r) (b : nD < r.base) (ne : r.lo < r.hi) : r ∈ g.regions nD := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ?_)
  cases h with
  | @buffer i n a l o j pub e => exact ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 e, by simp only at ne ⊢; rw [ite_eq_right (by omega)]; simp⟩
  | @list i _ _ _ _ _ _ _ e => exact ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 e, by simp⟩
  | @behind i _ _ _ _ _ _ _ j e lt => exact ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 e, List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩)⟩
  | _ => exact (Nat.lt_irrefl _ b).elim

theorem Wise.lt {g k} (h : Wise g k) {i : Nat} {a} (e : g.params[i]? = some a) : i < 8 := by
  have := (List.getElem?_eq_some_iff.1 e).1; have := h.few; split at this <;> omega

theorem Listed.one {g : Sig} {k nD r r'} (w : Wise g k) (h : Listed g nD r) (h' : Listed g nD r') (b : nD < r.base) (e : r.base = r'.base) : r = r' := by
  cases h with
  | stack | link => exact (Nat.lt_irrefl _ b).elim
  | buffer x | list x =>
    have := w.lt x
    cases h' with
    | buffer y | list y => cases Nat.add_left_cancel e; cases x.symm.trans y <;> rfl
    | _ => simp only at e; omega
  | behind x =>
    cases h' with
    | buffer y | list y => have := w.lt y; simp only at e; omega
    | behind y => cases Nat.add_left_cancel e; cases congrArg (·.1) ((w.pointers x).1.symm.trans (w.pointers y).1); cases x.symm.trans y; rfl
    | _ => simp only at e; omega

/-- A call of a routine with the signature `g`. -/
structure Scene (ρ : Frame) (g : Sig) (k : Nat × Nat) (p : Program) (m : NistP.Edge.Mem) (entry : Nat) (args : List NistP.Edge.Val)
    (s : State) (L : List (List Area)) : Prop where
  wise : Wise g k
  fit : Fit g m args L
  calls : ρ.Calls g.a64 p m entry args s

namespace Scene
variable {ρ g k p m entry args s L} (h : Scene ρ g k p m entry args s L)
include h

local notation "nD" => p.data.length
local notation "β" => bases ρ g k p.data.length (events L)
local notation "loc" => located ρ (events L)

theorem area {i j : Nat} {A a} (x : L[i]? = some A) (y : A[j]? = some a) : loc i j = ρ.block a.at'.blk + a.at'.off ∧
    ∃ z, m[a.at'.blk]? = some z ∧ a.at'.off + a.size ≤ z.cells.size ∧ ρ.block a.at'.blk + z.cells.size < 2 ^ 64 - 2 ^ 32 ∧
      z.aligned a.at'.off a.align = true ∧ (a.written = true → z.writable = true) := by
  obtain ⟨z, e, k1, k2⟩ := h.fit.inside A (List.mem_of_getElem? x) a (List.mem_of_getElem? y)
  exact ⟨by simp [located, events, x, y, touch, address], z, e, k1, h.calls.low (.block a.at'.blk) (_, _, z.writable) (by simp [Frame.spot, e]), k2⟩

theorem loc_lt (i j : Nat) : loc i j < 2 ^ 64 - 2 ^ 32 := by
  cases x : L[i]? with
  | none => simp [located, events, x]
  | some A => cases y : A[j]? with
    | none => simp [located, events, x, y]
    | some a => obtain ⟨e, z, _, _, _, _⟩ := h.area x y; omega

theorem sp_lt : 512 ≤ ρ.sp.toNat ∧ ρ.sp.toNat < 2 ^ 64 - 2 ^ 32 := by
  have := h.calls.low .stack _ rfl; have := h.calls.sp.2.1; simp only at *; omega

omit h in
theorem base_data {j} (e : j < nD) : β j = ρ.env.sym (.data j) := by simp [bases, e]

theorem base_stack : β nD = ρ.sp - .ofNat 64 g.stack ∧ (β nD).toNat = ρ.sp.toNat - g.stack := by
  have := h.sp_lt; have := h.wise.stack
  have e : β nD = ρ.sp - .ofNat 64 g.stack := by simp [bases]
  refine ⟨e, ?_⟩
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem base_lt (b : Nat) : (β b).toNat < 2 ^ 64 - 2 ^ 32 := by
  by_cases c : b < nD
  · have := h.calls.low (.data b) (_, p.data[b].size, false) (by simp [Frame.spot, c]; rfl)
    rw [base_data c]; simp only at this; omega
  by_cases e : b = nD
  · have := h.sp_lt; rw [e, h.base_stack.2]; omega
  · have := h.loc_lt (b - nD - 1) 0; have := h.loc_lt k.1 (b - nD - 15)
    simp only [bases, c, e, ite_false, BitVec.toNat_ofNat]; split <;> omega

/-- The pointer that an argument holds, with its area and base. -/
theorem pointer {i : Nat} {a n al w} (e : g.params[i]? = some a)
    (c : (∃ l o j pub, a = .buffer n al l o j pub ∧ w = !(o ++ j).isEmpty) ∨ (∃ l pub first c x, a = .pointers n al l pub first c x) ∧ w = false) :
    ∃ q A, args[i]? = some (.ptr q) ∧ L[i]? = some A ∧ A[0]? = some ⟨q, n, al, w⟩ ∧ β (nD + 1 + i) = .ofNat 64 (ρ.block q.blk + q.off) := by
  obtain ⟨v, A, x, y, z⟩ := h.fit.kind i a e
  have := h.wise.lt e
  have : ∃ q, v = .ptr q ∧ A[0]? = some ⟨q, n, al, w⟩ := by
    rcases c with ⟨_, _, _, _, rfl, rfl⟩ | ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩ <;> cases v <;> cases z <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨q, rfl, t⟩ := this
  refine ⟨q, A, x, y, t, ?_⟩
  rw [← show loc i 0 = _ from (h.area y t).1, bases, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show nD + 1 + i - nD - 1 = i by omega]

theorem behind {i : Nat} {n al l pub first c x j q} (e : g.params[i]? = some (.pointers n al l pub first c x)) (hq : args[i]? = some (.ptr q)) (lt : j < c) :
    let t := pointerAt m (plus q first) j
    ∃ A, L[i]? = some A ∧ A[j + 1]? = some ⟨plus t x.1, x.2 - x.1, 1, false⟩ ∧ β (nD + 16 + j) = .ofNat 64 (ρ.block t.blk + t.off) := by
  obtain ⟨v, A, x1, y, z⟩ := h.fit.kind i _ e
  cases hq.symm.trans x1; cases z
  have t : _ = some (⟨plus (pointerAt m (plus q first) j) x.1, x.2 - x.1, 1, false⟩ : Area) :=
    (List.getElem?_cons_succ (i := j) (a := (⟨q, n, al, false⟩ : Area))).trans (by rw [List.getElem?_map, List.getElem?_range lt]; rfl)
  refine ⟨_, y, t, ?_⟩
  have := (h.area y t).1
  rw [bases, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), (h.wise.pointers e).1, show nD + 16 + j - nD - 15 = j + 1 by omega, this]
  simp only [plus]; congr 1; omega

/-- The region lies in a spot. -/
theorem seat {r} (hr : r ∈ (g.contract nD entry).all p) : ∃ w a, ρ.spot g.a64 p m w = some a ∧ a.1 ≤ (β r.base).toNat + r.lo ∧
    (β r.base).toNat + r.hi ≤ a.1 + a.2.1 ∧ r.lo ≤ r.hi ∧ (r.w = true → a.2.2 = true) ∧
    (w = .data r.base ∨ (w = .stack ∨ w = .link) ∧ r.base = nD ∨ ∃ i j A x, L[i]? = some A ∧ A[j]? = some x ∧ w = .block x.at'.blk ∧
      r.base = (if j = 0 then nD + 1 + i else nD + 15 + j) ∧ (β r.base).toNat + r.lo = ρ.block x.at'.blk + x.at'.off ∧
      r.hi = r.lo + x.size ∧ r.w = x.written) := by
  have := h.sp_lt; have := h.wise.stack; have bs := h.base_stack.2
  have arg {i j : Nat} {A x} (a : L[i]? = some A) (b : A[j]? = some x) (r : Region) (e1 : r.base = (if j = 0 then nD + 1 + i else nD + 15 + j))
      {o} (e2 : β r.base = .ofNat 64 (ρ.block x.at'.blk + o)) (e3 : x.at'.off = o + r.lo) (e4 : r.hi = r.lo + x.size) (e5 : r.w = x.written) :
      ∃ w a, ρ.spot g.a64 p m w = some a ∧ a.1 ≤ (β r.base).toNat + r.lo ∧ (β r.base).toNat + r.hi ≤ a.1 + a.2.1 ∧ r.lo ≤ r.hi ∧
        (r.w = true → a.2.2 = true) ∧ (w = .data r.base ∨ (w = .stack ∨ w = .link) ∧ r.base = nD ∨ ∃ i j A x, L[i]? = some A ∧ A[j]? = some x ∧
          w = .block x.at'.blk ∧ r.base = (if j = 0 then nD + 1 + i else nD + 15 + j) ∧ (β r.base).toNat + r.lo = ρ.block x.at'.blk + x.at'.off ∧
          r.hi = r.lo + x.size ∧ r.w = x.written) := by
    obtain ⟨-, z, k1, k2, k3, -, k4⟩ := h.area a b
    have : (β r.base).toNat = ρ.block x.at'.blk + o := by rw [e2, BitVec.toNat_ofNat]; omega
    exact ⟨.block x.at'.blk, (_, z.cells.size, z.writable), by simp [Frame.spot, k1]; rfl, by simp only; omega, by simp only; omega, by omega,
      fun w => k4 (e5 ▸ w), .inr (.inr ⟨i, j, A, x, a, b, rfl, e1, by omega, e4, e5⟩)⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr
    rw [Nat.zero_add]
    exact ⟨.data j, (_, d.size, false), by simp [Frame.spot, e]; rfl, by simp [base_data (List.getElem?_eq_some_iff.1 e).1],
      by simp [base_data (List.getElem?_eq_some_iff.1 e).1], by simp, id, .inl rfl⟩
  cases listed hr with
  | stack => exact ⟨.stack, _, rfl, by simp only; omega, by simp only; omega, by simp, fun _ => rfl, .inr (.inl ⟨.inl rfl, rfl⟩)⟩
  | link e => exact ⟨.link, (ρ.sp.toNat, 8, false), by simp [Frame.spot, e], by simp only; omega, by simp only; omega, by simp, id, .inr (.inl ⟨.inr rfl, rfl⟩)⟩
  | buffer e => obtain ⟨q, A, -, a, b, c⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩); exact arg a b _ rfl c rfl (by simp) rfl
  | list e => obtain ⟨q, A, -, a, b, c⟩ := h.pointer e (.inr ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩); exact arg a b _ rfl c rfl (by simp) rfl
  | behind e lt =>
    obtain ⟨q, -, hq, -⟩ := h.pointer e (.inr ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩)
    obtain ⟨A, a, b, c⟩ := h.behind e hq lt
    have := (h.wise.pointers e).2.2.2.2.1
    exact arg a b _ (by simp; omega) c rfl (by simp only; omega) rfl

theorem layout : Layout ρ.env p (g.contract nD entry) β := by
  refine ⟨fun j d e => ?_, fun r hr => ?_, fun a ha => ?_, fun r hr r' hr' w ne => ?_⟩
  · have := base_data (ρ := ρ) (g := g) (k := k) (L := L) (List.getElem?_eq_some_iff.1 e).1
    exact ⟨this, this ▸ Nat.mod_eq_zero_of_dvd (h.calls.data j d e).1⟩
  · obtain ⟨w, a, e, _, _, _⟩ := h.seat hr
    have := h.calls.low w a e; omega
  · rcases List.mem_cons.1 ha with rfl | ha
    · have := h.sp_lt; have := h.wise.stack; have := h.calls.sp.2.2
      simp only [h.base_stack.2]; split <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at * <;> omega
    obtain ⟨⟨x, i⟩, e, ha⟩ := List.mem_filterMap.1 ha
    have e := List.mem_zipIdx_iff_getElem?.1 e
    have : ∃ q A n al w, L[i]? = some A ∧ A[0]? = some ⟨q, n, al, w⟩ ∧ β (nD + 1 + i) = .ofNat 64 (ρ.block q.blk + q.off) ∧ a = (nD + 1 + i, al, 0) := by
      cases x <;> simp only [reduceCtorEq, Option.ite_none_left_eq_some, Option.some.injEq] at ha
      · obtain ⟨q, A, -, a, b, c⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩); exact ⟨q, A, _, _, _, a, b, c, ha.2.symm⟩
      · obtain ⟨q, A, -, a, b, c⟩ := h.pointer e (.inr ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩); exact ⟨q, A, _, _, _, a, b, c, ha.2.symm⟩
    obtain ⟨q, A, n, al, w, a, b, c, rfl⟩ := this
    obtain ⟨-, z, k1, k2, k3, k4, -⟩ := h.area a b
    have pl := h.calls.placed _ z k1
    simp only [NistP.Edge.Block.aligned] at k2 k3 k4 pl ⊢
    rw [c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ + _) (by omega)]
    cases ad : z.addr <;> simp only [ad, Option.elim, Bool.and_eq_true, beq_iff_eq] at k4 pl
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero k4.1) pl) (Nat.dvd_of_mod_eq_zero k4.2))
    · rw [pl, k4]
  · obtain ⟨v, a, e, _, _, _, k1, c⟩ := h.seat hr
    obtain ⟨v', a', e', _, _, _, -, c'⟩ := h.seat hr'
    by_cases same : v = v'
    · subst same
      rcases c with rfl | ⟨rfl | rfl, c⟩ | ⟨i, j, A, x, x1, x2, rfl, x3, x4, x5, x6⟩ <;>
        rcases c' with c' | ⟨c' | c', d⟩ | ⟨i', j', A', y, y1, y2, c', y3, y4, y5, -⟩ <;> try (first | omega | (cases c'; done))
      · exact (ne (Spot.data.inj c')).elim
      have := h.fit.apart _ _ _ _ _ _ _ _ x1 x2 y1 y2 (fun c => by cases c; exact ne (x3.trans y3.symm)) (x6 ▸ w)
      have b := Spot.block.inj c'
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this
      rw [← b] at y4; omega
    · have := h.calls.apart v v' a a' same e e' (k1 w); omega

end Scene
end PQ.Join
