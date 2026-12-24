import Proof.Top.SoundTake
/-! # Calls by signature -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {E : Env} {P : Program} {Γ : Ctx} {m0 m : Mem} {σ σ' : List Bytes} {s : S} {v : Array Val} {st : Bool}

/-! ## All arguments -/

def inst (Γ : Ctx) : List Param → List V → List Param
  | a :: l, w :: r => instP Γ a w :: inst Γ l r
  | _, _ => []

def spans (all : Bool) : List Param → List V → List (Place × Nat)
  | a :: l, w :: r => spansP all a w ++ spans all l r
  | _, _ => []

def Src (E : Env) (Γ : Ctx) (σ : List Bytes) (s : S) (m : Mem) (st : Bool) (ar : List Area) (c : PQ.Area) : Prop :=
  (∃ b ∈ ar, b.Fine E Γ σ s m st c) ∨ FarArea Γ c

theorem All2.src {α β : Type} {R : α → β → Prop} : ∀ {l r}, All2 R l r → ∀ c ∈ r, ∃ b ∈ l, R b c
  | [], [], _, _, k => nomatch k
  | _ :: _, _ :: _, h, c, k => by
    rcases List.mem_cons.1 k with rfl | k
    · exact ⟨_, List.mem_cons_self .., h.1⟩
    · obtain ⟨b, x, y⟩ := h.2.src c k; exact ⟨b, List.mem_cons_of_mem _ x, y⟩

theorem far_apart (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {b : Area} {c d} (f : b.Fine E Γ σ s m st c) (w : c.written = true)
    (k : FarArea Γ d) : c.at'.apart c.size d.at' d.size = true := by
  obtain ⟨f1, f2, f3, f4, o, f5, f6⟩ := f
  obtain ⟨-, -, a, ha⟩ := k
  obtain ⟨ok, ap⟩ := h.ok.far a _ _ ha
  have lt : d.at'.blk < Γ.size := h.ok.size ▸ ((Mem.ok_iff ..).1 ok).1
  obtain ⟨a1, -, -, a4, -⟩ := accessBy_fine hg h f4 f5
  obtain ⟨w1, w2, w3⟩ := writable_spec (f6 (f3 ▸ w))
  have ps := place_spec (Γ := Γ) (σ := σ) b.p
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, f1, f2, ps.1, ps.2, w2, shift] at ap ⊢
  cases e : b.p.r with
  | glob g => exact absurd e (w3 g)
  | loc i => simp only [Ctx.blk]; omega
  | arg j =>
    rw [e] at a1
    obtain ⟨s1, s2, s3, -⟩ := h.shape a1
    have := ap j s1 (s3.trans w1)
    simp only [Ctx.blk, Ctx.off]; omega

theorem src_apart (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {ar ar' c d} (x : Src E Γ σ s m st ar c) (y : Src E Γ σ s m st ar' d)
    (a : ∀ b ∈ ar, ∀ b' ∈ ar', (!(b.written || b'.written) || apart b.p b.n b'.p b'.n) = true) (w : (c.written || d.written) = true) :
    c.at'.apart c.size d.at' d.size = true := by
  rcases x with ⟨b, hb, f⟩ | x <;> rcases y with ⟨b', hb', f'⟩ | y
  · have := a b hb b' hb'
    obtain ⟨f1, f2, f3, f4, o, f5, f6⟩ := f
    obtain ⟨g1, g2, g3, g4, o', g5, g6⟩ := f'
    rw [← f3, ← g3, w] at this
    rw [f1, f2, g1, g2]
    rcases Bool.or_eq_true_iff.1 w with w | w
    · exact apartBy_ok hg h f4 g4 f5 g5 (f6 (f3 ▸ w)) (.inl this)
    · exact apart_symm (apartBy_ok hg h g4 f4 g5 f5 (g6 (g3 ▸ w)) (.inr this))
  · exact far_apart hg h f (by simpa [y.1] using w) y
  · exact apart_symm (far_apart hg h f' (by simpa [x.1] using w) x)
  · simp [x.1, y.1] at w

theorem allApart_append : ∀ {a b : List Area}, allApart (a ++ b) = true → allApart b = true ∧
    ∀ x ∈ a, ∀ y ∈ b, (!(x.written || y.written) || apart x.p x.n y.p y.n) = true
  | [], _, h => ⟨h, fun _ k => nomatch k⟩
  | x :: a, b, h => by
    simp only [List.cons_append, allApart, Bool.and_eq_true] at h
    refine ⟨(allApart_append h.2).1, fun z hz y hy => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.all_eq_true.1 h.1 y (List.mem_append_right _ hy)
    · exact (allApart_append h.2).2 z hz y hy

def touchOf (Γ : Ctx) (σ : List Bytes) (b : Area) : Event := .touch (Γ.place σ b.p).blk (Γ.place σ b.p).off b.n

structure TookAll (E : Env) (Γ : Ctx) (σ : List Bytes) (s : S) (m : Mem) (st : Bool) (l : List Param) (w : List V) (x : List Val)
    (i : List In) (ar : List Area) : Prop where
  len : (inst Γ l w).length = l.length ∧ x.length = l.length
  areas : ∃ A, ((inst Γ l w).zip x).mapM (fun y : Param × Val => y.1.areas m y.2) = some A ∧ (∀ c ∈ A.flatten, Src E Γ σ s m st ar c) ∧
    (A.flatten.Pairwise fun c d => (c.written || d.written) = true → c.at'.apart c.size d.at' d.size = true) ∧
    (l.all (!isFree ·) = true → (A.flatten.map fun a => Event.touch a.at'.blk a.at'.off a.size) = ar.map (touchOf Γ σ))
  ins : All2 (Match σ st) i (((inst Γ l w).zip x).flatMap (inOf m))
  like : ∀ y ∈ l.zip (inst Γ l w), if isFree y.1 then ∃ n, y.2 = .input n else y.2 = y.1
  slots : ∀ all, ∀ y ∈ spans all l w, y.1.Known Γ σ ∧ Slot E s y.1 y.2
  outs : ∀ m', ((inst Γ l w).zip x).flatMap (outOf m') = (spans false l w).map fun y => m'.read (Γ.place σ y.1) y.2
  writes : ∀ n al i' o j pub p y, (Param.buffer n al i' o j pub, Val.ptr p) ∈ (inst Γ l w).zip x → y ∈ o ++ j →
    ∃ z ∈ spans true l w, Γ.place σ z.1 = plus p y.1 ∧ z.2 = y.2 - y.1
  plain : st = true → ∀ n al i' o j pub p, (Param.buffer n al i' o j pub, Val.ptr p) ∈ (inst Γ l w).zip x →
    ∀ k, k < n → plainCell (m.cell p.blk (p.off + k))

theorem spansP_sub {a w} : ∀ y ∈ spansP false a w, y ∈ spansP true a w := by
  unfold spansP; split
  · simp only [Bool.false_eq_true, ite_false, ite_true, List.map_append]; exact fun _ => List.mem_append_left _
  · exact fun _ => id

theorem fine_touch : ∀ {ar : List Area} {A}, All2 (Area.Fine E Γ σ s m st) ar A →
    (A.map fun a => Event.touch a.at'.blk a.at'.off a.size) = ar.map (touchOf Γ σ)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, fine_touch h.2, touchOf, h.1.1, h.1.2.1]

theorem Vals.cons {a l x} (h : Vals Γ σ (a :: l) x) : ∃ y r, x = y :: r ∧ a.Is Γ σ y ∧ Vals Γ σ l r := by
  cases x with
  | nil => exact nomatch h.1
  | cons y r => exact ⟨y, r, rfl, h.2 (a, y) (List.mem_cons_self ..), by simpa using h.1, fun e k => h.2 e (List.mem_cons_of_mem _ k)⟩

theorem takeAll_sound (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) : ∀ {l w x i ar}, Vals Γ σ w x → takeAll E s st l w = some (i, ar) →
    allApart ar = true → TookAll E Γ σ s m st l w x i ar
  | [], [], x, _, _, is, e, _ => by
    cases e
    obtain rfl : x = [] := List.length_eq_zero_iff.1 is.1.symm
    exact ⟨⟨rfl, rfl⟩, ⟨[], rfl, fun _ k => (nomatch k), .nil, fun _ => rfl⟩, trivial, fun _ k => (nomatch k), fun _ _ k => (nomatch k),
      fun _ => rfl, fun _ _ _ _ _ _ _ _ k => (nomatch k), fun _ _ _ _ _ _ _ _ k => nomatch k⟩
  | a :: l, w :: r, x, i, ar, is, e, ap => by
    obtain ⟨y, x, rfl, i1, i2⟩ := is.cons
    simp only [takeAll] at e
    split at e
    · rename_i t u e1 e2
      cases e
      obtain ⟨ap1, ap2⟩ := allApart_append ap
      have T := takes_sound hg h (i := t.1) (ar := t.2) i1 e1
      have U := takeAll_sound hg h (i := u.1) (ar := u.2) i2 e2 ap1
      obtain ⟨A, a1, a2, a3⟩ := T.areas
      obtain ⟨B, b1, b2, b3, b4⟩ := U.areas
      have sA : ∀ c ∈ A, Src E Γ σ s m st t.2 c := fun c hc => a2.elim (fun k => .inl (k.src c hc)) fun k => .inr (k.2.2 c hc)
      refine ⟨⟨by simp [inst, U.len.1], by simp [U.len.2]⟩, ⟨A :: B, by simp [inst, a1, b1], fun c hc => ?_, ?_, fun nf => ?_⟩, T.ins.append U.ins,
        fun z hz => ?_, fun all z hz => ?_, fun m' => ?_, fun n al i' o j pub p z hz hy => ?_, fun t n al i' o j pub p hz => ?_⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact (sA c hc).imp_left fun ⟨b, k1, k2⟩ => ⟨b, List.mem_append_left _ k1, k2⟩
        · exact (b2 c hc).imp_left fun ⟨b, k1, k2⟩ => ⟨b, List.mem_append_right _ k1, k2⟩
      · exact List.pairwise_append.2 ⟨a3, b3, fun c hc d hd => src_apart hg h (sA c hc) (b2 d hd) ap2⟩
      · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at nf
        rw [List.flatten_cons, List.map_append, List.map_append, b4 nf.2, fine_touch (a2.resolve_right fun k => by simp [nf.1] at k)]
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact T.like
        · exact U.like z hz
      · rcases List.mem_append.1 hz with hz | hz
        · cases all
          · exact T.slots z (spansP_sub z hz)
          · exact T.slots z hz
        · exact U.slots all z hz
      · simp only [inst, spans, List.zip_cons_cons, List.flatMap_cons, List.map_append, T.outs, U.outs]
      · rcases List.mem_cons.1 hz with hz | hz
        · obtain ⟨q, k1, k2⟩ := T.writes _ _ _ _ _ _ _ z hz.symm hy
          exact ⟨q, List.mem_append_left _ k1, k2⟩
        · obtain ⟨q, k1, k2⟩ := U.writes _ _ _ _ _ _ _ z hz hy
          exact ⟨q, List.mem_append_right _ k1, k2⟩
      · rcases List.mem_cons.1 hz with hz | hz
        · exact T.plain t _ _ _ _ _ _ _ hz.symm
        · exact U.plain t _ _ _ _ _ _ _ hz
    · cases e

theorem takeAll_view : ∀ {l w x x' i ar}, Vals Γ σ w x → Vals Γ σ' w x' → takeAll E s st l w = some (i, ar) →
    (i.zip (l.flatMap wordP)).map (In.view σ) = (i.zip (l.flatMap wordP)).map (In.view σ') →
      x = x' ∧ ar.map (touchOf Γ σ) = ar.map (touchOf Γ σ')
  | [], [], x, x', _, _, is, is', e, _ => by
    cases e
    exact ⟨(List.length_eq_zero_iff.1 is.1.symm).trans (List.length_eq_zero_iff.1 is'.1.symm).symm, rfl⟩
  | a :: l, w :: r, x, x', i, ar, is, is', e, k => by
    obtain ⟨y, x, rfl, i1, i2⟩ := is.cons
    obtain ⟨y', x', rfl, j1, j2⟩ := is'.cons
    simp only [takeAll] at e
    split at e
    · rename_i t u e1 e2
      cases e
      obtain ⟨a1, a2⟩ := takes_view (i := t.1) (ar := t.2) i1 j1 e1
      rw [List.flatMap_cons, List.zip_append a1, List.map_append, List.map_append] at k
      obtain ⟨k1, k2⟩ := List.append_inj k (by simp)
      obtain ⟨b1, b2⟩ := takeAll_view (i := u.1) (ar := u.2) i2 j2 e2 k2
      refine ⟨by rw [(a2 k1).1, b1], ?_⟩
      rw [List.map_append, List.map_append, b2, List.map_congr_left fun b hb => by rw [touchOf, (a2 k1).2 b hb, ← touchOf]]
    · cases e

theorem like_flat {β : Type} {F : Param → List β} (hF : ∀ n, F (.input n) = F .free) : ∀ {l r : List Param}, r.length = l.length →
    (∀ y ∈ l.zip r, if isFree y.1 then ∃ n, y.2 = .input n else y.2 = y.1) → r.flatMap F = l.flatMap F
  | [], [], _, _ => rfl
  | a :: l, b :: r, h, k => by
    rw [List.flatMap_cons, List.flatMap_cons, like_flat hF (by simpa using h) fun y hy => k y (List.mem_cons_of_mem _ hy)]
    have := k (a, b) (List.mem_cons_self ..)
    split at this
    · obtain ⟨n, rfl⟩ := this
      rw [hF, ← free_eq ‹_›]
    · cases this; rfl

theorem like_same : ∀ {l r : List Param}, r.length = l.length → l.all (!isFree ·) = true →
    (∀ y ∈ l.zip r, if isFree y.1 then ∃ n, y.2 = .input n else y.2 = y.1) → r = l
  | [], [], _, _, _ => rfl
  | a :: l, b :: r, h, nf, k => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at nf
    have := k (a, b) (List.mem_cons_self ..)
    simp only [nf.1, Bool.false_eq_true, ite_false] at this
    rw [this, like_same (by simpa using h) nf.2 fun y hy => k y (List.mem_cons_of_mem _ hy)]

theorem fills_of {i C} (h : All2 (Match σ st) i C) : (∀ b, Fills C b → Ins σ i b) ∧ (∃ b, Fills C b) ∧ (st = true → ∃ b : List Bytes, C = b.map cells) := by
  refine ⟨fun b f => ⟨h.get.1.trans f.1, fun j hj => ?_⟩, ?_, fun e => ?_⟩
  · have h1 : j < C.length := f.1 ▸ hj
    have h2 : j < i.length := h.get.1 ▸ h1
    have := f.2 j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at this ⊢
    exact (h.get.2 j _ _ (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1)).1 _ this
  · induction i generalizing C with
    | nil => cases C with
      | nil => exact ⟨[], rfl, fun _ k => nomatch k⟩
      | cons => exact h.elim
    | cons a i ih => cases C with
      | nil => exact h.elim
      | cons c C =>
        obtain ⟨b, f⟩ := h.1.2.1
        obtain ⟨r, g⟩ := ih h.2
        refine ⟨b :: r, by simp [g.1], fun j hj => ?_⟩
        cases j with
        | zero => exact f
        | succ j => exact g.2 j (by simpa using hj)
  · induction i generalizing C with
    | nil => cases C with
      | nil => exact ⟨[], rfl⟩
      | cons => exact h.elim
    | cons a i ih => cases C with
      | nil => exact h.elim
      | cons c C =>
        obtain ⟨b, rfl⟩ := h.1.2.2 e
        obtain ⟨r, rfl⟩ := ih h.2
        exact ⟨b :: r, rfl⟩

theorem fills_cells (b : List Bytes) : Fills (b.map cells) b :=
  ⟨by simp, fun i h => by simpa [List.getD_eq_getElem?_getD, h] using fill_cells _⟩

/-! ## After the call -/

def spoilOne (E : Env) (s : S) (y : Place × Nat) : S := change E s y.1 fun o => (o.l.mid y.1.off y.2).spoil
def giveOne (E : Env) (s : S) (y : Place × Nat) : S := { change E s y.1 fun _ => [.seg ⟨s.next, 0, y.2⟩] with next := s.next + 1 }

theorem spoilAll_eq : ∀ (l w) (s : S), spoilAll E l w s = (spans true l w).foldl (spoilOne E) s
  | [], _, _ => by simp [spoilAll, spans]
  | _ :: _, [], _ => by simp [spoilAll, spans]
  | a :: l, w :: r, s => by
    rw [spans, List.foldl_append, ← spoilAll_eq l r]
    cases a <;> cases w <;> first | rfl | (simp only [spoilAll, spansP, ite_true, List.foldl_map]; rfl)

theorem giveAll_eq : ∀ (l w) (s : S), giveAll E l w s = (spans false l w).foldl (giveOne E) s
  | [], _, _ => by simp [giveAll, spans]
  | _ :: _, [], _ => by simp [giveAll, spans]
  | a :: l, w :: r, s => by
    rw [spans, List.foldl_append, ← giveAll_eq l r]
    cases a <;> cases w <;> first | rfl | (simp only [giveAll, spansP, Bool.false_eq_true, ite_false, List.foldl_map]; rfl)

theorem Slot.change {p q : Place} {n k f} (hp : Slot E s p n) (hq : Slot E s q k) : Slot E (change E s p f) q k := by
  obtain ⟨o, p1, -, p3, -⟩ := hp
  obtain ⟨u, q1, q2, q3, q4⟩ := hq
  simp only [Top.change, p1]
  by_cases e : q.r = p.r
  · rw [e] at q1; cases p1.symm.trans q1
    refine ⟨{ o with l := o.l.put p.off (f o) }, ?_, q2, q3, q4⟩
    rw [e]
    cases r : p.r with
    | glob g => exact absurd r ((writable_spec p3).2.2 g)
    | arg j => rw [r] at p1; simp [objOf, write, slot, r, (objOf_arg p1).1, Nat.blt_eq]
    | loc j => rw [r] at p1; simp [objOf, write, slot, r, (objOf_loc p1).1, Nat.blt_eq]
  · refine ⟨u, ?_, q2, q3, q4⟩
    rw [← q1]
    cases r : p.r with
    | glob g => exact absurd r ((writable_spec p3).2.2 g)
    | arg j =>
      rw [r] at p1 e
      have := (objOf_arg p1).1
      cases r' : q.r <;> simp only [objOf, write, slot, r, Trie.get_set] <;> rw [ite_eq_right]
      · rintro rfl; exact e r'
      · omega
    | loc j =>
      rw [r] at p1 e
      cases r' : q.r with
      | glob => rfl
      | arg i =>
        rw [r'] at q1
        have := (objOf_arg q1).1
        simp only [objOf, write, slot, r, Trie.get_set]; rw [ite_eq_right (by omega)]
      | loc i =>
        simp only [objOf, write, slot, r, Trie.get_set]; rw [ite_eq_right]
        intro c; exact e (by rw [r']; congr 1; omega)

theorem change_top {p f} : (change E s p f).top = s.top := by unfold change; split <;> rfl

theorem slot_access {p : Place} {n o} (h1 : objOf E s p.r = some o) (h2 : 0 < o.size) (h3 : writable p o = true) (h4 : p.off + n ≤ o.size) :
    accessBy E s false p n 1 = some o := by
  simp [accessBy, access, h1, (writable_spec h3).2.1, reach, Nat.blt_eq, Nat.ble_eq, h2, h4, Bool.cond_eq_ite]

open Classical in
/-- The memory `m` with the cells of `m'` where `D` holds. -/
noncomputable def patch (m m' : Mem) (D : Nat → Nat → Prop) : Mem :=
  m.mapIdx fun b x => { x with cells := x.cells.mapIdx fun o c => if D b o then m'.cell b o else c }

theorem patch_form {m' D} (b) : form (patch m m' D) b = form m b := by
  simp only [form, patch, Array.getElem?_mapIdx]; cases m[b]? <;> simp

open Classical in
theorem patch_cell {m' D} (f : ∀ b, form m' b = form m b) (b o) : (patch m m' D).cell b o = if D b o then m'.cell b o else m.cell b o := by
  have := f b
  simp only [form] at this
  simp only [patch, Mem.cell, Array.getElem?_mapIdx]
  cases e : m[b]? <;> cases e' : m'[b]? <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at this
  · simp
  · rename_i x y
    simp only [Option.map_some, Option.bind_some, Array.getElem?_mapIdx]
    by_cases c : o < x.cells.size
    · simp only [Array.getElem?_eq_getElem c, Option.map_some, Option.getD_some]
    · simp [Array.getElem?_eq_none (show x.cells.size ≤ o by omega), Array.getElem?_eq_none (show y.cells.size ≤ o by omega)]

def Within (Γ : Ctx) (y : Place × Nat) (b o : Nat) : Prop := b = Γ.blk y.1.r ∧ Γ.off y.1.r + y.1.off ≤ o ∧ o < Γ.off y.1.r + y.1.off + y.2

theorem Rel.same {m' : Mem} (h : Rel E P Γ m0 σ s v m) (sz : m'.size = m.size) (f : ∀ b, form m' b = form m b)
    (c : ∀ b o, m'.cell b o = m.cell b o) : Rel E P Γ m0 σ s v m' where
  ok := h.ok
  next := h.next
  vars := h.vars
  size := sz ▸ h.size
  args j hj := let ⟨o, a, b, d, e⟩ := h.args j hj; ⟨o, a, b, d, fun z => (e z).keep (sz ▸ (e z).blk) (f _) fun _ _ => c _ _⟩
  locs i hi := let ⟨o, a, b, e⟩ := h.locs i hi; ⟨o, a, b, e.keep (sz ▸ e.blk) (f _) fun _ _ => c _ _⟩
  far := h.far
  frame b hb := ⟨(f b).trans (h.frame b hb).1, fun o => c b o ▸ (h.frame b hb).2 o⟩
  clean j a b i d := (c _ _).trans (h.clean j a b i d)

theorem spoil_sound (hg : Globs E P) {m' : Mem} : ∀ {l : List (Place × Nat)} {s m}, Rel E P Γ m0 σ s v m →
    (∀ y ∈ l, y.1.Known Γ σ ∧ Slot E s y.1 y.2) → m'.size = m.size → (∀ b, form m' b = form m b) →
    (∀ b o, m'.cell b o = m.cell b o ∨ (∃ y ∈ l, Within Γ y b o) ∧ plainCell (m'.cell b o)) →
    Rel E P Γ m0 σ (l.foldl (spoilOne E) s) v m' ∧ (l.foldl (spoilOne E) s).top = s.top ∧
      ∀ q k, Slot E s q k → Slot E (l.foldl (spoilOne E) s) q k
  | [], s, m, h, _, _, f, c => by
    exact ⟨h.same ‹_› f (fun b o => (c b o).resolve_right fun ⟨⟨_, k, _⟩, _⟩ => nomatch k), rfl, fun _ _ => id⟩
  | y :: l, s, m, h, sl, sz, f, c => by
    obtain ⟨k, sy⟩ := sl y (List.mem_cons_self ..)
    obtain ⟨o, o1, o2, o3, o4⟩ := id sy
    have L := h.lies hg o1 o2
    have hl : (o.l.mid y.1.off y.2).spoil.len = y.2 := by rw [len_spoil, len_mid (L.len ▸ o4)]
    have step : Rel E P Γ m0 σ (spoilOne E s y) v (patch m m' (Within Γ y)) := by
      simp only [spoilOne, change, o1]
      refine writeBy_ok hg h k (hl.symm ▸ slot_access o1 o2 o3 o4) o3 (by simp [patch]) patch_form (fun i hi => ?_) fun b i n => ?_
      · rw [hl] at hi
        rw [patch_cell f, ite_eq_left ⟨rfl, by omega, by omega⟩]
        have := (c (Γ.blk y.1.r) (Γ.off y.1.r + y.1.off + i)).imp_right (·.2)
        exact ⟨Is_spoil (Is_mid hi (Nat.add_assoc .. ▸ L.cells (y.1.off + i) (by omega))) this, .inr this⟩
      · rw [hl] at n; rw [patch_cell f, ite_eq_right (show ¬Within Γ y b i from n)]
    obtain ⟨a1, a2, a3⟩ := spoil_sound hg (m' := m') (l := l) step
      (fun z hz => ⟨(sl z (List.mem_cons_of_mem _ hz)).1, sy.change (sl z (List.mem_cons_of_mem _ hz)).2⟩) (by simp [patch, sz])
      (fun b => (f b).trans (patch_form b).symm) fun b i => by
        rw [patch_cell f]
        split
        · exact .inl rfl
        · refine (c b i).imp_right fun ⟨⟨z, hz, w⟩, pl⟩ => ⟨⟨z, (List.mem_cons.1 hz).resolve_left ?_, w⟩, pl⟩
          rintro rfl; contradiction
    exact ⟨a1, a2.trans change_top, fun q n x => a3 q n (sy.change x)⟩

theorem give_sound (hg : Globs E P) : ∀ {l : List (Place × Nat)} {os σ s}, Rel E P Γ m0 σ s v m →
    (∀ y ∈ l, y.1.Known Γ σ ∧ Slot E s y.1 y.2) → (l.map fun y => m.read (Γ.place σ y.1) y.2) = os.map cells →
    Rel E P Γ m0 (σ ++ os) (l.foldl (giveOne E) s) v m ∧ (l.foldl (giveOne E) s).top = s.top
  | [], [], _, _, h, _, _ => ⟨by simpa using h, rfl⟩
  | y :: l, b :: os, σ, s, h, sl, e => by
    obtain ⟨k, sy⟩ := sl y (List.mem_cons_self ..)
    obtain ⟨o, o1, o2, o3, o4⟩ := id sy
    simp only [List.map_cons, List.cons.injEq] at e
    have hb : b.length = y.2 := by simpa [cells] using (congrArg List.length e.1).symm
    have ps := place_spec (Γ := Γ) (σ := σ) y.1
    have step : Rel E P Γ m0 (σ ++ [b]) (giveOne E s y) v m := by
      simp only [giveOne, change, o1]
      refine writeBy_ok (s := { s with next := s.next + 1 }) (x := [.seg ⟨s.next, 0, y.2⟩]) hg (h.extend (ρ := [b])) k.mono.1
        (slot_access (s := { s with next := s.next + 1 }) o1 o2 o3 o4) o3 rfl (fun _ => rfl) (fun i hi => ⟨?_, .inr (.inl rfl)⟩) fun _ _ _ => rfl
      have hi : i < y.2 := hi
      have := congrArg (·[i]?) e.1
      simp only [read_get hi, cells_get (hb ▸ hi), ps.1, ps.2, (writable_spec o3).2.1, shift, Nat.add_zero, Option.some.injEq] at this
      simp only [Str.Is, Piece.len, hi, ite_true]
      exact ⟨by simp [h.next], by simp [this, Piece.byte, h.next]⟩
    obtain ⟨a1, a2⟩ := give_sound hg (l := l) (os := os) step
      (fun z hz => ⟨(sl z (List.mem_cons_of_mem _ hz)).1.mono.1, sy.change (sl z (List.mem_cons_of_mem _ hz)).2⟩)
      (by rw [← e.2]; exact List.map_congr_left fun z hz => by rw [(sl z (List.mem_cons_of_mem _ hz)).1.mono.2])
    exact ⟨by simpa using a1, a2.trans change_top⟩

theorem ev_vars {X Λ f x r m' l} (h : Ev P X Λ (.call f x) #[] m (.ok [r]) #[] m' l) : Ev P X Λ (.call f x) v m (.ok [r]) v m' l := by
  generalize ht : Task.call f x = t, he : (Except.ok [r] : End) = e, (#[] : Array Val) = w at h
  generalize hw : w = w' at h
  rw [← hw] at h
  cases h <;> cases ht <;> cases he
  · exact .outside ‹_› ‹_›
  · exact .inside ‹_› ‹_› ‹_› ‹_› ‹_›

theorem out_sizes {g : Sig} {m m' args x wide} {outs : List Bytes} (fits : g.Fits m args wide) (e : g.outCells m' args x = outs.map cells)
    (st : if g.status then ∃ n, n < 2 ^ 64 ∧ x = .int n else x = .unset) : outs.map (·.length) = g.outSizes := by
  have : outs.map (·.length) = (g.outCells m' args x).map (·.length) := by rw [e]; simp [cells]
  obtain ⟨len, A, hA, -⟩ := fits
  rw [this, show g.outCells m' args x = (g.params.zip args).flatMap (outOf m') ++ _ from rfl, List.map_append, List.map_flatMap, Sig.outSizes]
  congr 1
  · refine flatMap_eq (by simp [len]) fun i a b ha hb => ?_
    obtain ⟨b', y⟩ := a
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans (List.getElem?_zip_eq_some.1 ha).1)
    obtain ⟨c, -, k⟩ := mapM_get hA i _ ha
    cases b <;> cases y <;> simp only [Param.areas, reduceCtorEq] at k <;> simp [outOf, spanCells, Function.comp_def]
  · split at st
    · obtain ⟨n, -, rfl⟩ := st; simp [*, encode]
    · simp [*]

theorem bySig_sound {Z : Scene} {s : S} {f l tag args} (e : Z.E.pick f l = some tag) :
    Sim Z (Vals Z.Γ · args) (bySig Z.E tag args s) s (fun σ a x => a.Is Z.Γ σ x)
      fun x v m r v' m' ev => Ev Z.P Z.X Z.Λ (.call f x) v m (.ok [r]) v' m' ev := by
  intro p
  have called := Z.ok.called f l tag e
  have hg : Globs Z.E Z.P := Z.ok.globs
  cases et : takeAll Z.E s (Z.E.strict tag) (Z.E.sig tag).params args with
  | none => exact ⟨fun _ => False, fun _ _ _ h => h.elim, fun k _ _ _ _ _ _ _ _ c => by simp only [bySig, et] at c; exact c.elim⟩
  | some t =>
  obtain ⟨ins, ar⟩ := t
  let g0 : Sig := { Z.E.sig tag with params := inst Z.Γ (Z.E.sig tag).params args }
  let s2 := giveAll Z.E (Z.E.sig tag).params args (spoilAll Z.E (Z.E.sig tag).params args s)
  -- the leakage of a function of the program
  obtain ⟨shown, hshown⟩ : ∃ shown : Nat → List Val → List Bytes → List Event → List Event, Z.E.strict tag = true → Like (Z.E.sig tag) g0 →
      ∀ [Z.At] m a t, ((Z.M tag).sig.params.all (!isFree ·) → g0.touched m a = t) → ∀ i, Z.P.Loaded m → g0.Fits m a → g0.Plain m a → g0.inCells m a = i.map cells →
        (Z.M tag).pre i → ∃ v m' l, Ev Z.P Z.X Z.Λ (.call f a) #[] m (.ok [v]) #[] m' l ∧
          (Z.ω.isSome = true → l = shown m.size a (Meaning.seen { Z.M tag with sig := g0 } i) t) ∧
          ((∃ outs, (Z.M tag).post i outs ∧ g0.outCells m' a v = outs.map cells ∧ if g0.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨
            v = .int 0 ∧ (Z.M tag).fails i ∧ g0.Spared a m m') ∧ m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
          ∀ b o, m'.cell b o = m.cell b o ∨ g0.Writes a b o ∧ plainCell (m'.cell b o) := by
    by_cases c : Z.E.strict tag = true ∧ Like (Z.E.sig tag) g0
    · rw [ite_eq_left c.1] at called
      obtain ⟨h1, h2⟩ := called.2 g0 c.2 fun w => by
        obtain ⟨sp, ss⟩ := Z.ok.sig w f l tag e
        unfold Like; rw [sp, ss]; exact c.2
      by_cases q : Z.ω.isSome = true
      · obtain ⟨shown, h⟩ | ⟨nf, shown, h⟩ := h2 q
        · refine ⟨fun n a s _ => shown n a s, fun _ _ _ m a _ _ i x y u z w => ?_⟩
          obtain ⟨v, m', l, k1, k2, k3⟩ := h _ m a i x y u z w
          exact ⟨v, m', l, k1, fun _ => k2, k3⟩
        · refine ⟨shown, fun _ _ _ m a _ t i x y u z w => ?_⟩
          obtain ⟨v, m', k1, k3⟩ := h _ m a i x y u z w
          exact ⟨v, m', _, k1, fun _ => t (nf _) ▸ rfl, k3⟩
      · refine ⟨fun _ _ _ _ => [], fun _ _ _ m a _ _ i x y u z w => ?_⟩
        obtain ⟨v, m', l, k1, -, k3⟩ := h1 _ m a i x y u z w
        exact ⟨v, m', l, k1, fun k => absurd k q, k3⟩
    · exact ⟨fun _ _ _ _ => [], fun a b => absurd ⟨a, b⟩ c⟩
  refine ⟨fun r => r.2 = (bif (Z.E.sig tag).status then ((fresh s2).1, (fresh s2).2, p + 1) else (.void, s2, p + 1)) ∧
    ∀ w, Z.ω = some w → ∃ σ xs, Vals Z.Γ σ args xs ∧ (ins.zip ((Z.E.sig tag).params.flatMap wordP)).map (In.view σ) = (w p).2 ∧
      r.1 = if Z.E.strict tag then shown (Z.Γ.size + (s.top - Z.E.nArg)) xs (w p).1 (ar.map (touchOf Z.Γ σ))
        else (spelled (w p).1 ++ ar.map (touchOf Z.Γ σ)) ++ [.call f xs], fun q a b ha hb => ?_, fun k m0 σ v m Φ xs is rel c => ?_⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨σ, x, a1, a2, a3⟩ := ha.2 w hw
    obtain ⟨σ', x', b1, b2, b3⟩ := hb.2 w hw
    obtain ⟨rfl, k⟩ := takeAll_view a1 b1 et (a2.trans b2.symm)
    exact Prod.ext (by rw [a3, b3, k]) (ha.1.trans hb.1.symm)
  obtain ⟨sp, ss⟩ : (Z.M tag).sig.params = _ ∧ (Z.M tag).sig.status = _ := Z.ok.sig _ f l tag e
  simp only [bySig, et] at c
  cases ap : allApart ar <;> simp only [ap, Bool.cond_true, Bool.cond_false] at c
  · exact c.elim
  have T := takeAll_sound hg rel is et ap
  have like0 : Like (Z.E.sig tag) g0 := ⟨rfl, T.len.1, T.like⟩
  replace hshown := fun a => hshown a like0
  let g : Sig := { (Z.M tag).sig with params := inst Z.Γ (Z.E.sig tag).params args, status := (Z.E.sig tag).status }
  have like : Like (Z.M tag).sig g := ⟨ss.symm, by rw [sp]; exact T.len.1, by rw [sp]; exact T.like⟩
  obtain ⟨A, a1, a2, a3, a4⟩ := T.areas
  have fits : g.Fits m xs (!Z.E.strict tag) := by
    refine ⟨T.len.2.trans T.len.1.symm, A, a1, fun b hb => ?_, a3⟩
    rcases a2 b hb with ⟨y, -, f1, f2, f3, f4, o, f5, f6⟩ | ⟨f1, f2, a, f3⟩
    · obtain ⟨-, -, -, -, k1, k2⟩ := accessBy_fine hg rel f4 f5
      rw [f1, f2]; exact ⟨k1, fun w => k2 (f6 (f3 ▸ w))⟩
    · refine ⟨?_, fun w => by simp [f1] at w⟩
      have := (Mem.ok_iff ..).1 (far_read rel f3).1
      rw [f2]; unfold widen; split
      · exact (Mem.ok_iff ..).2 ⟨this.1, Nat.zero_le _, Nat.le_trans this.2.2.1 this.2.2.2.1, Nat.le_refl _, this.2.2.2.2⟩
      · exact (Mem.ok_iff ..).2 this
  obtain ⟨toIns, some', set⟩ := fills_of T.ins
  rw [← inCells_eq g] at toIns some' set
  have inw : (Z.M tag).sig.inWord = (Z.E.sig tag).params.flatMap wordP := by rw [← sp]; rfl
  -- the call
  have call : ∃ i outs x m' ev, Ins σ ins i ∧ Ev Z.P Z.X Z.Λ (.call f xs) v m (.ok [x]) v m' ev ∧
      (∀ w, Z.ω = some w → ev = if Z.E.strict tag then shown (Z.Γ.size + (s.top - Z.E.nArg)) xs (w p).1 (ar.map (touchOf Z.Γ σ))
        else (spelled (w p).1 ++ ar.map (touchOf Z.Γ σ)) ++ [.call f xs]) ∧
      (Z.M tag).post i outs ∧ g.outCells m' xs x = outs.map cells ∧ (if g.status then ∃ n, n < 2 ^ 64 ∧ x = .int n else x = .unset) ∧
      m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes xs b o ∧ plainCell (m'.cell b o) := by
    cases st : Z.E.strict tag
    · simp only [st, Bool.false_eq_true, ite_false] at called ⊢
      obtain ⟨c1, c2⟩ := called
      obtain ⟨c2, c3, c4⟩ : Obeys Z.X f (Z.M tag) ∧ _ ∧ (_ → Shows Z.Λ f (Z.M tag)) := c2 _
      have same : g = (Z.M tag).sig := by
        simp only [g]
        rw [like_same T.len.1 (sp ▸ c3) T.like, ← sp, ← ss]
      rw [st, same] at fits
      rw [same] at toIns some' ⊢
      obtain ⟨i, outs, x, m', k1, k2, k3, k4, k5, k6, k7, k8⟩ := c2 m xs fits some' fun i hi => (c i (toIns i hi)).1
      refine ⟨i, outs, x, m', _, toIns i k1, .outside c1 k2, fun w hw => ?_, k3, k4, k5, k6, k7, fun b o => (k8 b o).imp_right fun h => ⟨h.1, .inr h.2⟩⟩
      rw [c4 (by simp [hw]) m xs (w p).1 fits some' fun i hi => by rw [(c i (toIns i hi)).2.1 w hw], Sig.touched, ← same]
      simp only [g, a1, Option.getD_some, a4 (sp ▸ c3)]
    · rw [ite_eq_left st] at called
      obtain ⟨i, hi⟩ := set st
      have ii := toIns i (hi ▸ fills_cells i)
      rw [st] at fits
      obtain ⟨x, m', ev, k1, k2, k3, k4⟩ := hshown st m xs (ar.map (touchOf Z.Γ σ))
        (fun nf => by simp only [Sig.touched, g0, a1, Option.getD_some, a4 (sp ▸ nf)]) i rel.loaded fits (T.plain st) hi (c i ii).1
      obtain ⟨outs, k5, k6, k7⟩ := k3.resolve_right fun h => called.1 _ i h.2.1
      refine ⟨i, outs, x, m', ev, ii, ev_vars k1, fun w hw => ?_, k5, k6, k7, k4⟩
      have pub : g0.inPublic = (Z.M tag).sig.inPublic := like_flat (fun _ => rfl) like.2.1 like.2.2
      rw [ite_eq_left rfl, k2 (by simp [hw]), rel.size.2, (c i ii).2.1 w hw]
      simp only [Meaning.seen, pub]
  obtain ⟨i, outs, x, m', ev, ii, run, hev, post, oc, st, sz, fm, fr⟩ := call
  have next := (c i ii).2.2 outs post ((out_sizes fits oc st).trans (by
    simp only [Sig.outSizes]; rw [like_flat (fun _ => rfl) like.2.1 like.2.2, like.1]))
  have R : ∀ w, Z.ω = some w → ∃ σ xs, Vals Z.Γ σ args xs ∧ (ins.zip ((Z.E.sig tag).params.flatMap wordP)).map (In.view σ) = (w p).2 ∧
      ev = if Z.E.strict tag then shown (Z.Γ.size + (s.top - Z.E.nArg)) xs (w p).1 (ar.map (touchOf Z.Γ σ))
        else (spelled (w p).1 ++ ar.map (touchOf Z.Γ σ)) ++ [.call f xs] :=
    fun w hw => ⟨σ, xs, is, by rw [(c i ii).2.1 w hw, inw], hev w hw⟩
  obtain ⟨r1, t1, sl⟩ := spoil_sound hg (m' := m') rel (T.slots true) sz fm fun b o => (fr b o).imp_right fun ⟨⟨_, _, _, _, _, _, q, y, w1, w2, w3, w4, w5⟩, pl⟩ => by
    obtain ⟨z, z1, z2, z3⟩ := T.writes _ _ _ _ _ _ q y w1 w2
    have ps := place_spec (Γ := Z.Γ) (σ := σ) z.1
    obtain ⟨o', -, -, z4, -⟩ := (T.slots true z z1).2
    simp only [z2, plus, (writable_spec z4).2.1, shift] at ps
    exact ⟨⟨z, z1, w3.trans ps.1, by omega, by omega⟩, pl⟩
  rw [← spoilAll_eq] at r1 t1 sl
  rw [show g.outCells m' xs x = (g.params.zip xs).flatMap (outOf m') ++ _ from rfl, T.outs] at oc
  have give := fun os => give_sound hg (os := os) r1 fun y hy => ⟨(T.slots false y hy).1, sl _ _ (T.slots false y hy).2⟩
  rw [← giveAll_eq] at give
  have gs : g.status = (Z.E.sig tag).status := rfl
  rw [gs] at st oc
  cases q : (Z.E.sig tag).status <;> simp only [q, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ite_true, ite_false, List.append_nil] at st oc next ⊢
  · obtain ⟨r2, t2⟩ := give outs oc
    exact ⟨ev, .void, s2, p + 1, outs, x, v, m', ⟨rfl, R⟩, run, st, r2, t2.trans t1, next⟩
  · obtain ⟨n, hn, rfl⟩ := st
    obtain ⟨os, u, rfl, o1, o2⟩ := List.map_eq_append_iff.1 oc.symm
    obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.1 o2
    rw [encode_word] at hb
    cases cells_inj hb
    obtain ⟨r2, t2⟩ := give os o1.symm
    refine ⟨ev, (fresh s2).1, (fresh s2).2, p + 1, os ++ [word n], _, v, m', ⟨rfl, R⟩, run, ?_, ?_, t2.trans t1, next⟩
    · have := fresh_is (Γ := Z.Γ) (σ := σ ++ os) (b := word n) (by simp [word])
      rw [little_word hn, ← r2.next, List.append_assoc] at this
      exact this
    · rw [← List.append_assoc]; exact r2.extend (ρ := [word n])

end PQ.Top
