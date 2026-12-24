import Proof.Port.Relocate
import Proof.Top.SoundOps
/-! # The routines that follow pointers: they copy the strings and call the routine on the copies -/
namespace PQ.Port
open NistP.Edge PQ.Top

variable {P : Program} {X : Outside} {Λ : Leak} {v : Array Val} {m m1 : Mem}

theorem Ev.to {t v m e v' m' l e2 v2 m2 l2} (h : Ev P X Λ t v m e v' m' l) (a : e = e2 := by rfl) (b : v' = v2 := by rfl)
    (c : m' = m2 := by rfl) (d : l = l2 := by simp) : Ev P X Λ t v m e2 v2 m2 l2 := by subst a b c d; exact h

theorem ev_get {x a} (h : v[x]? = some a) (k : a ≠ .unset) : Ev P X Λ (.code (.get x)) v m (.ok [a]) v m [] :=
  Ev.to (.op (e := .ok a) (v2 := v) (m2 := m) (l2 := []) rfl .nil (by simp [action, act_run, h, Option.filter, k]))
theorem ev_num {n} : Ev P X Λ (.code (.num n)) v m (.ok [.int n]) v m [] := Ev.to (.op (e := .ok _) rfl .nil rfl)
theorem ev_fn {n} : Ev P X Λ (.code (.fn n)) v m (.ok [.fn n]) v m [] := Ev.to (.op (e := .ok _) rfl .nil rfl)
theorem ev_one {a x l} (h : Ev P X Λ (.code a) v m (.ok [x]) v m1 l) : Ev P X Λ (.list [a]) v m (.ok [x]) v m1 l := Ev.to (.cons h .nil)
theorem ev_two {a b x y l l'} (h : Ev P X Λ (.code a) v m (.ok [x]) v m l) (k : Ev P X Λ (.code b) v m (.ok [y]) v m l') :
    Ev P X Λ (.list [a, b]) v m (.ok [x, y]) v m (l' ++ l) := Ev.to (.cons h (ev_one k))
theorem ev_step {z : Nat} {a b p i l l'} (h : Ev P X Λ (.code a) v m (.ok [.ptr p]) v m l) (k : Ev P X Λ (.code b) v m (.ok [.int i]) v m l')
    (hi : i < 2 ^ 64) (lo : p.lo ≤ p.off + z * i) (up : p.off + z * i ≤ p.hi) :
    Ev P X Λ (.code (.step z ⟨64, false, true⟩ a b)) v m (.ok [.ptr (plus p (z * i))]) v m (l' ++ l) := by
  refine Ev.to (.op (e := .ok (.ptr (plus p (z * i)))) (l2 := []) rfl (ev_two h k) ?_)
  have e : Ty.val ⟨64, false, true⟩ i = i := by simp [Ty.val]
  have t : ((p.off : Int) + z * i).toNat = p.off + z * i := by rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  simp only [action, e, t]
  rw [ite_eq_left (by rw [← Int.natCast_mul]; omega)]; rfl
theorem ev_narrow {a p n l} (h : Ev P X Λ (.code a) v m (.ok [.ptr p]) v m l) (lo : p.lo ≤ p.off) (up : p.off + n ≤ p.hi) :
    Ev P X Λ (.code (.narrow a (.num n))) v m (.ok [.ptr { p with lo := p.off, hi := p.off + n }]) v m l :=
  Ev.to (.op (e := .ok _) (l2 := []) rfl (ev_two h ev_num) (by simp only [action]; rw [ite_eq_left ⟨lo, up⟩]; rfl))
theorem ev_load {a p x l} (h : Ev P X Λ (.code a) v m (.ok [.ptr p]) v m l) (ok : m.ok p 8 8 = true) (d : decode (m.read p 8) = some x) :
    Ev P X Λ (.code (.load 8 a)) v m (.ok [x]) v m (.touch p.blk p.off 8 :: l) :=
  Ev.to (.op (e := .ok x) (v2 := v) (m2 := m) (l2 := [.touch p.blk p.off 8]) rfl (ev_one h)
    (by simp [action, fetch, bind_run, need, see, look, must, act_run, ok, d]))
theorem ev_bin {o a b x y r l l'} (h : Ev P X Λ (.code a) v m (.ok [.int x]) v m l) (k : Ev P X Λ (.code b) v m (.ok [.int y]) v m l')
    (e : Op.eval o ⟨64, false, true⟩ x y = some r) :
    Ev P X Λ (.code (.bin o ⟨64, false, true⟩ a b)) v m (.ok [.int r]) v m ((o.shows x y r).reverse ++ (l' ++ l)) :=
  Ev.to (.op rfl (ev_two h k) (bin_run e))
theorem ev_set {x a y l} (h : Ev P X Λ (.code a) v m (.ok [y]) v m1 l) (hx : x < v.size) :
    Ev P X Λ (.code (.set x a)) v m (.ok [y]) (v.setIfInBounds x y) m1 l :=
  Ev.to (.op (e := .ok y) (v2 := v.setIfInBounds x y) (m2 := m1) (l2 := []) rfl (ev_one h) (by simp [action, bind_run, assign, act_run, pure_run, hx]))
theorem ev_copy {a b c d s l l'} {x : Bytes} (h : Ev P X Λ (.code a) v m (.ok [.ptr d]) v m l) (k : Ev P X Λ (.code b) v m (.ok [.ptr s]) v m l')
    (j : Ev P X Λ (.code c) v m (.ok [.int x.length]) v m []) (ap : d.blk ≠ s.blk) (ok : m.ok s x.length 1 = true)
    (room : m.room d x.length 1 = true) (r : m.read s x.length = cells x) :
    Ev P X Λ (.code (.copy false a b c)) v m (.ok [.ptr d]) v (m.write d (cells x))
      (.touch d.blk d.off x.length :: .touch s.blk s.off x.length :: (l' ++ l)) := by
  refine Ev.to (.op (e := .ok (.ptr d)) (l2 := [.touch d.blk d.off x.length, .touch s.blk s.off x.length]) rfl (.cons h (ev_two k j)) ?_)
  have n : (cells x).length = x.length := by simp [cells]
  have c : ∀ y ∈ cells x, Cell.before (d.blk + 1) y = true := by simp [cells, Cell.before]
  have c : (cells x).all (·.before (d.blk + 1)) = true := List.all_eq_true.2 c
  have a : (false || d.apart x.length s x.length) = true := by simp [Ptr.apart, ap]
  simp only [action, a, ite_true, put, fetch, bind_run, need, see, look, NistP.Edge.change, act_run, pure_run, ok, r, n, room, c,
    Bool.and_self, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append]
theorem ev_fill {a d n} (h : Ev P X Λ (.code a) v m (.ok [.ptr d]) v m []) (room : m.room d n 1 = true) :
    Ev P X Λ (.code (.fill a (.num 0) (.num n))) v m (.ok [.ptr d]) v (m.write d (.replicate n (.byte 0))) [.touch d.blk d.off n] := by
  refine Ev.to (.op (e := .ok (.ptr d)) (l2 := [.touch d.blk d.off n]) rfl (.cons h (ev_two ev_num ev_num)) ?_)
  simp [action, put, bind_run, need, see, NistP.Edge.change, act_run, pure_run, room, Cell.before]

def gets (l : List Nat) : Code := l.foldr (fun i r => .arg (.get i) r) .nil
theorem gets_closed : ∀ l, closed (gets l) = true
  | [] => rfl
  | _ :: l => gets_closed l
theorem ev_gets : ∀ {l : List Nat} {xs : List Val}, l.map (v[·]?) = xs.map some → .unset ∉ xs → Ev P X Λ (.list (arguments (gets l))) v m (.ok xs) v m []
  | [], [], _, _ => .nil
  | i :: l, x :: xs, h, k => by
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, not_or] at h k
    exact Ev.to (.cons (ev_get h.1 (Ne.symm k.1)) (ev_gets h.2 k.2))

/-! ## gather -/

def U : Ty := ⟨64, false, true⟩
def gatherF : Func := ⟨5, 7, .seq (.set 5 (.num 0)) (.loop (.seq (.ite (.bin .lt U (.get 5) (.get 4)) .unset .brk)
  (.copy false (.step 1 U (.get 0) (.bin .mul U (.get 3) (.get 5)))
    (.step 1 U (.load 8 (.step 8 U (.narrow (.get 1) (.num 512)) (.get 5))) (.get 2)) (.get 3))) (.set 5 (.bin .add U (.get 5) (.num 1))))⟩

def turns (z len : Nat) (c : Ptr) : List (Nat × Nat) → Nat → List Event
  | [], _ => [.turn false, .word 0]
  | q :: r, n => turns z len c r (n + 1) ++ [.touch z (len * n) len, .touch q.1 q.2 len, .touch c.blk (c.off + 8 * n) 8, .turn true, .word 1]

/-- The new object has `size` bytes, may be written, and holds no pointer. -/
structure Fresh (m m1 : Mem) (size al : Nat) : Prop where
  ext : Ext m m1
  form : form m1 m.size = some (size, true, al, none, 0)
  plain : ∀ o, plainCell (m1.cell m.size o)

theorem form_ok' {z size al lo hi off n a} (f : form m1 z = some (size, true, al, none, 0)) (h : lo ≤ off ∧ off + n ≤ hi ∧ hi ≤ size)
    (k : al % a = 0 ∧ off % a = 0) : m1.room ⟨z, lo, hi, off⟩ n a = true := by
  simp only [PQ.form, Option.map_eq_some_iff, Prod.mk.injEq] at f
  obtain ⟨b, e, f1, f2, f3, f4, -⟩ := f
  refine (Mem.room_iff ..).2 ⟨(Mem.ok_iff ..).2 ⟨(Array.getElem?_eq_some_iff.1 e).1, h.1, h.2.1, ?_, ?_⟩, ?_⟩
  · simp [Mem.extent, e, f1, h.2.2]
  · simp [Mem.aligned, e, Block.aligned, f3, f4, k]
  · simp [Mem.opened, e, f2]

theorem Fresh.push {size al} : Fresh m (m.push ⟨.replicate size .unset, true, al, none, 0⟩) size al :=
  ⟨⟨by simp, fun b hb => by rw [Array.getElem?_push, ite_eq_right (by omega)]⟩, by simp [PQ.form], fun o => by
    simp only [Mem.cell, Array.getElem?_push, ite_true, Option.bind_some, Array.getElem?_replicate]; split <;> exact .inl rfl⟩

theorem form_write (p : Ptr) (l b) : form (m.write p l) b = form m b := by
  have := Mem.extent_write m p l b
  simp only [PQ.form, Mem.extent, Mem.getElem?_write] at this ⊢
  cases h : m[b]? <;> simp only [h, Option.map_none, Option.map_some, Option.getD_some] at this ⊢
  rw [this]; split <;> rfl

theorem Fresh.write {size al} (h : Fresh m m1 size al) {p : Ptr} (e : p.blk = m.size) (x : Bytes) : Fresh m (m1.write p (cells x)) size al :=
  ⟨h.ext.write e _, (form_write ..).trans h.form, fun o => by
    rw [Mem.cell_write]; split
    · rename_i c
      have : o - p.off < x.length := by have := c.2.2.1; simp [cells] at this; omega
      simp only [List.getD_eq_getElem?_getD, cells_get this]; exact .inr ⟨_, rfl⟩
    · exact h.plain o⟩

theorem extent_of {z size x} (f : form m1 z = some (size, x)) : m1.extent z = size := by
  simp only [PQ.form, Option.map_eq_some_iff, Prod.mk.injEq] at f
  obtain ⟨b, e, f1, -⟩ := f
  simp [Mem.extent, e, f1]

theorem pointer_at {p : Ptr} {j s n a} (h : m.ok (plus (pointerAt m p j) s) n a = true) :
    decode (m.read (plus p (8 * j)) 8) = some (.ptr (pointerAt m p j)) := by
  have := (Ly.ok_facts h).1
  unfold pointerAt at this ⊢
  split
  · assumption
  · rename_i k; split at this
    · exact (k _ ‹_›).elim
    · simp [plus] at this

theorem gather_loop {c : Ptr} {further len τ size : Nat} {x : Nat → Bytes} (hs : size = len * τ) (hτ : τ ≤ 64) (small : size < 2 ^ 64) (hf : further < 2 ^ 64)
    (okc : m.ok c 512 64 = true) (q : ∀ j, j < τ → m.ok (plus (pointerAt m c j) further) len 1 = true ∧
      m.read (plus (pointerAt m c j) further) len = cells (x j)) :
    ∀ k n m1, n + k = τ → Fresh m m1 size 1 → (∀ j, j < n → m1.read ⟨m.size, 0, size, len * j⟩ len = cells (x j)) →
      ∃ m2, Ev P X Λ (.code (.loop (.seq (.ite (.bin .lt U (.get 5) (.get 4)) .unset .brk)
          (.copy false (.step 1 U (.get 0) (.bin .mul U (.get 3) (.get 5)))
            (.step 1 U (.load 8 (.step 8 U (.narrow (.get 1) (.num 512)) (.get 5))) (.get 2)) (.get 3))) (.set 5 (.bin .add U (.get 5) (.num 1)))))
          #[.ptr ⟨m.size, 0, size, 0⟩, .ptr c, .int further, .int len, .int τ, .int n, .unset] m1 (.ok [.unset])
          #[.ptr ⟨m.size, 0, size, 0⟩, .ptr c, .int further, .int len, .int τ, .int τ, .unset] m2
          (turns m.size len c ((List.range' n k).map fun j => ((pointerAt m c j).blk, (pointerAt m c j).off + further)) n) ∧
        Fresh m m2 size 1 ∧ ∀ j, j < τ → m2.read ⟨m.size, 0, size, len * j⟩ len = cells (x j)
  | 0, n, m1, e, f, r => by
    obtain rfl : n = τ := e
    have lt : Op.eval .lt U n n = some 0 := by simp [Op.eval]
    have brk : ∀ {v}, Ev P X Λ (.code .brk) v m1 (.error .brk) v m1 [] := Ev.to (.op (e := .error .brk) (l2 := []) rfl .nil rfl)
    exact ⟨m1, Ev.to (.leave (.jump (.inl ⟨_, rfl⟩) (.ite (t := false) (ev_bin (ev_get rfl nofun) (ev_get rfl nofun) lt) rfl brk)) nofun rfl)
      (d := by simp [turns, Op.shows]), f, r⟩
  | k + 1, n, m1, e, f, r => by
    have hn : n < τ := by omega
    obtain ⟨q1, q2⟩ := q n hn
    have lx : (x n).length = len := by simpa [cells, Mem.read] using (congrArg List.length q2).symm
    have up : len * n + len ≤ size := by rw [hs, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
    have val : ∀ a, a < 2 ^ 64 → U.val a = a := fun a h => by simp [U, Ty.val]
    have fit : ∀ a : Nat, a < 2 ^ 64 → U.fit a = some a := fun a h => by
      simp only [U, Ty.fit, Ty.pat, true_or, ite_true, Option.some.injEq]
      rw [show ((a : Int) % 2 ^ 64) = ((a % 2 ^ 64 : Nat) : Int) by simp, Int.toNat_natCast, Nat.mod_eq_of_lt h]
    have l64 : len < 2 ^ 64 := by omega
    have lt : Op.eval .lt U n τ = some 1 := by simp [Op.eval, val n (by omega), val τ (by omega), hn]
    have mul : Op.eval .mul U len n = some (len * n) := by
      rw [Op.eval, val _ l64, val n (by omega), ← Int.natCast_mul, fit _ (by omega)]
    have add : Op.eval .add U n 1 = some (n + 1) := by
      rw [Op.eval, val n (by omega), val 1 (by decide), ← Int.natCast_add, fit _ (by omega)]
    have cf := Ly.ok_facts okc
    have qf := Ly.ok_facts q1
    let c' : Ptr := plus { c with lo := c.off, hi := c.off + 512 } (8 * n)
    have okc' : m.ok c' 8 8 = true := Ly.ok_intro cf.1 (Nat.le_refl _) ⟨Nat.le_add_right .., by show c.off + 8 * n + 8 ≤ c.off + 512; omega,
      Nat.le_trans cf.2.2.1 cf.2.2.2⟩ (Ly.aligned_at (Ly.ok_aligned okc) ⟨rfl, by decide, by show (c.off + 8 * n) % 8 = _; omega⟩)
    have dec : decode (m1.read c' 8) = some (.ptr (pointerAt m c n)) := by
      rw [f.ext.read (p := c') cf.1]; exact pointer_at q1
    obtain ⟨m2, ev, f2, r2⟩ := gather_loop hs hτ small hf okc q k (n + 1) (m1.write ⟨m.size, 0, size, len * n⟩ (cells (x n))) (by omega)
      (f.write rfl _) fun j hj => by
        by_cases c : j = n
        · subst c
          rw [Mem.read_write_in _ _ _ _ _ rfl (Nat.le_refl _) (by simp [cells, lx]) (by simp [cells, lx, extent_of f.form, up])]
          simp only [Nat.sub_self, List.drop_zero]; exact List.take_of_length_le (by simp [cells, lx])
        · rw [Mem.read_write_apart _ _ _ _ _ (.inr (.inl ?_))]
          · exact r j (by omega)
          · show len * j + len ≤ len * n
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    subst lx
    have un : ∀ {v}, Ev P X Λ (.code .unset) v m1 (.ok [.unset]) v m1 [] := Ev.to (.op (e := .ok .unset) (l2 := []) rfl .nil rfl)
    refine ⟨m2, Ev.to (.again (.seq (.ite (t := true) (ev_bin (ev_get rfl nofun) (ev_get rfl nofun) lt) rfl un)
      (ev_copy (x := x n) (ev_step (z := 1) (ev_get rfl nofun) (ev_bin (ev_get rfl nofun) (ev_get rfl nofun) mul) (by omega) (by simp) (by simp; omega))
        (ev_step (z := 1) (ev_load (ev_step (z := 8) (ev_narrow (ev_get rfl nofun) cf.2.1 cf.2.2.1) (ev_get rfl nofun) (by omega) (by simp) (by simp; omega))
          (f.ext.ok okc') dec) (ev_get rfl nofun) hf (by simpa [plus] using qf.2.1) (by simp [plus] at qf ⊢; omega))
        (ev_get rfl nofun) (by simp [plus] at qf ⊢; omega) (by simpa using f.ext.ok q1)
        (by simpa [plus] using form_ok' f.form ⟨Nat.zero_le _, up, Nat.le_refl _⟩ ⟨rfl, Nat.mod_one _⟩)
        (by rw [Nat.one_mul, f.ext.read qf.1, q2])))
      (.inl rfl) (ev_set (ev_bin (ev_get rfl nofun) ev_num add) (by simp)) (by simpa [plus] using ev))
      (d := by simp [turns, Op.shows, List.range'_succ, plus]), f2, r2⟩

theorem ev_call {f args xs m1 m2 r l} (a : Ev P X Λ (.list (arguments args)) v m1 (.ok xs) v m1 []) (c : closed args = true) (u : .unset ∉ xs)
    (h : Ev P X Λ (.call f xs) #[] m1 (.ok [r]) #[] m2 l) : Ev P X Λ (.code (.call (.fn f) args)) v m1 (.ok [r]) v m2 l :=
  Ev.to (.call ev_fn c a u (ev_vars h))

theorem two_of {α} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [_, _], _ => ⟨_, _, rfl⟩
theorem three_of {α} : ∀ {l : List α}, l.length = 3 → ∃ a b c, l = [a, b, c]
  | [_, _, _], _ => ⟨_, _, _, rfl⟩

def coords : Event → Nat × Nat
  | .touch b o _ => (b, o)
  | _ => (0, 0)

def gathering (x ci fi len τ : Nat) (g : String) (l : List Nat) : Code :=
  .scope x (.num (len * τ)) 1 (.seq (.call (.fn "gather") (.arg (.get x) (.arg (.get ci) (.arg (.get fi) (.arg (.num len) (.arg (.num τ) .nil))))))
    (.seq (.set (x + 1) (.call (.fn g) (gets l))) (.seq (.fill (.get x) (.num 0) (.num (len * τ))) (.seq (.get x) (.ret (.get (x + 1)))))))

def side (len τ : Nat) : Param := .buffer (len * τ) 1 ((List.range τ).map fun j => (len * j, len * j + len)) [] [] false

theorem ptr_set {Z : List Param} {l : List Val} (e : l.length = Z.length) (h : ∀ y ∈ Z.zip l, IsBuffer y) : .unset ∉ l := fun k => by
  obtain ⟨i, hi, c⟩ := List.getElem_of_mem k
  obtain ⟨_, _, _, _, _, _, _, q⟩ := h (Z[i], l[i]) (List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some]⟩)
  rw [c] at q; exact nomatch (Prod.mk.inj q).2

theorem ok_less {p : Ptr} {n k a} (h : m.ok p n a = true) (c : k ≤ n) : m.ok p k a = true := by
  have := (Mem.ok_iff ..).1 h
  exact (Mem.ok_iff ..).2 ⟨this.1, this.2.1, by omega, this.2.2.2⟩

theorem Cut.lt {A M B args as ms bs lm} (c : Cut A M B m args as ms bs lm) : ∀ y ∈ A.zip as ++ B.zip bs, (area y).at'.blk < m.size := fun y k =>
  (Ly.ok_facts (c.ok _ (by rcases List.mem_append.1 k with k | k <;> simp only [List.mem_append, List.mem_map] <;>
    first | exact .inl ⟨y, k, rfl⟩ | exact .inr (.inr ⟨y, k, rfl⟩))).1).1

theorem Cut.strings {g : Sig} {A M B args as ms bs lm} {ins : List Bytes} (c : Cut A M B m args as ms bs lm) (e : g.params = A ++ (M ++ B))
    (hi : g.inCells m args = ins.map cells) : ∃ y : List Bytes, (M.zip ms).flatMap (inOf m) = y.map cells := by
  rw [inCells_eq, e, c.eq, zip3 c.la c.lm', List.flatMap_append, List.flatMap_append] at hi
  obtain ⟨_, y, _, _, b⟩ := List.map_eq_append_iff.1 hi.symm
  obtain ⟨y, _, _, b, _⟩ := List.map_eq_append_iff.1 b
  exact ⟨y, b.symm⟩

theorem Cut.touched {g : Sig} {A M B args as ms bs lm} (c : Cut A M B m args as ms bs lm) (e : g.params = A ++ (M ++ B)) :
    g.touched m args = ((A.zip as).map area ++ (lm.flatten ++ (B.zip bs).map area)).map fun a => .touch a.at'.blk a.at'.off a.size := by
  rw [Sig.touched, e, c.eq, zip3 c.la c.lm', List.mapM_append, List.mapM_append, areas_of m c.ba, areas_of m c.bb, c.mid]
  simp [flat_single, -List.map_map]

/-- If `swap`, the distance comes before the pointers. -/
def middle {α} (swap : Bool) (p c : α) : List α := if swap then [c, p] else [p, c]

theorem vars_get {as ms bs : List Val} {k n : Nat} {w : Val} (hn : (as ++ (ms ++ bs)).length = n) :
    ∃ v, v = ((as ++ (ms ++ bs)).toArray ++ Array.replicate (k + 1) Val.unset).setIfInBounds n w ∧
    v.size = n + (k + 1) ∧ v[n]? = some w ∧ (∀ i, i < n → v[i]? = (as ++ (ms ++ bs))[i]?) ∧
      (List.range as.length).map (v[·]?) = as.map some ∧ (List.range' (as.length + ms.length) bs.length).map (v[·]?) = bs.map some := by
  let v := ((as ++ (ms ++ bs)).toArray ++ Array.replicate (k + 1) Val.unset).setIfInBounds n w
  have g : ∀ i, i < n → v[i]? = (as ++ (ms ++ bs))[i]? := fun i hi => by
    simp only [v, Array.getElem?_setIfInBounds, show n ≠ i by omega, ite_false]
    rw [Array.getElem?_append_left (by simpa [hn] using hi), List.getElem?_toArray]
  simp only [List.length_append] at hn
  refine ⟨v, rfl, by simp [v]; omega, by simp [v, Array.getElem?_setIfInBounds]; omega, g, List.ext_getElem (by simp) fun i a b => ?_, List.ext_getElem (by simp) fun i a b => ?_⟩
  · simp only [List.length_map, List.length_range] at a
    simp [g i (by omega), List.getElem?_append_left a, a]
  · simp only [List.length_map] at b
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [g _ (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp [show as.length + ms.length + i - as.length - ms.length = i by omega, b]

theorem gathered_touching {f g : String} {μ : Meaning} {g' : Sig} {A B : List Param} {swap : Bool} {room further len τ : Nat}
    (own : P.funcs.lookup f = some ⟨A.length + 2 + B.length, A.length + 2 + B.length + 2, gathering (A.length + 2 + B.length) (A.length + swap.toNat)
      (A.length + (!swap).toNat) len τ g (List.range A.length ++ (A.length + 2 + B.length) :: List.range' (A.length + 2) B.length)⟩)
    (ga : P.funcs.lookup "gather" = some gatherF) (callee : Steady P X Λ g { μ with sig := g' })
    (e : μ.sig.params = A ++ (middle swap (.pointers room 64 [] false 0 τ (further, further + len)) (.const further) ++ B))
    (e' : g'.params = A ++ ([side len τ] ++ B)) (st : g'.status = μ.sig.status) (yes : μ.sig.status = true) (nf : ∀ i, ¬μ.fails i)
    (pub : g'.inPublic = μ.sig.inPublic)
    (ha : A.all bufferP = true) (hb : B.all bufferP = true) (hr : 512 ≤ room) (hτ : τ ≤ 64) (small : len * τ < 2 ^ 64) (hf : further < 2 ^ 64) :
    Touching P X Λ f μ := by
  obtain ⟨shown, callee⟩ := callee
  refine ⟨fun n a s t => .touch n 0 (len * τ) :: (shown (n + 1) (a.take A.length ++ ([.ptr ⟨n, 0, len * τ, 0⟩] ++ a.drop (A.length + 2))) s ++
    (turns n len (ptrOf a[A.length + swap.toNat]?) (((t.drop (A.length + 1)).take τ).map coords) 0 ++ [.call "gather" [], .word (len * τ), .call f []])),
    fun m args ins ld fit pl hi pre => ?_⟩
  obtain ⟨as, ms, bs, lm, c⟩ := cut_of e ha hb fit
  obtain ⟨p, rfl, hl⟩ : ∃ p, ms = middle swap (.ptr p) (.int further) ∧ lm.flatten = ⟨p, room, 64, false⟩ ::
      (List.range τ).map fun j => ⟨plus (pointerAt m p j) further, len, 1, false⟩ := by
    have mid := c.mid
    have l2 : ms.length = 2 := by rw [c.lm']; cases swap <;> rfl
    obtain ⟨u, w, rfl⟩ := two_of l2
    · cases swap <;> cases u <;> cases w <;> simp [middle, Param.areas, plus] at mid
      · rename_i p n
        by_cases h : n = further <;> simp [h] at mid
        subst h mid; exact ⟨p, rfl, by simp [plus]⟩
      · rename_i n p
        by_cases h : n = further <;> simp [h] at mid
        subst h mid; exact ⟨p, rfl, by simp [plus]⟩
  have inl : ∀ a ∈ lm.flatten, m.ok a.at' a.size a.align = true := fun a k => (c.ok a (List.mem_append_right _ (List.mem_append_left _ k))).1
  rw [hl] at inl
  obtain ⟨y, hy⟩ := c.strings e hi
  have mp : ((middle swap (Param.pointers room 64 [] false 0 τ (further, further + len)) (.const further)).zip (middle swap (Val.ptr p) (.int further))).flatMap (inOf m) =
      (List.range τ).map fun j => m.read (plus (pointerAt m p j) further) len := by cases swap <;> simp [middle, inOf, spanCells, plus]
  have rd : ∀ j, j < τ → m.read (plus (pointerAt m p j) further) len = cells (y.getD j []) := fun j hj => by
    have := congrArg (·[j]?) (mp.symm.trans hy)
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
    rw [List.getD_eq_getElem?_getD]
    cases h : y[j]? <;> simp only [h, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
    exact this
  obtain ⟨m2, ev, f2, r2⟩ := gather_loop (P := P) (X := X) (Λ := Λ) rfl hτ small hf (ok_less (inl _ (List.mem_cons_self ..)) hr)
    (fun j hj => ⟨inl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hj))), rd j hj⟩) τ 0 _ (Nat.zero_add _) .push nofun
  obtain ⟨w, m3, ev3, s3, f3, val, -, fin⟩ := relocate (ms' := [.ptr ⟨m.size, 0, len * τ, 0⟩]) callee e e' st pub nf (by cases swap <;> rfl) rfl c f2.ext ld pl hi pre rfl
    (fun y k => by cases List.mem_singleton.1 k; exact ⟨_, _, _, _, _, _, _, rfl⟩)
    (fun y k => by
      cases List.mem_singleton.1 k
      refine ⟨Ly.room_ok (form_ok' f2.form ⟨Nat.le_refl _, by simp [area, side], Nat.le_refl _⟩ ⟨Nat.mod_self 1, Nat.zero_mod _⟩), fun _ _ => f2.plain _, fun z hz _ => ?_⟩
      have := c.lt z hz
      simp only [Ptr.apart, area, side, Bool.or_eq_true, bne_iff_ne] at this ⊢
      exact .inl (.inl (by omega)))
    (by
      rw [mp]
      simp only [side, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil, inOf, List.map_map]
      exact List.map_congr_left fun j hj => by
        have hj := List.mem_range.1 hj
        simpa [spanCells, plus] using (r2 j hj).trans (rd j hj).symm)
  obtain ⟨r, rfl⟩ := val yes
  have l2 : (middle swap (Val.ptr p) (.int further)).length = 2 := by cases swap <;> rfl
  have len' : (as ++ (middle swap (Val.ptr p) (.int further) ++ bs)).length = A.length + 2 + B.length := by simp [c.la, c.lb, l2]; omega
  obtain ⟨v1, hv, vs, vn, vi, va, vb⟩ := vars_get (k := 1) (w := .ptr ⟨m.size, 0, len * τ, 0⟩) len'
  have vc : (as ++ (middle swap (Val.ptr p) (.int further) ++ bs))[A.length + swap.toNat]? = some (.ptr p) := by
    rw [List.getElem?_append_right (by rw [c.la]; omega), c.la]; cases swap <;> simp [middle]
  have vf : (as ++ (middle swap (Val.ptr p) (.int further) ++ bs))[A.length + (!swap).toNat]? = some (.int further) := by
    rw [List.getElem?_append_right (by rw [c.la]; omega), c.la]; cases swap <;> simp [middle]
  have sz2 : m2.size = m.size + 1 := f2.ext.1
  have after := fin (m3.write ⟨m.size, 0, len * τ, 0⟩ (.replicate (len * τ) (.byte 0))) (Mem.size_write ..) fun b hb => by
    rw [Mem.getElem?_write]; cases m3[b]? <;> simp [show b ≠ m.size by omega]
  refine ⟨.int r, _, ?_, after⟩
  rw [c.touched e, hl, c.eq]
  rw [c.la, l2, c.lb] at vb; rw [c.la] at va
  have g1 := ev_call (v := v1) (.cons (ev_get vn nofun) (.cons (ev_get ((vi _ (by cases swap <;> simp <;> omega)).trans vc) nofun)
      (.cons (ev_get ((vi _ (by cases swap <;> simp <;> omega)).trans vf) nofun) (ev_two ev_num ev_num))))
    (args := .arg (.get _) (.arg (.get _) (.arg (.get _) (.arg (.num len) (.arg (.num τ) .nil))))) rfl (by simp)
    (.inside ga rfl (by decide) (.seq (ev_set ev_num (by simp [gatherF])) ev) rfl)
  rw [Mem.shrink_of_le _ _ (by simp; omega)] at g1
  have g2 := ev_call (v := v1) (ev_gets (l := List.range A.length ++ (A.length + 2 + B.length) :: List.range' (A.length + 2) B.length)
    (by simp only [List.map_append, List.map_cons, List.map_nil, va, vb, vn, List.cons_append, List.nil_append]) (by
      simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨ptr_set c.la c.ba, nofun, ptr_set c.lb c.bb⟩)) (gets_closed _) (by
      simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨ptr_set c.la c.ba, nofun, ptr_set c.lb c.bb⟩) ev3
  have vn' := Array.getElem?_setIfInBounds_ne (i := A.length + 2 + B.length + 1) (j := A.length + 2 + B.length) (a := Val.int r) (by omega) |>.trans vn
  subst hv
  refine Ev.to (.inside own len' (Nat.le_add_right ..) (e := .error (.ret (.int r))) (Ev.to (.scope ev_num (by simp [len']) (.seq
    (by simpa only [Nat.add_sub_cancel_left] using g1) (.seq (ev_set g2 (by omega)) (.seq (ev_fill (ev_get vn' nofun)
      (form_ok' ((f3 _).trans f2.form) ⟨Nat.le_refl _, by simp, Nat.le_refl _⟩ ⟨rfl, rfl⟩)) (.seq (ev_get vn' nofun)
        (.op (e := .error (.ret (.int r))) (l2 := []) rfl (ev_one (ev_get (a := .int r) (by simp only [Array.getElem?_setIfInBounds_self, vs]; simp) nofun)) rfl))))))
      (d := rfl)) rfl) (c := Mem.shrink_of_le _ _ (Nat.le_of_eq after.2.1)) (d := ?_)
  have la : (List.map area (A.zip as)).length = A.length := by simp [c.la]
  simp only [vc, ptrOf]
  simp [← c.la, l2, List.range_eq_range', coords, plus, Function.comp_def, List.drop_append, List.take_append, List.drop_eq_nil_of_le (Nat.le_add_right as.length 2),
    List.drop_eq_nil_of_le (show (List.map (fun x => ((area x).at'.blk, (area x).at'.off)) (A.zip as)).length ≤ as.length + 1 by simp; omega)]

def verifying (g : String) : Func := ⟨6, 7, .scope 6 (.num 1024) 64 (.seq
  (.copy false (.get 6) (.step 1 U (.load 8 (.step 1 U (.get 4) (.num 1024))) (.get 3)) (.num 1024))
  (.call (.fn g) (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) (.arg (.narrow (.get 4) (.num 1024)) (.arg (.get 6) (.arg (.get 5) .nil))))))))⟩

theorem verifying_touching {f g : String} {μ : Meaning} {g' : Sig} {A B : List Param} {further : Nat}
    (own : P.funcs.lookup f = some (verifying g)) (callee : Steady P X Λ g { μ with sig := g' })
    (e : μ.sig.params = A ++ ([.const further, .pointers 1600 64 [(0, 1024)] false 1024 1 (further, further + 1024)] ++ B))
    (e' : g'.params = A ++ ([.input 1024 64, .input 1024 64] ++ B)) (st : g'.status = μ.sig.status) (no : μ.sig.status = false)
    (nf : ∀ i, ¬μ.fails i) (pub : g'.inPublic = μ.sig.inPublic) (ha : A.all bufferP = true) (hb : B.all bufferP = true)
    (la : A.length = 3) (lb : B.length = 1) (hf : further < 2 ^ 64) : Touching P X Λ f μ := by
  obtain ⟨shown, callee⟩ := callee
  refine ⟨fun n a s t => let p := ptrOf a[4]?; let q := coords (t.getD 4 (.word 0))
    shown (n + 1) (a.take 3 ++ ([.ptr { p with lo := p.off, hi := p.off + 1024 }, .ptr ⟨n, 0, 1024, 0⟩] ++ a.drop 5)) s ++
      [.touch n 0 1024, .touch q.1 q.2 1024, .touch p.blk (p.off + 1024) 8, .word 1024, .call f []], fun m args ins ld fit pl hi pre => ?_⟩
  obtain ⟨as, ms, bs, lm, c⟩ := cut_of e ha hb fit
  obtain ⟨p, rfl, hl⟩ : ∃ p, ms = [.int further, .ptr p] ∧
      lm.flatten = [⟨p, 1600, 64, false⟩, ⟨plus (pointerAt m (plus p 1024) 0) further, 1024, 1, false⟩] := by
    have mid := c.mid
    obtain ⟨u, w, rfl⟩ := two_of c.lm'
    cases u <;> cases w <;> simp [Param.areas] at mid
    rename_i n p
    by_cases h : n = further <;> simp [h] at mid
    subst h mid; exact ⟨p, rfl, rfl⟩
  have inl : ∀ a ∈ lm.flatten, m.ok a.at' a.size a.align = true := fun a k => (c.ok a (List.mem_append_right _ (List.mem_append_left _ k))).1
  rw [hl] at inl
  have okp : m.ok p 1600 64 = true := inl _ (List.mem_cons_self ..)
  have okq : m.ok (plus (pointerAt m (plus p 1024) 0) further) 1024 1 = true := inl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨y, hy⟩ := c.strings e hi
  have mp : (([Param.const further, .pointers 1600 64 [(0, 1024)] false 1024 1 (further, further + 1024)]).zip [Val.int further, .ptr p]).flatMap (inOf m) =
      [m.read p 1024, m.read (plus (pointerAt m (plus p 1024) 0) further) 1024] := by simp [inOf, spanCells, plus]
  obtain ⟨y0, y1, r0, r1⟩ : ∃ y0 y1, m.read p 1024 = cells y0 ∧ m.read (plus (pointerAt m (plus p 1024) 0) further) 1024 = cells y1 := by
    rw [mp] at hy
    obtain ⟨a, b, rfl⟩ := two_of (l := y) (by simpa only [List.length_map, List.length_cons, List.length_nil] using (congrArg List.length hy).symm)
    exact ⟨a, b, (List.cons.inj hy).1, (List.cons.inj (List.cons.inj hy).2).1⟩
  have l0 : y0.length = 1024 := by simpa [cells, Mem.read] using (congrArg List.length r0).symm
  have l1 : y1.length = 1024 := by simpa [cells, Mem.read] using (congrArg List.length r1).symm
  have f1 : Fresh m _ 1024 64 := .push
  have f2 := f1.write (p := ⟨m.size, 0, 1024, 0⟩) rfl y1
  have pf := Ly.ok_facts okp
  have qf := Ly.ok_facts okq
  have ap := c.apart
  rw [hl] at ap
  simp only [List.pairwise_append, List.mem_append] at ap
  obtain ⟨w, m3, ev3, s3, f3, -, val, fin⟩ := relocate (ms' := [.ptr { p with lo := p.off, hi := p.off + 1024 }, .ptr ⟨m.size, 0, 1024, 0⟩])
    callee e e' st pub nf rfl rfl c f2.ext ld pl hi pre rfl
    (fun y k => by rcases List.mem_cons.1 k with rfl | k; exact ⟨_, _, _, _, _, _, _, rfl⟩; cases List.mem_singleton.1 k; exact ⟨_, _, _, _, _, _, _, rfl⟩)
    (fun y k => by
      rcases List.mem_cons.1 k with rfl | k
      · refine ⟨f2.ext.ok (Ly.ok_intro pf.1 (Nat.le_refl _) ⟨Nat.le_refl _, Nat.le_refl _, by show p.off + 1024 ≤ m.extent p.blk; omega⟩ (Ly.ok_aligned okp)),
          fun k hk => ?_, fun z hz w => ?_⟩
        · have hk : k < 1024 := hk
          have := (read_get (m := m) (p := p) hk).symm.trans (r0 ▸ cells_get (l0 ▸ hk))
          show plainCell (Mem.cell _ p.blk (p.off + k))
          rw [f2.ext.cell pf.1, Option.some.inj this]; exact .inr ⟨_, rfl⟩
        · have : (area z).at'.apart (area z).size p 1600 = true := (List.mem_append.1 hz).elim
            (fun k => ap.2.2 _ (List.mem_map_of_mem k) ⟨p, 1600, 64, false⟩ (.inl (List.mem_cons_self ..)) (by simp [w]))
            fun k => apart_symm (ap.2.1.2.2 ⟨p, 1600, 64, false⟩ (List.mem_cons_self ..) _ (List.mem_map_of_mem k) (by simp [w]))
          show (area z).at'.apart (area z).size { p with lo := p.off, hi := p.off + 1024 } 1024 = true
          simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this ⊢; omega
      · cases List.mem_singleton.1 k
        refine ⟨Ly.room_ok (form_ok' f2.form ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩ ⟨Nat.mod_self 64, Nat.zero_mod _⟩), fun _ _ => f2.plain _, fun z hz _ => ?_⟩
        have := c.lt z hz
        show (area z).at'.apart (area z).size ⟨m.size, 0, 1024, 0⟩ 1024 = true
        simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne]
        exact .inl (.inl (by omega)))
    (by
      rw [mp, r1]
      have a := f2.ext.read (p := p) pf.1 1024
      have b := Mem.read_write_in (m.push ⟨.replicate 1024 .unset, true, 64, none, 0⟩) ⟨m.size, 0, 1024, 0⟩ ⟨m.size, 0, 1024, 0⟩ (cells y1) 1024 rfl (Nat.le_refl _)
        (by simp [cells, l1]) (by simp [cells, l1, extent_of f1.form])
      rw [List.take_of_length_le (by simp [cells, l1])] at b
      exact congr (congrArg List.cons a) (congrArg (· :: []) b))
  obtain rfl := val no
  have after := fin m3 rfl fun _ _ => rfl
  refine ⟨.unset, _, ?_, after⟩
  rw [c.touched e, hl, c.eq]
  have sa := ptr_set c.la c.ba
  have sb := ptr_set c.lb c.bb
  obtain ⟨a0, a1, a2, rfl⟩ := three_of (c.la.trans la)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (c.lb.trans lb)
  obtain ⟨A0, A1, A2, rfl⟩ := three_of la
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at sa sb
  have okl : m.ok (plus p 1024) 8 8 = true := Ly.ok_intro pf.1 (Nat.le_refl _) ⟨by omega, by omega, pf.2.2.2⟩
    (Ly.aligned_at (Ly.ok_aligned okp) ⟨rfl, by decide, by omega⟩)
  refine Ev.to (.inside own rfl (Nat.le_succ 6) (.scope ev_num (by simp [verifying]) (.seq
    (ev_copy (x := y1) (ev_get rfl nofun) (ev_step (z := 1) (ev_load (ev_step (z := 1) (ev_get rfl nofun) ev_num (by decide) (by omega) (by omega))
      (f1.ext.ok okl) (by rw [f1.ext.read (p := plus p (1 * 1024)) pf.1]; exact pointer_at okq)) (ev_get rfl nofun) hf
      (by simpa [plus] using qf.2.1) (by simp [plus] at qf ⊢; omega)) (l1 ▸ ev_num) (by simp [plus] at qf ⊢; omega)
      (by simpa [l1] using f1.ext.ok okq) (form_ok' f1.form ⟨Nat.le_refl _, by omega, Nat.le_refl _⟩ ⟨rfl, rfl⟩)
      (by rw [Nat.one_mul, l1, f1.ext.read qf.1, r1]))
    (ev_call (Ev.to (.cons (ev_get rfl (Ne.symm sa.1)) (.cons (ev_get rfl (Ne.symm sa.2.1)) (.cons (ev_get rfl (Ne.symm sa.2.2))
      (.cons (ev_narrow (ev_get rfl nofun) pf.2.1 (by omega)) (ev_two (ev_get rfl nofun) (ev_get rfl (Ne.symm sb)))))))) rfl
      (by simp [sa, sb]) ev3))) rfl) (c := Mem.shrink_of_le _ _ (Nat.le_of_eq after.2.1)) (d := ?_)
  simp [ptrOf, coords, plus, l1]

end PQ.Port
