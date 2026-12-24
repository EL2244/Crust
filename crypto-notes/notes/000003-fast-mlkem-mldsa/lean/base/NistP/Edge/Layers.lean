import NistP.Edge.Steps
/-! # Facts about memory through layers of writes and allocations -/
namespace NistP.Edge

/-- The `n` bytes at `v`, if it is a pointer, are apart from the `k` bytes at `q`. -/
def Val.clear (v : Val) (n : Nat) (q : Ptr) (k : Nat) : Prop := ∀ p, v = .ptr p → p.apart n q k = true
/-- Block `g` is constant and holds `l`. -/
def Mem.Data (m : Mem) (g al : Nat) (l : List Cell) : Prop := m[g]? = some ⟨l.toArray, false, al, none, 0⟩
/-- The functions and the data of `Q` are among those of `P`. -/
structure Program.Extends (P Q : Program) : Prop where
  funcs : ∀ f F, Q.funcs.lookup f = some F → P.funcs.lookup f = some F
  data : ∀ (g : Nat) d, Q.data[g]? = some d → P.data[g]? = some d

theorem Program.Extends.refl (P : Program) : P.Extends P := ⟨fun _ _ h => h, fun _ _ h => h⟩
/-- The code with other names of functions and other numbers of constant objects. -/
def Code.rename (ρ : String → String) (γ : Nat → Nat) : Code → Code
  | .fn f => .fn (ρ f) | .glob g => .glob (γ g)
  | .set x a => .set x (a.rename ρ γ) | .bin o t a b => .bin o t (a.rename ρ γ) (b.rename ρ γ) | .cast s t a => .cast s t (a.rename ρ γ)
  | .step n t a b => .step n t (a.rename ρ γ) (b.rename ρ γ) | .narrow a b => .narrow (a.rename ρ γ) (b.rename ρ γ)
  | .load n a => .load n (a.rename ρ γ) | .store n a b => .store n (a.rename ρ γ) (b.rename ρ γ)
  | .copy o a b c => .copy o (a.rename ρ γ) (b.rename ρ γ) (c.rename ρ γ) | .fill a b c => .fill (a.rename ρ γ) (b.rename ρ γ) (c.rename ρ γ)
  | .apart a b c d => .apart (a.rename ρ γ) (b.rename ρ γ) (c.rename ρ γ) (d.rename ρ γ) | .alloca a => .alloca (a.rename ρ γ)
  | .scope x a n b => .scope x (a.rename ρ γ) n (b.rename ρ γ) | .seq a b => .seq (a.rename ρ γ) (b.rename ρ γ)
  | .ite a b c => .ite (a.rename ρ γ) (b.rename ρ γ) (c.rename ρ γ) | .loop a b => .loop (a.rename ρ γ) (b.rename ρ γ)
  | .ret a => .ret (a.rename ρ γ) | .call a b => .call (a.rename ρ γ) (b.rename ρ γ) | .arg a b => .arg (a.rename ρ γ) (b.rename ρ γ)
  | c => c

/-- The functions and the data of `Q` are among those of `P`, under the names `ρ` and the numbers `γ`. -/
structure Program.Has (P Q : Program) (ρ : String → String) (γ : Nat → Nat) : Prop where
  funcs : ∀ f F, Q.funcs.lookup f = some F → P.funcs.lookup (ρ f) = some ⟨F.params, F.vars, F.body.rename ρ γ⟩
  data : ∀ (g : Nat) d, Q.data[g]? = some d → P.data[γ g]? = some d

/-- The check of `Has`. -/
def Program.has (P Q : Program) (ρ : String → String) (γ : Nat → Nat) : Bool :=
  Q.funcs.all (fun x => P.funcs.lookup (ρ x.1) == some ⟨x.2.params, x.2.vars, x.2.body.rename ρ γ⟩) &&
  Q.data.zipIdx.all fun x => P.data[γ x.2]? == some x.1

theorem mem_of_lookup {β : Type} {f : String} {F : β} : ∀ {l : List (String × β)}, l.lookup f = some F → (f, F) ∈ l
  | [], h => by cases h
  | (g, G) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (mem_of_lookup h)

theorem Program.Has.of_check {P Q : Program} {ρ γ} (h : P.has Q ρ γ = true) : P.Has Q ρ γ := by
  simp only [Program.has, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun f F e => h.1 _ (mem_of_lookup e), fun g d e => h.2 (d, g) (List.mem_zipIdx_iff_getElem?.2 e)⟩

theorem Program.Extends.of_check {P Q : Program} (h : (Q.funcs.all (fun x => P.funcs.lookup x.1 == some x.2) &&
    Q.data.zipIdx.all fun x => P.data[x.2]? == some x.1) = true) : P.Extends Q := by
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun f F e => h.1 _ (mem_of_lookup e), fun g d e => h.2 (d, g) (List.mem_zipIdx_iff_getElem?.2 e)⟩

namespace Ly
variable {m m' : Mem} {b lo hi off n al : Nat} {p q : Ptr} {l c : List Cell} {x : Block}

theorem apart_iff {k : Nat} : p.apart n q k = true ↔ p.blk ≠ q.blk ∨ p.off + n ≤ q.off ∨ q.off + k ≤ p.off := by
  simp [Ptr.apart, or_assoc]
theorem apart_of {k : Nat} (h : p.blk ≠ q.blk ∨ p.off + n ≤ q.off ∨ q.off + k ≤ p.off) : p.apart n q k = true := apart_iff.2 h
theorem over_yes {t : Bool} : (true || t) = true := rfl
theorem over_no {k : Nat} (h : p.apart n q k = true) : (false || p.apart n q k) = true := h

/-! consequences of hypotheses -/
theorem ok_facts (h : m.ok p n al = true) : p.blk < m.size ∧ p.lo ≤ p.off ∧ p.off + n ≤ p.hi ∧ p.hi ≤ m.extent p.blk :=
  let ⟨a, b, c, d, _⟩ := (Mem.ok_iff ..).1 h; ⟨a, b, c, d⟩
theorem ok_aligned (h : m.ok p n al = true) : m.aligned p.blk p.off al = true := ((Mem.ok_iff ..).1 h).2.2.2.2
theorem room_ok (h : m.room p n al = true) : m.ok p n al = true := ((Mem.room_iff ..).1 h).1
theorem room_opened (h : m.room p n al = true) : m.opened p.blk = true := ((Mem.room_iff ..).1 h).2
theorem holds_ok {s : Bytes} (h : m.Holds p s) : m.ok p s.length 1 = true := h.1
theorem holds_read {s : Bytes} (h : m.Holds p s) : m.read p s.length = bytes s := h.2
theorem data_size {g : Nat} (h : m.Data g al l) : g < m.size := by
  rcases Nat.lt_or_ge g m.size with a | a
  · exact a
  · simp [Mem.Data, Array.getElem?_eq_none a] at h
theorem data_extent {g : Nat} (h : m.Data g al l) : m.extent g = l.length := by simp [Mem.extent, show m[g]? = _ from h]
theorem data_opened {g : Nat} (h : m.Data g al l) : m.opened g = false := by simp [Mem.opened, show m[g]? = _ from h]
theorem data_aligned {g : Nat} (h : m.Data g al l) : m.aligned g 0 al = true := by
  simp [Mem.aligned, show m[g]? = _ from h, Block.aligned]
theorem data_read {g : Nat} (h : m.Data g al l) : m.read ⟨g, 0, l.length, 0⟩ l.length = l := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [Mem.read, Mem.cell, show m[g]? = _ from h, hi]
theorem clear_sub {v : Val} {q' : Ptr} {k n' k' : Nat} (h : v.clear n q k)
    (e : n' ≤ n ∧ q'.blk = q.blk ∧ q.off ≤ q'.off ∧ q'.off + k' ≤ q.off + k) : v.clear n' q' k' := fun p hp => by
  have := apart_iff.1 (h p hp); exact apart_of (by omega)
theorem clear_ptr {k : Nat} (h : p.apart n q k = true) : (Val.ptr p).clear n q k := fun _ e => by cases e; exact h
theorem clear_int {k z : Nat} : (Val.int z).clear n q k := fun _ e => by cases e
theorem clear_apart {k : Nat} (h : (Val.ptr p).clear n q k) : p.apart n q k = true := h _ rfl

/-! goals -/
theorem ok_intro {e : Nat} (h1 : b < m.size) (he : e ≤ m.extent b) (h : lo ≤ off ∧ off + n ≤ hi ∧ hi ≤ e)
    (ha : m.aligned b off al = true) : m.ok ⟨b, lo, hi, off⟩ n al = true :=
  (Mem.ok_iff ..).2 ⟨h1, h.1, h.2.1, Nat.le_trans h.2.2 he, ha⟩
theorem room_intro (h : m.ok p n al = true) (k : m.opened p.blk = true) : m.room p n al = true := (Mem.room_iff ..).2 ⟨h, k⟩
theorem holds_intro {s : Bytes} (h : m.ok p n 1 = true) (k : m.read p n = bytes s) (e : n = s.length) : m.Holds p s := by
  subst e; exact ⟨h, k⟩
theorem extent_eq {w : Bool} {ad : Option Nat} (h : b = m.size) : Mem.extent (m.push ⟨c.toArray, w, al, ad, 0⟩) b = c.length := by
  simp [Mem.extent_push, h]
theorem extent_ne (h : b ≠ m.size) : Mem.extent (m.push x) b = m.extent b := by simp [Mem.extent_push, h]
theorem opened_eq {ad : Option Nat} (h : b = m.size) : Mem.opened (m.push ⟨c.toArray, true, al, ad, 0⟩) b = true := by
  simp [Mem.opened_push, h]
theorem opened_ne (h : b ≠ m.size) (k : m.opened b = true) : Mem.opened (m.push x) b = true := by simp [Mem.opened_push, h, k]
theorem opened_write (k : m.opened b = true) : (m.write p l).opened b = true := by simpa using k
theorem opened_at {b' : Nat} (k : m.opened b' = true) (e : b = b') : m.opened b = true := e ▸ k
theorem aligned_eq {w : Bool} {A : Nat} (h : b = m.size) (k : A % al = 0 ∧ off % al = 0) :
    Mem.aligned (m.push ⟨c.toArray, w, A, none, 0⟩) b off al = true := by simp [Mem.aligned_push, h, Block.aligned, k]
theorem aligned_ne (h : b ≠ m.size) (k : m.aligned b off al = true) : Mem.aligned (m.push x) b off al = true := by
  simp [Mem.aligned_push, h, k]
theorem aligned_write (k : m.aligned b off al = true) : (m.write p l).aligned b off al = true := by simpa using k
theorem aligned_at {b' o' al' : Nat} (h : m.aligned b' o' al' = true) (k : b = b' ∧ al' % al = 0 ∧ off % al = o' % al) :
    m.aligned b off al = true := m.aligned_of h k.1 k.2.1 k.2.2

theorem read_apart (h : p.blk ≠ q.blk ∨ p.off + n ≤ q.off ∨ q.off + l.length ≤ p.off) (e : m.read p n = c) :
    (m.write q l).read p n = c := e ▸ Mem.read_write_apart m q p l n h
theorem read_within (h : p.blk = q.blk ∧ q.off ≤ p.off ∧ p.off + n ≤ q.off + l.length) (k : q.off + l.length ≤ m.extent q.blk) :
    (m.write q l).read p n = slice l (p.off - q.off) n := Mem.read_write_in m q p l n h.1 h.2.1 h.2.2 k
theorem read_ne (h : p.blk ≠ m.size) (e : m.read p n = c) : Mem.read (m.push x) p n = c := e ▸ Mem.read_push_ne m x p n h
theorem read_eq {w : Bool} {ad : Option Nat} (h : p.blk = m.size) (k : p.off + n ≤ c.length) :
    Mem.read (m.push ⟨c.toArray, w, al, ad, 0⟩) p n = slice c p.off n := Mem.read_push_eq m c w al ad p n h k
theorem read_fact {k : Nat} (e : m.read q k = c) (h : p.blk = q.blk ∧ q.off ≤ p.off ∧ p.off + n ≤ q.off + k) :
    m.read p n = slice c (p.off - q.off) n := e ▸ Mem.read_in m q p n k h.1 h.2.1 h.2.2
theorem read_none (h : n = 0) : m.read p n = [] := by simp [h, Mem.read]

theorem write_eq {w : Bool} {ad : Option Nat} {c' : List Cell} (h : p.blk = m.size) (k : p.off + l.length ≤ c.length)
    (e : splice c p.off l = c') : Mem.write (m.push ⟨c.toArray, w, al, ad, 0⟩) p l = m.push ⟨c'.toArray, w, al, ad, 0⟩ := by
  rw [Mem.write_push_eq _ _ _ _ _ _ _ h, Mem.overlay_eq _ _ _ k, e]
theorem write_ne (h : p.blk ≠ m.size) (e : m.write p l = m') : Mem.write (m.push x) p l = m'.push x :=
  e ▸ Mem.write_push_ne m x p l h
theorem write_within {c' : List Cell} (h : p.blk = q.blk ∧ q.off ≤ p.off ∧ p.off + l.length ≤ q.off + c.length)
    (k : q.off + c.length ≤ m.extent q.blk) (e : splice c (p.off - q.off) l = c') : (m.write q c).write p l = m.write q c' := by
  rw [Mem.write_write_in m q p c l h.1 h.2.1 h.2.2 k, Mem.overlay_eq _ _ _ (by omega), e]
theorem write_over (h : q.blk = p.blk ∧ p.off ≤ q.off ∧ q.off + c.length ≤ p.off + l.length) (e : m.write p l = m') :
    (m.write q c).write p l = m' := e ▸ Mem.write_cover m p q l c h.1 h.2.1 h.2.2
theorem write_past (h : p.blk ≠ q.blk ∨ p.off + l.length ≤ q.off ∨ q.off + c.length ≤ p.off) (e : m.write p l = m') :
    (m.write q c).write p l = m'.write q c := e ▸ Mem.write_comm m p q l c h
theorem write_same (e : m = m') (h : p.blk = q.blk ∧ p.off = q.off) (k : l = c) : m.write p l = m'.write q c := by
  rw [e, k]; exact Mem.write_ptr _ _ h.1 h.2
theorem unwritten (h : c = m.read q n) : m = m.write q c := by rw [h, Mem.write_read]
theorem push_same {c' : List Cell} {w : Bool} {ad : Option Nat} (e : m = m') (k : c = c') :
    m.push ⟨c.toArray, w, al, ad, 0⟩ = m'.push ⟨c'.toArray, w, al, ad, 0⟩ := by rw [e, k]
theorem write_after (h : p.blk = q.blk ∧ p.off = q.off + c.length) : (m.write q c).write p l = m.write q (c ++ l) :=
  Mem.write_adjoin m q p c l h.1 h.2
theorem write_before (h : q.blk = p.blk ∧ q.off = p.off + l.length) : (m.write q c).write p l = m.write p (l ++ c) := by
  rw [Mem.write_comm m p q l c (by omega), Mem.write_adjoin m p q l c h.1 h.2]

theorem shrink_push {k : Nat} (h : k ≤ m.size) (e : m.shrink k = m') : Array.shrink (m.push x) k = m' := e ▸ Mem.shrink_push m x k h
theorem shrink_none {k : Nat} (h : m.size ≤ k) : m.shrink k = m := Mem.shrink_of_le m k h

theorem loaded_push {P : Program} (h : P.Loaded m) : P.Loaded (m.push x) := fun g d e => by
  have := h g d e
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt (data_size (l := d.2.flatMap Init.cells) this)), this]
theorem loaded_write {P : Program} (h : P.Loaded m) (k : m.opened p.blk = true) : P.Loaded (m.write p l) := fun g d e => by
  have := h g d e
  rw [Mem.getElem?_write, this, Option.map_some, if_neg (Mem.ne_of_opened k (data_opened (l := d.2.flatMap Init.cells) this)).symm]
theorem holds_push {s : Bytes} (h : m.Holds p s) : Mem.Holds (m.push x) p s := by
  have ⟨a, b, c, d⟩ := ok_facts h.1
  exact holds_intro (ok_intro (by simp; omega) (Nat.le_of_eq (extent_ne (by omega)).symm) ⟨b, c, d⟩ (Mem.aligned_one _ _ _ (by simp; omega)))
    (read_ne (by omega) h.2) rfl
theorem holds_write {s : Bytes} (h : m.Holds p s) (k : p.apart s.length q l.length = true) : (m.write q l).Holds p s := by
  have ⟨a, b, c, d⟩ := ok_facts h.1
  exact holds_intro (ok_intro (by simpa) (Nat.le_of_eq (Mem.extent_write ..).symm) ⟨b, c, d⟩ (Mem.aligned_one _ _ _ (by simpa)))
    (read_apart (apart_iff.1 k) h.2) rfl

theorem outlive_of {v : Val} (h : v.before b = true) : v.outlive b = v := by simp [Val.outlive, h]
theorem outlive_dead (h : b ≤ p.blk) : (Val.ptr p).outlive b = .unset := by simp [Val.outlive, Val.before, Nat.not_lt.2 h]
theorem map_nil {f : Val → Val} : List.map f [] = [] := rfl
theorem map_cons {f : Val → Val} {a a' : Val} {r r' : List Val} (h : f a = a') (k : r.map f = r') : (a :: r).map f = a' :: r' := by
  rw [← h, ← k]; rfl
theorem map_array {f : Val → Val} {r r' : List Val} (k : r.map f = r') : r.toArray.map f = r'.toArray := by rw [← k]; simp
theorem get_some {v : Array Val} {i : Nat} {w : Val} (h : v[i]? = some w) (k : w ≠ .unset) :
    v[i]?.filter (· != .unset) = some w := by simp [h, k]
theorem ite_set {c : Prop} [Decidable c] {a a' : Val} (h : a ≠ .unset) (k : a' ≠ .unset) : (if c then a else a') ≠ .unset := by
  split <;> assumption
theorem decode_eq {s : Bytes} {z : Nat} (e : unle s = z) : decode (bytes s) = some (.int z) := e ▸ decode_bytes s
theorem encode_eq {s : Bytes} {z : Nat} (e : le n z = s) : encode n (.int z) = some (bytes s) := e ▸ encode_int n z
theorem arrays {a a' : Val} {r r' : List Val} (h : a = a') (k : r = r') : a :: r = a' :: r' := by rw [h, k]
theorem ptr_eq {b' lo' hi' off' : Nat} (h : b = b' ∧ lo = lo' ∧ hi = hi' ∧ off = off') :
    Val.ptr ⟨b, lo, hi, off⟩ = .ptr ⟨b', lo', hi', off'⟩ := by obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
end Ly

end NistP.Edge
