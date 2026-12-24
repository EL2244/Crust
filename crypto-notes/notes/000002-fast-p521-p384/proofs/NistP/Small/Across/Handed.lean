import NistP.Small.Across.Cells
import NistP.Small.Across.Fine
/-! # Runs that have ended, read backwards: the parts of the stand-in -/
namespace NistP.Small.Across
variable [Paces]
open NistP.Edge
open Isa (W)
open Isa.Core (byteOf)
set_option maxHeartbeats 200000
attribute [local irreducible] memoryWords touch apart Across.must move
theorem seqs_cons (a l) : seqs (a :: l) = .seq a (seqs l) := rfl
variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem}

def part (y : List W) (s k : ℕ) : List W := (y.drop s).take k
theorem byteOf_part {y s k o} (h : o < 8 * k) : byteOf (part y s k) o = byteOf y (8 * s + o) := by
  simp only [byteOf, part, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show o / 8 < k by omega), List.getElem?_drop, show (8 * s + o) / 8 = s + o / 8 by omega, show (8 * s + o) % 8 = o % 8 by omega]
theorem part_length {y : List W} {s k} (h : s + k ≤ y.length) : (part y s k).length = k := by simp [part]; omega
theorem cut (y : List W) (s k) : y.drop s = part y s k ++ y.drop (s + k) := by rw [← List.drop_drop, part, List.take_append_drop]
theorem word_of_bytes {l l' : List W} {i i'} (h : ∀ j < 8, byteOf l (8 * i + j) = byteOf l' (8 * i' + j)) : l.getD i 0 = l'.getD i' 0 := by
  have g (j) (hj : j < 8) : (l.getD i 0).toNat / 2 ^ (8 * j) % 256 = (l'.getD i' 0).toNat / 2 ^ (8 * j) % 256 := by
    have := congrArg BitVec.toNat (h j hj)
    simpa only [byteOf, show (8 * i + j) / 8 = i by omega, show (8 * i' + j) / 8 = i' by omega, show (8 * i + j) % 8 = j by omega, show (8 * i' + j) % 8 = j by omega, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] using this
  have := (l.getD i 0).isLt
  have := (l'.getD i' 0).isLt
  have := g 0; have := g 1; have := g 2; have := g 3; have := g 4; have := g 5; have := g 6; have := g 7
  exact BitVec.eq_of_toNat_eq (by omega)
theorem byte_inj {a b : BitVec 8} (h : Cell.byte ⟨a⟩ = .byte ⟨b⟩) : a = b := by cases h; rfl
theorem byteOf_at (l : List W) (k j) (hj : j < 8) : (⟨byteOf l (8 * k + j)⟩ : UInt8) = UInt8.ofNat ((l.getD k 0).toNat >>> (8 * j)) := by
  rw [byteOf, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]; rfl

theorem Numbers.lie {p : Ptr} {k} (h : Numbers m p k) : Lie m p.blk p.off (8 * k) (wordsAt m p k) := fun t ht => by
  have l : t / 8 < (wordsAt m p k).length := by simp [wordsAt]; omega
  have := (h (t / 8) _ (List.getElem?_eq_getElem l)).2 (t % 8) (by omega)
  rw [Nat.add_assoc, Nat.div_add_mod] at this
  rw [this, ← List.getD_eq_getElem _ 0, ← byteOf_at _ _ _ (by omega), Nat.div_add_mod]
theorem lie_cells {p : Ptr} {l : List W} (h : m.room p (8 * l.length) 1 = true) :
    Upd m (m.write p (cellsFor l)) (fun b _ => b = p.blk) ∧ Lie (m.write p (cellsFor l)) p.blk p.off (8 * l.length) l := by
  obtain ⟨u, w⟩ := wrote (cellsFor_length l ▸ h)
  refine ⟨u.mono fun _ _ k => k.1, fun t ht => (w t (cellsFor_length l ▸ ht)).trans ?_⟩
  have lt : t / 8 < l.length := by omega
  have := cellsFor_get l (t / 8) _ (List.getElem?_eq_getElem lt) (t % 8) (by omega)
  rw [Nat.div_add_mod] at this
  rw [this, ← List.getD_eq_getElem _ 0, ← byteOf_at _ _ _ (by omega), Nat.div_add_mod]
theorem wordsAt_congr {m' : Mem} {p : Ptr} {k} (h : ∀ o, m'.cell p.blk o = m.cell p.blk o) : wordsAt m' p k = wordsAt m p k := by simp only [wordsAt, Mem.read, h]

/-- A word that is read as a number, where the words l lie, is that of l. -/
theorem IsWord.eq {x k z p l s} (h : IsWord v m x k z) (hx : v[x]? = some (.ptr p)) (w : Lie m p.blk p.off (8 * s) l) (hk : k < s) : (l.getD k 0).toNat = z := by
  obtain ⟨q, a, -, d⟩ := h
  cases ptr_eq hx a
  have : Sym.Has m (shift p (8 * k)).blk (shift p (8 * k)).off 8 (l.getD k 0).toNat := ⟨(l.getD k 0).isLt, fun t ht => by
    simp only [shift]; rw [Nat.add_assoc, w _ (by omega), byteOf_at _ _ _ ht]⟩
  rw [this.decode] at d; cases d; rfl

theorem number_some : ∀ {l : List Cell} {z}, Edge.number l = some z → ∃ b, l = bytes b ∧ z = unle b
  | [], _, h => ⟨[], rfl, by cases h; rfl⟩
  | .byte a :: l, _, h => by
    simp only [Edge.number, Option.map_eq_some_iff] at h
    obtain ⟨_, e, rfl⟩ := h
    obtain ⟨b, rfl, rfl⟩ := number_some e
    exact ⟨a :: b, rfl, rfl⟩
  | .part .. :: _, _, h | .unset :: _, _, h => nomatch h
theorem IsBytes.cells {k z p} (h : IsBytes v m k z) (hx : v[0]? = some (.ptr p)) :
    m.ok (shift p (8 * k)) 8 8 = true ∧ ∀ j < 8, m.cell p.blk (p.off + (8 * k + j)) = .byte (UInt8.ofNat ((BitVec.ofNat 64 z).toNat >>> (8 * j))) := by
  obtain ⟨⟨q, a, o, d⟩, q', _, a', d'⟩ := h
  cases ptr_eq hx a; cases ptr_eq hx a'
  obtain ⟨u, first, -⟩ := decode_one (x := m.cell p.blk (p.off + 8 * k + 0)) d'
  refine ⟨o, fun j hj => ?_⟩
  have l : (m.read (shift p (8 * k)) 8).length = 8 := by simp [Mem.read]
  have g := Sym.getD_read (m := m) (q := shift p (8 * k)) hj
  have : Edge.number (m.read (shift p (8 * k)) 8) = some z := by
    have e : m.read (shift p (8 * k)) 8 = .byte u :: (m.read (shift p (8 * k)) 8).tail := by rw [← first]; rfl
    rw [e] at d ⊢
    simpa [Edge.decode] using d
  obtain ⟨b, e, rfl⟩ := number_some this
  have lb : b.length = 8 := by simpa [e, bytes] using l
  have lt : unle b < 2 ^ 64 := by have := unle_le 8 (unle b); rw [← lb, le_unle, lb] at this; omega
  rw [e, ← le_unle b, lb, Sym.getD_le hj] at g
  rw [← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact g.symm

def ptrOf (a : Val) : Ptr := a.place.getD default
/-- The first six variables -/
def Args (v : Array Val) (pr w t a b o : Val) : Prop := v[0]? = some pr ∧ v[1]? = some w ∧ v[2]? = some t ∧ v[3]? = some a ∧ v[4]? = some b ∧ v[5]? = some o
def Lives (m : Mem) (a : Val) (k : ℕ) : Prop := k ≠ 0 → a = .ptr (ptrOf a) ∧ (ptrOf a).blk < m.size

structure Demanded (r : Run) (free : List ℕ) (v : Array Val) (m : Mem) (pr w t a b o : Val) : Prop where
  lives : Lives m w 1 ∧ Lives m t r.tables ∧ Lives m a r.in0 ∧ Lives m b r.in1 ∧ Lives m o r.out
  memory : ∀ e ∈ [(pr, 8 * r.prog.length), (t, 8 * r.tables), (a, r.in0), (b, r.in1), (o, r.out)], Apart w (8 * memoryWords) e.1 e.2
  output : Apart o r.out pr (8 * r.prog.length) ∧ Apart o r.out t (8 * r.tables)
  pace : ∃ y ∈ Paces.of r, IsWord v m 1 119 y
  consts : ∀ e ∈ asked r free, IsWord v m 1 e.1 e.2

theorem reads_demands {r free pr w t a b o} (A : Args v pr w t a b o) : Reads (eval c n (demands r free)) v m fun _ => Demanded r free v m pr w t a b o := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := A
  have lives {x : ℕ} {k u} (h : v[x]? = some u) (q : k = 0 ∨ ∃ p, v[x]? = some (.ptr p) ∧ p.blk < m.size) : Lives m u k := fun z =>
    let ⟨p, e, l⟩ := q.resolve_left z; by cases h.symm.trans e; exact ⟨rfl, l⟩
  have apart {x y : ℕ} {k l u u'} (h : v[x]? = some u) (h' : v[y]? = some u') (q : k = 0 ∨ l = 0 ∨ ∃ p q, v[x]? = some (.ptr p) ∧ v[y]? = some (.ptr q) ∧ p.apart k q l = true) : Apart u k u' l :=
    q.imp_right (·.imp_right fun ⟨p, q, e, e', s⟩ => ⟨p, q, Option.some.inj (h.symm.trans e), Option.some.inj (h'.symm.trans e'), s⟩)
  simp only [demands, List.cons_append, List.nil_append, seqs_cons]
  refine reads_seq (reads_touch _ _) fun _ t2 => reads_seq (reads_touch _ _) fun _ t3 => reads_seq (reads_touch _ _) fun _ t4 => reads_seq (reads_touch _ _) fun _ t5 =>
    reads_seq (reads_apart _ _ _ _) fun _ s0 => reads_seq (reads_apart _ _ _ _) fun _ s2 => reads_seq (reads_apart _ _ _ _) fun _ s3 => reads_seq (reads_apart _ _ _ _) fun _ s4 => reads_seq (reads_apart _ _ _ _) fun _ s5 =>
    reads_seq (reads_apart _ _ _ _) fun _ o0 => reads_seq (reads_apart _ _ _ _) fun _ o2 => reads_seq (reads_among _ _ _) fun _ pace => (reads_all (Q := fun e : ℕ × ℕ => IsWord v m 1 e.1 e.2) fun e => reads_eq 1 e.1 e.2).mono fun _ k =>
      ⟨⟨lives a1 (.inr ?_), lives a2 t2, lives a3 t3, lives a4 t4, lives a5 t5⟩, ?_, ⟨apart a5 a0 o0, apart a5 a2 o2⟩, pace, k⟩
  · obtain ⟨_, -, p, e, ok, -⟩ := pace; exact ⟨p, e, ((Mem.ok_iff ..).1 ok).1⟩
  · simp only [List.forall_mem_cons]
    exact ⟨apart a1 a0 s0, apart a1 a2 s2, apart a1 a3 s3, apart a1 a4 s4, apart a1 a5 s5, nofun⟩

theorem has_program {prog : List ℕ} {pr} (ne : prog ≠ []) (a0 : v[0]? = some pr) (h : ∀ e ∈ prog.zipIdx, IsBytes v m e.2 e.1) : Has m pr (8 * prog.length) (prog.map (.ofNat 64)) := by
  have l : 0 < prog.length := List.length_pos_iff.2 ne
  have g (k) (hk : k < prog.length) := h (prog[k], k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
  obtain ⟨⟨p, e, -⟩, -⟩ := g 0 l
  cases a0.symm.trans e
  have first := (Mem.ok_iff ..).1 ((g 0 l).cells a0).1
  have last := (Mem.ok_iff ..).1 ((g (prog.length - 1) (by omega)).cells a0).1
  simp only [shift] at first last
  refine .inr ⟨p, rfl, (Mem.ok_iff ..).2 ⟨first.1, by omega, by omega, first.2.2.2.1, Mem.aligned_one _ _ _ first.1⟩, fun o ho => ?_⟩
  have := ((g (o / 8) (by omega)).cells a0).2 (o % 8) (by omega)
  rw [Nat.div_add_mod] at this
  have b := byteOf_at (prog.map (.ofNat 64)) (o / 8) (o % 8) (by omega)
  rw [Nat.div_add_mod] at b
  rw [this, b]
  simp [show o / 8 < prog.length by omega]

/-- The three local objects behind those of m -/
structure Within (r : Run) (v : Array Val) (m : Mem) (v' : Array Val) (m' : Mem) : Prop where
  args : ∀ i < 7, v'[i]? = v[i]?
  ptrs : ∃ a b d, v'[7]? = some (.ptr ⟨m.size, 0, a, 0⟩) ∧ v'[8]? = some (.ptr ⟨m.size + 1, 0, b, 0⟩) ∧ v'[9]? = some (.ptr ⟨m.size + 2, 0, d, 0⟩) ∧
    m'.room ⟨m.size + 1, 0, b, 0⟩ (8 * (cellsOf r.out + r.memOut.length)) 1 = true ∧ m'.room ⟨m.size + 2, 0, d, 0⟩ (8 * memoryWords) 1 = true
  size : m'.size = m.size + 3
  old : ∀ k < m.size, m'[k]? = m[k]?

theorem post_within {r body} {Q : ℕ → Mem → Prop} (h : ∀ v' m', Within r v m v' m' → Post (eval c n body) v' m' fun x _ m2 => ∃ z, x = .error (.ret (.int z)) ∧ m2.size = m'.size ∧
    ∀ m3 : Mem, m3.size = m.size → (∀ k < m.size, m3[k]? = m2[k]?) → Q z m3) : Post (eval c n (within r body)) v m fun x _ m' => ∃ z, x = .error (.ret (.int z)) ∧ Q z m' := by
  refine post_scope fun l7 => post_scope fun l8 => post_scope fun l9 => (h _ _ ⟨fun i hi => ?_, ⟨8 * (r.nArg + 1 + memoryWords + cellsOf r.out), 8 * (cellsOf r.out + r.memOut.length), 8 * memoryWords, ?_, ?_, ?_, ?_, ?_⟩, by simp, fun k hk => ?_⟩).mono fun _ _ m2 ⟨z, e, s, q⟩ => ⟨z, e, q _ ?_ fun k hk => ?_⟩
  · simp [Array.getElem?_setIfInBounds, show 7 ≠ i by omega, show 8 ≠ i by omega, show 9 ≠ i by omega]
  iterate 3 · simp [Array.getElem?_setIfInBounds] at l8 l9 ⊢; first | omega | exact ⟨by omega, rfl⟩
  iterate 2 · simp [Mem.room_iff, Mem.ok_iff, Mem.extent_push, Mem.opened_push, Mem.aligned_push, Block.aligned, Nat.mod_one]
  · simp [Array.getElem?_push, show k ≠ m.size by omega, show k ≠ m.size + 1 by omega, show k ≠ m.size + 1 + 1 by omega]
  · simp at s ⊢; omega
  · rw [Sym.get_shrink _ hk, Sym.get_shrink _ (by simp; omega), Sym.get_shrink _ (by simp; omega)]

theorem gives_call {f x y p q} {Q} (hx : v[x]? = some (.ptr p)) (hy : v[y]? = some (.ptr q)) (h : Gives (c f [.ptr p, .ptr q]) v m Q) : Gives (eval c n (calls f [.get x, .get y])) v m Q := by
  simp only [calls, List.foldr]
  rw [eval, eval, pure_bind]
  dsimp only
  refine Reads.bind (Q := (· = [.ptr p, .ptr q])) ?_ fun _ e => e ▸ h
  rw [evals]
  refine (reads_get x).bind fun _ ⟨e, _⟩ => ?_
  cases hx.symm.trans e
  rw [if_neg nofun, evals]
  refine Reads.bind (Q := (· = [.ptr q])) ((reads_get y).bind fun _ ⟨e, _⟩ => ?_) fun _ e => e ▸ reads_pure rfl
  cases hy.symm.trans e
  rw [if_neg nofun, evals, pure_bind]
  exact reads_pure rfl

end NistP.Small.Across
