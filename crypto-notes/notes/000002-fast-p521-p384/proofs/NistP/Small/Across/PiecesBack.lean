import NistP.Small.Across.PiecesStand
import NistP.Small.Across.Handed
import NistP.Small.Across.Replace
/-! # The stand-in of the writers, read backwards -/
namespace NistP.Small.Across
variable [Paces]
open NistP.Edge
open Isa (W)
open Isa.Core (byteOf)

open Classical in
/-- Functions outside that give h k, on numbers only. -/
noncomputable def strictly (N : ℕ) (h : ℕ → List W → List W) (control : W) : String → List Val → Mem → Option (Val × Mem)
  | f, [], m => if f = "fastp_control" then some (.int control.toNat, m) else none
  | f, [.ptr p, .ptr q], m => if Numbers m p (1 + memoryWords) then Prep.outside N h control f [.ptr p, .ptr q] m else none
  | _, _, _ => none

theorem strictly_serves {D i h control} (l : ∀ k x, (h k x).length = 1 + memoryWords) : Prep.Serving (strictly (D.pieces i).length h control) D i h control := by
  obtain ⟨a, b⟩ := Prep.outside_serves (D := D) (i := i) (control := control) (Prep.named_all _) l
  refine ⟨fun k hk m args x I pw => ?_, fun m args x I pw => ?_⟩
  · obtain ⟨p, q, rfl, e⟩ := numbers rfl rfl I
    simpa only [strictly, if_pos e] using a k hk m _ x I pw
  · obtain rfl : args = [] := by cases args <;> [rfl; exact I.elim]
    exact b m _ x I pw

theorem strictly_mine {N h control f a m r} (e : strictly N h control f a m = some r) : mine f := by
  unfold strictly at e
  split at e
  · split at e <;> [simp [mine, *]; cases e]
  · split at e <;> [skip; cases e]
    simp only [Prep.outside, Option.map_eq_some_iff] at e
    obtain ⟨k, e, -⟩ := e
    have := List.find?_some e
    simp only [beq_iff_eq, Prep.pieceSum] at this
    simp [mine, this, toString, String.startsWith_string_iff]
  · cases e

theorem strictly_piece {N h control k p q m r} (hk : k < N) (e : strictly N h control s!"fastp_piece{k}" [.ptr p, .ptr q] m = some r) :
    Numbers m p (1 + memoryWords) ∧ r = (.unset, m.write q (cellsFor (h k (wordsAt m p (1 + memoryWords))))) := by
  have n := beq_iff_eq.1 (List.all_eq_true.1 (Prep.named_all N) k (List.mem_range.2 hk))
  simp only [strictly] at e
  split at e <;> [skip; cases e]
  simp only [Prep.outside] at e
  rw [show s!"fastp_piece{k}" = (Prep.pieceSum k 0).name from rfl, n] at e
  exact ⟨‹_›, (Option.some.inj e).symm⟩

/-- The memory after a call: the cells that are kept, and else the words y behind the status. -/
def later (r : Run) (free : List ℕ) (old y : List W) : List W := (List.range memoryWords).map fun k => if k ∈ kept r free then old.getD k 0 else y.getD (1 + k) 0

/-- As `Does`: END 1 alone, or program k of comb i. -/
def Writes (D : Dump) (i : ℕ) (free : List ℕ) (pace : ℕ) (h : ℕ → List W → List W) (control : W) (pr w t a b o : Val) (k : ℕ) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ x : Handed, x.In m pr w t a b o ∧ (x.Fits (wipeRun D) free ∧ v = .int 0 ∧ Becomes m m' w o 0 (wiped x.mem) [] ∨
    ∃ hk : k < (D.pieces i).length, x.Fits (plain D (D.pieces i)[k].1) free ∧ (119 ∉ free → (x.mem.getD 119 0).toNat = Prep.paceAt pace k) ∧
      v = .int (((h k (control :: x.mem)).getD 0 0).toNat % 2 ^ 32) ∧ Becomes m m' w o 0 (later (plain D (D.pieces i)[k].1) free x.mem (h k (control :: x.mem))) [])

variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem} {D : Dump} {free : List ℕ} {pr w t a b o : Val}

/-- A program and a memory of numbers are what a call is handed. -/
theorem handed_plain {prog mem p s} (A : Args v pr w t a b o) (d : Demanded { plain D prog with secret := s } free v m pr w t a b o) (hp : Has m pr (8 * prog.length) (prog.map (.ofNat 64))) (lp : prog.length ≤ 2 ^ 20)
    (lc : D.constants.length ≤ memoryWords) (e : w = .ptr p) (r : m.room p (8 * memoryWords) 1 = true) (l : Lie m p.blk p.off (8 * memoryWords) mem) (lm : mem.length = memoryWords) :
    let x : Handed := ⟨prog, mem, [], [], [], [], 0, 0, 0⟩; x.In m pr w t a b o ∧ x.Fits { plain D prog with secret := s } free := by
  subst e
  refine ⟨⟨⟨lm, lp, by simp, by simp, by simp, by simp⟩, ⟨hp, .inr ⟨p, rfl, ((Mem.room_iff ..).1 r).1, l⟩, .inl rfl⟩, ⟨.inl rfl, .inl rfl, .inl rfl⟩, ⟨.inr ⟨p, rfl, r⟩, .inl rfl⟩, d.memory, .inl rfl, .inl rfl⟩,
    rfl, ⟨rfl, rfl, rfl, rfl, by simp [plain, cellsOf], by simp [plain, cellsOf], by simp [plain, cellsOf]⟩, ?_, fun e he => (d.consts e he).eq A.2.1 l ?_⟩
  · obtain ⟨y, a, b⟩ := d.pace; exact b.eq A.2.1 l (by decide) ▸ a
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 he).1
    exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hz)).1.trans_le lc

theorem turned_to {m' : Mem} {p mem} (u : Upd m m' fun b o => b = p.blk ∧ p.off ≤ o ∧ o < p.off + 8 * memoryWords) (ok : m.ok p (8 * memoryWords) 1 = true) (l : Lie m' p.blk p.off (8 * memoryWords) mem) :
    Becomes m m' (.ptr p) o 0 mem [] :=
  ⟨u.1, fun k _ => ⟨u.2.1 k, fun i z => u.2.2 k i fun r => z (.inl ⟨p, rfl, r⟩)⟩, .inr ⟨p, rfl, (shape_ok (u.2.1 _) ..).1.trans ok, l⟩, .inl rfl⟩

theorem word_bytes {k z p} (hx : v[1]? = some (.ptr p)) (h : IsWord v m 1 k z) (f : ∃ a, Edge.decode (m.read (shift p (8 * k)) 1) = some a) :
    m.ok (shift p (8 * k)) 8 8 = true ∧ ∀ j < 8, m.cell p.blk (p.off + (8 * k + j)) = .byte (UInt8.ofNat ((BitVec.ofNat 64 z).toNat >>> (8 * j))) := by
  obtain ⟨q, e, h⟩ := h
  cases ptr_eq hx e
  obtain ⟨a, f⟩ := f
  exact IsBytes.cells (v := #[.ptr p]) ⟨⟨p, rfl, h⟩, p, a, rfl, f⟩ rfl

omit [Paces] in
theorem reads_once {a} {Q : Prop} (h : Reads (eval c n a) v m fun _ => Q) : Reads (eval c n (once a)) v m fun _ => Q := by
  have t : Post (eval c n (.seq a .brk)) v m fun r v' m' => r = .error .brk ∧ v' = v ∧ m' = m ∧ Q := reads_seq h fun _ q => by rw [eval]; exact post_throw ⟨rfl, rfl, rfl, q⟩
  unfold once
  rw [eval]
  generalize eval c n (.seq a .brk) = y at t ⊢
  cases n with
  | zero => exact post_stuck
  | succ n =>
    intro s r v' m' s' e
    simp only [turns, catching, bind_run, tryCatch_run, eval] at e
    rcases ey : y ⟨v, m, s⟩ with _ | ⟨r1, v1, m1, s1⟩ <;> rw [ey] at e
    · cases e
    obtain ⟨rfl, rfl, rfl, q⟩ := t _ _ _ _ _ ey
    simp [throw_run, pure_run] at e; obtain ⟨rfl, rfl, rfl, -⟩ := e; exact ⟨_, rfl, rfl, rfl, q⟩

theorem post_clean (A : Args v pr w t a b o) (lc : D.constants.length ≤ memoryWords) (hp : Has m pr (8 * [256].length) ([256].map (.ofNat 64))) :
    Post (eval c n (clean (wipeRun D) free)) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧
      ∃ x : Handed, x.In m pr w t a b o ∧ x.Fits (wipeRun D) free ∧ z = 0 ∧ Becomes m m' w o 0 (wiped x.mem) [] := by
  refine reads_seq (reads_demands A) fun _ d => ?_
  obtain ⟨e, -⟩ := d.lives.1 one_ne_zero
  generalize ptrOf w = p at e
  have a1 := e ▸ A.2.1
  refine reads_seq (reads_all fun j => reads_once <| reads_all (Q := fun k => ∃ z, IsWord v m 1 k z ∧ ∃ a, Edge.decode (m.read (shift p (8 * k)) 1) = some a) fun k => reads_seq (reads_cast (reads_load 8 1 _)) fun _ ⟨z, h, _⟩ =>
    (reads_load 1 1 _).mono fun x ⟨q, g, _, f⟩ => ⟨z, h, x, ptr_eq a1 g ▸ f⟩) fun _ all => ?_
  replace all (k) (hk : k < memoryWords) := all (k / 64) (List.mem_range.2 (by omega)) k (List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), decide_eq_true hk⟩)
  choose! z hz using all
  have g (k) (hk : k < memoryWords) := word_bytes a1 (hz k hk).1 (hz k hk).2
  have l : Lie m p.blk p.off (8 * memoryWords) ((List.range memoryWords).map fun k => .ofNat 64 (z k)) := fun i hi => by
    have := (g (i / 8) (by omega)).2 (i % 8) (by omega)
    rw [Nat.div_add_mod] at this
    rw [this, ← Nat.div_add_mod i 8, byteOf_at _ _ _ (by omega), getD_range (by omega), Nat.div_add_mod]
  refine post_seq (gives_fill 1 _) fun _ _ m' ⟨_, q, g1, r, em⟩ => ?_
  cases ptr_eq a1 g1
  have last := (Mem.ok_iff ..).1 (g 7703 (by decide)).1
  have r' := (Mem.room_iff ..).1 r
  have first := (Mem.ok_iff ..).1 r'.1
  simp only [shift] at last
  have room : m.room p (8 * memoryWords) 1 = true := (Mem.room_iff ..).2 ⟨(Mem.ok_iff ..).2 ⟨first.1, first.2.1, by unfold memoryWords; omega, first.2.2.2⟩, r'.2⟩
  obtain ⟨i1, i2⟩ := handed_plain (D := D) (prog := [256]) (s := true) A d hp (by decide) lc e room l (by simp)
  obtain ⟨u, wr⟩ := wrote (l := .replicate (8 * fieldAt) (.byte 0)) (by simpa using r)
  rw [List.length_replicate, ← em] at u wr
  rw [eval]
  refine (reads_num 0).bind fun _ e0 => post_throw ⟨0, e0 ▸ rfl, _, i1, i2, rfl, e ▸ turned_to (u.mono fun _ _ k => ⟨k.1, k.2.1, by unfold fieldAt memoryWords at *; omega⟩) ((Mem.room_iff ..).1 room).1 fun i hi => ?_⟩
  rw [← Nat.div_add_mod i 8, byteOf_at _ _ _ (by omega), wiped, getD_range (by omega), Nat.div_add_mod]
  split
  · rw [wr i (by omega), List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [u.2.2 _ _ (by omega), l i hi, ← byteOf_at _ _ _ (by omega), Nat.div_add_mod]

theorem gives_two {f x y p q} {Q} (hx : v[x]? = some (.ptr p)) (hy : v[y]? = some (.ptr q)) (h : Gives (c f [.ptr p, .ptr q]) v m Q) : Gives (eval c n (calls f [.get x, .get y])) v m Q := by
  simp only [calls, List.foldr]
  rw [eval, eval, pure_bind, evals, evals, evals]
  simp only [bind_assoc]
  refine (reads_get x).bind fun _ ⟨e, _⟩ => ?_
  cases hx.symm.trans e
  rw [if_neg nofun]
  simp only [bind_assoc]
  refine (reads_get y).bind fun _ ⟨e, _⟩ => ?_
  cases hy.symm.trans e
  rw [if_neg nofun]
  simp only [pure_bind]
  exact h

theorem post_piece {k prog pace control} {h : List W → List W} (A : Args v pr w t a b o) (lc : D.constants.length ≤ memoryWords) (lp : prog.length ≤ 2 ^ 20) (hp : Has m pr (8 * prog.length) (prog.map (.ofNat 64)))
    (lh : ∀ x, (h x).length = 1 + memoryWords) (hc : ∀ v m, Reads (c "fastp_control" []) v m (· = .int control.toNat))
    (hk : ∀ p q v m, Gives (c s!"fastp_piece{k}" [.ptr p, .ptr q]) v m fun _ v' m' => v' = v ∧ Numbers m p (1 + memoryWords) ∧ m' = m.write q (cellsFor (h (wordsAt m p (1 + memoryWords))))) :
    Post (eval c n (piece k (plain D prog) free pace)) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ ∃ x : Handed, x.In m pr w t a b o ∧ x.Fits (plain D prog) free ∧
      (119 ∉ free → (x.mem.getD 119 0).toNat = pace) ∧ z = ((h (control :: x.mem)).getD 0 0).toNat % 2 ^ 32 ∧ Becomes m m' w o 0 (later (plain D prog) free x.mem (h (control :: x.mem))) [] := by
  refine reads_seq (reads_demands A) fun _ d => reads_seq (Q := fun _ => 119 ∉ free → IsWord v m 1 119 pace) (by
    split
    · exact reads_unset.mono fun _ _ q => absurd (by simpa using ‹free.contains 119 = true›) q
    · exact (reads_eq 1 119 pace).mono fun _ q _ => q) fun _ pc => post_scope fun l7 => post_scope fun l8 => ?_
  obtain ⟨e, pl⟩ := d.lives.1 one_ne_zero
  generalize ptrOf w = p at e pl
  generalize hv : Array.setIfInBounds (Array.setIfInBounds v ..) .. = v2
  generalize hm : Array.push (Array.push m _) _ = m2
  change Mem at m2
  have a1 : v2[1]? = some (.ptr p) := by subst hv; simpa [Array.getElem?_setIfInBounds, e] using A.2.1
  have a7 : v2[7]? = some (.ptr ⟨m.size, 0, 8 * (1 + memoryWords), 0⟩) := by subst hv; simp [Array.getElem?_setIfInBounds, l7]
  have a8 : v2[8]? = some (.ptr ⟨m.size + 1, 0, 8 * (1 + memoryWords), 0⟩) := by subst hv; simp at l8; simp [Array.getElem?_setIfInBounds, l8]
  have r8 : m2.room ⟨m.size + 1, 0, 8 * (1 + memoryWords), 0⟩ (8 * (1 + memoryWords)) 1 = true := by
    have : m2[m.size + 1]? = some ⟨.replicate (8 * (1 + memoryWords)) .unset, true, 8, none⟩ := by subst hm; rw [Array.getElem?_push, if_pos (by simp)]
    simp [Mem.room, Mem.ok, this, Block.aligned, Nat.mod_one]
  have sz : m2.size = m.size + 2 := by subst hm; simp
  have old (j) (hj : j < m.size) : m2[j]? = m[j]? := by subst hm; simp [Array.getElem?_push, show j ≠ m.size by omega, show j ≠ m.size + 1 by omega]
  simp only [List.cons_append, List.nil_append, seqs, List.foldr_cons]
  refine post_seq (gives_store (A := (· = control.toNat)) (by simp only [calls, List.foldr]; rw [eval, eval, pure_bind, evals]; simp only [pure_bind]; exact (hc _ _).mono fun _ q => ⟨_, rfl, q⟩)) fun _ _ m3 ⟨e3, q, _, g, ez, r3, w3⟩ => ?_
  cases ptr_eq a7 g; subst e3 ez
  obtain ⟨u3, c3⟩ := wrote (l := bytes (le 8 control.toNat)) (by simpa [bytes, le] using r3)
  rw [← w3] at u3 c3
  refine post_seq (gives_move' a7 fun _ => a1) fun _ _ m4 ⟨e4, u4, c4, _⟩ => e4 ▸ post_seq (gives_two a7 a8 (hk _ _ _ _)) fun _ _ m5 ⟨e5, nb, w5⟩ => e5 ▸ ?_
  have lz := nb.lie
  generalize hz : wordsAt m4 _ (1 + memoryWords) = z at lz w5
  have zl : z.length = 1 + memoryWords := by simp [← hz, wordsAt]
  have u24 : Upd m2 m4 fun b _ => b = m.size := (u3.mono fun _ _ r => r.1).trans (u4.mono fun _ _ r => r.1)
  obtain ⟨u5, c5⟩ := lie_cells (p := ⟨m.size + 1, 0, 8 * (1 + memoryWords), 0⟩) (m := m4) (l := h z) (by rw [lh]; exact (shape_ok (u24.2.1 _) ..).2.trans r8)
  rw [← w5, lh] at *
  have cell (j) (hj : j < m.size) (i) : m2.cell j i = m.cell j i := by simp only [Mem.cell, old j hj]
  obtain ⟨mem, rfl⟩ : ∃ mem, z = control :: mem := by
    obtain ⟨z0, mem, rfl⟩ := List.exists_cons_of_length_pos (l := z) (by omega)
    refine ⟨mem, congrArg (· :: mem) (word_of_bytes (l := z0 :: mem) (l' := [control]) (i := 0) (i' := 0) fun j hj => byte_inj ?_)⟩
    have := c3 j (by simpa [bytes, le] using hj)
    rw [Sym.getD_le hj] at this
    rw [Nat.mul_zero, Nat.zero_add, ← lz j (by omega), u4.2.2 _ _ (by dsimp only; omega)]
    exact this.trans (congrArg _ (by simpa using (byteOf_at [control] 0 j hj).symm))
  have lm : mem.length = memoryWords := by simp at zl; omega
  have l : Lie m p.blk p.off (8 * memoryWords) mem := fun i hi => by
    have := lz (8 + i) (by omega)
    rw [← cell _ pl, ← u3.2.2 _ _ (by simp only [shift]; omega), ← Nat.add_zero p.off, ← c4 i hi]
    refine Eq.trans (congrArg (m4.cell _) (by dsimp only; omega)) (this.trans ?_)
    simp only [byteOf, show (8 + i) / 8 = i / 8 + 1 by omega, show (8 + i) % 8 = i % 8 by omega, List.getD_cons_succ]
  change Post (eval c n (seqs _)) _ _ _
  rw [seqs_append]
  refine post_seq (gives_moves (d := fun e : ℕ × ℕ => 1 + e.1) (s := (·.1)) (k := (·.2)) _ a8 a1 (by dsimp only; omega) fun _ _ _ _ _ _ _ _ q => by omega) fun _ _ m6 ⟨e6, u6, c6⟩ => e6 ▸ ?_
  simp only [seqs, List.foldr_cons]
  refine post_seq (gives_move' a1 fun _ => a8) fun _ _ m7 ⟨e7, u7, c7, r7⟩ => e7 ▸ ?_
  have u26 : Upd m2 m6 fun b _ => m.size ≤ b := ((u24.mono fun _ _ r => r.ge).trans (u5.mono fun _ _ r => by dsimp only at r; omega)).trans (u6.mono fun _ _ r => by have := r.1; dsimp only at this; omega)
  have room : m.room p (8 * memoryWords) 1 = true := by
    have := (r7 (by decide)).1
    rw [show shift p 0 = p from rfl, (shape_ok (u26.2.1 _) ..).2] at this
    simpa only [Mem.room, Mem.ok, old _ pl] using this
  obtain ⟨i1, i2⟩ := handed_plain (s := false) A d hp lp lc e room l lm
  rw [eval, eval]
  refine Post.bind' (Q := fun r _ m' => m' = m7 ∧ r = .error (.ret (.int (((h (control :: mem)).getD 0 0).toNat % 2 ^ 32)))) ((reads_cast (reads_load 8 8 _)).bind fun _ ⟨y, wy, ey⟩ => post_throw ⟨rfl, ?_⟩) (fun _ _ _ q => nomatch q.2) fun _ _ _ ⟨em, er⟩ => ⟨_, er, _, i1, i2,
    fun nf => (pc nf).eq (e ▸ A.2.1) l (by decide), rfl, em ▸ e ▸ turned_to ⟨by simp [u7.1, u26.1, sz], fun j => ?_, fun j i no => ?_⟩ ((Mem.room_iff ..).1 room).1 fun i hi => ?_⟩
  · have : ((h (control :: mem)).getD 0 0).toNat = y := IsWord.eq (s := 1) (k := 0) wy a8 (fun i hi => by
      rw [u7.2.2 _ _ (by dsimp only; omega), u6.2.2 _ _ (by rintro ⟨-, _, -, _, -, _, -, q⟩; dsimp only at q; omega)]; exact c5 i (by omega)) one_pos
    rw [ey, ← this]
    simp only [Ty.pat, Ty.val, u64, i32, Bool.false_eq_true, false_and, if_false]
    congr 3
  · by_cases hj : j < m.size
    · rw [Sym.shape, Sym.get_shrink _ hj, Sym.get_shrink _ (by simp; omega), ← Sym.shape, u7.2.1, u26.2.1, Sym.shape, old j hj, Sym.shape]
    · simp only [Sym.shape]; rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]
  · by_cases hj : j < m.size
    · rw [Mem.cell, Sym.get_shrink _ hj, Sym.get_shrink _ (by simp; omega), ← Mem.cell, u7.2.2 _ _ (by simpa using no), u26.2.2 _ _ (by omega), cell j hj]
    · simp only [Mem.cell]; rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]
  · rw [Mem.cell, Sym.get_shrink _ pl, Sym.get_shrink _ (by simp; omega), ← Mem.cell, ← Nat.add_zero p.off, c7 i hi, ← Nat.div_add_mod i 8, byteOf_at _ _ _ (by omega), later, getD_range (by omega)]
    dsimp only
    split
    · rename_i kp
      obtain ⟨s, hs, j, hj, ej⟩ := mem_spans.2 kp
      have := c6 s hs j hj (i % 8) (by omega)
      dsimp only at this
      rw [show 0 + 8 + (8 * (i / 8) + i % 8) = 0 + 8 * (1 + s.1 + j) + i % 8 by omega, this, u5.2.2 _ _ (by dsimp only; omega), u24.2.2 _ _ (by omega), cell _ pl, Nat.add_assoc, l _ (by omega), ← ej, byteOf_at _ _ _ (by omega)]
    · rename_i kp
      rw [u6.2.2 _ _ (by rintro ⟨-, s, hs, j, hj, _, _, q⟩; dsimp only at q; exact kp (mem_spans.1 ⟨s, hs, j, hj, by omega⟩)), show 0 + 8 + (8 * (i / 8) + i % 8) = 0 + (8 * (1 + i / 8) + i % 8) by omega, c5 _ (by omega), byteOf_at _ _ _ (by omega)]

/-- Sizes are modest, and no program is empty. -/
def smallish (D : Dump) (i : ℕ) : Bool := D.constants.length ≤ memoryWords && (D.pieces i).all fun x => !x.1.isEmpty && x.1.length ≤ 2 ^ 20

theorem pieces_write {P : Program} {i pace control args r m'} {h : ℕ → List W → List W} (lk : Lacks P) (md : smallish D i) (lh : ∀ k x, (h k x).length = 1 + memoryWords)
    (e : Edge.Ran (P.with "fastp_code" (pieces D i free pace)) (strictly (D.pieces i).length h control) "fastp_code" args m r m') :
    ∃ pr w t a b o u k, args = [pr, w, t, a, b, o] ++ [u] ∧ Writes D i free pace h control pr w t a b o k m r m' := by
  obtain ⟨n, l, e⟩ := Edge.ran_bounded.1 e
  simp only [Lacks, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at lk
  have no (f) (q : f = "fastp_code" ∨ mine f) : P.funcs.lookup f = none := List.lookup_eq_none_iff.2 fun x hx => bne_iff_ne.2 fun z => by
    have := (lk x hx).1; rcases q with q | q <;> simp_all
  have out (f) (q : mine f) : (P.with "fastp_code" (pieces D i free pace)).funcs.lookup f = none := by
    rw [lookup_with, no f (.inr q), if_neg (by rintro rfl; exact absurd q (by decide))]; rfl
  have far {k f a v m Q} (q : mine f) (g : ∀ x, strictly (D.pieces i).length h control f a m = some x → Q x.1 v x.2) :
      Gives (run (P.with "fastp_code" (pieces D i free pace)) (strictly (D.pieces i).length h control) k f a) v m Q := fun s r v' m' s' e => by
    cases k with
    | zero => cases e
    | succ k =>
      rw [run_none (out f q), Option.map_eq_some_iff] at e
      obtain ⟨x, e, z⟩ := e
      cases z; exact ⟨_, rfl, g x e⟩
  have e := e (n + 1) (by omega) #[] []
  rw [run_some (F := pieces D i free pace) (by rw [lookup_with, no _ (.inl rfl), if_pos rfl]; rfl)] at e
  split at e <;> [skip; cases e]
  rename_i len
  obtain ⟨pr, w, t, a, b, o, k, rfl⟩ : ∃ pr w t a b o k, args = [pr, w, t, a, b, o, k] := by
    match args, len.1 with | [_, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  simp only [smallish, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at md
  generalize hv : [pr, w, t, a, b, o, k].toArray ++ _ = v at e
  have A : Args v pr w t a b o := by subst hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have main : Post (eval (run (P.with "fastp_code" (pieces D i free pace)) (strictly (D.pieces i).length h control) n) n (pieces D i free pace).body) v m
      fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ ∃ j, Writes D i free pace h control pr w t a b o j m (.int z) m' := by
    generalize hc : run _ _ n = c
    have step {x rest} (hx : Post (eval c n x) v m fun r v' m' => (∃ a, r = .ok a ∧ v' = v ∧ m' = m) ∨ ∃ z, r = .error (.ret (.int z)) ∧ ∃ j, Writes D i free pace h control pr w t a b o j m (.int z) m')
        (hr : Post (eval c n rest) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ ∃ j, Writes D i free pace h control pr w t a b o j m (.int z) m') :
        Post (eval c n (.seq x rest)) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ ∃ j, Writes D i free pace h control pr w t a b o j m (.int z) m' := by
      rw [eval]
      refine hx.bind' (fun _ _ _ q => ?_) fun _ _ _ q => q.elim (fun ⟨_, e, _⟩ => nomatch e) id
      obtain ⟨_, -, rfl, rfl⟩ | ⟨_, e, _⟩ := q <;> [exact hr; cases e]
    simp only [pieces, List.cons_append, seqs, List.foldr_cons]
    refine step (post_ifProgram fun q => (post_clean A md.1 (has_program (by simp) A.1 q)).mono fun _ _ _ ⟨z, e, x, a, b, d, f⟩ => ⟨z, e, 0, x, a, .inl ⟨b, d ▸ rfl, f⟩⟩) ?_
    have all : ∀ x ∈ (D.pieces i).zipIdx, ∃ hk : x.2 < (D.pieces i).length, (D.pieces i)[x.2] = x.1 := fun x hx => List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    generalize (D.pieces i).zipIdx = L at all
    induction L with
    | nil => exact reads_seq (Q := fun _ => False) reads_stop nofun
    | cons x L ih =>
      simp only [List.map_cons, List.cons_append, List.foldr_cons]
      obtain ⟨hk, ex⟩ := all x (.head _)
      have mx := md.2 _ (ex ▸ List.getElem_mem hk)
      refine step (post_ite (reads_bin (reads_get 6) (reads_num _)) (fun _ _ _ => post_ifProgram fun q => (post_piece A md.1 mx.2 (has_program mx.1 A.1 q) (lh x.2) (fun _ _ => hc ▸ far (by decide) fun y e => ?_)
        fun _ _ _ _ => hc ▸ far (by simp [mine, toString, String.startsWith_string_iff]) fun y e => ?_).mono fun _ _ _ ⟨z, e, y, a, b, d, f, g⟩ => ⟨z, e, x.2, y, a, .inr ⟨hk, ex ▸ b, d, f ▸ rfl, ex ▸ g⟩⟩)
        fun _ _ _ => Post.mono reads_unset fun _ _ _ ⟨a, e, p, q, _⟩ => .inl ⟨a, e, p, q⟩) (ih fun y hy => all y (.tail _ hy))
      · obtain ⟨p, rfl⟩ := strictly_piece hk e; exact ⟨rfl, p, rfl⟩
      · cases e; exact ⟨rfl, rfl, rfl⟩
  simp only [body, tryCatch_run, bind_run, Option.map_eq_some_iff] at e
  obtain ⟨y, e, z⟩ := e
  split at e <;> try cases e
  all_goals rename_i q; split at q <;> try cases q
  all_goals rename_i q
  all_goals obtain ⟨j, ej, k', wr⟩ := main _ _ _ _ _ q
  all_goals cases ej
  cases e
  simp only [Prod.mk.injEq, Except.ok.injEq, State.mk.injEq] at z
  obtain ⟨rfl, -, rfl, -⟩ := z
  have sz : ∀ {m2}, Writes D i free pace h control pr w t a b o k' m (.int j) m2 → m2.shrink m.size = m2 := by
    rintro m2 ⟨_, -, ⟨-, -, s, -⟩ | ⟨_, -, -, -, s, -⟩⟩ <;> simp [← s]
  exact ⟨pr, w, t, a, b, o, k, k', rfl, (sz wr).symm ▸ wr⟩

end NistP.Small.Across
