import Proof.Join.StandCopy
/-! # Addresses in the machine as pointers in the memory of C -/
namespace PQ.Join
open NistP.Edge Top
open Isa.Core (byteOf)
open Spec.Keccak (little)

def Same (m m' : Mem) : Prop := ∀ b, form m' b = form m b

theorem Same.size {m m' : Mem} (h : Same m m') : m'.size = m.size := by
  have k (b : Nat) : b < m'.size ↔ b < m.size := by
    have := h b
    by_cases c : b < m.size <;> by_cases c' : b < m'.size <;> simp_all [form]
    omega
  have := k m.size; have := k m'.size; omega

theorem Same.ok {m m' : Mem} (h : Same m m') {p n al} (k : m.ok p n al = true) : m'.ok p n al = true := by
  rw [Mem.ok_iff] at k ⊢
  rwa [h.size, (form_eq (h _)).1, (form_eq (h _)).2.2]

theorem Same.room {m m' : Mem} (h : Same m m') {p n al} (k : m.room p n al = true) : m'.room p n al = true := by
  rw [Mem.room_iff] at k ⊢
  exact ⟨h.ok k.1, (form_eq (h _)).2.1 ▸ k.2⟩

theorem Same.pop {m m' : Mem} {x} (h : Same (m.push x) m') : Same m (m'.shrink m.size) := fun b => by
  by_cases c : b < m.size
  · rw [← form_push x c, ← h b]; simp only [form, shrink_get c]
  · simp [form, c]; omega

theorem Same.push {m m' : Mem} (h : Same m m') (x) : Same (m.push x) (m'.push x) := fun b => by
  have := h b
  simp only [form, Array.getElem?_push, h.size] at this ⊢
  split <;> simp [this]

theorem cell_pop {m : Mem} {k b} (h : b < k) (o) : Mem.cell (m.shrink k) b o = m.cell b o := by simp only [Mem.cell, shrink_get h]

theorem holds_write {ρ : Frame} {m M p v} (h : ρ.Holds m M) (k : ∀ i < 8, M (.ofNat 64 (ρ.block p.blk + (p.off + i))) = byteOf [ρ.word v] i) :
    ρ.Holds (m.write p (parts v)) M := holds_iff.2 fun b o => by
  rw [Mem.cell_write]
  split
  · rename_i c
    obtain ⟨rfl, c⟩ := c
    have := k _ c.2.1
    rw [show p.off + (o - p.off) = o by omega] at this
    simpa [parts, List.getD_eq_getElem?_getD, List.getElem?_range (show o - p.off < 8 from c.2.1), Is] using this
  · exact holds_iff.1 h b o

theorem holds_byte {ρ : Frame} {m M p n y} (h : ρ.Holds m M) (e : m.read p n = cells y) {k} (lt : k < n) :
    M (.ofNat 64 (ρ.block p.blk + (p.off + k))) = y.getD k 0 := by
  have l : n = y.length := by simpa [cells, length_read] using congrArg List.length e
  have := holds_iff.1 h p.blk (p.off + k)
  rwa [Option.some.inj ((read_get lt).symm.trans (e ▸ cells_get (l ▸ lt)))] at this

theorem byte_of_little {y : Bytes} {o x i} (h : little ((y.drop o).take 8) = x % 2 ^ 64) (lt : i < 8) : y.getD (o + i) 0 = byteOf [.ofNat 64 x] i := by
  have := little_byte ((y.drop o).take 8) i
  simp only [byteOf, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, List.getD_cons_zero, BitVec.toNat_ofNat, ← h, this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt lt]

theorem fills_nil {l} : Fills [] l ↔ l = [] := ⟨fun h => List.length_eq_zero_iff.1 h.1.symm, fun h => h ▸ ⟨rfl, nofun⟩⟩

theorem fills_cons {c r l} : Fills (c :: r) l ↔ ∃ a b, l = a :: b ∧ Fill c a ∧ Fills r b := by
  refine ⟨fun h => ?_, fun ⟨a, b, e, x, y⟩ => e ▸ ⟨by simp [y.1], fun i hi => ?_⟩⟩
  · obtain _ | ⟨a, b⟩ := l
    · cases h.1
    · exact ⟨a, b, rfl, h.2 0 (by simp), by simpa using h.1, fun i hi => h.2 (i + 1) (by simpa using hi)⟩
  · cases i with
    | zero => exact x
    | succ i => exact y.2 i (by simpa using hi)

theorem fill_cells {x y : Bytes} : Fill (cells x) y ↔ y = x := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨by simp [cells], fun i hi => .inl (by simp [cells, hi])⟩⟩
  have l : x.length = y.length := by simpa [cells] using h.1
  refine List.ext_getElem l.symm fun i h1 h2 => ?_
  have := h.2 i h1
  simp [cells, h2] at this
  exact this.symm

theorem little_two {m : Mem} {p a k w} (f : Fill (m.read p 128) a) (lt : k + 2 ≤ 128) (h : number (m.read (plus p k) 2) = some w) :
    little ((a.drop k).take 2) = w := by
  have l : a.length = 128 := by rw [← f.1, length_read]
  have f0 := f.2 k (by omega)
  have f1 := f.2 (k + 1) (by omega)
  rw [read_get (by omega)] at f0 f1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [Mem.read, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, plus, Nat.add_zero, Nat.add_assoc] at h
  rcases f0 with f0 | f0 <;> rcases f1 with f1 | f1 <;> simp only [Option.some.inj f0, Option.some.inj f1, number] at h <;> cases h
  simp [little, -List.getElem_cons_drop]

theorem val_u64 (n : Nat) : u64.val n = n := by simp [u64, Ty.val]

variable {V : Array Val} {o p q : Ptr} (h0 : V[0]? = some (.ptr o)) (h1 : V[1]? = some (.ptr p)) (h2 : ∀ w, V[2]? = some w → w ≠ .unset → w = .ptr q)

abbrev aiming (st j : Nat) : Code :=
  .store 8 (.step 8 u64 (.get 0) (.num j)) (.step st u64 (.get 2) (.load 2 (.step 2 u64 (.get 1) (.num j))))

include h0 h1 h2 in
theorem aim_one {st j n x n' l n₂} (h : Str V (aiming st j) n x n' l) (s : Same n n₂) (e : n₂.read (plus p (2 * j)) 2 = n.read (plus p (2 * j)) 2) :
    ∃ w, number (n.read (plus p (2 * j)) 2) = some w ∧ n' = n.write (plus o (8 * j)) (parts (.ptr (plus q (st * w)))) ∧
      Str V (aiming st j) n₂ x (n₂.write (plus o (8 * j)) (parts (.ptr (plus q (st * w))))) l := by
  cases h with | store a b c rm bf =>
  cases a with | step a1 a2 a3 =>
  cases b with | step b1 b2 b3 =>
  cases b2 with | load d1 ok de =>
  cases d1 with | step d1 d2 d3 =>
  cases a1 with | get a1 a0 =>
  cases a2
  cases b1 with | get b1 b0 =>
  cases d1 with | get d1 d0 =>
  cases d2; cases c
  cases h0.symm.trans a1; cases h1.symm.trans d1; cases h2 _ b1 b0
  rename_i w
  have e1 : ((p.off : Int) + 2 * u64.val j).toNat = p.off + 2 * j := by rw [val_u64]; omega
  have e2 : ((o.off : Int) + 8 * u64.val j).toNat = o.off + 8 * j := by rw [val_u64]; omega
  have e3 : ((q.off : Int) + st * u64.val w).toNat = q.off + st * w := by rw [val_u64]; exact_mod_cast Int.toNat_natCast _
  have t := Str.store (.step (.get a1 a0) .num a3) (.step (.get b1 b0) (.load (.step (.get d1 d0) .num d3) (s.ok ok)
    (by rw [e1] at de ⊢; exact (congrArg decode e).trans de)) b3) rfl (s.room rm) bf
  rw [e1] at de
  refine ⟨w, ?_, by rw [e2, e3]; rfl, by simp only [e2, e3] at t ⊢; exact t⟩
  change decode (n.read (plus p (2 * j)) 2) = _ at de
  unfold decode at de
  split at de
  · split at de
    · rename_i k; cases (length_read ..).symm.trans (congrArg List.length (‹n.read _ _ = _›.trans k))
    · cases de
  · simpa using de

include h0 h1 h2 in
theorem aim_all {ρ : Frame} {st} {m : Mem} (ap : o.apart 512 p 128 = true) : ∀ (L : List Nat) {n x n' l n₂}, (∀ j ∈ L, j < 64) →
    Str V (L.foldr (fun j => .seq (aiming st j)) .unset) n x n' l → Same n n₂ →
    (∀ k < 128, n.cell p.blk (p.off + k) = m.cell p.blk (p.off + k)) → (∀ k < 128, n₂.cell p.blk (p.off + k) = m.cell p.blk (p.off + k)) →
    ∃ n₂', Str V (L.foldr (fun j => .seq (aiming st j)) .unset) n₂ x n₂' l ∧ ∀ M, ρ.Holds n₂ M →
      (∀ j ∈ L, ∀ w, number (m.read (plus p (2 * j)) 2) = some w → ∀ i < 8,
        M (.ofNat 64 (ρ.block o.blk + (o.off + 8 * j + i))) = byteOf [ρ.word (.ptr (plus q (st * w)))] i) → ρ.Holds n₂' M
  | [], _, _, _, _, _, _, h, _, _, _ => by cases h; exact ⟨_, .unset, fun _ h _ => h⟩
  | j :: L, n, _, _, _, n₂, lt, h, s, c, c₂ => by
    cases h with | seq a b =>
    have hj := lt j (by simp)
    have rd {n : Mem} (c : ∀ k < 128, n.cell p.blk (p.off + k) = m.cell p.blk (p.off + k)) : n.read (plus p (2 * j)) 2 = m.read (plus p (2 * j)) 2 :=
      List.map_congr_left fun i hi => by simp only [plus, Nat.add_assoc]; exact c _ (by simp at hi; omega)
    have wr {n : Mem} {v} (c : ∀ k < 128, n.cell p.blk (p.off + k) = m.cell p.blk (p.off + k)) (k) (hk : k < 128) :
        (n.write (plus o (8 * j)) (parts v)).cell p.blk (p.off + k) = m.cell p.blk (p.off + k) := by
      rw [Mem.cell_write, ite_eq_right, c k hk]
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ap
      simp only [plus, length_parts]; omega
    obtain ⟨w, nw, rfl, a₂⟩ := aim_one h0 h1 h2 a s ((rd c₂).trans (rd c).symm)
    obtain ⟨n₂', b₂, H⟩ := aim_all ap L (fun j hj => lt j (by simp [hj])) b
      (fun b => (Mem.shape_write ..).trans ((s b).trans (Mem.shape_write ..).symm)) (wr c) (wr c₂)
    exact ⟨n₂', .seq a₂ b₂, fun M hM k => H M (holds_write hM (k j (by simp) w (rd c ▸ nw))) fun j hj => k j (by simp [hj])⟩

end PQ.Join
