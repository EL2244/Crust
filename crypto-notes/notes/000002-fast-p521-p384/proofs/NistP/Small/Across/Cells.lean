import NistP.Small.Across.Read
import NistP.Small.Across.Acts
import NistP.Small.Across.Strict
/-! # Runs that have ended, read backwards: what is written -/
namespace NistP.Small.Across
open NistP.Edge
open Isa (W)
open Isa.Core (byteOf)

/-- The objects keep their form, and their bytes outside R. -/
def Upd (m m' : Mem) (R : ℕ → ℕ → Prop) : Prop := m'.size = m.size ∧ (∀ b, Sym.shape m' b = Sym.shape m b) ∧ ∀ b o, ¬ R b o → m'.cell b o = m.cell b o
theorem Upd.refl {m R} : Upd m m R := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩
theorem Upd.mono {m m' R R'} (h : Upd m m' R) (k : ∀ b o, R b o → R' b o) : Upd m m' R' := ⟨h.1, h.2.1, fun b o n => h.2.2 b o fun r => n (k b o r)⟩
theorem Upd.trans {m m1 m2 R} (h : Upd m m1 R) (k : Upd m1 m2 R) : Upd m m2 R :=
  ⟨k.1.trans h.1, fun b => (k.2.1 b).trans (h.2.1 b), fun b o n => (k.2.2 b o n).trans (h.2.2 b o n)⟩
theorem shape_ok {m m' : Mem} {p : Ptr} (h : Sym.shape m' p.blk = Sym.shape m p.blk) (n al) : m'.ok p n al = m.ok p n al ∧ m'.room p n al = m.room p n al := by
  unfold Sym.shape at h
  unfold Mem.room Mem.ok
  rcases e : m[p.blk]? with _ | x <;> rcases e' : m'[p.blk]? with _ | y <;> rw [e, e'] at h <;> simp_all [Block.aligned]
theorem wrote {m : Mem} {p : Ptr} {l : List Cell} {al} (h : m.room p l.length al = true) :
    Upd m (m.write p l) (fun b o => b = p.blk ∧ p.off ≤ o ∧ o < p.off + l.length) ∧ ∀ t < l.length, (m.write p l).cell p.blk (p.off + t) = l.getD t .unset :=
  have := (Mem.ok_iff ..).1 ((Mem.room_iff ..).1 h).1
  ⟨⟨by simp, fun _ => Mem.shape_write .., fun _ _ n => Sym.cell_out (by omega)⟩, fun _ ht => Sym.cell_in (by omega) ht⟩

variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem}

/-- Steps that write to the object b only: step e writes within A e, and val e at the places B e. -/
theorem gives_each {α} {g : α → Code} {b} {A B : α → ℕ → Prop} {val : α → ℕ → Cell} {F : α → Prop} (l : List α)
    (h : ∀ e ∈ l, ∀ m1, Upd m m1 (fun k _ => k = b) → Gives (eval c n (g e)) v m1 fun _ v' m' => v' = v ∧ Upd m1 m' (fun k o => k = b ∧ A e o) ∧ (∀ o, B e o → m'.cell b o = val e o) ∧ F e)
    (agree : ∀ e ∈ l, ∀ e' ∈ l, ∀ o, B e o → A e' o → B e' o ∧ val e' o = val e o) :
    Gives (eval c n (seqs (l.map g))) v m fun _ v' m' => v' = v ∧ Upd m m' (fun k o => k = b ∧ ∃ e ∈ l, A e o) ∧ ∀ e ∈ l, (∀ o, B e o → m'.cell b o = val e o) ∧ F e := by
  suffices ∀ m1, Upd m m1 (fun k _ => k = b) → Gives (eval c n (seqs (l.map g))) v m1 fun _ v' m' => v' = v ∧ Upd m1 m' (fun k o => k = b ∧ ∃ e ∈ l, A e o) ∧ ∀ e ∈ l, (∀ o, B e o → m'.cell b o = val e o) ∧ F e from this m .refl
  induction l with
  | nil => exact fun _ _ => Gives.mono reads_unset fun _ _ _ e => ⟨e.1, e.2.1 ▸ .refl, nofun⟩
  | cons a l ih =>
    intro m1 u
    refine post_seq (h a (.head _) m1 u) fun _ _ m2 ⟨e, u2, w, f⟩ => ?_
    subst e
    refine (ih (fun e he => h e (.tail _ he)) (fun e he e' he' => agree e (.tail _ he) e' (.tail _ he')) m2
      (u.trans (u2.mono fun _ _ k => k.1))).mono fun _ _ m3 ⟨e, u3, k⟩ => ⟨e, (u2.mono fun _ _ r => ⟨r.1, a, .head _, r.2⟩).trans (u3.mono fun _ _ ⟨r, x, hx, s⟩ => ⟨r, x, .tail _ hx, s⟩),
        List.forall_mem_cons.2 ⟨⟨fun o ho => ?_, f⟩, k⟩⟩
    by_cases q : ∃ e ∈ l, A e o
    · obtain ⟨x, hx, s⟩ := q
      obtain ⟨r1, r2⟩ := agree a (.head _) x (.tail _ hx) o ho s
      rw [(k x hx).1 o r1, r2]
    · rw [u3.2.2 b o fun r => q r.2, w o ho]

theorem ptr_eq {v : Array Val} {x : ℕ} {p q} (h : v[x]? = some (Val.ptr p)) (k : v[x]? = some (Val.ptr q)) : q = p := by cases h.symm.trans k; rfl

theorem gives_move' {x i y j k p q} (hx : v[x]? = some (.ptr p)) (hy : k ≠ 0 → v[y]? = some (.ptr q)) : Gives (eval c n (move x i y j k)) v m fun _ v' m' => v' = v ∧
    Upd m m' (fun b o => b = p.blk ∧ p.off + i ≤ o ∧ o < p.off + i + k) ∧ (∀ t < k, m'.cell p.blk (p.off + i + t) = m.cell q.blk (q.off + j + t)) ∧
    (k ≠ 0 → m.room (shift p i) k 1 = true ∧ m.ok (shift q j) k 1 = true) :=
  (gives_move x i y j k).mono fun _ _ m' ⟨e, h⟩ => by
    refine ⟨e, ?_⟩
    by_cases z : k = 0
    · rcases h with ⟨-, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩
      · exact ⟨.refl, fun _ ht => by omega, fun a => absurd z a⟩
      · subst z; simpa [Mem.read] using Upd.refl
    rcases h with ⟨a, -⟩ | ⟨p', q', a, b, r, o, rfl⟩
    · exact absurd a z
    cases ptr_eq hx a; cases ptr_eq (hy z) b
    have l : (m.read (shift q j) k).length = k := by simp [Mem.read]
    obtain ⟨u, w⟩ := wrote (l.symm ▸ r)
    rw [l] at u w
    exact ⟨u, fun t ht => (w t ht).trans (Sym.getD_read ht), fun _ => ⟨r, o⟩⟩

/-- For each e, k e words from word s e of y to word d e of x. -/
theorem gives_moves {α} {x y p q} {d s k : α → ℕ} (l : List α) (hx : v[x]? = some (.ptr p)) (hy : v[y]? = some (.ptr q)) (ne : q.blk ≠ p.blk)
    (fn : ∀ e ∈ l, ∀ e' ∈ l, ∀ t < k e, ∀ t' < k e', d e + t = d e' + t' → s e + t = s e' + t') :
    Gives (eval c n (seqs (l.map fun e => move x (8 * d e) y (8 * s e) (8 * k e)))) v m fun _ v' m' => v' = v ∧
      Upd m m' (fun b o => b = p.blk ∧ ∃ e ∈ l, ∃ t < k e, ∃ j < 8, o = p.off + 8 * (d e + t) + j) ∧
      ∀ e ∈ l, ∀ t < k e, ∀ j < 8, m'.cell p.blk (p.off + 8 * (d e + t) + j) = m.cell q.blk (q.off + 8 * (s e + t) + j) := by
  refine (gives_each (b := p.blk) (A := fun e o => p.off + 8 * d e ≤ o ∧ o < p.off + 8 * d e + 8 * k e) (B := fun e o => p.off + 8 * d e ≤ o ∧ o < p.off + 8 * d e + 8 * k e)
    (val := fun e o => m.cell q.blk (q.off + 8 * s e + (o - (p.off + 8 * d e)))) (F := fun _ => True) l (fun e _ m1 u => (gives_move' hx fun _ => hy).mono fun _ _ m' ⟨a, b, w, _⟩ =>
      ⟨a, b, fun o ho => ?x, trivial⟩) fun e he e' he' o a b => ⟨b, ?y⟩).mono fun _ _ m' ⟨a, u, w⟩ => ⟨a, u.mono fun _ o ⟨r, e, he, z⟩ => ⟨r, e, he, (o - p.off) / 8 - d e, by omega, (o - p.off) % 8, by omega, by omega⟩,
        fun e he t ht j hj => ((w e he).1 _ (by omega)).trans (by congr 1; omega)⟩
  case x => rw [← u.2.2 q.blk _ ne, ← w _ (show o - (p.off + 8 * d e) < _ by omega)]; congr 1; omega
  case y =>
    have := fn e he e' he' ((o - p.off) / 8 - d e) (by omega) ((o - p.off) / 8 - d e') (by omega) (by omega)
    congr 1; omega

theorem decode_one {x : Cell} {a} (h : Edge.decode [x] = some a) : ∃ b, x = .byte b ∧ a = .int b.toNat := by
  cases x with
  | byte b => exact ⟨b, rfl, by simpa [Edge.decode, Edge.number] using h.symm⟩
  | part w i => simp [Edge.decode, List.range_succ] at h
  | unset => simp [Edge.decode, Edge.number] at h

theorem reads_packed {y j q} (hy : v[y]? = some (.ptr q)) : ∀ k ≤ 8, Reads (eval c n (packed y j k)) v m fun a => ∃ z, (z < 2 ^ (8 * k) ∧
    ∀ t < k, m.ok (shift q (j + t)) 1 1 = true ∧ m.cell q.blk (q.off + (j + t)) = .byte (UInt8.ofNat (z >>> (8 * t)))) ∧ a = .int z
  | 0, _ => (reads_num 0).mono fun _ e => ⟨0, ⟨by simp, nofun⟩, e⟩
  | k + 1, hk => (reads_bin (reads_packed hy k (by omega)) (reads_bin (reads_cast (reads_load 1 y (j + k))) (reads_num (8 * k)))).mono fun _ ⟨z, w, r, ⟨_, ⟨lt, h⟩, e⟩, ⟨x, _, _, ⟨b, ⟨q', a1, a2, a3⟩, e1⟩, e2, e3, e4⟩, e5, e6⟩ => by
    cases e; cases e1; cases e2; cases e4; cases e5; cases ptr_eq hy a1
    obtain ⟨u, a4, a5⟩ := decode_one (x := m.cell q.blk (q.off + (j + k))) a3
    cases a5
    have ul := u.toNat_lt
    have hw : w = 2 ^ (8 * k) * u.toNat := by
      have k7 : k < 8 := by omega
      simp only [Op.eval, u64, u8, Ty.fit, Ty.val, Ty.pat, show 8 * k < 64 by omega, Bool.false_eq_true, false_and, if_false, true_or, and_self, if_true, Option.some.injEq] at e3
      subst e3; interval_cases k <;> omega
    have sum : z ||| w = 2 ^ (8 * k) * u.toNat + z := by rw [hw, Nat.two_pow_add_eq_or_of_lt lt, Nat.or_comm]
    refine ⟨_, ⟨?_, fun t ht => ?_⟩, e6⟩
    · rw [sum]
      have k7 : k < 8 := by omega
      have : u.toNat < 256 := ul
      clear e3 h a2 a3 a4 sum hw
      interval_cases k <;> omega
    · rw [sum]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · refine ⟨(h t ht).1, (h t ht).2.trans (congrArg _ (UInt8.toNat_inj.1 ?_))⟩
        have k7 : k < 8 := by omega
        simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
        interval_cases k <;> interval_cases t <;> omega
      · refine ⟨a2, a4.trans (congrArg _ (UInt8.toNat_inj.1 ?_))⟩
        simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt]; omega

theorem ok_bytes {q : Ptr} {k} (z : k ≠ 0) (h : ∀ o < k, m.ok (shift q o) 1 1 = true) : m.ok q k 1 = true := by
  have a := (Mem.ok_iff ..).1 (h 0 (by omega))
  have b := (Mem.ok_iff ..).1 (h (k - 1) (by omega))
  simp only [shift] at a b
  exact (Mem.ok_iff ..).2 ⟨a.1, by omega, by omega, a.2.2.2.1, Mem.aligned_one _ _ _ a.1⟩

theorem gives_pack {x i y k p q} (hx : v[x]? = some (.ptr p)) (hy : k ≠ 0 → v[y]? = some (.ptr q) ∧ q.blk ≠ p.blk) : Gives (eval c n (pack x i y k)) v m fun _ v' m' => v' = v ∧
    Upd m m' (fun b o => b = p.blk ∧ p.off + 8 * i ≤ o ∧ o < p.off + 8 * (i + cellsOf k)) ∧ (∀ o < k, m'.cell p.blk (p.off + 8 * i + o) = m.cell q.blk (q.off + o)) ∧ (k ≠ 0 → m.ok q k 1 = true) := by
  refine (gives_each (b := p.blk) (A := fun e o => p.off + 8 * (i + e) ≤ o ∧ o < p.off + 8 * (i + e) + 8) (B := fun e o => p.off + 8 * (i + e) ≤ o ∧ o < p.off + 8 * (i + e) + 8 ∧ o < p.off + 8 * i + k)
    (val := fun _ o => m.cell q.blk (q.off + (o - (p.off + 8 * i)))) (F := fun e => ∀ t < min 8 (k - 8 * e), m.ok (shift q (8 * e + t)) 1 1 = true) (List.range (cellsOf k)) (fun e he m1 u => ?x)
      fun e _ e' _ o a b => ⟨by omega, rfl⟩).mono fun _ _ m' ⟨a, u, w⟩ => ⟨a, u.mono fun _ o ⟨r, e, he, z⟩ => ⟨r, by have := List.mem_range.1 he; omega⟩, fun o ho => ?y, fun z => ok_bytes z fun o ho => ?z⟩
  case x =>
    have lt := List.mem_range.1 he
    unfold cellsOf at lt
    obtain ⟨hy, ne⟩ := hy (by omega)
    refine (gives_store (reads_packed hy _ (Nat.min_le_left ..))).mono fun _ _ m' ⟨a, p', z, b, ⟨_, h⟩, r, e'⟩ => ?_
    cases ptr_eq hx b; subst e'
    have l : (bytes (le 8 z)).length = 8 := by simp [bytes, le]
    obtain ⟨u2, w⟩ := wrote (l.symm ▸ r)
    rw [l] at u2 w
    refine ⟨a, u2, fun o ho => ?_, fun t ht => (shape_ok (p := shift q _) (u.2.1 _) 1 1).1 ▸ (h t ht).1⟩
    have := w (o - (p.off + 8 * (i + e))) (by omega)
    rw [Sym.getD_le (by omega), ← (h _ (by omega)).2, u.2.2 _ _ ne] at this
    simp only [shift] at this
    rw [show o = p.off + 8 * (i + e) + (o - (p.off + 8 * (i + e))) by omega]
    exact this.trans (by congr 1; omega)
  case y => exact ((w (o / 8) (List.mem_range.2 (by unfold cellsOf; omega))).1 _ (by omega)).trans (by congr 1; omega)
  case z =>
    have := (w (o / 8) (List.mem_range.2 (by unfold cellsOf; omega))).2 (o % 8) (by omega)
    rwa [Nat.div_add_mod] at this

/-- The words l lie from byte o of object b on. -/
def Lie (m : Mem) (b o : ℕ) (k : ℕ) (l : List W) : Prop := ∀ t < k, m.cell b (o + t) = .byte ⟨byteOf l t⟩

theorem gives_unpack {x y k p q l} (hx : k ≠ 0 → v[x]? = some (.ptr p) ∧ q.blk ≠ p.blk) (hy : v[y]? = some (.ptr q)) (w : Lie m q.blk q.off (8 * cellsOf k) l) : Gives (eval c n (unpack x y k)) v m fun _ v' m' => v' = v ∧
    Upd m m' (fun b o => b = p.blk ∧ p.off ≤ o ∧ o < p.off + k) ∧ Lie m' p.blk p.off k l ∧ (k ≠ 0 → m.room p k 1 = true) := by
  refine (gives_each (b := p.blk) (A := fun e o => o = p.off + e) (B := fun e o => o = p.off + e) (val := fun e _ => .byte ⟨byteOf l e⟩) (F := fun e => m.room (shift p e) 1 1 = true) (List.range k) (fun e he m1 u => ?_)
      fun e _ e' _ o a b => ⟨b, by rw [show e' = e by omega]⟩).mono fun _ _ m' ⟨a, u, w⟩ => ⟨a, u.mono fun _ o ⟨r, e, he, z⟩ => ⟨r, by have := List.mem_range.1 he; omega⟩,
        fun t ht => (w t (List.mem_range.2 ht)).1 _ rfl, fun z => (Mem.room_iff ..).2 ⟨ok_bytes z fun o ho => ((Mem.room_iff ..).1 (w o (List.mem_range.2 ho)).2).1,
          ((Mem.room_iff ..).1 (w 0 (List.mem_range.2 (by omega))).2).2⟩⟩
  have lt := List.mem_range.1 he
  obtain ⟨hx, ne⟩ := hx (by omega)
  refine (gives_store (A := fun z => UInt8.ofNat z = ⟨byteOf l e⟩) ((reads_cast (reads_bin (reads_load 8 y (8 * (e / 8))) (reads_num (8 * (e % 8))))).mono
    fun _ ⟨_, ⟨z, _, _, ⟨q', a1, _, a3⟩, e1, e2, e3⟩, e4⟩ => ⟨_, ?x, e4⟩)).mono fun _ _ m' ⟨a, p', z, b, h, r, e'⟩ => ?y
  case x =>
    cases e1; cases e3; cases ptr_eq hy a1
    have : Sym.Has m1 (shift q (8 * (e / 8))).blk (shift q (8 * (e / 8))).off 8 (l.getD (e / 8) 0).toNat := ⟨(l.getD (e / 8) 0).isLt, fun t ht => by
      simp only [shift]
      rw [u.2.2 _ _ ne, Nat.add_assoc, w _ (by unfold cellsOf; omega), byteOf, show (8 * (e / 8) + t) / 8 = e / 8 by omega, show (8 * (e / 8) + t) % 8 = t by omega]; rfl⟩
    rw [this.decode] at a3; cases a3
    have := (l.getD (e / 8) 0).isLt
    have e8 : e % 8 < 8 := by omega
    simp only [Op.eval, u64, Ty.val, Ty.pat, show 8 * (e % 8) < 64 by omega, Bool.false_eq_true, false_and, if_false, if_true, Option.some.injEq] at e2
    subst e2
    refine UInt8.toNat_inj.1 ?_
    simp only [u8, u64, Ty.val, Ty.pat, Bool.false_eq_true, false_and, if_false, UInt8.toNat_ofNat', byteOf, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
    generalize e % 8 = j at *
    interval_cases j <;> omega
  case y =>
    cases ptr_eq hx b; subst e'
    have l1 : (bytes (le 1 z)).length = 1 := by simp [bytes, le]
    obtain ⟨u2, w⟩ := wrote (l1.symm ▸ r)
    rw [l1] at u2 w
    refine ⟨a, u2.mono fun _ _ k => ⟨k.1, by simp only [shift] at k; omega⟩, fun o ho => ?_, (shape_ok (p := shift p _) (u.2.1 _) 1 1).2 ▸ r⟩
    have := w 0 (by omega)
    rw [Sym.getD_le (by omega)] at this
    exact ho ▸ this.trans (congrArg _ h)

def expand (s : List (ℕ × ℕ)) : List ℕ := s.flatMap fun e => List.range' e.1 e.2
theorem expand_spans : ∀ l, expand (Text.spans l) = l
  | [] => rfl
  | a :: r => by
    have := expand_spans r
    unfold Text.spans
    split <;> rename_i e <;> rw [e] at this
    · split
      · subst ‹_ = _›; rw [← this]; simp [expand, List.range'_succ]
      · rw [← this]; simp [expand]
    · rw [← this]; rfl
theorem mem_spans {l k} : (∃ e ∈ Text.spans l, ∃ t < e.2, k = e.1 + t) ↔ k ∈ l := by
  conv_rhs => rw [← expand_spans l]
  simp only [expand, List.mem_flatMap, List.mem_range'_1]
  exact exists_congr fun e => and_congr_right fun _ => ⟨fun ⟨t, a, b⟩ => by omega, fun h => ⟨k - e.1, by omega, by omega⟩⟩
theorem mem_placed {x i} : ∀ {s k}, (∃ e ∈ placed s k, ∃ t < e.2.2, x = e.1 + t ∧ i = e.2.1 + t) ↔ k ≤ i ∧ (expand s)[i - k]? = some x
  | [], k => by simp [placed, expand]
  | (a, n) :: s, k => by
    have ih := mem_placed (x := x) (i := i) (s := s) (k := k + n)
    simp only [placed, List.mem_cons, exists_eq_or_imp, ih, expand, List.flatMap_cons] at ih ⊢
    by_cases h : i - k < n
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_range' h]
      exact ⟨fun q => q.elim (fun ⟨t, a, b, d⟩ => ⟨by omega, by congr 1; omega⟩) fun q => by omega, fun ⟨a, b⟩ => .inl ⟨i - k, h, by simpa using b.symm, by omega⟩⟩
    · rw [List.getElem?_append_right (by simpa using h), List.length_range', Nat.sub_sub]
      exact ⟨fun q => q.elim (fun ⟨t, a, b, d⟩ => by omega) fun q => ⟨by omega, q.2⟩, fun ⟨a, b⟩ => .inr ⟨by omega, b⟩⟩

end NistP.Small.Across
