import NistP.Small.Extra.Turn
/-! # fastp_decompress for every count -/
namespace NistP.Small.Extra
open Isa (W)
open NistP.Edge NistP.Edge.Sym Across

/-- The text of fastp_decompress as it is read -/
def outer : Func :=
  let op (o : Edge.Op) := Code.bin o u64
  let left := op .sub (.get 5) (.get 7)
  let twice := op .mul (.num 2) (.get 6)
  ⟨6, 8, .seq (.set 6 (calls "curve.c:size_of" [.get 0, .get 1])) <| .seq (.ite (op .eq (.get 6) (.num 0)) (.ret (.num 1)) .unset) <| .seq (.seq (.set 7 (.num 0)) (.loop
    (.seq (.ite (op .lt (.get 7) (.get 5)) .unset .brk) (.ite
      (calls "curve.c:sixteen" [.get 0, .get 1, .get 2, .step 1 u64 (.get 3) (op .mul twice (.get 7)), .step 1 u64 (.get 4) (op .mul (op .add (.get 6) (.num 1)) (.get 7)), .ite (op .lt left (.num 16)) left (.num 16)])
      (.seq (.fill (.get 3) (.num 0) (op .mul twice (.get 5))) (.ret (.num 1))) .unset))
    (.set 7 (op .add (.get 7) (.num 16))))) (.ret (.num 0))⟩

variable {C : Curve} {P : Program} {Y : Outside} {more : ℕ} {lays : List Lay} {m m' : Mem} {c e w o i : Ptr} {xc xe : List W}

/-- Only output and work area have changed, and status and output are those of the points. -/
def Whole (C : Curve) (m : Mem) (w o : Ptr) (cs : List Bytes) (v : Val) (m' : Mem) : Prop :=
  m'.size = m.size ∧ Frame m m' (fun b k => Within o (2 * C.bytes * cs.length) b k ∨ Within w (8 * workWords) b k) ∧ (∃ xw, Stored m' w workWords xw) ∧
    ∃ (status : ℕ) (out : Bytes), v = .int status ∧ Lies m' o out ∧ Decompressed C cs ([status] :: shown out)

/-- From any objects that hold the words of lays, fastp_decompress completes any number of points below 2^56, or leaves zeros and returns 1. -/
def DecompressesAll (C : Curve) (P : Program) (Y : Outside) (more : ℕ) (lays : List Lay) : Prop :=
  ∀ m c e w o i xc xe (cs : List Bytes), cs.length < 2 ^ 56 → (∀ x ∈ cs, x.length = C.bytes + 1) → xe.length = more → Laid lays xc xe → Scene P m c e w o i xc xe (2 * C.bytes * cs.length) cs.flatten →
    Edge.Call P Y "fastp_decompress" [.ptr c, .ptr e, .ptr w, .ptr o, .ptr i, .int cs.length] m (Whole C m w o cs)

/-- What the loop asks of the two functions that it calls -/
structure Turns (C : Curve) (P : Program) (Y : Outside) (more : ℕ) (lays : List Lay) : Prop where
  size : ∀ m c e w o i xc xe, xe.length = more → Laid lays xc xe → Scene P m c e w o i xc xe 0 [] → Edge.Call P Y "curve.c:size_of" [.ptr c, .ptr e] m (After m w o 0 (· = [[C.bytes]]))
  some : ∀ m c e w o i xc xe (cs : List Bytes), 0 < cs.length → cs.length ≤ 16 → (∀ x ∈ cs, x.length = C.bytes + 1) → xe.length = more → Laid lays xc xe → Scene P m c e w o i xc xe (2 * C.bytes * cs.length) cs.flatten →
    Edge.Call P Y "curve.c:sixteen" [.ptr c, .ptr e, .ptr w, .ptr o, .ptr i, .int cs.length] m (After m w o (2 * C.bytes * cs.length) (Expanded C cs []))

theorem ok_of {out p n al} (f : Frame m m' out) (h : m.ok p n al = true) : m'.ok p n al = true ∧ m'.opened p.blk = m.opened p.blk := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := (Mem.ok_iff ..).1 h
  obtain ⟨s1, s2, s3⟩ := shape_facts (f _ a1).1
  exact ⟨(Mem.ok_iff ..).2 ⟨lt_of_shape (f _ a1).1 a1, a2, a3, s1 ▸ a4, s3 .. ▸ a5⟩, s2⟩
theorem room_of {out p n al} (f : Frame m m' out) (h : m.room p n al = true) : m'.room p n al = true :=
  let ⟨a, b⟩ := (Mem.room_iff ..).1 h; (Mem.room_iff ..).2 ⟨(ok_of f a).1, (ok_of f a).2 ▸ b⟩
theorem inside {p n al} (h : m.ok p n al = true) : p.blk < m.size := ((Mem.ok_iff ..).1 h).1
theorem away {p q : Ptr} {n k b j} (h : p.apart n q k = true) (a : Within p n b j) (z : Within q k b j) : False := by
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h; unfold Within at a z; omega

theorem less {p q : Ptr} {n k a n' b k'} (h : p.apart n q k = true) (x : a + n' ≤ n) (y : b + k' ≤ k) : Ptr.apart { p with off := p.off + a } n' { q with off := q.off + b } k' = true := by
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h ⊢; omega

/-- A part of output and input -/
theorem Scene.part {n input} (S : Scene P m c e w o i xc xe n input) {a k b l} (h1 : a + k ≤ n) (h2 : b + l ≤ input.length) :
    Scene P m c e w { o with off := o.off + a } { i with off := i.off + b } xc xe k ((input.drop b).take l) := by
  obtain ⟨ro, old, lo, so⟩ := S.out
  obtain ⟨⟨a1, a2, a3, a4, -⟩, a6⟩ := ((Mem.room_iff ..).1 ro).imp_left (Mem.ok_iff ..).1
  obtain ⟨b1, b2, b3, b4, -⟩ := (Mem.ok_iff ..).1 S.inp.1
  have n' : ((input.drop b).take l).length = l := by simp; omega
  refine ⟨S.loaded, S.curve, S.extra, S.work, ⟨(Mem.room_iff ..).2 ⟨(Mem.ok_iff ..).2 ⟨a1, by dsimp only; omega, by dsimp only; omega, a4, aligned_one a1⟩, a6⟩, (old.drop a).take k, by simp; omega, fun j hj => ?_⟩,
    ⟨(Mem.ok_iff ..).2 ⟨b1, by dsimp only; omega, by dsimp only; omega, b4, aligned_one b1⟩, fun j hj => ?_⟩, ?_⟩
  · simpa [Nat.add_assoc] using so (a + j) (by simp at hj; omega)
  · simpa [Nat.add_assoc] using S.inp.2 (b + j) (by omega)
  · have ap := S.apart
    simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil, n'] at ap ⊢
    obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6, p7⟩, ⟨p8, p9⟩, p10⟩ := ap
    exact ⟨⟨less p1 h1 (b := 0) (by omega), less p2 h1 (b := 0) (by omega), less p3 h1 (b := 0) (by omega), less p4 h1 h2⟩, ⟨p5, p6, less p7 (a := 0) (by omega) h2⟩, ⟨p8, less p9 (a := 0) (by omega) h2⟩, less p10 (a := 0) (by omega) h2⟩

/-- After writes to output and work area that leave bytes and words there, the objects are as before. -/
theorem Scene.after {n input} (S : Scene P m c e w o i xc xe n input) (f : Frame m m' fun b k => Within o n b k ∨ Within w (8 * workWords) b k) (hw : ∃ xw, Stored m' w workWords xw)
    (ho : ∀ j < n, ∃ x, m'.cell o.blk (o.off + j) = .byte x) : Scene P m' c e w o i xc xe n input := by
  have ap := S.apart
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil] at ap
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6, p7⟩, ⟨p8, p9⟩, p10⟩ := ap
  have st {p k x} (s : Stored m p k x) (a : o.apart n p (8 * k) = true) (b : p.apart (8 * k) w (8 * workWords) = true) : Stored m' p k x :=
    ⟨room_of f s.1, s.2.1, fun j v hj => (s.2.2 j v hj).congr fun t ht => by
      have z : Within p (8 * k) p.blk (p.off + 8 * j + t) := ⟨rfl, by omega, by have := (List.getElem?_eq_some_iff.1 hj).1; have := s.2.1; omega⟩
      exact (f _ (inside ((Mem.room_iff ..).1 s.1).1)).2 _ fun q => q.elim (away a · z) (away b z)⟩
  choose! g hg using ho
  refine ⟨fun b d hd => ?_, st S.curve p1 p6, st S.extra p2 p8, ⟨S.work.1, S.work.2.1, hw⟩, ⟨room_of f S.out.1, (List.range n).map g, by simp, fun j hj => by simpa using hg j (by simpa using hj)⟩,
    ⟨(ok_of f S.inp.1).1, fun j hj => ?_⟩, S.apart⟩
  · have l := S.loaded b d hd
    have lt := (Array.getElem?_eq_some_iff.1 l).1
    have shut (p : Ptr) (k al) (r : m.room p k al = true) : b ≠ p.blk := by
      rintro rfl; have := ((Mem.room_iff ..).1 r).2; simp [Mem.opened, l] at this
    obtain ⟨_, r, -⟩ := S.work.2.2
    rw [block_eq (f b lt).1 fun k => (f b lt).2 k fun q => q.elim (shut _ _ _ S.out.1 ·.1) (shut _ _ _ r ·.1), l]
  · have z : Within i input.length i.blk (i.off + j) := ⟨rfl, by omega, by omega⟩
    rw [(f _ (inside S.inp.1)).2 _ fun q => q.elim (away p4 · z) (away p10 · z)]; exact S.inp.2 j hj

theorem frame_trans {m1 m2 m3 : Mem} {a b} (s : m2.size = m1.size) (f : Frame m1 m2 a) (g : Frame m2 m3 b) (h : ∀ x y, b x y → a x y) : Frame m1 m3 a := fun x hx =>
  ⟨(g x (s ▸ hx)).1.trans (f x hx).1, fun k nk => ((g x (s ▸ hx)).2 k fun q => nk (h _ _ q)).trans ((f x hx).2 k nk)⟩

theorem flatten_part {s} : ∀ (cs : List Bytes), (∀ x ∈ cs, x.length = s) → ∀ k, cs.flatten.length = s * cs.length ∧ cs.flatten.drop (s * k) = (cs.drop k).flatten ∧ cs.flatten.take (s * k) = (cs.take k).flatten
  | [], _, _ => by simp
  | x :: r, h, k => by
    have l := h x (.head _)
    have ih := flatten_part r fun y hy => h y (.tail _ hy)
    refine ⟨by simp only [List.flatten_cons, List.length_append, l, (ih 0).1, List.length_cons]; ring, ?_⟩
    cases k with
    | zero => simp
    | succ k => simp only [List.flatten_cons, List.drop_succ_cons, List.take_succ_cons, ← (ih k).2.1, ← (ih k).2.2, Nat.mul_succ, Nat.add_comm _ s]; subst l; exact ⟨List.drop_length_add_append _, List.take_length_add_append _⟩

theorem expanded_length : ∀ (cs : List Bytes), (∀ x ∈ cs, (C.decodeC x).isSome) → (expanded C cs).length = 2 * C.bytes * cs.length
  | [], _ => rfl
  | x :: r, h => by
    rw [expanded, List.flatMap_cons, List.length_append, (below_of (h x (.head _))).2, ← expanded, expanded_length r fun y hy => h y (.tail _ hy), List.length_cons]; ring

theorem shown_inj {a b : Bytes} (h : shown a = shown b) : a = b := List.map_injective_iff.2 (fun _ _ e => UInt8.toNat_inj.1 (List.cons.inj e).1) h

/-- Code that gives a value and changes nothing -/
def Is (v : Array Val) (c : Code) (x : Val) : Prop := ∀ P Y m Q J, Q x v m → Wp P Y c v m Q J
namespace Is
variable {v : Array Val} {a b : Code} {x y : ℕ}
theorem get (k) {z} (h : v[k]? = some z := by rfl) (n : z ≠ .unset := by nofun) : Is v (.get k) z := fun _ _ _ _ _ q => Wp.get (by simpa [h, Option.filter, n] using q)
theorem num : Is v (.num x) (.int x) := fun _ _ _ _ _ => Wp.num
theorem bin {o r} (h : Is v a (.int x)) (k : Is v b (.int y)) (e : o.eval u64 x y = some r) : Is v (.bin o u64 a b) (.int r) := fun _ _ _ _ _ q => Wp.bin (h _ _ _ _ _ (k _ _ _ _ _ (by rw [Nat'_int, e]; exact q)))
theorem mul (h : Is v a (.int x)) (k : Is v b (.int y)) (l : x * y < 2 ^ 64) : Is v (.bin .mul u64 a b) (.int (x * y)) := h.bin k (Op.mul_lt rfl l)
theorem add (h : Is v a (.int x)) (k : Is v b (.int y)) (l : x + y < 2 ^ 64) : Is v (.bin .add u64 a b) (.int (x + y)) := h.bin k (Op.add_lt rfl l)
theorem sub (h : Is v a (.int x)) (k : Is v b (.int y)) (l : y ≤ x) (n : x < 2 ^ 64) : Is v (.bin .sub u64 a b) (.int (x - y)) := h.bin k (Op.sub_le rfl l n)
theorem lt (h : Is v a (.int x)) (k : Is v b (.int y)) : Is v (.bin .lt u64 a b) (.int (decide (x < y)).toNat) := h.bin k (by simp [Op.eval, Ty.val, u64])
theorem step {p} (h : Is v a (.ptr p)) (k : Is v b (.int y)) (l : p.lo ≤ p.off ∧ p.off + y ≤ p.hi) : Is v (.step 1 u64 a b) (.ptr { p with off := p.off + y }) := fun _ _ _ _ _ q =>
  Wp.step (h _ _ _ _ _ (k _ _ _ _ _ (by
    simp only [Nat'_int, Ty.val, u64, Bool.false_eq_true, false_and, if_false, Int.one_mul]
    exact ⟨by omega, by omega, by rwa [show ((p.off : ℤ) + y).toNat = p.off + y by omega]⟩)))
theorem ite {c z} {t : Prop} [Decidable t] (h : Is v c (.int (decide t).toNat)) (y : t → Is v a z) (n : ¬t → Is v b z) : Is v (.ite c a b) z := fun _ _ _ _ _ q =>
  Wp.ite (h _ _ _ _ _ (by by_cases e : t <;> simp [e, Val.truth]; exacts [y e _ _ _ _ _ q, n e _ _ _ _ _ q]))
theorem args {P Y m J} {Q : List Val → Array Val → Mem → Prop} : ∀ {l xs}, List.Forall₂ (fun c x => Is v c x ∧ x ≠ .unset) l xs → Q xs v m → Wps P Y (l.foldr .arg .nil) v m Q J
  | _, _, .nil, q => Wp.nil q
  | _, _, .cons h r, q => Wp.arg (h.1 _ _ _ _ _ ⟨h.2, args r q⟩)
end Is

/-- STATUS: if the text of the loop is outer, and the functions that it calls do their part, the call holds for every count. -/
theorem every (text : P.funcs.lookup "fastp_decompress" = some outer) (small : 0 < C.bytes ∧ C.bytes < 100) (T : Turns C P Y more lays) : DecompressesAll C P Y more lays := by
  intro m c e w o i xc xe cs few len me L S
  obtain ⟨fl, -⟩ := flatten_part cs len 0
  have b1 : 2 * C.bytes * cs.length < 2 ^ 64 := by nlinarith
  have b2 : (C.bytes + 1) * cs.length < 2 ^ 64 := by nlinarith
  obtain ⟨⟨-, o1, o2, o3, -⟩, -⟩ := ((Mem.room_iff ..).1 S.out.1).imp_left (Mem.ok_iff ..).1
  obtain ⟨-, i1, i2, -⟩ := (Mem.ok_iff ..).1 S.inp.1
  have bytes {m : Mem} {n input} (S : Scene P m c e w o i xc xe n input) (j) (hj : j < n) : ∃ x, m.cell o.blk (o.off + j) = .byte x := let ⟨_, l, h⟩ := S.out.2; ⟨_, h j (l ▸ hj)⟩
  let vars' (s k : Val) : Array Val := #[.ptr c, .ptr e, .ptr w, .ptr o, .ptr i, .int cs.length, s, k]
  let vars := vars' (.int C.bytes)
  have g0 {s k} : Is (vars' s k) (.get 0) (.ptr c) := .get 0
  have g1' {s k} : Is (vars' s k) (.get 1) (.ptr e) := .get 1
  have g2 {s k} : Is (vars' s k) (.get 2) (.ptr w) := .get 2
  have g3 {s k} : Is (vars' s k) (.get 3) (.ptr o) := .get 3
  have g4 {s k} : Is (vars' s k) (.get 4) (.ptr i) := .get 4
  have g5 {s k} : Is (vars' s k) (.get 5) (.int cs.length) := .get 5
  have g6 {k} : Is (vars k) (.get 6) (.int C.bytes) := .get 6
  have g7 {k} : Is (vars (.int k)) (.get 7) (.int k) := .get 7
  refine Call.enter text rfl (by decide) (Wp.seq (Wp.set (Wp.call (Wp.fn (Is.args (v := vars' .unset .unset) (.cons ⟨g0, nofun⟩ (.cons ⟨g1', nofun⟩ .nil)) ?_)))))
  refine (T.size m c e w _ _ xc xe me L (by simpa using S.part (a := 0) (k := 0) (b := 0) (l := 0) (by omega) (by omega))).mono ?_
  rintro _ m1 ⟨s1, f1, w1, _, k, out, rfl, lo, -, q⟩
  obtain ⟨⟨⟩, -⟩ := List.cons.inj q
  have g1 (j) (hj : j < 2 * C.bytes * cs.length) : m1.cell o.blk (o.off + j) = m.cell o.blk (o.off + j) :=
    (f1 _ (inside ((Mem.room_iff ..).1 S.out.1).1)).2 _ fun z => z.elim (fun z => by unfold Within at z; omega) (away (List.rel_of_pairwise_cons S.apart (a' := (w, _)) (by simp)) ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left hj _⟩)
  replace f1 : Frame m m1 fun b k => Within o (2 * C.bytes * cs.length) b k ∨ Within w (8 * workWords) b k := frame_trans rfl (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) f1 fun _ _ h => h.imp_left fun z => by unfold Within at z; omega
  have S1 := S.after f1 w1 fun j hj => g1 j hj ▸ bytes S j hj
  refine ⟨show 6 < 8 by decide, Wp.seq (Wp.ite ((g6 (k := .unset)).bin (r := 0) .num (by simp [Edge.Op.eval, small.1.ne']) _ _ _ _ _ ?_))⟩
  simp only [Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
  refine Wp.unset (Wp.seq (Wp.seq (Wp.set (Wp.num ⟨by simp [vars, vars'], ?_⟩))))
  refine Wp.loop (fun (k : ℕ) v m' => v = vars (.int k) ∧ k < cs.length + 16 ∧ m'.size = m.size ∧ Frame m m' (fun b k => Within o (2 * C.bytes * cs.length) b k ∨ Within w (8 * workWords) b k) ∧
    Scene P m' c e w o i xc xe (2 * C.bytes * cs.length) cs.flatten ∧ (∀ x ∈ cs.take k, (C.decodeC x).isSome) ∧ Lies m' o (expanded C (cs.take k))) (cs.length + 16 - ·) (a := 0)
    ⟨rfl, by omega, s1, f1, S1, by simp, nofun⟩ ?_
  rintro k _ m2 ⟨rfl, kb, s2, f2, S2, ok, done⟩
  have shrink {m' : Mem} (h : m'.size = m.size) : m'.shrink m.size = m' := by simp [Array.shrink_eq_take, ← h]
  refine Wp.seq (Wp.ite (g7.lt g5 _ _ _ _ _ ?_))
  by_cases kl : k < cs.length; swap
  · simp only [kl, decide_false, Bool.toNat_false, Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    rw [List.take_of_length_le (by omega)] at ok done
    refine Wp.brk (Wp.ret (Wp.num ?_))
    show _ ∧ _
    rw [shrink s2]
    exact ⟨s2, f2, S2.work.2.2, 0, _, rfl, done, (if_pos ok).symm⟩
  simp only [kl, decide_true, Bool.toNat_true, Val.truth, Opt_some, show (1 != 0) = true from rfl, if_true]
  let ds := (cs.drop k).take 16
  have dl : ds.length = min 16 (cs.length - k) := by simp [ds]
  have c1 : 2 * C.bytes * k + 2 * C.bytes * ds.length ≤ 2 * C.bytes * cs.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have c2 : (C.bytes + 1) * k + (C.bytes + 1) * ds.length ≤ (C.bytes + 1) * cs.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have left : Is (vars (.int k)) (.bin .sub u64 (.get 5) (.get 7)) (.int (cs.length - k)) := g5.sub g7 kl.le (by omega)
  have twice : Is (vars (.int k)) (.bin .mul u64 (.num 2) (.get 6)) (.int (2 * C.bytes)) := Is.num.mul g6 (by omega)
  refine Wp.unset (Wp.ite (Wp.call (Wp.fn (Is.args (xs := [_, _, _, _, _, .int ds.length]) (.cons ⟨g0, nofun⟩ (.cons ⟨g1', nofun⟩ (.cons ⟨g2, nofun⟩
    (.cons ⟨g3.step (twice.mul g7 (by omega)) ⟨o1, by omega⟩, nofun⟩ (.cons ⟨g4.step ((g6.add .num (by omega)).mul g7 (by omega)) ⟨i1, by omega⟩, nofun⟩
    (.cons ⟨(left.lt .num).ite (fun h => by rwa [dl, min_eq_right h.le]) fun h => by rw [dl, min_eq_left (by omega)]; exact .num, nofun⟩ .nil)))))) ?_))))
  have Sd := S2.part (l := (C.bytes + 1) * ds.length) c1 (fl ▸ c2)
  have ld (x) (hx : x ∈ cs.drop k) := len x (List.mem_of_mem_drop hx)
  rw [(flatten_part cs len k).2.1, (flatten_part _ ld _).2.2, show (cs.drop k).take ds.length = ds by rw [dl]; simp only [ds, ← List.length_drop]; exact List.take_eq_take_min.symm] at Sd
  refine (T.some _ _ _ _ _ _ _ _ ds (by omega) (by omega) (fun x hx => ld x (List.mem_of_mem_take hx)) me L Sd).mono ?_
  rintro _ m3 ⟨s3, f3, w3, st, j, out, rfl, lo, lies, q⟩
  have sub (b j) (h : Within { o with off := o.off + 2 * C.bytes * k } (2 * C.bytes * ds.length) b j) : Within o (2 * C.bytes * cs.length) b j := by unfold Within at h ⊢; dsimp only at h; omega
  have f3' := frame_trans rfl (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) f3 fun b j h => h.imp_left (sub b j)
  have old (j) (h1 : j < 2 * C.bytes * cs.length) (h2 : j < 2 * C.bytes * k ∨ 2 * C.bytes * k + 2 * C.bytes * ds.length ≤ j) : m3.cell o.blk (o.off + j) = m2.cell o.blk (o.off + j) :=
    (f3 _ (inside ((Mem.room_iff ..).1 S2.out.1).1)).2 _ fun z => z.elim (fun z => by unfold Within at z; dsimp only at z; omega)
      (away (List.rel_of_pairwise_cons S2.apart (a' := (w, _)) (by simp)) ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left h1 _⟩)
  have new (j) (h : j < out.length) : m3.cell o.blk (o.off + (2 * C.bytes * k + j)) = .byte out[j] := Nat.add_assoc .. ▸ lies j h
  have S3 := S2.after f3' w3 fun j hj => by
    by_cases z : j < 2 * C.bytes * k ∨ 2 * C.bytes * k + 2 * C.bytes * ds.length ≤ j
    · rw [old j hj z]; exact bytes S2 j hj
    · exact ⟨_, by rw [← new (j - 2 * C.bytes * k) (by omega)]; congr 2; omega⟩
  have f4 := frame_trans s2 f2 f3' fun _ _ => id
  by_cases all : ∀ x ∈ ds, (C.decodeC x).isSome
  · rw [Expanded, if_pos all] at q
    obtain ⟨⟨⟩, q'⟩ := List.cons.inj q
    have el := expanded_length ds all
    obtain rfl : out = expanded C ds := by
      have := shown_inj q'
      rwa [List.take_of_length_le (by have := congrArg List.length this; simp at this; omega)] at this
    simp only [Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    refine Wp.unset (Wp.set ((g7.add .num (by omega)) _ _ _ _ _ ⟨by simp [vars, vars'], k + 16, by omega, rfl, by omega, s3.trans s2, f4, S3, ?_, fun j hj => ?_⟩))
    · rw [List.take_add, List.forall_mem_append]; exact ⟨ok, all⟩
    · have pl := expanded_length _ ok
      rw [List.length_take, min_eq_left kl.le] at pl
      have cat : expanded C (cs.take (k + 16)) = expanded C (cs.take k) ++ expanded C ds := by rw [List.take_add]; exact List.flatMap_append
      revert j; rw [cat]; intro j hj
      rw [List.length_append] at hj
      by_cases z : j < 2 * C.bytes * k
      · rw [old j (by omega) (.inl z), List.getElem_append_left (pl ▸ z)]; exact done j _
      · rw [List.getElem_append_right (by omega), ← new _ (by omega)]; congr 2; omega
  · rw [Expanded, if_neg all] at q
    obtain ⟨⟨⟩, -⟩ := List.cons.inj q
    simp only [Val.truth, Opt_some, show (1 != 0) = true from rfl, if_true]
    refine Wp.seq (Wp.fill (g3 _ _ _ _ _ (Wp.num (twice.mul g5 b1 _ _ _ _ _ ⟨S3.out.1, Wp.ret (Wp.num ?_)⟩))))
    show _ ∧ _
    rw [shrink (by simp [s3, s2])]
    have f5 : Frame m3 (m3.write o (.replicate (2 * C.bytes * cs.length) (.byte (UInt8.ofNat 0)))) fun b k => Within o (2 * C.bytes * cs.length) b k := frame_write (Nat.le_refl _) (by simp)
    obtain ⟨xw, sw⟩ := w3
    refine ⟨by simp [s3, s2], frame_trans (s3.trans s2) f4 f5 fun _ _ => .inl, ⟨xw, room_of f5 sw.1, sw.2.1, fun j v hj => (sw.2.2 j v hj).congr fun t ht => (f5 _ (inside ((Mem.room_iff ..).1 sw.1).1)).2 _ fun z =>
      away (List.rel_of_pairwise_cons S.apart (a' := (w, 8 * workWords)) (by simp)) z ⟨rfl, by dsimp only; omega, by have := (List.getElem?_eq_some_iff.1 hj).1; have := sw.2.1; dsimp only; omega⟩⟩, 1, .replicate (2 * C.bytes * cs.length) 0, rfl, fun j hj => ?_, ?_⟩
    · have := ((Mem.ok_iff ..).1 ((Mem.room_iff ..).1 S3.out.1).1).2.2.2.1
      simp only [List.length_replicate] at hj
      rw [cell_in (by simp; omega) (by simpa)]; simp [List.getD_eq_getElem?_getD, hj]
    · rw [Decompressed, if_neg fun a => all fun x hx => a x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]; simp [refusal, shown]

open NistP.SmallBase.Trace Expect Text in
def lifting' (K : Consts) (l : List Lot) : Trees :=
  ⟨fun _ _ _ S => lifted S K l, fun _ _ _ _ _ _ _ _ _ H => lifting_map H K (status_map H 1) l [], rfl, fun _ _ => rfl⟩
open NistP.SmallBase.Trace Expect Text in
def sized (K : Consts) : Trees := ⟨fun _ _ _ S => status S K.size, fun _ _ _ _ _ _ _ _ _ H => status_map H _, rfl, fun _ _ => rfl⟩

/-- What turn_covered gives for turn number n, with s bytes to a number -/
def Turned {C : Curve} (X : Format C.p) (L : ℕ) (P : Program) (Y : Outside) (more : ℕ) (lays : List Lay) (s n : ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  let u := turnSum s!"turn{n}" (2 * s * n) more ((s + 1) * n)
  ∀ m args v, P.Loaded m → Sym.Ins m u.objs u.params args v → (u.params.zip args).Pairwise (PairOk u) →
    (∀ g ∈ byteGiven (2 * s * n + curveWords + more + workWords) (s + 1) n, g.Holds (Seam.flat X L) ι v) →
    ∃ o out j, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (byteWant j) out ∧ Q out ∧
      ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (o.drop (2 * s * n)).take (curveWords + more) = (overlaid (2 * s * n) more lays).map (·.eval σ)

/-- P has the text of the loop, the two functions that it calls, and no function named as a turn. -/
def shapely (P : Program) (more : ℕ) (lays : List Lay) : Bool :=
  P.funcs.lookup "fastp_decompress" == some outer && (P.funcs.lookup "curve.c:sixteen").isSome && (P.funcs.lookup "curve.c:size_of").isSome && (List.range 17).all (fun n => (P.funcs.lookup s!"turn{n}").isNone) && layable more lays

theorem turns_of {X : Format C.p} {n} (ok : shapely P more lays = true) (size : ∀ ι, Turned X n (turning P lays) Y more lays C.bytes 0 ι (· = [[C.bytes]]))
    (some : ∀ (cs : List Bytes) ι, 0 < cs.length → cs.length ≤ 16 → Packed C ι 200 cs → Turned X n (turning P lays) Y more lays C.bytes cs.length ι (Expanded C cs [])) :
    (turning P lays).funcs.lookup "fastp_decompress" = .some outer ∧ Turns C (turning P lays) Y more lays := by
  simp only [shapely, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨a1, F, a2⟩, G, a3⟩, a4⟩, a5⟩ := ok
  have old {f x} (h : P.funcs.lookup f = .some x) : (turning P lays).funcs.lookup f = .some x := by
    rw [turning, List.lookup_append, List.lookup_eq_none_iff.2, Option.none_or, h]
    simp only [List.forall_mem_map, List.mem_range, bne_iff_ne]
    rintro n hn rfl; rw [a4 n hn] at h; cases h
  have new (n) (hn : n < 17) : (turning P lays).funcs.lookup s!"turn{n}" = .some ⟨5, 5, laying lays P.data.length (if n = 0 then sizing else sixteen n)⟩ := by
    rw [turning, List.lookup_append]
    interval_cases n <;> rfl
  have dat (i) (e : Lay) (h : lays[i]? = .some e) : (turning P lays).data[P.data.length + i]? = .some e.datum := by simp [turning, List.getElem?_append_right, h]
  have len {y j out} (h : Shows X y (byteWant j) out) : out.length = j + 1 := by obtain ⟨_, a, rfl⟩ := h; simpa [byteWant] using a.length_eq.symm
  refine ⟨old a1, fun m c e w o i xc xe me L S => ?_, fun m c e w o i xc xe cs h0 h1 hl me L S => ?_⟩ <;> subst me
  · refine inverted (X := X) S a5 L (new 0 (by decide)) (old a3) dat (Is.args (.cons ⟨.get 1 rfl, nofun⟩ (.cons ⟨.get 2 rfl, nofun⟩ .nil)) ⟨rfl, rfl, rfl⟩) fun a v I pw _ => ?_
    obtain ⟨r, out, j, b1, b2, b3, b4⟩ := size (fun _ => []) m a v S.loaded I pw nofun
    exact ⟨r, out, j, b1, b2, ⟨by have := len b2; rw [b3] at this; simp at this; omega, b3⟩, b4⟩
  have fl := (flatten_part cs hl 0).1
  have nw : Is #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] (.narrow (.get 3) (.num (8 * workWords))) (.ptr w) := fun _ _ _ _ _ q =>
    Wp.narrow (Is.get (z := .ptr w) 3 rfl nofun _ _ _ _ _ (Wp.num ⟨S.work.1.le, S.work.2.1.ge, by rwa [← S.work.2.1, show ({ w with lo := w.off, hi := w.hi } : Ptr) = w by have := S.work.1; cases w; cases this; rfl]⟩))
  refine inverted (X := X) S a5 L ((new cs.length (by omega)).trans (by rw [if_neg h0.ne']; rfl)) (old a2) dat
    (Is.args (.cons ⟨.get 1 rfl, nofun⟩ (.cons ⟨.get 2 rfl, nofun⟩ (.cons ⟨nw, nofun⟩ (.cons ⟨.get 0 rfl, nofun⟩ (.cons ⟨.get 4 rfl, nofun⟩ (.cons ⟨.num, nofun⟩ .nil)))))) ⟨rfl, rfl, rfl⟩) fun a v I pw tail => ?_
  rw [fl] at I pw ⊢
  obtain ⟨r, out, j, b1, b2, b3, b4⟩ := some cs (fun h => values (cs.getD (h - 200) [])) h0 h1 (fun j l => ⟨by simp [List.getD_eq_getElem?_getD, l], hl _ (List.getElem_mem l)⟩) m a v S.loaded I pw fun g hg => by
    simp only [byteGiven, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, k, hk, rfl⟩ := hg
    have lj := hl _ (List.getElem_mem hj)
    have at' : cs.flatten[(C.bytes + 1) * j + k]? = .some (cs[j][k]'(lj ▸ hk)) := by
      rw [← List.getElem?_drop, (flatten_part cs hl j).2.1, List.drop_eq_getElem_cons hj, List.flatten_cons, List.getElem?_append_left (lj ▸ hk), List.getElem?_eq_getElem]
    have := (cs[j][k]'(lj ▸ hk)).toNat_lt
    simp only [Given.Holds, List.range_one, List.map, Fields, and_true, Nat.add_assoc _ ((C.bytes + 1) * j), List.getD_eq_getElem?_getD, ← List.getElem?_drop (xs := v), tail, asWords, List.getElem?_map, at', Nat.add_sub_cancel_left, Nat.add_zero, values,
      List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (lj ▸ hk), Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    congr 1; omega
  refine ⟨r, out, j, b1, b2, ⟨?_, b3⟩, b4⟩
  have := len b2
  rw [b3] at this
  split at this
  · rename_i all; simp [shown, expanded_length cs all] at this; omega
  · simp at this; omega

end NistP.Small.Extra
