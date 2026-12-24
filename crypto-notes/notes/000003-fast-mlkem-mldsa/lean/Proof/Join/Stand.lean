import Proof.Join.StandMem
import Proof.Join.Lock
import Proof.Join.Acts
/-! # The stand-ins do on pointers what their routines do on addresses -/
namespace PQ.Join
open NistP.Edge Top

/-- `E` gives `f` the results of one of the contracts `M`. -/
def Answers (E : Results) (f : String) (M : Meaning → Prop) : Prop :=
  ∀ a m r, E f a m r → ∃ μ, M μ ∧ Covers μ m a ∧ ∀ r', E f a m r' ↔ Answer μ m a r'

theorem ok_pop {m : Mem} {x p n al} (lt : x.cells.size < n) (h : Mem.ok (m.push x) (widen true (m.push x) p) n al = true) :
    p.blk < m.size ∧ m.ok (widen true m p) n al = true := by
  have e (m : Mem) : widen true m p = ⟨p.blk, 0, m.extent p.blk, p.off⟩ := rfl
  simp only [e, Mem.ok_iff, Mem.extent_push, Mem.aligned_push, Array.size_push] at h ⊢
  by_cases c : p.blk = m.size <;> simp only [c, ite_true, ite_false] at h
  · omega
  · exact ⟨by omega, by omega, h.2⟩

theorem room_pop {m : Mem} {x p n al} (lt : x.cells.size < n) (h : Mem.room (m.push x) (widen true (m.push x) p) n al = true) :
    m.room (widen true m p) n al = true := by
  rw [Mem.room_iff] at h ⊢
  have := ok_pop lt h.1
  exact ⟨this.2, by simpa [Mem.opened_push, widen, Nat.ne_of_lt this.1] using h.2⟩

theorem calls_congr {ρ : Frame} {a64 p m entry a a' s} (c : ρ.Calls a64 p m entry a s) (h : a'.map ρ.word = a.map ρ.word) :
    ρ.Calls a64 p m entry a' s := { c with
  args := fun i v e => by
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map, e, Option.map_some] at this
    obtain ⟨w, k, e⟩ := Option.map_eq_some_iff.1 this.symm
    rw [c.args i w k, e] }

theorem word_int (ρ : Frame) (v : Val) : ρ.word (.int (ρ.word v).toNat) = ρ.word v := by simp [Frame.word]

theorem relabel {ρ : Frame} {a64 p m u s tr r m'} (h : ρ.Returns a64 p m u s tr r) (k : ∀ M, ρ.Holds r.2 M → ρ.Holds m' M) (f : Same r.2 m') :
    ρ.Returns a64 p m u s tr (.unset, m') :=
  let ⟨s', a, b, c, d, _, e, g, t⟩ := h; ⟨s', a, b, c, d, .inl rfl, k _ e, fun b => (f b).trans (g b), t⟩

/-- What a run of a stand-in gives, and how to make another one from another result of its call. -/
theorem through_inv {k i E a m r} (hk : ∀ b, k ≠ .copy b) (t : Through k i E a m r) :
    ∃ p q h b r₀ x n l, a[1]? = some (.ptr p) ∧ a[2]? = some (.ptr q) ∧ passed k a = some (h, b) ∧ E h b (m.push (record i p q)) r₀ ∧
      Str (a.map (·.outlive m.size) ++ [Val.unset]).toArray (rest k) (r₀.2.shrink m.size) x n l ∧
      ∀ m₁ x n l, Same m m₁ → E h b (m.push (record i p q)) (.unset, m₁.push (record i p q)) →
        Str (a.map (·.outlive m.size) ++ [Val.unset]).toArray (rest k) m₁ x n l → Through k i E a m (.unset, n) := by
  classical
  obtain ⟨X, hX, _, D⟩ := t
  obtain ⟨p, q, h, b, r₀, x, n, l, a1, a2, ps, s1, s2, u, hx, S, -⟩ := (kind_iff rfl rfl rfl hk).1 D
  refine ⟨p, q, h, b, r₀, x, n, l, a1, a2, ps, hX _ _ _ _ hx, S, fun m₁ x n l s e S => ?_⟩
  refine ⟨fun g c w => if (g, c, w) = (h, b, m.push (record i p q)) then some (.unset, m₁.push (record i p q)) else none, fun g c w r k => ?_,
    _, (kind_iff rfl rfl rfl hk).2 ⟨p, q, h, b, _, x, n, l, a1, a2, ps, s1, s2, u, ite_eq_left rfl, ?_, rfl, rfl, ?_, rfl⟩⟩
  · obtain ⟨k, e'⟩ := Option.ite_none_right_eq_some.1 k
    cases k; cases e'; exact e
  · rwa [Mem.shrink_push _ _ _ (Nat.le_of_eq s.size.symm), ← s.size, Mem.shrink_size, s.size]
  · exact (Mem.shrink_of_le _ _ (Nat.le_of_eq ((Same.size S.form).trans s.size))).symm

theorem size_record (i p q) : (record i p q).cells.size = 16 + i := by simp [record, length_parts]; omega

/-- No lists of pointers, and buffers of more than k bytes. -/
def flat (k : Nat) : Param → Prop
  | .buffer n .. => k < n
  | .pointers .. => False
  | _ => True

theorem flat_areas {k m} : ∀ {z : List (Param × Val)} {l}, (∀ y ∈ z, flat k y.1) → z.mapM (fun x => x.1.areas m x.2) = some l →
    (∀ m', z.mapM (fun x => x.1.areas m' x.2) = some l) ∧ (∀ a ∈ l.flatten, k < a.size) ∧
      ∀ n al i o j pub p, (Param.buffer n al i o j pub, Val.ptr p) ∈ z → ∃ a ∈ l.flatten, a.at' = p
  | [], _, _, e => by cases e; simp
  | (a, x) :: z, l, f, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨A, e1, l, e2, rfl⟩ := e
    obtain ⟨i1, i2, i3⟩ := flat_areas (fun y hy => f y (List.mem_cons_of_mem _ hy)) e2
    have f0 := f _ (List.mem_cons_self ..)
    have : (∀ m', a.areas m' x = some A) ∧ (∀ b ∈ A, k < b.size) ∧ ∀ n al i o j pub p, a = .buffer n al i o j pub → x = .ptr p → ∃ b ∈ A, b.at' = p := by
      cases a <;> cases x <;> simp only [Param.areas, flat, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e1 f0 ⊢ <;>
        first | grind | (subst e1; simpa using f0)
    refine ⟨fun m' => ⟨A, this.1 m', l, i1 m', rfl⟩, by grind, fun n al i o j pub p h => ?_⟩
    rcases List.mem_cons.1 h with h | h
    · cases h; grind
    · grind

def writes (b o : Nat) : Param × Val → Prop
  | (.buffer _ _ _ l j _, .ptr p) => ∃ s ∈ l ++ j, b = p.blk ∧ p.off + s.1 ≤ o ∧ o < p.off + s.2
  | _ => False

theorem writes_iff {g : Sig} {a b o} : g.Writes a b o ↔ ∃ y ∈ g.params.zip a, writes b o y :=
  ⟨fun ⟨_, _, _, _, _, _, _, s, h, k⟩ => ⟨_, h, s, k⟩, fun ⟨⟨y, v⟩, h, k⟩ => by
    cases y <;> cases v <;> first | exact k.elim | exact let ⟨s, k⟩ := k; ⟨_, _, _, _, _, _, _, s, h, k⟩⟩

variable {μ : Meaning} {m : Mem} {x : Block} {a : List Val} (f : ∀ y ∈ μ.sig.params, flat x.cells.size y)

include f in
theorem fits_pop (h : μ.sig.Fits (m.push x) a true) : μ.sig.Fits m a true ∧ μ.sig.inCells (m.push x) a = μ.sig.inCells m a ∧
    ∀ r, Answer μ m a r → Answer μ (m.push x) a (r.1, r.2.push x) := by
  obtain ⟨len, l, e, ok, ap⟩ := h
  obtain ⟨i1, i2, i3⟩ := flat_areas (fun y hy => f _ (List.of_mem_zip hy).1) e
  have old {n al i o j pub p} (h : (Param.buffer n al i o j pub, Val.ptr p) ∈ μ.sig.params.zip a) : p.blk ≠ m.size :=
    let ⟨b, hb, k⟩ := i3 _ _ _ _ _ _ _ h; Nat.ne_of_lt (k ▸ (ok_pop (i2 b hb) (ok b hb).1).1)
  have ins : μ.sig.inCells (m.push x) a = μ.sig.inCells m a := congrArg List.flatten <| List.map_congr_left fun ⟨y, v⟩ h => by
    have := f _ (List.of_mem_zip h).1
    cases y <;> cases v <;> first | rfl | exact this.elim | exact List.map_congr_left fun s _ => Mem.read_push_ne _ _ _ _ (old h :)
  refine ⟨⟨len, l, i1 m, fun b hb => ⟨(ok_pop (i2 b hb) (ok b hb).1).2, fun w => room_pop (i2 b hb) ((ok b hb).2 w)⟩, ap⟩, ins, ?_⟩
  rintro r ⟨i, o, a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨i, o, ins ▸ a1, a2, a3 ▸ congrArg (· ++ _) (congrArg List.flatten (List.map_congr_left fun ⟨y, v⟩ h => ?_)), a4, by simp [a5], Same.push a6 x, fun b k => ?_⟩
  · cases y <;> cases v <;> first | rfl | exact List.map_congr_left fun s _ => Mem.read_push_ne _ _ _ _ (a5 ▸ old h :)
  · simp only [Mem.cell_push, a5]
    split
    · exact .inl rfl
    · exact a7 b k

theorem fits_ptr {g : Sig} {m args w} (h : g.Fits m args w) {i : Nat} {n a x o j p} (e : g.params[i]? = some (.buffer n a x o j p)) :
    ∃ q, args[i]? = some (.ptr q) := by
  obtain ⟨len, l, e1, -⟩ := h
  have lt : i < args.length := len ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨y, -, k⟩ := mapM_get e1 i (_, args[i]) (List.getElem?_zip_eq_some.2 ⟨e, by simp⟩)
  obtain ⟨q, k, -⟩ := areas_buffer k
  exact ⟨q, by rw [List.getElem?_eq_getElem lt]; exact congrArg some k⟩

theorem aims_spoil {a64 s τ st n more ex z} {o p : Ptr} (hk : n = 512 ∧ more = [] ∧ ex = [] ∨ n = 1600 ∧ more = [.scratch 4096] ∧ ∃ t, ex = [.ptr t])
    (hτ : τ ≤ 64) (hz : z < 2 ^ 64) (h : (spoil n).sig.Fits m (.ptr o :: .ptr p :: .int n :: ex) true) :
    let g := (aims a64 s τ st n more).sig
    let a := Val.ptr o :: .ptr p :: .int z :: ex
    let b := Val.ptr o :: .ptr p :: .int n :: ex
    g.Fits m a true ∧ o.apart 512 p 128 = true ∧ g.touched m a = (spoil n).sig.touched #[] b ∧
      (∀ c k, g.Writes a c k → (spoil n).sig.Writes b c k) ∧ (∀ k < 128, ¬(spoil n).sig.Writes b p.blk (p.off + k)) ∧
      (spoil n).sig.inCells m b = [m.read p 128] ∧ g.inCells m a = [m.read p 128, cells (word z)] ∧
      (∀ m v, (spoil n).sig.outCells m b v = []) ∧ ∀ m v, g.outCells m a v = [m.read o (8 * τ)] := by
  have e1 : 8 * τ + (512 - 8 * τ) = 512 := by omega
  have e2 : 8 * τ + (1600 - 8 * τ) = 1600 := by omega
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, t, rfl⟩ <;>
    simp [Sig.Fits, Sig.touched, writes_iff, writes, Sig.inCells, Sig.outCells, spanCells, plus, encode_word, aims, spoil, Param.areas, Param.scratch, Param.input,
      Param.output, e1, e2, hz, Ptr.apart] at h ⊢
  all_goals grind

theorem outlive_old {p : Ptr} {b} (h : p.blk < b) : (Val.ptr p).outlive b = .ptr p := by simp [Val.outlive, Val.before, h]

theorem outlive_set {v w : Val} {b} (h : some (v.outlive b) = some w) (u : w ≠ .unset) : w = v := by
  cases h; unfold Val.outlive at u ⊢; split <;> simp_all

theorem fits_old {g : Sig} {m args} (h : g.Fits m args true) {i : Nat} {n a x o j u p} (e : g.params[i]? = some (.buffer n a x o j u))
    (k : args[i]? = some (.ptr p)) : p.blk < m.size := by
  obtain ⟨-, l, e1, ok, -⟩ := h
  obtain ⟨y, hy, k⟩ := mapM_get e1 i (_, .ptr p) (List.getElem?_zip_eq_some.2 ⟨e, k⟩)
  cases k
  exact ((Mem.ok_iff ..).1 (ok _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? hy, List.mem_singleton_self _⟩)).1).1

theorem aims_returns {B : Build} {f k i E τ s n st more}
    (hk : k = .aim τ ∧ n = 512 ∧ st = 1 ∧ more = [] ∨ k = .hintC τ ∧ n = 1600 ∧ st = 2 ∧ more = [.scratch 4096])
    (h : B.Has f (aims B.a64 s τ st n more)) (hi : i < 64) (hτ : τ ≤ 64) (h1 : Answers E "spoil" fun μ => ∃ n, μ = spoil n) :
    ∃ p ∈ B.asm, ∃ entry, p.labels.lookup f = some entry ∧
      ∃ T : List Val → Frame → List Isa.Core.Event, ∀ a m, (∃ r, Through k i E a m r) → a.length ≤ 6 ∧
        ∀ (ρ : Frame) s u, ρ.Calls B.a64 p m entry a s → ∃ r, Through k i E a m r ∧ ρ.Returns B.a64 p m u s (T (shown k a) ρ) r := by
  obtain ⟨-, w, P, hP, -, h⟩ := h
  obtain ⟨entry, e1, T, h⟩ := returns h w
  refine ⟨P, hP, entry, e1, fun a ρ => T ρ ((spoil n).sig.touched #[] a) [], fun a m ⟨r, t⟩ => ?_⟩
  obtain ⟨p, q, g, b, r₀, x, n₁, l, a1, a2, ps, e, S, again⟩ := through_inv (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> nofun) t
  obtain ⟨o, ex, rfl, rfl, rfl, hr, sh, short, hx⟩ : ∃ o ex, a = o :: .ptr p :: .ptr q :: ex ∧ g = "spoil" ∧ b = o :: .ptr p :: .int n :: ex ∧
      rest k = addresses τ st ∧ shown k a = b ∧ ex.length ≤ 1 ∧ (n = 512 ∧ more = [] ∧ ex = [] ∨ n = 1600 ∧ more = [.scratch 4096] ∧ ∃ t, ex = [t]) := by
    rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp only [shown, ps] <;> unfold passed at ps <;> split at ps <;> cases ps <;>
      first | contradiction | (cases a1; cases a2; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩)
  obtain ⟨_, ⟨n', rfl⟩, ⟨fits, ⟨ins, fill⟩, -⟩, eq⟩ := h1 _ _ _ e
  cases fits.const (i := 2) rfl
  obtain ⟨o, ⟨⟩⟩ := fits_ptr fits (i := 0) rfl
  replace hx := hx.imp_right fun ⟨a, b, t, c⟩ => (⟨a, b, by
    subst a c; obtain ⟨_, ⟨⟩⟩ := fits_ptr fits (i := 3) rfl; exact ⟨_, rfl⟩⟩ : _ ∧ _ ∧ ∃ t, ex = [Val.ptr t])
  obtain ⟨fm, im, lift⟩ := fits_pop (μ := spoil n) (by
    rw [size_record]
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [spoil, flat, Param.scratch, Param.input] <;> omega) fits
  refine ⟨by simp; omega, fun ρ σ u c => ?_⟩
  obtain ⟨f1, ap, tc, w1, w2, i0, i1, o0, o1⟩ := aims_spoil (a64 := B.a64) (s := s) (st := st) hx hτ (ρ.word (.ptr q)).isLt fm
  rw [im, i0] at fill
  obtain ⟨y, _, rfl, fy, k⟩ := fills_cons.1 fill
  have shape {ins} (h : Fills [m.read p 128, cells (word (ρ.word (.ptr q)).toNat)] ins) :
      ∃ y, Fill (m.read p 128) y ∧ ins = [y, word (ρ.word (.ptr q)).toNat] := by
    simp only [fills_cons, fills_nil, fill_cells] at h
    obtain ⟨y, _, rfl, fy, _, _, rfl, rfl, rfl⟩ := h
    exact ⟨y, fy, rfl⟩
  obtain ⟨⟨v, m₁⟩, ⟨ins, outs, b1, b2, b3, -, b5, b6, b7⟩, R⟩ := h ρ m _ σ u []
    ⟨f1, ⟨_, i1 ▸ fills_cons.2 ⟨y, _, rfl, fy, fills_cons.2 ⟨_, _, rfl, fill_cells.2 rfl, fills_nil.2 rfl⟩⟩⟩, fun _ _ => trivial⟩
    (fun ins h => by
      obtain ⟨y, -, rfl⟩ := shape (i1 ▸ h)
      rcases hx with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl)
    (calls_congr c (by simp [word_int]))
  obtain ⟨y, fy, rfl⟩ := shape (i1 ▸ b1)
  obtain ⟨_, _, -, -, -, -, -, c6, c7⟩ := (eq r₀).1 e
  have op := fits_old fm (i := 1) rfl rfl
  rw [hr] at S again
  obtain ⟨m₂, S₂, H⟩ := aim_all (ρ := ρ) (m := m) (q := q) (n₂ := m₁) (congrArg some (outlive_old (fits_old fm (i := 0) rfl rfl))) (congrArg some (outlive_old op))
    (fun _ => outlive_set) ap _ (fun j hj => by simp at hj; omega) S (fun b => (b6 b).trans (Same.pop c6 b).symm)
    (fun k hk => by rw [cell_pop op, (c7 _ _).resolve_right fun z => w2 k hk z.1, Mem.cell_push, ite_eq_right (Nat.ne_of_lt op)])
    (fun k hk => (b7 _ _).resolve_right fun z => w2 k hk (w1 _ _ z.1))
  refine ⟨_, again m₁ _ _ _ b6 ((eq _).2 (lift (.unset, m₁) ⟨[y], [], i0 ▸ fills_cons.2 ⟨y, _, rfl, fy, fills_nil.2 rfl⟩, trivial, o0 .., rfl, b5, b6,
    fun b k => (b7 b k).imp_right fun z => ⟨w1 _ _ z.1, z.2⟩⟩)) S₂, ?_⟩
  rw [sh]; rw [tc] at R
  refine relabel R (fun M hM => H M hM fun j hj w nw i hi => ?_) S₂.form
  rw [o1] at b3
  obtain ⟨out, rfl, ho⟩ := List.map_eq_singleton_iff.1 b3.symm
  have hj := List.mem_range.1 hj
  have := b2 j hj
  simp only [aims.part, List.getElem!_cons_zero, List.getElem!_cons_succ, little_two fy (by omega) nw, little_word (BitVec.isLt _)] at this
  rw [Nat.add_assoc, holds_byte hM ho.symm (by omega), byte_of_little this hi]
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, Frame.word, ← BitVec.ofNat_add, Nat.add_assoc]; rfl

theorem readies_readied {a64 s P C y z} {o w t : Ptr} (hy : y < 2 ^ 64) (hz : z < 2 ^ 64) (h : (readied P C).sig.Fits m [.ptr o, .ptr w, .ptr t] true) :
    let g := (readies a64 s P C).sig
    let a := [Val.ptr o, .int y, .int z, .ptr w, .ptr t]
    let b := [Val.ptr o, .ptr w, .ptr t]
    g.Fits m a true ∧ g.touched m a = (readied P C).sig.touched #[] b ∧ (∀ c k, g.Writes a c k → (readied P C).sig.Writes b c k) ∧
      (readied P C).sig.inCells m b = [m.read t 256] ∧ g.inCells m a = [cells (word y), cells (word z), m.read t 256] ∧
      (∀ m v, (readied P C).sig.outCells m b v = [m.read o 1024]) ∧ ∀ m v, g.outCells m a v = [m.read o 1024, m.read (plus o 1024) 8] := by
  simp [Sig.Fits, Sig.touched, writes_iff, writes, Sig.inCells, Sig.outCells, spanCells, plus, encode_word, readies, readied, Param.areas,
    Param.scratch, Param.input, Param.output, hy, hz, Ptr.apart] at h ⊢
  refine ⟨h, fun c k => Or.imp_left fun ⟨a, b, e, _⟩ => ?_⟩
  rcases e with (e | e) | e <;> first | exact ⟨0, 1024, by omega⟩ | exact ⟨1024, 1600, by omega⟩

theorem readies_returns {B : Build} {f i E s P C} (h : B.Has f (readies B.a64 s P C)) (hi : i < 64) (h2 : Answers E "verify_c" (· = readied P C)) :
    ∃ p ∈ B.asm, ∃ entry, p.labels.lookup f = some entry ∧
      ∃ T : List Val → Frame → List Isa.Core.Event, ∀ a m, (∃ r, Through .verifyC i E a m r) → a.length ≤ 6 ∧
        ∀ (ρ : Frame) s u, ρ.Calls B.a64 p m entry a s → ∃ r, Through .verifyC i E a m r ∧ ρ.Returns B.a64 p m u s (T (shown .verifyC a) ρ) r := by
  obtain ⟨-, w, A, hP, -, h⟩ := h
  obtain ⟨entry, e1, T, h⟩ := returns h w
  refine ⟨A, hP, entry, e1, fun a ρ => T ρ ((readied P C).sig.touched #[] a) [], fun a m ⟨r, t⟩ => ?_⟩
  obtain ⟨p, q, g, b, r₀, x, n₁, l, a1, a2, ps, e, S, again⟩ := through_inv (k := .verifyC) (fun _ => nofun) t
  unfold passed at ps
  split at ps <;> cases ps <;> try contradiction
  cases a1; cases a2
  obtain ⟨_, rfl, ⟨fits, ⟨ins, fill⟩, pre⟩, eq⟩ := h2 _ _ _ e
  obtain ⟨o, ⟨⟩⟩ := fits_ptr fits (i := 0) rfl
  obtain ⟨w, ⟨⟩⟩ := fits_ptr fits (i := 1) rfl
  obtain ⟨d, ⟨⟩⟩ := fits_ptr fits (i := 2) rfl
  obtain ⟨fm, im, lift⟩ := fits_pop (μ := readied P C) (by
    rw [size_record]; simp [readied, flat, Param.scratch, Param.input, Param.output]; omega) fits
  refine ⟨by simp, fun ρ σ u c => ?_⟩
  obtain ⟨f1, tc, w1, i0, i1, o0, o1⟩ := readies_readied (a64 := B.a64) (s := s) (ρ.word (.ptr p)).isLt (ρ.word (.ptr q)).isLt fm
  rw [im, i0] at fill pre
  obtain ⟨y, _, rfl, fy, k⟩ := fills_cons.1 fill
  have one {y} (fy : Fill (m.read d 256) y) : Fills [m.read d 256] [y] := fills_cons.2 ⟨y, _, rfl, fy, fills_nil.2 rfl⟩
  have shape {ins} (h : Fills [cells (word (ρ.word (.ptr p)).toNat), cells (word (ρ.word (.ptr q)).toNat), m.read d 256] ins) :
      ∃ y, Fill (m.read d 256) y ∧ ins = [word (ρ.word (.ptr p)).toNat, word (ρ.word (.ptr q)).toNat, y] := by
    simp only [fills_cons, fills_nil, fill_cells] at h
    obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, y, _, rfl, fy, rfl⟩ := h
    exact ⟨y, fy, rfl⟩
  obtain ⟨⟨v, m₁⟩, ⟨ins, outs, b1, b2, b3, -, b5, b6, b7⟩, R⟩ := h ρ m _ σ u []
    ⟨f1, ⟨_, i1 ▸ fills_cons.2 ⟨_, _, rfl, fill_cells.2 rfl, fills_cons.2 ⟨_, _, rfl, fill_cells.2 rfl, one fy⟩⟩⟩,
      fun ins h => by obtain ⟨y, fy, rfl⟩ := shape (i1 ▸ h); exact pre _ (one fy)⟩
    (fun ins h => by obtain ⟨y, -, rfl⟩ := shape (i1 ▸ h); rfl) (calls_congr c (by simp [word_int]))
  obtain ⟨y, fy, rfl⟩ := shape (i1 ▸ b1)
  obtain ⟨_, _, -, -, -, -, -, c6, -⟩ := (eq r₀).1 e
  rw [o1] at b3
  obtain ⟨out, _, rfl, ho, k⟩ := List.map_eq_cons_iff.1 b3.symm
  obtain ⟨_, rfl, ha⟩ := List.map_eq_singleton_iff.1 k
  cases S with | store s1 s2 s3 rm bf =>
  cases s1 with | step s1 s4 s5 =>
  cases s1 with | get s1 s6 =>
  cases s4
  cases s2 with | get s2 s7 =>
  cases outlive_set s1 s6; cases outlive_set s2 s7; cases s3
  have S₂ := Str.store (.step (.get s1 s6) .num s5) (.get s2 s7) rfl (Same.room (fun b => (b6 b).trans (Same.pop c6 b).symm) rm) bf
  refine ⟨_, again m₁ _ _ _ b6 ((eq _).2 (lift (.unset, m₁) ⟨[y], [out], i0 ▸ one fy, b2.1, by rw [o0, ← ho]; rfl, rfl, b5, b6,
    fun b k => (b7 b k).imp_right fun z => ⟨w1 _ _ z.1, z.2⟩⟩)) S₂, ?_⟩
  rw [tc] at R
  refine relabel R (fun M hM => holds_write hM fun i hi => ?_) S₂.form
  cases b2.2
  have := byte_of_little (y := word (ρ.word (.ptr q)).toNat) (o := 0) (x := (ρ.word (.ptr q)).toNat) (by
    rw [List.drop_zero, List.take_of_length_le (by simp [word]), little_word (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _)]) hi
  rw [Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact (holds_byte hM ha.symm hi).trans this

theorem stand_returns {B : Build} {P C f k i E} (h : B.Stands P C f k) (hk : kinds[i]? = some (f, k))
    (h1 : Answers E "spoil" fun μ => ∃ n, μ = spoil n) (h2 : Answers E "verify_c" (· = readied P C)) :
    ∃ p ∈ B.asm, ∃ entry, p.labels.lookup f = some entry ∧
      ∃ T : List Val → Frame → List Isa.Core.Event, ∀ a m, (∃ r, Through k i E a m r) → a.length ≤ 6 ∧
        ∀ (ρ : Frame) s u, ρ.Calls B.a64 p m entry a s → ∃ r, Through k i E a m r ∧ ρ.Returns B.a64 p m u s (T (shown k a) ρ) r := by
  have hi : i < 64 := Nat.lt_trans (List.getElem?_eq_some_iff.1 hk).1 (by decide)
  have hτ := List.all_eq_true.1 (show kinds.all (fun e => match e.2 with | .aim τ | .hintC τ => τ ≤ 64 | _ => true) = true by decide) _
    (List.mem_of_getElem? hk)
  cases k with
  | copy => obtain ⟨rfl, p, hp, h⟩ := h; exact ⟨p, hp, copy_returns h⟩
  | aim => exact let ⟨_, h⟩ := h; aims_returns (.inl ⟨rfl, rfl, rfl, rfl⟩) h hi (by simpa using hτ) h1
  | hintC => exact let ⟨_, h⟩ := h; aims_returns (.inr ⟨rfl, rfl, rfl, rfl⟩) h hi (by simpa using hτ) h1
  | verifyC => exact let ⟨_, h⟩ := h; readies_returns h hi h2

end PQ.Join
