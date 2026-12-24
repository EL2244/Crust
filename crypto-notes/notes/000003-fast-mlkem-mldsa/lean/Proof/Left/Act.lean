import Proof.Left.Mem
import Proof.Left.Join
import NistP.Edge.Sim
/-! # Operations -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx}

def turns (l : List Event) : List Event := l.filter fun | .turn _ => true | _ => false

/-- The results of `action`, without the trace. -/
inductive Did (v : Array Val) (m : Mem) : Code → List Val → Except Jump Val → Array Val → Mem → Prop
  | unset : Did v m .unset [] (.ok .unset) v m
  | num {n} : Did v m (.num n) [] (.ok (.int n)) v m
  | fn {f} : Did v m (.fn f) [] (.ok (.fn f)) v m
  | glob {g} : Did v m (.glob g) [] (.ok (.ptr ⟨g, 0, m.extent g, 0⟩)) v m
  | get {x y} : v[x]? = some y → Did v m (.get x) [] (.ok y) v m
  | brk : Did v m .brk [] (.error .brk) v m
  | cont : Did v m .cont [] (.error .cont) v m
  | ret {a y} : Did v m (.ret a) [y] (.error (.ret y)) v m
  | set {x a y} : Did v m (.set x a) [y] (.ok y) (v.setIfInBounds x y) m
  | cast {s t a x} : Did v m (.cast s t a) [.int x] (.ok (.int (t.pat (s.val x)))) v m
  | load {n a p y} : decode (m.read p n) = some y → Did v m (.load n a) [.ptr p] (.ok y) v m
  | alloca {a x e w n} : Did v m (.alloca a) x e w n
  | bin {o t a b x y r} : o.eval t x y = some r → Did v m (.bin o t a b) [.int x, .int y] (.ok (.int r)) v m
  | step {size t a b p i} : Did v m (.step size t a b) [.ptr p, .int i] (.ok (.ptr { p with off := (p.off + size * t.val i).toNat })) v m
  | narrow {a b p n} : Did v m (.narrow a b) [.ptr p, .int n] (.ok (.ptr { p with lo := p.off, hi := p.off + n })) v m
  | store {n a b p y l} : encode n y = some l → p.off + l.length ≤ m.extent p.blk → Did v m (.store n a b) [.ptr p, y] (.ok y) v (m.write p l)
  | copy {o a b c d s n} : d.off + n ≤ m.extent d.blk → Did v m (.copy o a b c) [.ptr d, .ptr s, .int n] (.ok (.ptr d)) v (m.write d (m.read s n))
  | fill {a b c d y n} : d.off + n ≤ m.extent d.blk → Did v m (.fill a b c) [.ptr d, .int y, .int n] (.ok (.ptr d)) v (m.write d (.replicate n (.byte (UInt8.ofNat y))))
  | apart {a b c d x} : Did v m (.apart a b c d) x (.ok .unset) v m

theorem turns_shows (o : Op) (a b r : Nat) : turns (o.shows a b r).reverse = [] := by cases o <;> rfl

theorem room_le {m : Mem} {p k al c} (h : (m.room p k al && c) = true) : p.off + k ≤ m.extent p.blk := by
  have := (Mem.ok_iff ..).1 ((Mem.room_iff ..).1 (Bool.and_eq_true_iff.1 h).1).1
  omega

theorem did {c x v m e w n k} (q : action c x ⟨v, m, []⟩ = some (e, ⟨w, n, k⟩)) : turns k = [] ∧ Did v m c x e w n := by
  unfold action at q
  split at q <;> try simp only [bind_run, pure_run, throw_run, act_run, must, look, need, see, change, assign, fetch, put, birth, stuck,
    Option.map_some, Option.map_none, reduceCtorEq] at q
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 | h_10 => cases q; exact ⟨rfl, by constructor⟩
  case h_4 g =>
    cases b : m[g]? <;> simp only [b, Option.map_some, Option.map_none, reduceCtorEq] at q
    cases q; exact ⟨rfl, by simpa [Mem.extent, b] using Did.glob (v := v) (m := m) (g := g)⟩
  case h_5 i =>
    obtain ⟨_, u, e⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 u
    cases e; exact ⟨rfl, .get (Option.filter_eq_some_iff.1 z).1⟩
  case h_9 i _ _ =>
    by_cases c : i < v.size <;> simp only [c, ite_true, ite_false, Option.map_some, Option.map_none, reduceCtorEq] at q
    cases q; exact ⟨rfl, .set⟩
  case h_11 z _ p =>
    cases c : m.ok p z z <;> simp only [c, ite_true, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none, reduceCtorEq] at q
    obtain ⟨_, u, e⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 u
    cases e; exact ⟨rfl, .load z⟩
  case h_12 => cases q; exact ⟨rfl, .alloca⟩
  case h_13 o t _ _ a b =>
    cases c : o.eval t a b <;> simp only [c, Option.map_some, Option.map_none, reduceCtorEq] at q
    cases q; exact ⟨by simpa using turns_shows .., .bin c⟩
  case h_14 | h_15 | h_19 =>
    split at q
    · cases q; exact ⟨rfl, by constructor⟩
    · cases q
  case h_16 z _ _ p y =>
    cases c : encode z y <;> simp only [c, Option.map_some, Option.map_none, reduceCtorEq] at q
    split at q <;> rename_i h <;> split at h <;> rename_i g <;> split at g <;> cases g <;> cases h <;> cases q
    exact ⟨rfl, .store c (room_le ‹_›)⟩
  case h_17 d s z =>
    split at q
    case isFalse => cases q
    simp only [bind_run, pure_run, act_run] at q
    cases c : m.ok s z 1 <;> simp only [c, ite_true, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none, reduceCtorEq] at q
    cases r : m.room d (m.read s z).length 1 && (m.read s z).all (Cell.before (d.blk + 1)) <;>
      simp only [r, ite_true, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none, reduceCtorEq] at q
    cases q
    exact ⟨rfl, .copy (by simpa using room_le r)⟩
  case h_18 =>
    split at q <;> rename_i h <;> split at h <;> rename_i g <;> split at g <;> cases g <;> cases h <;> cases q
    rename_i h
    exact ⟨rfl, .fill (by simpa using room_le h)⟩

theorem Moves.given {s t m m' n n'} {A B Q : Prop} (h : Moves Γ s m m' t n n' A Q) (a : Equal Γ s m m' → B → A) : Moves Γ s m m' t n n' B Q :=
  ⟨h.one, h.two, h.top, h.bad, fun e x => h.eq e (a e x)⟩

theorem Vals.nil : Vals Γ [] [] := ⟨rfl, by simp⟩
theorem Vals.cons {a l y x} (h : V.Is Γ a y) (k : Vals Γ l x) : Vals Γ (a :: l) (y :: x) :=
  ⟨by simp [k.1], fun i b z u w => by
    cases i with
    | zero => cases u; cases w; exact h
    | succ i => exact k.2 i b z u w⟩
theorem Vals.of_nil {l} (h : Vals Γ l []) : l = [] := List.eq_nil_of_length_eq_zero h.1
theorem Vals.of_cons {l y x} (h : Vals Γ l (y :: x)) : ∃ a r, l = a :: r ∧ V.Is Γ a y ∧ Vals Γ r x := by
  cases l with
  | nil => cases h.1
  | cons a r => exact ⟨a, r, rfl, h.2 0 a y rfl rfl, by simpa using h.1, fun i => h.2 (i + 1)⟩
theorem Vals.head {a l y x} (h : Vals Γ (a :: l) (y :: x)) : V.Is Γ a y := h.2 0 a y rfl rfl
theorem Vals.tail {a l y x} (h : Vals Γ (a :: l) (y :: x)) : Vals Γ l x := ⟨by simpa using h.1, fun i => h.2 (i + 1)⟩
theorem Same.head {a l y x y' x'} (h : Same (a :: l) (y :: x) (y' :: x')) (z : a.isHigh = false) : y = y' := Option.some.inj (h 0 a rfl z)
theorem Same.tail {a l y x y' x'} (h : Same (a :: l) (y :: x) (y' :: x')) : Same l x x' := fun i => h (i + 1)
theorem Same.one {a y y'} (h : V.isHigh a = false → y = y') : Same [a] [y] [y'] := fun i b e z => by
  cases i with
  | zero => cases e; exact congrArg some (h z)
  | succ i => cases e

/-- What `act_sound` states after the traces. -/
def Acted (Γ : Ctx) (s : S) (c c' : Conf) (A : Prop) (r : Res) (t : S) (e e' : Except Jump Val) (d d' : Conf) : Prop :=
  r.Is Γ (e.map ([·])) ∧ r.Is Γ (e'.map ([·])) ∧ Steps Γ s c c' t d d' A (r.Same (e.map ([·])) (e'.map ([·])))

/-- An operation that leaves the variables alone and gives a value. -/
theorem acted {s t v m v' m' n n' a y y'} {A : Prop} (b : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (vars : t.vars = s.vars) (is : V.Is Γ a y) (is' : V.Is Γ a y')
    (h : Moves Γ s (view m) (view m') t (view n) (view n') (Same s.vars v.toList v'.toList ∧ A) (a.isHigh = false → y = y')) :
    Acted Γ s ⟨v, m⟩ ⟨v', m'⟩ A (.ok [a]) t (.ok y) (.ok y') ⟨v, n⟩ ⟨v', n'⟩ :=
  ⟨⟨_, rfl, .cons is .nil⟩, ⟨_, rfl, .cons is' .nil⟩, h.mono id fun x z => ⟨vars ▸ x.1, .one z⟩, vars ▸ b.vars, vars ▸ b.vars'⟩

theorem still {s v m v' m' a y y'} {A : Prop} (b : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (is : V.Is Γ a y) (is' : V.Is Γ a y')
    (h : Equal Γ s (view m) (view m') → Same s.vars v.toList v'.toList → A → a.isHigh = false → y = y') :
    Acted Γ s ⟨v, m⟩ ⟨v', m'⟩ A (.ok [a]) s (.ok y) (.ok y') ⟨v, m⟩ ⟨v', m'⟩ :=
  acted b rfl is is' ⟨b.one, b.two, rfl, id, fun e x => .inr ⟨e, h e x.1 x.2⟩⟩

theorem changed_write (m : Mem) (p : Ptr) (l : List Cell) {W : Nat → Prop} (w : ∀ o, p.off ≤ o → o < p.off + l.length → W o) :
    Changed (view m) (view (m.write p l)) p.blk W :=
  ⟨Mem.size_write .., funext (Mem.extent_write m p l), fun c o => by
    simp only [view, Mem.cell_write]
    split
    · rename_i h; exact .inr ⟨h.1, h.1 ▸ h.2.2.2, w o h.2.1 (by omega)⟩
    · exact .inl rfl⟩

theorem cell_written {m : Mem} {p : Ptr} {l : List Cell} (h : p.off + l.length ≤ m.extent p.blk) {i} (hi : i < l.length) :
    (m.write p l).cell p.blk (p.off + i) = l.getD i .unset := by
  rw [Mem.cell_write, ite_eq_left ⟨rfl, by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- A write at a known offset. -/
theorem write_known {s t : S} {r k z h} {m m' : Mem} {p p' : Ptr} {l l' : List Cell} (e : s.write r k z h = some t) (a : Holds Γ s (view m)) (a' : Holds Γ s (view m'))
    (is : V.Is Γ (.ptr r (some k)) (.ptr p)) (is' : V.Is Γ (.ptr r (some k)) (.ptr p')) (len : l.length = z) (len' : l'.length = z)
    (room : p.off + l.length ≤ m.extent p.blk) (room' : p'.off + l'.length ≤ m'.extent p'.blk) :
    t.vars = s.vars ∧ Moves Γ s (view m) (view m') t (view (m.write p l)) (view (m'.write p' l'))
      (∀ i < z, h.testBit i = false → l.getD i .unset = l'.getD i .unset) True := by
  obtain ⟨real, _, ⟨⟩, b, o⟩ := is
  obtain ⟨-, _, ⟨⟩, b', o'⟩ := is'
  have o := o k rfl
  have o' := o' k rfl
  refine (write_sound e real a a' (b ▸ changed_write m p l fun _ _ _ => by omega) (b' ▸ changed_write m' p' l' fun _ _ _ => by omega)).imp_right
    (·.mono (fun x i hi u => ?_) fun _ => id)
  have c := cell_written room (len ▸ hi)
  have c' := cell_written room' (len' ▸ hi)
  rw [b, o] at c
  rw [b', o'] at c'
  exact c.trans ((x i hi u).trans c'.symm)

/-- A write at a place that is not known. -/
theorem write_unknown {s t : S} {r k high} {m m' : Mem} {p p' : Ptr} {l l' : List Cell} (e : s.smear r high = some t) (a : Holds Γ s (view m))
    (a' : Holds Γ s (view m')) (is : V.Is Γ (.ptr r k) (.ptr p)) (is' : V.Is Γ (.ptr r k) (.ptr p'))
    (room : p.off + l.length ≤ m.extent p.blk) (room' : p'.off + l'.length ≤ m'.extent p'.blk) :
    t.vars = s.vars ∧ Moves Γ s (view m) (view m') t (view (m.write p l)) (view (m'.write p' l')) (high = false → p = p' ∧ l = l') True := by
  obtain ⟨real, _, ⟨⟩, b, -⟩ := is
  obtain ⟨-, _, ⟨⟩, b', -⟩ := is'
  refine (smear_sound e real a a' (b ▸ changed_write m p l fun _ _ _ => trivial) (b' ▸ changed_write m' p' l' fun _ _ _ => trivial)).imp_right
    (·.mono (fun x z o => ?_) fun _ => id)
  obtain ⟨rfl, rfl⟩ := x z
  rw [← b]
  by_cases w : p.off ≤ o ∧ o < p.off + l.length
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le w.1
    exact .inl ((cell_written room (by omega)).trans (cell_written room' (by omega)).symm)
  · exact .inr ⟨((changed_write m p l fun _ x y => And.intro x y).cell _ o).resolve_right fun h => w h.2.2,
      ((changed_write m' p l fun _ x y => And.intro x y).cell _ o).resolve_right fun h => w h.2.2⟩

theorem add_fact {t : S} {x : Fact} {n n' : View} (a : Holds Γ t n) (a' : Holds Γ t n') (real : Γ.Real x.r) (low : x.v.isHigh = false)
    (is : ∃ y, decode (n.read (Γ.at x.r) x.off x.n) = some y ∧ x.v.Is Γ y) (is' : ∃ y, decode (n'.read (Γ.at x.r) x.off x.n) = some y ∧ x.v.Is Γ y) :
    Moves Γ t n n' { t with facts := x :: t.facts } n n' (n.read (Γ.at x.r) x.off x.n = n'.read (Γ.at x.r) x.off x.n) True :=
  have holds {n} (a : Holds Γ t n) is : Holds Γ { t with facts := x :: t.facts } n :=
    ⟨a.size, a.const, a.extent, a.apart, List.forall_mem_cons.2 ⟨⟨real, is⟩, a.facts⟩, List.forall_mem_cons.2 ⟨low, a.low⟩, a.after⟩
  ⟨holds a is, holds a' is', rfl, id, fun e z => .inr ⟨⟨e.cells, List.forall_mem_cons.2 ⟨z, e.facts⟩⟩, trivial⟩⟩

theorem encode_length {z y l} (h : encode z y = some l) : l.length = z := by
  cases y <;> simp only [encode, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  · subst h; simp
  all_goals obtain ⟨rfl, rfl⟩ := h; simp

theorem note_sound {E : Env} {t : S} {r k z a y y' l l'} {n n' : View} (h : Holds Γ t n) (h' : Holds Γ t n') (real : Γ.Real r)
    (is : V.Is Γ a y) (is' : V.Is Γ a y') (e : encode z y = some l) (e' : encode z y' = some l') (c : n.read (Γ.at r) k z = l) (c' : n'.read (Γ.at r) k z = l') :
    (note E r k z a t).vars = t.vars ∧ Moves Γ t n n' (note E r k z a t) n n' (a.isHigh = false → y = y') True := by
  have same : (a.isHigh = false → y = y') → a.isHigh = false → n.read (Γ.at r) k z = n'.read (Γ.at r) k z := fun u w => by
    cases u w; exact c.trans ((Option.some.inj (e.symm.trans e')).trans c'.symm)
  unfold note
  split
  · rename_i q off
    cases w : Nat.beq z 8
    · exact ⟨rfl, .refl h h'⟩
    obtain rfl := Nat.eq_of_beq_eq_true w
    have dec {n : View} {y l} (is : V.Is Γ (.ptr q off) y) (e : encode 8 y = some l) (c : n.read (Γ.at r) k 8 = l) :
        ∃ y, decode (n.read (Γ.at r) k 8) = some y ∧ V.Is Γ (.ptr q off) y := by
      have ⟨_, p, u, _⟩ := is
      subst u; cases e
      exact ⟨_, by rw [c]; simp [decode, List.range, List.range.loop], is⟩
    exact ⟨rfl, (add_fact (x := ⟨r, k, 8, _⟩) h h' real rfl (dec is e c) (dec is' e' c')).mono (same · rfl) fun _ => id⟩
  · rename_i x
    cases E.keep.elem k
    · exact ⟨rfl, .refl h h'⟩
    cases is; cases is'
    have dec {n : View} {l} (e : encode z (.int x) = some l) (c : n.read (Γ.at r) k z = l) :
        ∃ y, decode (n.read (Γ.at r) k z) = some y ∧ V.Is Γ (.k (x % 256 ^ z)) y := by
      rw [encode_int] at e; cases e
      exact ⟨_, by rw [c, decode_bytes, unle_le], rfl⟩
    exact ⟨rfl, (add_fact (x := ⟨r, k, z, _⟩) h h' real rfl (dec e c) (dec e' c')).mono (same · rfl) fun _ => id⟩
  · exact ⟨rfl, .refl h h'⟩

theorem read_written {m : Mem} {p : Ptr} {l : List Cell} (h : p.off + l.length ≤ m.extent p.blk) : (view (m.write p l)).read p.blk p.off l.length = l :=
  List.ext_getElem (by simp [View.read]) fun i h1 h2 => by
    simp only [View.read, view, List.getElem_map, List.getElem_range, cell_written h h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Within a range that has been written, only bytes of arguments are fixed. -/
theorem write_fixed {s t : S} {r off k h o i} (e : s.write r off k h = some t) (ho : t.obj r = some o) (hi : i < k) (z : o.fixed.testBit (off + i) = true) :
    ∃ j, r = .arg j := by
  unfold S.write at e
  split at e
  case h_2 => cases e
  rename_i x hx
  cases c : x.out && Nat.beq (x.fixed &&& span off k) 0 <;> simp only [c, Bool.cond_false, Bool.cond_true] at e
  · cases e
  simp only [Bool.and_eq_true] at c
  cases e
  rw [obj_set hx (out_not_glob hx c.1), ite_eq_left rfl] at ho
  cases ho
  have := beq_zero_bit c.2 (off + i)
  cases r
  · exact ⟨_, rfl⟩
  all_goals simp only [Nat.or_zero] at z; simp [z, testBit_span, hi] at this

theorem write_out {s t : S} {r off k h} (e : s.write r off k h = some t) : ∃ o, s.obj r = some o ∧ o.out = true := by
  unfold S.write at e
  split at e
  case h_2 => cases e
  rename_i x hx
  cases c : x.out
  · simp only [c, Bool.false_and, Bool.cond_false] at e; cases e
  · exact ⟨x, hx, c⟩

theorem back_sound {t : S} {d off f k} {n n' : View} (h : Holds Γ t n) (h' : Holds Γ t n') (real : Γ.Real d)
    (fixed : ∀ o i, t.obj d = some o → i < k → o.fixed.testBit (off + i) = true → ∃ j, d = .arg j)
    (c : ∀ r z, f = .ptr r (some z) → r ≠ d → ∀ i < k, n.cell (Γ.at d) (off + i) = n.cell (Γ.at r) (z + i) ∧ n'.cell (Γ.at d) (off + i) = n'.cell (Γ.at r) (z + i)) :
    (t.back d off f k).vars = t.vars ∧ Moves Γ t n n' (t.back d off f k) n n' True True := by
  unfold S.back
  split
  case h_2 => exact ⟨rfl, .refl h h'⟩
  rename_i r z o ho
  split
  case h_2 => exact ⟨rfl, .refl h h'⟩
  rename_i x hx
  by_cases ne : r = d <;> simp only [ne, decide_true, decide_false, Bool.cond_true, Bool.cond_false]
  · exact ⟨trivial, .refl h h'⟩
  by_cases ng : ∃ g, r = .glob g
  · obtain ⟨g, rfl⟩ := ng; exact ⟨rfl, .refl h h'⟩
  generalize hy : ({ x with high := without x.high (bits o.fixed off k <<< z) } : Obj) = y
  have set : ∀ r', (t.setObj r y).obj r' = if r' = r then some y else t.obj r' := fun r' => obj_set hx (fun g e => ng ⟨g, e⟩) (t.setObj r y).facts
  have facts : (t.setObj r y).facts = t.facts := by cases r <;> rfl
  have old : ∀ r' u, (t.setObj r y).obj r' = some u → ∃ w, t.obj r' = some w ∧ { w with high := u.high } = u := fun r' u e => by
    rw [set] at e
    split at e
    · rename_i q; cases e; exact ⟨x, q ▸ hx, by subst hy; rfl⟩
    · exact ⟨u, e, rfl⟩
  have holds {n} (a : Holds Γ t n) : Holds Γ (t.setObj r y) n :=
    ⟨a.size.trans (congrArg _ (set_top r y).symm), a.const, fun r' u e => let ⟨w, p, q⟩ := old r' u e; q ▸ a.extent r' w p,
      fun r1 r2 u e => let ⟨w, p, q⟩ := old r1 u e; q ▸ a.apart r1 r2 w p, facts ▸ a.facts, facts ▸ a.low,
      fun j u i e => let ⟨w, p, q⟩ := old (.arg j) u e; q ▸ a.after j w i p⟩
  have bad : Bad Γ t n n' → Bad Γ (t.setObj r y) n n' := fun ⟨j, u, i, e, re, b, w⟩ => by
    by_cases q : Ref.arg j = r
    · subst q; cases hx.symm.trans e
      exact ⟨j, y, i, (set (.arg j)).trans (ite_eq_left rfl), re, by subst hy; exact b, w⟩
    · exact ⟨j, u, i, (set (.arg j)).trans ((ite_eq_right q).trans e), re, b, w⟩
  refine ⟨set_vars .., holds h, holds h', set_top .., bad, fun e _ => (Classical.em (Bad Γ t n n')).imp bad fun nb =>
    ⟨⟨fun r' u i p re w => ?_, facts ▸ e.facts⟩, trivial⟩⟩
  rw [set] at p
  split at p
  case isFalse => exact e.cells r' u i p re w
  rename_i q
  subst q; cases p; subst hy
  cases b : (bits o.fixed off k <<< z).testBit i
  · exact e.cells r' x i hx re fun u => w (u.imp_left fun u => by simp [testBit_without, u, b])
  simp only [Nat.testBit_shiftLeft, testBit_bits, Bool.and_eq_true, decide_eq_true_eq] at b
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le b.1
  rw [Nat.add_sub_cancel_left] at b
  obtain ⟨j, rfl⟩ := fixed o a ho b.2.1 b.2.2
  obtain ⟨u, u'⟩ := c r' z rfl ne a b.2.1
  rw [← u, ← u']
  exact Classical.byContradiction fun x => nb ⟨j, o, _, ho, real, b.2.2, x⟩

theorem level_bit {a : V} {z i} (hi : i < z) (h : (bif a.isHigh then ones z else 0).testBit i = false) : a.isHigh = false := by
  cases e : a.isHigh
  · rfl
  · simp [e, testBit_ones, hi] at h

theorem set_vals {l : List V} {v : Array Val} {x a y} (h : Vals Γ l v.toList) (is : V.Is Γ a y) : Vals Γ (l.set x a) (v.setIfInBounds x y).toList :=
  ⟨by simp [h.1], fun i b z u w => by
    simp only [Array.toList_setIfInBounds, List.getElem?_set] at u w
    split at u
    · split at u <;> cases u
      rename_i e _
      simp only [e, ite_true, Option.ite_none_right_eq_some, Option.some.injEq] at w
      exact w.2 ▸ is
    · rename_i e; rw [ite_eq_right e] at w; exact h.2 i b z u w⟩

theorem set_same {l : List V} {v v' : Array Val} {x a y y'} (b : Vals Γ l v.toList) (b' : Vals Γ l v'.toList) (h : Same l v.toList v'.toList)
    (e : V.isHigh a = false → y = y') : Same (l.set x a) (v.setIfInBounds x y).toList (v'.setIfInBounds x y').toList := fun i c u z => by
  simp only [Array.toList_setIfInBounds, List.getElem?_set, ← b.1, ← b'.1] at u ⊢
  split
  · rename_i q
    simp only [q, ite_true, Option.ite_none_right_eq_some, Option.some.injEq] at u
    rw [e (u.2 ▸ z)]
  · rename_i q; rw [ite_eq_right q] at u; exact h i c u z

theorem acted_did {E : Env} {c l s r t x x' v m v' m' e w n e' w' n'} (hd : E.data ≤ Γ.data) (h : act E c l s = some (r, t))
    (b : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (a : Vals Γ l x) (a' : Vals Γ l x') (q : Did v m c x e w n) (q' : Did v' m' c x' e' w' n') :
    Acted Γ s ⟨v, m⟩ ⟨v', m'⟩ (Same l x x') r t e e' ⟨w, n⟩ ⟨w', n'⟩ := by
  cases q with
  | unset | num | fn => cases a.of_nil; cases q'; cases h; exact still b (by trivial) (by trivial) fun _ _ _ _ => rfl
  | brk | cont => cases a.of_nil; cases q'; cases h; exact ⟨rfl, rfl, Steps.refl b⟩
  | @glob g =>
    cases a.of_nil; cases q'
    cases z : Nat.blt g E.data <;> simp only [act, z, Bool.cond_false, Bool.cond_true] at h <;> cases h
    have lt : g < Γ.data := Nat.lt_of_lt_of_le (Nat.blt_eq ▸ z) hd
    exact still b ⟨lt, _, rfl, rfl, fun _ e => Option.some.inj e⟩ ⟨lt, _, rfl, rfl, fun _ e => Option.some.inj e⟩ fun _ _ _ _ => by
      rw [show m.extent g = m'.extent g from (b.one.const g lt).2.trans (b.two.const g lt).2.symm]
  | @get i y u =>
    cases a.of_nil
    cases q' with | get u' =>
    obtain ⟨z, hz, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    exact still b (b.vars.2 i z _ hz (by simpa using u)) (b.vars'.2 i z _ hz (by simpa using u')) fun _ k _ lo => by
      have := k i z hz lo
      simp only [Array.getElem?_toList, u, u'] at this
      exact Option.some.inj this
  | ret =>
    obtain ⟨z, _, rfl, is, a⟩ := a.of_cons
    cases a.of_nil; cases q'; cases h
    exact ⟨⟨_, rfl, is⟩, ⟨_, rfl, a'.head⟩, (Steps.refl b).mono id fun k _ lo => by rw [k.head lo]⟩
  | set =>
    obtain ⟨z, _, rfl, is, a⟩ := a.of_cons
    cases a.of_nil; cases q'; cases h
    exact ⟨⟨_, rfl, .cons is .nil⟩, ⟨_, rfl, .cons a'.head .nil⟩,
      ⟨⟨b.one.1, b.one.2, b.one.3, b.one.4, b.one.5, b.one.6, b.one.7⟩, ⟨b.two.1, b.two.2, b.two.3, b.two.4, b.two.5, b.two.6, b.two.7⟩, rfl, id,
        fun e k => .inr ⟨⟨e.1, e.2⟩, set_same b.vars b.vars' k.1 k.2.head, k.2⟩⟩, set_vals b.vars is, set_vals b.vars' a'.head⟩
  | cast =>
    obtain ⟨z, _, rfl, is, a⟩ := a.of_cons
    cases a.of_nil; cases q'; cases h
    have is' := a'.head
    split
    · cases is; cases is'; exact still b rfl rfl fun _ _ _ _ => rfl
    · exact still b either_is either_is fun _ _ k lo => by cases k.head (either_low lo).1; rfl
  | @load k _ p _ u =>
    obtain ⟨z, _, rfl, is, a⟩ := a.of_cons
    cases a.of_nil
    cases q' with | load u' =>
    cases h
    refine still b (load_is b.one is u) (load_is b.two a'.head u') fun e _ x lo => ?_
    cases k with
    | zero => exact Option.some.inj (u.symm.trans u')
    | succ k =>
      have : z.isHigh = false := by
        cases z <;> first | rfl | exact absurd (beq_zero_bit (level_low lo) 0) (by rw [S.mask, testBit_ones]; simp; nofun)
      cases x.head this
      have : m.read p (k + 1) = m'.read p (k + 1) := load_same b.one e is lo
      rw [this, u'] at u; exact (Option.some.inj u).symm
  | alloca => unfold act at h; split at h <;> first | contradiction | cases h
  | bin u =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    cases a.of_nil
    cases q' with | bin u' =>
    have is' := a'.head
    have iz' := a'.tail.head
    simp only [act] at h
    split at h
    · cases is; cases iz; cases is'; cases iz'
      rw [u] at h u'; cases h; cases u'
      exact still b rfl rfl fun _ _ _ _ => rfl
    · cases h
      exact still b either_is either_is fun _ _ k lo => by
        cases k.head (either_low lo).1; cases k.tail.head (either_low lo).2; rw [u] at u'; cases u'; rfl
  | step =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    cases a.of_nil; cases q'; cases h
    have is' := a'.head
    have iz' := a'.tail.head
    split
    · cases iz; cases iz'
      have mv {p : Ptr} {r k} (f : Nat → Nat) (u : V.Is Γ (.ptr r (some k)) (.ptr p)) : V.Is Γ (.ptr r (some (f k))) (.ptr { p with off := f p.off }) := by
        obtain ⟨re, _, ⟨⟩, u, o⟩ := u
        exact ⟨re, _, rfl, u, fun _ e => by cases e; rw [o k rfl]⟩
      exact still b (mv (fun k => (k + _ * _ : Int).toNat) is) (mv (fun k => (k + _ * _ : Int).toNat) is') fun _ _ k _ => by cases k.head rfl; rfl
    · cases c : z.isHigh
      · obtain ⟨re, _, ⟨⟩, u, -⟩ := is
        obtain ⟨-, _, ⟨⟩, u', -⟩ := is'
        exact still b ⟨re, _, rfl, u, nofun⟩ ⟨re, _, rfl, u', nofun⟩ fun _ _ k _ => by cases k.head rfl; cases k.tail.head c; rfl
      · exact still b trivial trivial nofun
    · exact still b either_is either_is fun _ _ k lo => by cases k.head (either_low lo).1; cases k.tail.head (either_low lo).2; rfl
  | narrow =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    cases a.of_nil; cases q'; cases h
    cases c : z.isHigh
    · cases y
      case ptr =>
        have mv {p : Ptr} {i j r o} (u : V.Is Γ (.ptr r o) (.ptr p)) : V.Is Γ (.ptr r o) (.ptr { p with lo := i, hi := j }) :=
          let ⟨re, _, e, u⟩ := u; ⟨re, _, rfl, by cases e; exact u⟩
        exact still b (mv is) (mv a'.head) fun _ _ k lo => by cases k.head lo; cases k.tail.head c; rfl
      all_goals exact still b trivial trivial fun _ _ k lo => by cases k.head (by first | rfl | exact lo); cases k.tail.head c; rfl
    · exact still b trivial trivial nofun
  | store u room =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    cases a.of_nil
    cases q' with | store u' room' =>
    have is' := a'.head
    have iz' := a'.tail.head
    simp only [act] at h
    split at h
    · obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_known ht b.one b.two is is' (encode_length u) (encode_length u') room room'
      obtain ⟨re, _, ⟨⟩, p, o⟩ := is
      obtain ⟨-, _, ⟨⟩, p', o'⟩ := is'
      have c := read_written room
      have c' := read_written room'
      rw [p, o _ rfl, encode_length u] at c
      rw [p', o' _ rfl, encode_length u'] at c'
      obtain ⟨vars', nt⟩ := note_sound (E := E) mv.one mv.two re iz iz' u u' c c'
      refine acted b (vars'.trans vars) iz iz' (((mv.mono (fun k i hi lo => ?_) fun _ => id).trans nt fun k _ => k.2.tail.head).mono id fun k _ => k.2.tail.head)
      cases k.2.tail.head (level_bit hi lo); rw [u] at u'; cases u'; rfl
    · obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_unknown ht b.one b.two is is' room room'
      refine acted b vars iz iz' (mv.mono (fun k lo => ?_) fun k _ => k.2.tail.head)
      cases k.2.head rfl; cases k.2.tail.head lo; rw [u] at u'; cases u'; exact ⟨rfl, rfl⟩
    · cases h
  | @copy _ _ _ _ d f k room =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    obtain ⟨g, _, rfl, ig, a⟩ := a.of_cons
    cases a.of_nil
    cases q' with | @copy _ _ _ _ d' f' k' room' =>
    have is' := a'.head
    have iz' := a'.tail.head
    have ig' := a'.tail.tail.head
    rw [← Mem.length_read m f k] at room
    rw [← Mem.length_read m' f' k'] at room'
    simp only [act] at h
    split at h
    · cases ig; cases ig'
      rename_i r off _ _
      obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_known ht b.one b.two is is' (Mem.length_read ..) (Mem.length_read ..) room room'
      obtain ⟨o, ho, out⟩ := write_out ht
      have copied {m : Mem} {d f : Ptr} (hm : Holds Γ s (view m)) (is : V.Is Γ (.ptr r (some off)) (.ptr d)) (iz : V.Is Γ z (.ptr f))
          (room : d.off + (m.read f k).length ≤ m.extent d.blk) r' j (e : z = .ptr r' (some j)) (ne : r' ≠ r) i (hi : i < k) :
          (view (m.write d (m.read f k))).cell (Γ.at r) (off + i) = (view (m.write d (m.read f k))).cell (Γ.at r') (j + i) := by
        subst e
        obtain ⟨re, _, ⟨⟩, p, u⟩ := is
        obtain ⟨re', _, ⟨⟩, p', u'⟩ := iz
        rw [Changed.other (W := fun _ => True) (p ▸ changed_write m d _ fun _ _ _ => trivial) hm ho out re re' ne, ← p, ← u _ rfl, ← p', ← u' _ rfl]
        exact (cell_written room (by simpa using hi)).trans (by simp [Mem.read, hi, view])
      obtain ⟨vars', bk⟩ := back_sound (f := z) mv.one mv.two is.1 (fun _ _ => write_fixed ht) fun r' j e ne i hi =>
        ⟨copied b.one is iz room r' j e ne i hi, copied b.two is' iz' room' r' j e ne i hi⟩
      refine acted b (vars'.trans vars) is is' (((mv.given fun e x i hi lo => ?_).trans bk fun _ _ => trivial).mono id fun x _ => x.2.head)
      have : z.isHigh = false := by
        cases z <;> first | rfl | simp [S.mask, testBit_ones, hi] at lo
      cases x.2.tail.head this
      simpa [Mem.read, hi, view] using mask_sound e iz hi lo
    · obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_unknown ht b.one b.two is is' room room'
      refine acted b vars is is' ((mv.given fun e x lo => ?_).mono id fun x _ => x.2.head)
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at lo
      have : z.isHigh = false := by
        cases z <;> first | rfl | simp [S.calm] at lo
      cases x.2.head rfl; cases x.2.tail.head this; cases x.2.tail.tail.head lo.1
      exact ⟨rfl, by simp only [Mem.read]; exact congrArg (fun c => (List.range k).map fun i => c (f.off + i)) (calm_sound e iz lo.2)⟩
    · cases h
  | @fill _ _ _ d f k room =>
    obtain ⟨y, _, rfl, is, a⟩ := a.of_cons
    obtain ⟨z, _, rfl, iz, a⟩ := a.of_cons
    obtain ⟨g, _, rfl, ig, a⟩ := a.of_cons
    cases a.of_nil
    cases q' with | @fill _ _ _ d' f' k' room' =>
    have is' := a'.head
    have ig' := a'.tail.tail.head
    rw [← List.length_replicate (n := k) (a := Cell.byte (UInt8.ofNat f))] at room
    rw [← List.length_replicate (n := k') (a := Cell.byte (UInt8.ofNat f'))] at room'
    simp only [act] at h
    split at h
    · cases ig; cases ig'
      obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_known ht b.one b.two is is' List.length_replicate List.length_replicate room room'
      refine acted b vars is is' (mv.mono (fun x i hi lo => ?_) fun x _ => x.2.head)
      cases x.2.tail.head (level_bit hi lo); rfl
    · obtain ⟨t, ht, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vars, mv⟩ := write_unknown ht b.one b.two is is' room room'
      refine acted b vars is is' (mv.mono (fun x lo => ?_) fun x _ => x.2.head)
      simp only [Bool.or_eq_false_iff] at lo
      cases x.2.head rfl; cases x.2.tail.head lo.2; cases x.2.tail.tail.head lo.1
      exact ⟨rfl, rfl⟩
    · cases h
  | apart => cases q'; cases h; exact still b trivial trivial fun _ _ _ _ => rfl

theorem act_sound {E : Env} {c l s r t x x' v m v' m' e w n k e' w' n' k'} (hd : E.data ≤ Γ.data) (h : act E c l s = some (r, t))
    (b : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (a : Vals Γ l x) (a' : Vals Γ l x')
    (q : action c x ⟨v, m, []⟩ = some (e, ⟨w, n, k⟩)) (q' : action c x' ⟨v', m', []⟩ = some (e', ⟨w', n', k'⟩)) :
    turns k = [] ∧ turns k' = [] ∧ r.Is Γ (e.map ([·])) ∧ r.Is Γ (e'.map ([·])) ∧
      Steps Γ s ⟨v, m⟩ ⟨v', m'⟩ t ⟨w, n⟩ ⟨w', n'⟩ (Same l x x') (r.Same (e.map ([·])) (e'.map ([·]))) :=
  ⟨(did q).1, (did q').1, acted_did hd h b a a' (did q).2 (did q').2⟩

end PQ.Left
