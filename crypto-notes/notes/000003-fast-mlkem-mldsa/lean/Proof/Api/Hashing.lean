import Proof.Api.Init
/-! # Initialization, absorbing and squeezing through the public functions -/
namespace PQ.Api
open NistP.Edge Sha3 Spec.Keccak

variable {m m' : Mem} {h p : Ptr} {n al : Nat}

/-- Only the object at `h` has changed. -/
def Near (h : Ptr) (m m' : Mem) : Prop :=
  (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨ b = h.blk ∧ h.off ≤ o ∧ o < h.off + 256

theorem Near.trans {m''} (a : Near h m m') (b : Near h m' m'') : Near h m m'' :=
  ⟨fun x => (b.1 x).trans (a.1 x), fun x o => (b.2 x o).elim (fun e => e ▸ a.2 x o) .inr⟩

theorem Near.room (a : Near h m m') : m'.ok p n al = m.ok p n al ∧ m'.room p n al = m.room p n al := by
  have := a.1 p.blk
  simp only [Mem.room, Mem.ok, form] at this ⊢
  cases e : m[p.blk]? <;> cases e' : m'[p.blk]? <;> simp_all [Block.aligned]

theorem Near.read (a : Near h m m') (k : h.apart 256 p n = true) : m'.read p n = m.read p n :=
  List.map_congr_left fun i hi => (a.2 _ _).resolve_right (by simp [Ptr.apart] at k hi; omega)

theorem Near.loaded {P : Program} (a : Near h m m') (w : m.room h 256 64 = true) (l : P.Loaded m) : P.Loaded m' := fun g d hd => by
  have e := l g d hd
  have ne : g ≠ h.blk := by rintro rfl; simp [Mem.room, e] at w
  have f := a.1 g
  have c o := (a.2 g o).resolve_right fun x => ne x.1
  simp only [form, Mem.cell, e] at f c
  cases e' : m'[g]? with
  | none => simp [e'] at f
  | some x =>
    obtain ⟨cells, _, _, _, _⟩ := x
    simp only [e', Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.bind_some] at f c
    obtain ⟨s, rfl, rfl, rfl, f⟩ := f
    obtain rfl : cells = _ := Array.ext s fun i x y => by simpa only [Array.getElem?_eq_getElem x, Array.getElem?_eq_getElem y, Option.getD_some] using c i
    simpa using f

/-- The object at `h` has the state `s`, the counters `c` and the number `cpu`. -/
def Object (m : Mem) (h : Ptr) (cpu : Nat) (s c : Bytes) : Prop :=
  m.read (plus h 0) 200 = cells s ∧ m.read (plus h 204) 16 = cells c ∧ m.read (plus h 200) 4 = bytes (le 4 cpu)

theorem plain_read {l : List Cell} (e : m.read p n = l) (b : ∀ x ∈ l, plainCell x) {k} (hk : k < n) : plainCell (m.cell p.blk (p.off + k)) :=
  b _ (e ▸ List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

theorem plain_cells (b : Bytes) : ∀ x ∈ cells b, plainCell x := fun _ hx => let ⟨_, _, e⟩ := List.mem_map.1 hx; .inr ⟨_, e.symm⟩

theorem Object.plain {cpu s c} (o : Object m h cpu s c) {k} (hk : k < 220) : plainCell (m.cell h.blk (h.off + k)) := by
  by_cases a : k < 200
  · exact plain_read o.1 (plain_cells s) a
  by_cases b : k < 204
  · have := plain_read o.2.2 (fun _ hx => let ⟨_, _, e⟩ := List.mem_map.1 hx; .inr ⟨_, e.symm⟩) (show k - 200 < 4 by omega)
    simp only [plus] at this; rwa [show h.off + 200 + (k - 200) = h.off + k by omega] at this
  · have := plain_read o.2.1 (plain_cells c) (show k - 204 < 16 by omega)
    simp only [plus] at this; rwa [show h.off + 204 + (k - 204) = h.off + k by omega] at this

theorem smaller (w : m.room h 256 64 = true) : m.ok h 220 8 = true ∧ m.room h 220 8 = true := by
  simp only [Mem.room_iff, Mem.ok_iff] at w ⊢
  have := Mem.aligned_of m (al' := 8) w.1.2.2.2.2 rfl rfl rfl
  refine ⟨?_, ?_, w.2⟩ <;> exact ⟨w.1.1, w.1.2.1, by omega, w.1.2.2.2.1, this⟩

def word (n : Nat) : Bytes := (le 8 n).map (·.toBitVec)

theorem little_word (hn : n < 2 ^ 64) : little (word n) = n := by
  have (l : List UInt8) : little (l.map (·.toBitVec)) = unle l := by induction l <;> simp_all [little, unle]
  rw [word, this, unle_le, Nat.mod_eq_of_lt hn]

theorem nulled (g a) : Nulled g a a := ⟨rfl, fun _ => .inl rfl⟩

variable {A : Arch} {B : Below} {cpu : Nat} {Is : Sha3.Object} {k s c}

/-- The tag lies in no span of results. -/
theorem tag_kept {g : Sig} {x : Param} {y : Param} {v} (e : g.params = [object, x, y]) (k : h.apart 256 p n = true)
    (hx : ∀ i l j pub, x = .buffer n 1 i l j pub → ∀ s ∈ l ++ j, s = (0, n)) (sx : ∃ i l j pub, x = .buffer n 1 i l j pub)
    (f : ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes [.ptr h, .ptr p, .int v] b o ∧ plainCell (m'.cell b o)) :
    m'.read (plus h 200) 4 = m.read (plus h 200) 4 := List.map_congr_left fun i hi => (f _ _).resolve_right <| by
  rintro ⟨⟨_, _, _, _, _, _, q, s, mem, hs, a, b, c⟩, -⟩
  obtain ⟨_, _, _, _, rfl⟩ := sx
  simp only [e, object, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq, Val.ptr.injEq, reduceCtorEq,
    and_false, List.not_mem_nil, or_false, plus, List.mem_range, Ptr.apart] at mem a b c hi k
  rcases mem with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩
  · simp at hs; rcases hs with rfl | rfl <;> omega
  · cases hx _ _ _ _ rfl s hs; simp at k; omega

theorem absorb (hA : Exposes A (Sha3.api Is)) (hB : Offers A B cpu (Sha3.api Is)) (hc : cpu < 2 ^ 32) (hk : k ∈ kinds) {M N : Bytes}
    (hn : N.length < 2 ^ 64) (l : B.P.Loaded m) (w : m.room h 256 64 = true) (r : m.ok p N.length 1 = true) (ap : h.apart 256 p N.length = true)
    (hN : m.read p N.length = cells N) (o : Object m h cpu s c) (is : Is k M none [s, c]) :
    ∃ m' l s' c', Runs A B "fastpq_sha3_absorb" [.ptr h, .ptr p, .int N.length] m .unset m' l ∧ Near h m m' ∧ Object m' h cpu s' c' ∧
      Is k (M ++ N) none [s', c'] := by
  let g : Sig := { a64 := false, params := [object, .input N.length, .word true] }
  have like : Like (absorbing Is).sig g := ⟨rfl, rfl, by simp [absorbing, g, isFree, object, Param.free]; exact ⟨_, rfl⟩⟩
  have api : Sha3.api Is (A.target cpu) ("fastpq_sha3_absorb" ++ "_" ++ A.target cpu) (absorbing Is) := .inl ⟨rfl, rfl⟩
  obtain ⟨_, run⟩ := (hA B cpu _ _ g hc api like).1 (hB _ _ api g like)
  obtain ⟨r', m', l', runs, -, ⟨-, gives, -, forms, frame⟩, -⟩ := run m [.ptr h, .ptr p, .int N.length] [s, c, N, word N.length] _
    ⟨l, ⟨rfl, [[⟨h, 220, 8, true⟩], [⟨p, N.length, 1, false⟩], []], by simp [g, object, Param.input, Param.areas, hn], by simp [widen, smaller w, r],
        by simp [Ptr.apart] at ap ⊢; omega⟩,
      by rintro _ _ _ _ _ _ q mem j hj
         simp only [g, object, Param.input, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq, Val.ptr.injEq,
           reduceCtorEq, false_and, List.not_mem_nil, or_false] at mem
         rcases mem with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩
         · exact o.plain hj
         · exact plain_read hN (plain_cells N) hj,
      by simp only [Sig.inCells, g, object, Param.input, List.zip_cons_cons, List.flatMap_cons, List.map_cons, spanCells, o.1, o.2.1]
         simp [plus, hN, encode_int, word, cells, bytes],
      ⟨k, hk, M, is⟩, little_word hn⟩
    ⟨h, rfl, by rw [o.2.2, encode_int]⟩ (nulled ..)
  obtain ⟨outs, post, out, -⟩ | ⟨e, -⟩ := gives
  · match outs, (congrArg List.length out).trans (List.length_map ..), out with
    | [s', c'], _, out =>
      simp only [Sig.outCells, g, object, Param.input, List.zip_cons_cons, List.flatMap_cons, List.map_cons, spanCells] at out
      simp only [List.map_nil, List.zip_nil_left, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false,
        List.cons.injEq, and_true] at out
      refine ⟨m', l', s', c', runs, ⟨forms, fun b x => (frame b x).imp_right ?_⟩,
        ⟨out.1, out.2, (tag_kept rfl ap (by rintro _ _ _ _ ⟨⟩; nofun) ⟨_, _, _, _, rfl⟩ frame).trans o.2.2⟩, post k hk M is⟩
      rintro ⟨⟨_, _, _, _, _, _, q, s, mem, hs, a⟩, -⟩
      simp only [g, object, Param.input, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq, Val.ptr.injEq,
        reduceCtorEq, false_and, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩
      · simp at hs; rcases hs with rfl | rfl <;> omega
      · cases hs
  · cases e

theorem squeeze (hA : Exposes A (Sha3.api Is)) (hB : Offers A B cpu (Sha3.api Is)) (hc : cpu < 2 ^ 32) (hk : k ∈ kinds) {M : Bytes}
    (hn : n < 2 ^ 64) (l : B.P.Loaded m) (w : m.room h 256 64 = true) (r : m.room p n 1 = true) (ap : h.apart 256 p n = true)
    (pl : ∀ j < n, plainCell (m.cell p.blk (p.off + j))) (o : Object m h cpu s c) (is : Is k M none [s, c]) :
    ∃ m' l, Runs A B "fastpq_sha3_squeeze" [.ptr h, .ptr p, .int n] m .unset m' l ∧
      m'.read p n = cells (output k M n) := by
  have like : Like (squeezing Is n).sig (squeezing Is n).sig := ⟨rfl, rfl, by simp [squeezing, isFree, object, Param.output]⟩
  have api : Sha3.api Is (A.target cpu) ("fastpq_sha3_squeeze" ++ "_" ++ A.target cpu) (squeezing Is n) := .inr ⟨rfl, n, hn, rfl⟩
  obtain ⟨_, run⟩ := (hA B cpu _ _ _ hc api like).1 (hB _ _ api _ like)
  obtain ⟨r', m', l', runs, -, ⟨-, gives, -⟩, -⟩ := run m [.ptr h, .ptr p, .int n] [s, c] _
    ⟨l, ⟨rfl, [[⟨h, 220, 8, true⟩], [⟨p, n, 1, true⟩], []], by simp [squeezing, object, Param.output, Param.areas],
        by simp [widen, smaller w, r, ((Mem.room_iff ..).1 r).1], by simp [Ptr.apart] at ap ⊢; omega⟩,
      by rintro _ _ _ _ _ _ q mem j hj
         simp only [squeezing, object, Param.output, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq,
           Val.ptr.injEq, reduceCtorEq, false_and, List.not_mem_nil, or_false] at mem
         rcases mem with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩
         · exact o.plain hj
         · exact pl j hj,
      by simp only [Sig.inCells, squeezing, object, Param.output, List.zip_cons_cons, List.flatMap_cons, List.map_cons, spanCells, o.1, o.2.1]
         simp,
      k, hk, M, none, is⟩
    ⟨h, rfl, by rw [o.2.2, encode_int]⟩ (nulled ..)
  obtain ⟨outs, post, out, -⟩ | ⟨e, -⟩ := gives
  · match outs, (congrArg List.length out).trans (List.length_map ..), out with
    | [s', c', x], _, out =>
      have := (post k hk M none is).2
      refine ⟨m', l', runs, ?_⟩
      rw [Option.getD_none, Nat.zero_add, List.drop_zero] at this
      exact (congrArg (·[2]!) out).trans (congrArg cells this)
  · cases e

theorem hashes {A} (h : ∀ Is, Exposes A (Sha3.api Is)) :
    ∀ B cpu Is, cpu < 2 ^ 32 → Proper Is → Offers A B cpu (Sha3.api Is) → Hashes A B cpu Text.init := by
  rintro B cpu Is hc ⟨new, -⟩ hB e he m p a b o M N n hM hN hn ⟨ld, ⟨-, l, q, ok, ap⟩, pl, ins, -⟩
  simp [taking, Param.scratch, Param.input, Param.output, Param.areas] at q
  subst q
  simp [widen] at ok ap
  simp [taking, Sig.inCells, Param.scratch, Param.input, Param.output, spanCells, plus] at ins
  have w := ok.1.2
  have hk := (List.of_mem_zip he).2
  have n1 : Near p m (m.write p (bytes (image cpu e.2))) := ⟨fun b => Mem.shape_write .., fun b o => (frame m p _ b o).imp_right fun x => length_image cpu e.2 ▸ x.1⟩
  obtain ⟨m2, l2, s2, c2, r2, n2, o2, i2⟩ := absorb (h Is) hB hc hk hM (n1.loaded w ld) (n1.room.2 ▸ w) (n1.room.1 ▸ ok.2.1) ap.1.1
    ((n1.read ap.1.1).trans ins.1) (read_image w) (new _ hk)
  have n2 := n1.trans n2
  obtain ⟨m3, l3, s3, c3, r3, n3, o3, i3⟩ := absorb (h Is) hB hc hk hN (n2.loaded w ld) (n2.room.2 ▸ w) (n2.room.1 ▸ ok.2.2.1) ap.1.2.1
    ((n2.read ap.1.2.1).trans ins.2) o2 i2
  have n3 := n2.trans n3
  obtain ⟨m4, l4, r4, out⟩ := squeeze (h Is) hB hc hk hn (n3.loaded w ld) (n3.room.2 ▸ w) (n3.room.2 ▸ ok.2.2.2.2) ap.1.2.2
    (fun _ => plain_read (n3.read ap.1.2.2) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact pl _ _ _ _ _ _ o (.tail _ (.tail _ (.tail _ (.head _)))) j (List.mem_range.1 hj)) o3 i3
  exact ⟨_, m2, m3, m4, _, l2, l3, l4, init_runs he cpu w, r2, r3, r4, out⟩

end PQ.Api
