import NistP.GoSmall.Seam.Both
/-! # Signatures in DER -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes arm b : Bool}

def listOf (l : List Trace.Arg) : Given := { content := .items l, unit := 1, size := some (l.length * 1), slice := some (some l.length) }
/-- n zeros, over which the results from f on are written. -/
def zerosAt (f n : ℕ) : Given := { listOf (.replicate n (.const 0)) with back := some (f, .each) }
def bytesOf (a : ℕ) : Given := { content := .bytes (.dat a), unit := 1, slice := some none }

theorem holds_of {m : Edge.Mem} {a : At} {lo hi} {l : List ℕ} (ok : m.ok ⟨a.1, lo, hi, a.2⟩ l.length 1 = true) (x : Lies (held m) a 1 l) : m.Holds ⟨a.1, lo, hi, a.2 + 0⟩ (l.map .ofNat) := by
  refine ⟨by simpa using ok, List.ext_getElem (by simp [Edge.Mem.read]) fun i _ hi => ?_⟩
  simp only [List.length_map] at hi
  simpa [Edge.Mem.read, At.plus] using held_byte.1 (x i _ (List.getElem?_eq_getElem hi) 0 one_pos)

theorem lookup_filled (f : ℕ) (v : ℕ → Data) (rest : List (ℕ × Data)) : ∀ (n j : ℕ) (l : List ℕ), l.length = n → ∀ i,
    ((l.zipIdx j).map (fun x => (f + x.2, v x.1)) ++ rest).lookup i = if f + j ≤ i ∧ i < f + j + n then some (v (l.getD (i - (f + j)) 0)) else rest.lookup i
  | 0, _, [], _, i => by simp
  | n + 1, j, a :: l, e, i => by
    rw [List.zipIdx_cons, List.map_cons, List.cons_append, List.lookup_cons]
    by_cases c : i = f + j
    · simp [c]
    · rw [show (i == f + j) = false by simpa using c, lookup_filled f v rest n (j + 1) l (by simpa using e)]
      by_cases d : f + (j + 1) ≤ i ∧ i < f + (j + 1) + n
      · rw [if_pos d, if_pos (by omega), show i - (f + j) = i - (f + (j + 1)) + 1 by omega]; rfl
      · rw [if_neg d, if_neg (by omega)]

theorem fills {T Φ k} {s : St (impl h lanes)} {e : Entry} {f n g y} (run : RunsText T Φ k s e [zerosAt f n, g] (some (f + n))) (p : g.pointer = true) (u : g.unit = 1) (o : g.off = 0) (nb : g.back = none)
    (l : g.length s.env = some (g.elements s.env).length) (z : g.bytes s.env = (g.elements s.env).length) (n0 : n < 2 ^ 64)
    (w : Words.Der.Fills e.program (key e.decl.name e.static []) n ((g.elements s.env).map .ofNat) y) :
    ∃ t : St (impl h lanes), Φ k s = some t ∧ t.mem = s.mem ∧ (∀ j < n + 1, t.env (f + j) = Data.num ((filledWords n y).getD j 0).toNat) ∧ ∀ i < f, t.env i = s.env i := by
  obtain ⟨X, m, L, -, -, laid, ok, fin⟩ := run
  have el : (zerosAt f n).elements s.env = .replicate n 0 := by simp [zerosAt, listOf, Given.elements, value, Data.number]
  have by0 : (zerosAt f n).bytes s.env = n := by simp [zerosAt, listOf, Given.bytes]
  obtain ⟨a1, a2, a3⟩ := ok 0 _ rfl rfl
  obtain ⟨b1, -, b3⟩ := ok 1 _ rfl p
  have wr := laid.written 0 _ rfl rfl rfl
  have ap := (wr.2 1 g rfl p (by decide)).resolve_left fun x => nomatch x.1
  rw [by0] at a1 wr ap; rw [z] at b1 ap; rw [u] at b1
  have s0 : (L.object 0).2 + n ≤ m.extent (L.object 0).1 := by have := (Edge.Mem.ok_iff ..).1 a1; simp only at this; omega
  have ly : (y ++ zeros (n - y.length)).length = n := by have := w.1; simp [zeros]; omega
  have ran := w.2 X m ⟨(L.object 0).1, L.low 0, L.high 0, (L.object 0).2 + 0⟩ ⟨(L.object 1).1, L.low 1, L.high 1, (L.object 1).2 + 0⟩
    ⟨by have := holds_of (l := .replicate n 0) (by rw [List.length_replicate]; exact a1) (el ▸ laid.data 0 _ rfl); simpa [zeros] using this, by simpa [zeros, zerosAt, listOf] using a3 n (by simp [zerosAt, listOf, Given.length])⟩
    (a2 (by simp [zerosAt])) ⟨holds_of b1 (u ▸ laid.data 1 g rfl), by simpa [u, o] using b3 _ l⟩
    (by simp only [Apart] at ap; simp only [Edge.Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, List.length_map]; omega)
  have cell (b o) := Edge.Mem.cell_write m ⟨(L.object 0).1, L.low 0, L.high 0, (L.object 0).2 + 0⟩ (Edge.bytes (y ++ zeros (n - y.length))) b o
  simp only [Edge.bytes, List.length_map, ly, Nat.add_zero] at cell
  refine ⟨_, fin _ _ (by simpa [passed, List.zipIdx_cons, p, o, show (zerosAt f n).pointer = true from rfl, show (zerosAt f n).off = 0 from rfl] using ran) fun b _ o => ?_, funext fun c => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · simp only [Edge.bytes]
    rw [cell]
    split
    · rename_i c
      exact .inl ⟨0, _, rfl, .inr ⟨rfl, o - (L.object 0).2, by rw [by0]; omega, Prod.ext c.1 (by simp only [At.plus]; omega)⟩⟩
    · exact .inr rfl
  · simp only [after]
    split
    · rename_i lc
      rw [← laid.cell lc]
      refine congrArg _ (peek_congr fun j hj => ?_)
      have := wr.1 c lc
      simp only [held, Edge.bytes, cell, At.plus]
      rw [if_neg (by simp only [Apart] at this; omega)]
    · rfl
  all_goals simp only [after, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, Given.results, nb, List.append_nil, show (zerosAt f n).back = some (f, .each) from rfl, by0, show (zerosAt f n).unit = 1 from rfl, Nat.div_one]
  all_goals rw [lookup_filled f Data.num _ n 0 _ (by simp)]
  · split
    · rename_i c
      have jn : j < n := by omega
      simp only [Option.getD_some, Nat.add_zero, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range jn, Option.map_some, peek, held, Edge.bytes, cell, At.plus, Nat.one_mul]
      have jl : j < (y ++ zeros (n - y.length)).length := ly.symm ▸ jn
      rw [if_pos ⟨trivial, by omega, by omega, by omega⟩, filledWords, List.getElem?_append_left (l₁ := byteWords _) (by simpa only [byteWords, List.length_map] using jl)]
      simp only [byteWords, List.getElem?_map, Nat.add_sub_cancel_left, List.getElem?_eq_getElem jl, Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
      have := (y ++ zeros (n - y.length))[j].toNat_lt
      congr 1; omega
    · obtain rfl : j = n := by omega
      have := w.1
      rw [filledWords, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [byteWords, List.length_map, ly]; rfl)]
      simp only [byteWords, List.length_map, ly, Nat.sub_self]
      simp [Edge.Val.nat, Nat.mod_eq_of_lt (show y.length < 18446744073709551616 by omega)]
  · rw [if_neg (by omega)]
    simp [List.lookup, show (i == f + n) = false by simp; omega]

theorem flat_one (l : List W) : (l.map ([·])).flatten = l := by induction l <;> simp_all

theorem post_filled {k : Call} {P : Link.Plan} {s t : St (impl h lanes)} {n y} (l : y.length ≤ n) (c : k.count = n + 1) (p : P.cells = [] ∧ P.width = 1 ∧ ∀ x, P.rel.data x = .num (val 64 x)) (m : t.mem = s.mem)
    (e : ∀ j < n + 1, t.env (k.first + j) = Data.num ((filledWords n y).getD j 0).toNat) (o : ∀ i < k.first, t.env i = s.env i)
    (r : Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) ((filledWords n y).map ([·]))) : Post k P s t := by
  have := length_filled l
  refine ⟨(filledWords n y).map ([·]), by simpa [p.1] using r, fun _ _ _ => by rw [m], by simp [this, c], fun j hj => ?_, fun i hi => o i (by omega)⟩
  simp only [List.length_map] at hj
  exact ⟨by simp [p.2.1], by rw [e j (by omega), p.2.2]; simp [val, List.getD_eq_getElem?_getD, hj]⟩

theorem give_list {k l r} (a : l.all fun x => x matches .int _ | .const _ | .dat _) : give false k (.slice (.int 8 false)) (.slice (.int 8 false)) (.items l.length :: (l ++ r)) = some (listOf l, r) :=
  (if_pos ⟨rfl, by simp, by decide, by decide, by rw [List.take_left']; exacts [a, rfl]⟩).trans (by simp [listOf, T.unit])

theorem der_prog (arm) : ∃ v c, Words.Der.text = (pkg arm).program v c := by cases arm; exacts [⟨_, _, rfl⟩, ⟨_, _, Words.Der.arm.symm⟩]

theorem der_bound {name f n g r} (hn : name = "readDER" ∨ name = "writeDER") (a : ∀ k, give false k (.slice (.int 8 false)) (.slice (.int 8 false)) r = some (g, [])) :
    Bound F.name (pkg arm) name none ⟨[0], true, none, "dat"⟩ ⟨name, .items n :: (.replicate n (.const 0) ++ r), f, n + 1⟩ [zerosAt f n, g] (some (f + n)) := by
  have go (d) (f1 : (pkg arm).funcs.find? (·.name == name) = some d) (f2 : (d.body != .none) = true)
      (f3 : site (pkg arm) d none name = some ⟨[.slice (.int 8 false), .slice (.int 8 false)], [.param 0 (.slice (.int 8 false)), .param 1 (.slice (.int 8 false))], none, true, false⟩) :
      Bound F.name (pkg arm) name none ⟨[0], true, none, "dat"⟩ ⟨name, .items n :: (.replicate n (.const 0) ++ r), f, n + 1⟩ [zerosAt f n, g] (some (f + n)) := by
    refine ⟨d, List.mem_of_find?_eq_some f1, by simpa using List.find?_some f1, by simpa using f2, ?_⟩
    have g1 (k) := give_list (k := k) (l := .replicate n (.const 0)) (r := r) (by simp)
    simp only [List.length_replicate] at g1
    exact Option.bind_eq_some_iff.2 ⟨_, f3, Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp), Option.bind_eq_some_iff.2 ⟨([(0, zerosAt f n), (1, g)], f + n), by simp [hand, g1, a, List.zipIdx_cons, listOf, zerosAt],
      Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp; omega), Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp), Option.bind_eq_some_iff.2 ⟨_, rfl, rfl⟩⟩⟩⟩⟩⟩
  refine go (((pkg arm).funcs.find? (·.name == name)).getD ⟨"", [], [], [], false, .none⟩) ?_ ?_ ?_ <;> rcases hn with rfl | rfl <;> cases arm <;> kernel_rfl

variable (h)
theorem cross_readDER {a f} : Crosses h lanes (target arm b) ⟨"readDER", .items (2 * C.bytes) :: (.replicate (2 * C.bytes) (.const 0) ++ [.dat a]), f, 2 * C.bytes + 1⟩ ⟨.readDER C.bytes, [.bytes (.dat a)], [], 1, []⟩ := by
  have h66 : C.bytes ≤ 66 := by both h <;> decide
  refine crosses (pkg_mem arm b) (der_prog arm) (pkg_serving ..) (fun _ => "readDER") none (fun _ => [zerosAt f (2 * C.bytes), bytesOf a]) (some (f + 2 * C.bytes)) (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [zerosAt, listOf, bytesOf]) (by simp [zerosAt, listOf, bytesOf, Given.data, Given.pointer]), by simp [zerosAt, listOf, bytesOf, Given.length, Given.bytes]⟩) fun R Q sh known _ ι ν s _ _ pre =>
      ⟨der_bound (.inl rfl) fun _ => rfl, by simp [Sized, zerosAt, listOf, bytesOf, Given.length, Given.bytes, Given.elements], fun Φ e _ e2 e3 run => ?_⟩
  obtain ⟨y, w, r⟩ := (der h66 C.toParams F (s.env a).asBytes).1 (by simpa [Rel.pre, In.read, byteWords, value] using pre)
  obtain ⟨t, x, m, v, o⟩ := fills run rfl rfl rfl rfl rfl (by simp [bytesOf, Given.bytes]) (by omega) (y := y) (by rw [e2, e3]; simpa [bytesOf, Given.elements, value, Function.comp_def, key] using w)
  exact ⟨t, x, post_filled w.1 rfl ⟨rfl, rfl, fun _ => rfl⟩ m v o (by simpa [Rel.holds, In.read, value, flat_one] using (r _).2 rfl)⟩

theorem cross_writeDER {x f} (l : x.length = 2 * C.bytes) (sx : x.all byte) : Crosses h lanes (target arm b)
    ⟨"writeDER", .items (2 * C.bytes + 9) :: (.replicate (2 * C.bytes + 9) (.const 0) ++ .items x.length :: x), f, 2 * C.bytes + 9 + 1⟩ ⟨.writeDER C.bytes, x.map .word, [], 1, []⟩ := by
  have h66 : C.bytes ≤ 66 := by both h <;> decide
  refine crosses (pkg_mem arm b) (der_prog arm) (pkg_serving ..) (fun _ => "writeDER") none (fun _ => [zerosAt f (2 * C.bytes + 9), listOf x]) (some (f + (2 * C.bytes + 9))) (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [zerosAt, listOf]) (by simp [zerosAt, listOf, Given.data, Given.pointer]), by simp [zerosAt, listOf, Given.length, Given.bytes]⟩) fun R Q sh known _ ι ν s _ _ pre =>
      ⟨der_bound (.inr rfl) fun k => by
        have := give_list (k := k) (l := x) (r := []) (List.all_eq_true.2 fun a ha => by have := List.all_eq_true.1 sx a ha; cases a <;> first | rfl | cases this)
        rwa [List.append_nil] at this, by simp [Sized, zerosAt, listOf, Given.length, Given.bytes, Given.elements], fun Φ e _ e2 e3 run => ?_⟩
  obtain ⟨y, w, r⟩ := (der h66 C.toParams F (((listOf x).elements s.env).map .ofNat)).2 (by simp [listOf, Given.elements, l])
  obtain ⟨t, z, m, v, o⟩ := fills run rfl rfl rfl rfl (by simp [listOf, Given.length, Given.elements]) (by simp [listOf, Given.bytes, Given.elements]) (by omega) (y := y) (by rw [e2, e3]; exact w)
  refine ⟨t, z, post_filled w.1 rfl ⟨rfl, rfl, fun _ => rfl⟩ m v o fun d ld ed => ?_⟩
  have : d = ((listOf x).elements s.env).map .ofNat := by
    have e : ((x.map In.word).map (·.read s.mem s.env)).flatten = x.map fun a => BitVec.ofNat 64 (value s.env a).number := by
      rw [List.map_map, ← flat_one (x.map _), List.map_map]; rfl
    simp only at ed
    rw [e] at ed
    refine List.ext_getElem (by simp [listOf, Given.elements, ld, l]) fun i h1 h2 => ?_
    have := congrArg (fun z => (z.getD i 0).toNat) ed
    have lt := d[i].toNat_lt
    simp only [listOf, Given.elements, List.length_map] at h2
    simp only [byteWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some, BitVec.toNat_ofNat] at this
    exact UInt8.toNat_inj.1 (by simp only [listOf, Given.elements, List.getElem_map, UInt8.toNat_ofNat']; omega)
  subst this
  simpa [flat_one] using (r _).2 rfl _ ld rfl

end NistP.GoSmall.Seam
