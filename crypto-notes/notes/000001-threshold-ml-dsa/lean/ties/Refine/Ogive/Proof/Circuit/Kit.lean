import Refine.Ogive.Proof.Circuit.Chains
import Refine.Ogive.Proof.Circuit.Tables
/-! # Lines 1 to 6 of Kit -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

theorem bits_val : circuit.BITS.val = 80 := by unfold circuit.BITS; rfl
/-- The products of a list exist. -/
def ArePairs (n : ℕ) (r : alloc.vec.Vec (Array Usize 2#usize)) (l : List (ℕ × ℕ)) (c : Program) : Prop :=
  r.val.map factorsOf = l ∧ l.length = n ∧ c.Has (flat l)
theorem pair_push {n l} {r : alloc.vec.Vec (Array Usize 2#usize)} (h : ArePairs n r l c) (hn : n < 2 ^ 31) (i j : Usize) {a b : ℕ}
    (ea : i.val = a) (eb : j.val = b) (ha : a < c.ops.length) (hb : b < c.ops.length) :
    alloc.vec.Vec.push r (Array.make 2#usize [i, j] : Array Usize 2#usize) ⦃ o => ArePairs (n + 1) o (l ++ [(a, b)]) c ⦄ := by
  obtain ⟨rfl, h2, h3⟩ := h
  subst ea eb
  refine spec_mono (push_at r _ (by rw [List.length_map] at h2; omega)) fun o e => ⟨by rw [e, List.map_append]; rfl, by simp [← h2], ?_⟩
  intro y hy
  simp only [flat, List.flatMap_append, List.mem_append] at hy
  rcases hy with k | k
  · exact h3 y k
  · simp at k; omega
section
variable (mono : Slice Usize) {m : List ℕ} (em : nats mono.val = m) {g : ℕ} (hg : g ≤ 4) (hl : m.length = 2 ^ g)
  (thr : Slice U128) {t : List ℕ} (et : nats thr.val = t) (ht : t.length = 2 ^ g)
include em hg hl et ht
theorem block_spec (h : IsBuilt x c) (hs : c.ops.length + 33 ≤ 2048) (hm : c.Has m) (k : Usize) (hk : k.val < 10) :
    circuit.Program.block x mono thr k ⦃ Ran (Make.block m t k.val) c 33 fun r b c' => IsWire r.1 b.1 c' ∧ IsWire r.2 b.2 c' ⦄ := by
  have big := usize_big; have b80 := bits_val
  have t16 : t.length ≤ 16 := ht ▸ Nat.pow_le_pow_right (by decide) hg
  unfold circuit.Program.block circuit.Program.block_loop
  refine ran_bind (prefixes_spec h 8#usize (by simp) (by simp; omega)) fun p y0 p' c0 e0 h0 g0 ⟨p1, p2, p3⟩ => ?_
  change p'.length = 9 at p2
  change c.Grows c0 16 at g0
  change Make.prefixes 8 c = _ at e0
  refine spec_bind (each_loop _ (fun j => do
      pure (← Make.sum [p'[j]!, p'[j + 1]!], ← Make.table m fun i => t[i]!.testBit (79 - 8 * k.val - j))) c0
    (fun j (s : circuit.Program × alloc.vec.Vec (Array Usize 2#usize)) l c' => IsBuilt s.1 c' ∧ c0.Grows c' (2 * j) ∧ ArePairs j s.2 l c')
    (fun r => ∃ l c', (Make.each 0 8 fun j => do
      pure (← Make.sum [p'[j]!, p'[j + 1]!], ← Make.table m fun i => t[i]!.testBit (79 - 8 * k.val - j))) c0 = (l, c') ∧
      IsBuilt r.1 c' ∧ c0.Grows c' 16 ∧ ArePairs 8 r.2 l c') _ (n := 8) rfl _ ⟨h0, .refl _, rfl, rfl, has_nil _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, out⟩ l c1 hi e ⟨h1, g1, a1⟩
    have := g0.size; have := g1.size
    simp only [circuit.Program.block_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (word_read p p1 i rfl (by omega)) fun u hu => ?_
    refine spec_bind (uadd i 1#usize (by simp; omega)) fun i1 hi1 => ?_
    refine spec_bind (word_read p p1 i1 (k := i.val + 1) hi1 (by omega)) fun v hv => ?_
    refine ran_bind (sum2 h1 (by omega) u v hu hv ((p3.grow g1).get (by omega)) ((p3.grow g1).get (by omega)))
      fun f y2 f' c2 e2 h2 g2 ⟨f1, f2⟩ => ?_
    have := g2.size
    refine spec_bind (usub _ 1#usize (by simp [b80])) fun i3 hi3 => spec_bind (umul 8#usize k (by simp; omega)) fun i4 hi4 => ?_
    change _ = _ - 1 at hi3
    change _ = 8 * _ at hi4
    refine spec_bind (usub i3 i4 (by omega)) fun i5 hi5 => spec_bind (usub i5 i (by omega)) fun i6 hi6 => ?_
    refine spec_bind (column_spec thr et t16 i6 (by omega)) fun col hc => ?_
    rw [show i6.val = 79 - 8 * k.val - i.val by omega, ht, ← hl] at hc
    refine ran_bind (table_spec h2 (by omega) mono em (((hm.grow g0).grow g1).grow g2) hg hl _ (by rw [deref_val]; exact hc))
      fun w y3 w' c3 e3 h3 g3 ⟨w1, w2⟩ => ?_
    have := g3.size
    exact spec_bind (pair_push ⟨a1.1, a1.2.1, (a1.2.2.grow g2).grow g3⟩ (by omega) f w f1 w1 (by omega) w2) fun o ho =>
      (spec_ok _).2 ⟨(y3, o), (f', w'), c3, rfl, by rw [Make.bind_eq e2, Make.bind_eq e3]; rfl, h3, (g1.trans (g2.trans g3)).mono (by omega), ho⟩
  · rintro it it' ⟨y, out⟩ l c1 e e1 k
    simp only [circuit.Program.block_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, c1, e1, k⟩
  rintro ⟨y, terms⟩ ⟨l, c1, e1, h1, g1, a1, a2, a3⟩
  have := g0.size; have := g1.size
  refine ran_bind (dot_spec h1 (by omega) _ (by rw [deref_val]; exact a1) a3 (by omega)) fun w y2 w' c2 e2 h2 g2 ⟨w1, _⟩ => ?_
  refine spec_bind (word_read p p1 8#usize (k := 8) rfl (by omega)) fun u hu => (spec_ok _).2 ⟨(w', p'[8]!), c2, ?_, h2,
    g0.trans (g1.trans g2), w1, hu, ((p3.grow g1).grow g2).get (by omega)⟩
  unfold Make.block
  rw [Make.bind_eq e0, Make.bind_eq e1, Make.bind_eq e2]; rfl

abbrev coinStep (l : List (ℕ × ℕ)) (t : List (ℕ × ℕ)) (k : ℕ) : Make (List (ℕ × ℕ)) := do
  pure (t ++ [(← Make.dot [(t[k - 1]!.1, l[k]!.2)], l[k + 1]!.1)])
omit em hg hl et ht in
theorem map_get {α : Type} [Inhabited α] (l : List α) (f : α → ℕ) {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos l i h, getElem!_pos _ i (by simpa using h), List.getElem_map]
theorem coin_spec (h : IsBuilt x c) (hs : c.ops.length + 340 ≤ 2048) (hm : c.Has m) :
    circuit.Program.coin x mono thr ⦃ Ran (Make.keep m t) c 340 IsWire ⦄ := by
  have big := usize_big; have b80 := bits_val
  unfold circuit.Program.coin circuit.Program.coin_loop0 circuit.Program.coin_loop1
  refine spec_bind (udiv _ 8#usize (by simp)) fun n hn => ?_
  have hn : n.val = 10 := by rw [hn, b80]; rfl
  refine spec_bind (each_loop _ (Make.block m t) c
    (fun j (s : circuit.Program × alloc.vec.Vec Usize × alloc.vec.Vec Usize) l c' => IsBuilt s.1 c' ∧ c.Grows c' (33 * j) ∧
      AreWires j s.2.1 (l.map (·.1)) c' ∧ AreWires j s.2.2 (l.map (·.2)) c')
    (fun r => ∃ l c', Make.each 0 10 (Make.block m t) c = (l, c') ∧ IsBuilt r.1 c' ∧ c.Grows c' 330 ∧
      AreWires 10 r.2.1 (l.map (·.1)) c' ∧ AreWires 10 r.2.2 (l.map (·.2)) c') _ hn _
      ⟨h, .refl _, ⟨rfl, rfl, has_nil _⟩, rfl, rfl, has_nil _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, u, v⟩ l c1 hi e ⟨h1, g1, ⟨a1, a2, a3⟩, b1, b2, b3⟩
    have := g1.size
    simp only [circuit.Program.coin_loop0.body, e, bind_tc_ok]
    refine ran_bind (block_spec mono em hg hl thr et ht h1 (by omega) (hm.grow g1) i (by omega))
      fun ⟨p, q⟩ y2 b c2 e2 h2 g2 ⟨⟨p1, p2⟩, q1, q2⟩ => ?_
    exact spec_bind (word_push u a1 p p1 (by omega)) fun u' hu => spec_bind (word_push v b1 q q1 (by omega)) fun v' hv =>
      (spec_ok _).2 ⟨(y2, u', v'), b, c2, rfl, e2, h2, (g1.trans g2).mono (by omega),
        ⟨by rw [hu, List.map_append]; rfl, by simpa using a2, by rw [List.map_append]; exact (a3.grow g2).snoc p2⟩,
        by rw [hv, List.map_append]; rfl, by simpa using b2, by rw [List.map_append]; exact (b3.grow g2).snoc q2⟩
  · rintro it it' ⟨y, u, v⟩ l c1 e e1 k
    simp only [circuit.Program.coin_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, c1, e1, k⟩
  rintro ⟨y, u, v⟩ ⟨l, c1, e1, h1, g1, ⟨a1, a2, a3⟩, b1, b2, b3⟩
  have ll : l.length = 10 := by simpa using a2
  have A (i : ℕ) (hi : i < 10) : (l.map (·.1))[i]! = l[i]!.1 ∧ l[i]!.1 < c1.ops.length :=
    ⟨map_get _ _ (by omega), by rw [← map_get l (·.1) (by omega)]; exact a3.get (by omega)⟩
  have B (i : ℕ) (hi : i < 10) : (l.map (·.2))[i]! = l[i]!.2 ∧ l[i]!.2 < c1.ops.length :=
    ⟨map_get _ _ (by omega), by rw [← map_get l (·.2) (by omega)]; exact b3.get (by omega)⟩
  have := g1.size
  refine spec_bind (word_read v b1 0#usize (k := 0) rfl (by omega)) fun p hp =>
    spec_bind (word_read u a1 1#usize (k := 1) rfl (by omega)) fun q hq => ?_
  rw [(B 0 (by omega)).1] at hp; rw [(A 1 (by omega)).1] at hq
  simp only [lift, bind_tc_ok]
  refine spec_bind (udiv _ 8#usize (by simp)) fun n1 hn1 => ?_
  have hn1 : n1.val = 10 := by rw [hn1, b80]; rfl
  refine spec_bind (usub n1 1#usize (by simp [hn1])) fun n2 hn2 => ?_
  have hn2 : n2.val = 9 := by rw [hn2, hn1]; rfl
  refine spec_bind (make_loop _ (coinStep l) [(l[0]!.2, l[1]!.1)] c1
    (fun j (s : circuit.Program × alloc.vec.Vec (Array Usize 2#usize)) t c' => IsBuilt s.1 c' ∧ c1.Grows c' (j - 1) ∧ ArePairs j s.2 t c')
    (fun r => ∃ t c', (List.range' 1 8).foldlM (coinStep l) [(l[0]!.2, l[1]!.1)] c1 = (t, c') ∧
      IsBuilt r.1 c' ∧ c1.Grows c' 8 ∧ ArePairs 9 r.2 t c') _ _ _ (by simp [hn2])
      ⟨h1, .refl _, by rw [← hp, ← hq]; rfl, rfl, by
        intro z hz
        have := (B 0 (by omega)).2; have := (A 1 (by omega)).2
        simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        omega⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, out⟩ s c2 h1i hi e ⟨h2, g2, a⟩
    have h1i : 1 ≤ i.val := h1i
    have := g2.size; have := a.2.1
    simp only [circuit.Program.coin_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (usub i 1#usize h1i) fun j hj => ?_
    change _ = _ - 1 at hj
    have lo : out.val.length = i.val := by rw [← a.2.1, ← a.1, List.length_map]
    refine spec_bind (vec_read out j (by omega)) fun z hz => spec_bind (first_read z) fun f hf => ?_
    have ef : f.val = s[i.val - 1]!.1 := by
      rw [hf, hz, ← a.1, hj, getElem!_pos (out.val.map factorsOf) _ (by simp; omega), List.getElem_map, getElem!_pos out.val _ (by omega)]
    have lf : s[i.val - 1]!.1 < c2.ops.length := a.2.2 _ (List.mem_flatMap.2 ⟨s[i.val - 1]!, by
      rw [getElem!_pos s _ (by omega)]; exact List.getElem_mem _, by simp⟩)
    refine spec_bind (word_read v b1 i rfl (by omega)) fun w hw => ?_
    rw [(B _ (by omega)).1] at hw
    have := (B i.val (by omega)).2
    refine ran_bind (dot1 h2 (by omega) f w ef hw lf (by omega)) fun d y3 d' c3 e3 h3 g3 ⟨⟨d1, d2⟩, _⟩ => ?_
    have := g3.size
    refine spec_bind (uadd i 1#usize (by simp; omega)) fun j1 hj1 => ?_
    refine spec_bind (word_read u a1 j1 (k := i.val + 1) hj1 (by omega)) fun r hr => ?_
    rw [(A _ (by omega)).1] at hr
    have := (A (i.val + 1) (by omega)).2
    exact spec_bind (pair_push ⟨a.1, a.2.1, a.2.2.grow g3⟩ (by omega) d r d1 hr d2 (by omega)) fun o ho =>
      (spec_ok _).2 ⟨(y3, o), _, c3, rfl, by unfold coinStep; rw [Make.bind_eq e3]; rfl, h3, (g2.trans g3).mono (by omega), ho⟩
  · rintro it it' ⟨y, out⟩ s c2 e e2 k
    simp only [circuit.Program.coin_loop1.body, e, bind_tc_ok]
    rw [hn2, show (1#usize).val = 1 from rfl, show 9 - 1 = 8 from rfl] at e2
    rw [hn2] at k
    exact (spec_ok _).2 ⟨_, rfl, s, c2, e2, k⟩
  rintro ⟨y2, terms⟩ ⟨s, c2, e2, h2, g2, s1, s2, s3⟩
  have := g2.size
  refine ran_bind (dot_spec h2 (by omega) _ (by rw [deref_val]; exact s1) s3 (by omega)) fun w y3 w' c3 e3 h3 g3 ⟨⟨w1, w2⟩, _⟩ => ?_
  have := g3.size
  refine spec_bind (word_read u a1 0#usize (k := 0) rfl (by omega)) fun r hr => ?_
  rw [(A _ (by omega)).1] at hr
  have := (A 0 (by omega)).2
  refine spec_mono (sum2 h3 (by omega) r w hr w1 (by omega) w2) ?_
  rintro z ⟨b, c4, e4, h4, g4, k⟩
  exact ⟨b, c4, by unfold Make.keep; rw [Make.bind_eq e1, Make.bind_eq e2, Make.bind_eq e3]; exact e4, h4,
    g1.trans (g2.trans (g3.trans g4)), k⟩
end
end Refine.Ogive.Circ
