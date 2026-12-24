import NistP.Small.A64.Chained
/-! # A turn of TWICE in NEON: elements in halves, and η in words -/
namespace NistP.Small.A64
open Isa NistP.Arith NistP.Small.Inv NistP.Cert.Inv
local notation "p" => params521.p

def count (c : ℕ) : ℕ := if c = 9 then 9 else 18
def most (c i : ℕ) : ℤ := if c = 9 then 2 ^ 57 + 128 else if c = 10 then 34 * 2 ^ 56 else if c = 4 then 2 * most29 i else if c = 5 then 0 else most29 i
def bits (c : ℕ) : ℕ := if c = 9 then 58 else 29
def view (c s : ℕ) : List (ℕ × Lanes.Part) := if c = 9 then (List.range' s 9).map (·, .word) else if c = 10 then columns.map fun e => (s + e.1, e.2) else halvesAt s

def views : ℕ → List ℕ → List (ℕ × Lanes.Part)
  | _, [] => []
  | s, c :: r => view c s ++ views (s + size521 c) r
def ranges : ℕ → List ℕ → Ranges
  | _, [] => []
  | a, c :: r => (List.range (count c)).map (fun i => (a + i, ⟨-most c i, most c i⟩)) ++ ranges (a + count c) r
def weights : ℕ → List ℕ → List Fe
  | _, [] => []
  | a, c :: r => (List.range (count c)).map (fun i => (a + i, 2 ^ (bits c * i))) :: weights (a + count c) r
def mixed (cs : List ℕ) : Side := ⟨ranges 0 cs, [], weights 0 cs, [], []⟩

theorem rep_iff {c l v} (n : l.length = size521 c) : neon521.rep c l v ↔ (∀ i < count c, |sAt (Lanes.pick (view c 0) l) i| ≤ most c i) ∧
    ((((List.range (count c)).map fun i => 2 ^ (bits c * i) * sAt (Lanes.pick (view c 0) l) i).sum : ℤ) : ZMod p) = v := by
  by_cases h : c = 9
  · replace n : l.length = 9 := by simpa [size521, h] using n
    have : Lanes.pick (view c 0) l = l := by rw [view, if_pos h, ← List.range_eq_range']; exact (pick_plain 9 l).trans (Cert.Inv.range_map_getD n)
    simp only [neon521, this, count, most, bits, if_pos h, abs_le]
    exact and_congr_left' ⟨fun a => a.2, fun a => ⟨n, a⟩⟩
  · simp only [neon521, view, count, most, bits, if_neg h, show halvesAt 0 = halves by decide, Nat.zero_add, List.map_id']
    unfold size521 at n
    split_ifs at n ⊢
    · exact ⟨fun a => a.2, fun a => ⟨n, a⟩⟩
    · exact ⟨fun a => a.2, fun a => ⟨n, a⟩⟩
    · exact ⟨fun a => a.2, fun a => ⟨n, a⟩⟩
    · exact and_congr_left' ⟨fun a => a.2, fun a => ⟨n, a⟩⟩

theorem rep_length {c l v} (h : neon521.rep c l v) : l.length = size521 c := by
  simp only [neon521, size521] at h ⊢
  split_ifs at h ⊢ <;> first | omega | exact h.1 | exact h.1.1

theorem pick_view (c : ℕ) {a l : List W} (r : List W) (n : l.length = size521 c) : Lanes.pick (view c a.length) (a ++ (l ++ r)) = Lanes.pick (view c 0) l ∧ (Lanes.pick (view c 0) l).length = count c := by
  have e (i) (h : i < size521 c) : (a ++ (l ++ r)).getD (a.length + i) 0 = l.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left (n ▸ h)]
  have v : view c a.length = (view c 0).map (fun e => (a.length + e.1, e.2)) ∧ (∀ e ∈ view c 0, e.1 < size521 c) ∧ (view c 0).length = count c := by
    unfold view count size521; split_ifs <;> first | omega | simp [halvesAt, halves, columns, List.range', List.range, List.range.loop, Nat.add_assoc]
  simp only [Lanes.pick, v.1, List.map_map, List.length_map, v.2.2, and_true]
  exact List.map_congr_left fun q hq => congrArg _ (e _ (v.2.1 q hq))

/-- Lists of words that hold these residues in these classes -/
inductive Several : List ℕ → List (List W) → List (ZMod p) → Prop
  | nil : Several [] [] []
  | cons {c l v cs ls vs} : neon521.rep c l v → Several cs ls vs → Several (c :: cs) (l :: ls) (v :: vs)

theorem Has.held {cs ls vs} (h : Has neon521 9 cs ls vs) : Several cs ls vs := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a.2 ih

theorem Several.mixed {cs ls vs} (h : Several cs ls vs) : ∀ (a b : List W), let y := b ++ Lanes.pick (views a.length cs) (a ++ ls.flatten)
    Within (ranges b.length cs) y ∧ (weights b.length cs).map (fun e => ((valWith (sAt y) e : ℤ) : ZMod p)) = vs := by
  induction h with
  | nil => exact fun _ _ => ⟨nofun, rfl⟩
  | @cons c l v cs ls vs k _ ih =>
    intro a b
    replace k := And.intro (rep_length k) k
    obtain ⟨e, n⟩ := pick_view c (a := a) ls.flatten k.1
    obtain ⟨r, z⟩ := (rep_iff k.1).1 k.2
    have ih := ih (a ++ l) (b ++ Lanes.pick (view c 0) l)
    simp only [List.length_append, k.1, n, List.append_assoc] at ih
    have y : Lanes.pick (views a.length (c :: cs)) (a ++ (l :: ls).flatten) = Lanes.pick (view c 0) l ++ Lanes.pick (views (a.length + size521 c) cs) (a ++ (l ++ ls.flatten)) := by
      rw [← e]; exact List.map_append
    have at' (t i) (h : i < count c) : sAt (b ++ (Lanes.pick (view c 0) l ++ t)) (b.length + i) = sAt (Lanes.pick (view c 0) l) i := by
      simp [sAt, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left (n ▸ h)]
    simp only [y, ranges, weights, List.map_cons, ih.2, valWith_map]
    refine ⟨fun q hq => (List.mem_append.1 hq).elim (fun hq => ?_) (ih.1 q), by rw [← z, List.map_congr_left fun i hi => by rw [at' _ i (List.mem_range.1 hi)]]⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    exact at' _ i (List.mem_range.1 hi) ▸ abs_le.1 (r i (List.mem_range.1 hi))

theorem mixed_iff {cs} (ok : Signed.sideOk (mixed cs)) (y : List W) : ((mixed cs).InRange y ↔ Within (ranges 0 cs) y) ∧
    ((mixed cs).InRange y → (mixed cs).res p y = (weights 0 cs).map fun e => ((valWith (sAt y) e : ℤ) : ZMod p)) := by
  simp only [Signed.sideOk, Bool.and_eq_true] at ok
  have w : (mixed cs).InRange y ↔ Within (mixed cs).words y := by rw [← within_iff ok.1]; simp [Side.InRange, mixed]
  refine ⟨w, fun h => ?_⟩
  simp only [Side.res, Side.vals, val_eq, int_eq ok.1 (w.1 h)]
  rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.2 e he), List.map_map]; rfl

theorem held_mixed {f g cs d} (h : Lanes.Refines p (views 0 cs) (view d 0) (mixed cs) (mixed [d]) f g) (ok : Signed.sideOk (mixed cs) && Signed.sideOk (mixed [d])) {x ls vs z} (len : (f x).length = size521 d)
    (H : Several cs ls vs) (at' : Lanes.pick (views 0 cs) x = Lanes.pick (views 0 cs) ls.flatten) (e : g vs = [z]) : neon521.rep d (f x) z := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨a, b⟩ := H.mixed [] []
  obtain ⟨i, j⟩ := mixed_iff ok.1 (Lanes.pick (views 0 cs) ls.flatten)
  obtain ⟨r, v⟩ := h x (at' ▸ i.2 a)
  obtain ⟨k, m⟩ := mixed_iff ok.2 (Lanes.pick (view d 0) (f x))
  rw [at', (j (i.2 a)).trans b, m r, e] at v
  refine (rep_iff len).2 ⟨fun i hi => abs_le.2 (by simpa using k.1 r _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi)))), ?_⟩
  simp only [weights, List.map, valWith_map, List.cons.injEq, and_true] at v
  simpa only [Nat.zero_add] using v

theorem makes_mixed {f g cs d} (h : Lanes.Refines p (views 0 cs) (view d 0) (mixed cs) (mixed [d]) f g) (ok : Signed.sideOk (mixed cs) && Signed.sideOk (mixed [d]) && size521 d == 9) (len : ∀ x, (f x).length = 9) :
    Makes neon521 9 f cs d g := fun _ _ H _ e =>
  have ok := Bool.and_eq_true_iff.1 ok
  ⟨len _, held_mixed h ok.1 ((len _).trans (beq_iff_eq.1 ok.2).symm) H.held rfl e⟩

/-- An element from elements that lie one behind the other. -/
theorem mixed_lane {D f g cs d e x} (h : Lanes.Refines p (views 0 cs) (view d 0) (mixed cs) (mixed [d]) f g)
    (ok : Signed.sideOk (mixed cs) && Signed.sideOk (mixed [d]) && (behind 0 (cs.map size521)).flatten == List.range (cs.map size521).sum && (views 0 cs).all (·.1 < (cs.map size521).sum) &&
      (behind 0 (cs.map size521)).length == cs.length) (len : (f x).length = size521 d) (hg : ∀ (vs : List (ZMod p × List ℕ)) r, vs.length = cs.length → g (vs.map (·.1)) = [e.value vs r]) :
    Lane.Holds neon521 D x ((List.range (size521 d)).map ((f x).getD · 0)) (linkLane (cs, e, d)) := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ok, flat⟩, lt⟩, n⟩ := ok
  refine Lane.plain fun vs hv o ho => ?_
  obtain rfl := List.mem_singleton.1 ho
  have H : vs.length = cs.length ∧ Several cs ((behind 0 (cs.map size521)).map (words x)) (vs.map (·.1)) := by
    clear ho flat
    replace hv : List.Forall₂ (Arg.Holds neon521 x) ((cs.zip (behind 0 (cs.map size521))).map fun a => .elem a.1 a.2) vs := hv
    generalize behind 0 (cs.map size521) = ps at hv n
    clear * - hv n
    induction cs generalizing ps vs with
    | nil => cases ps <;> cases hv <;> first | exact ⟨rfl, .nil⟩ | cases n
    | cons c cs ih =>
      obtain _ | ⟨q, ps⟩ := ps
      · cases n
      obtain _ | ⟨a, b⟩ := hv
      have := ih _ _ b (by simpa using n)
      exact ⟨by simp [this.1], .cons a.1 this.2⟩
  have := held_mixed h (Bool.and_eq_true_iff.2 ok) len H.2 (by
    rw [show ((behind 0 (cs.map size521)).map (words x)).flatten = words x (behind 0 (cs.map size521)).flatten by rw [words, List.map_flatten]; rfl, flat]
    exact List.map_congr_left fun q hq => congrArg _ (by simp [words, lt q hq])) (hg vs ((D.fn "" []).getD · []) H.1)
  rwa [Out.Holds, Cert.Inv.range_map_getD len, words, Cert.Inv.range_map_getD len]

/-- An element from one. -/
theorem Makes.lane {D f g c d x} (h : Makes neon521 9 f [c] d g) (e : ∀ a, g [a] = [a]) (first : f x = f (words x (List.range 9))) :
    Lane.Holds neon521 D x ((List.range 9).map ((f x).getD · 0)) (elems [(c, List.range 9)] d 9 (.var 0)) := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨n, r⟩ := h _ _ (.cons ⟨by simp [words], hv.1⟩ .nil) _ (e _)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← first] at n r
  rwa [Out.Holds, Cert.Inv.range_map_getD n, words, Cert.Inv.range_map_getD n]

variable {F : Calls}

theorem twice_neon {D g0 g1 g2 g3 g4 g5 g6 g7} {G : Field} (s : (G.name != "521") = false) (len : ∀ k y, baseOf "part0" ≤ k → k < baseOf "part0" + 8 → (F.fn k y).length = 9)
    (m0 : Makes neon521 9 (F.fn (baseOf "part0" + 0)) [8, 8] 8 g0 ∧ ∀ w t, g0 [w, t] = [(w - t) ^ 2]) (m1 : Makes neon521 9 (F.fn (baseOf "part0" + 1)) [8] 8 g1 ∧ ∀ t, g1 [t] = [t ^ 2])
    (m2 : Makes neon521 9 (F.fn (baseOf "part0" + 2)) [8, 8, 8] 8 g2 ∧ ∀ s w t, g2 [s, w, t] = [s * (w - t)]) (m3 : Makes neon521 9 (F.fn (baseOf "part0" + 3)) [8, 8, 8] 8 g3 ∧ ∀ s w t, g3 [s, w, t] = [s * (w - t) - w ^ 2])
    (m4 : Makes neon521 9 (F.fn (baseOf "part0" + 4)) [8, 8] 8 g4 ∧ ∀ g e, g4 [g, e] = [g * e]) (m5 : Makes neon521 9 (F.fn (baseOf "part0" + 5)) [8, 9] 9 g5 ∧ ∀ f y, g5 [f, y] = [f * y])
    (m6 : Makes neon521 9 (F.fn (baseOf "part0" + 6)) [8] 8 g6 ∧ ∀ f, g6 [f] = [f ^ 2]) (m7 : Makes neon521 9 (F.fn (baseOf "part0" + 7)) [8, 8, 8, 8] 8 g7 ∧ ∀ f t g e, g7 [f, t, g, e] = [f * t - g * e]) (x : List W) :
    (lanes521 "twice").Forall (Lane.Holds neon521 D x ((List.range (4 * 9)).map (((chained 9 G.parts).eval F x).getD · 0))) := by
  simp only [Field.parts, s, Bool.false_eq_true, if_false]
  obtain ⟨e, l, a, b, c⟩ := chained_elements (parts := [[3, 2], [2], [0, 3, 2], [0, 3, 2], [6, 4], [7, 1], [7], [7, 5, 6, 4]]) len (by decide +kernel) x
  have step {k} {s : List ℕ} {cs d vs g z} (hs : [[3, 2], [2], [0, 3, 2], [0, 3, 2], [6, 4], [7, 1], [7], [7, 5, 6, 4]][k]? = some s) (m : Makes neon521 9 (F.fn (baseOf "part0" + k)) cs d g) (H : Has neon521 9 cs (s.map e) vs) (ez : g vs = [z]) : (e (4 + k)).length = 9 ∧ neon521.rep d (e (4 + k)) z := by
    rw [b k s hs]; exact m _ _ H z ez
  refine Lane.plain ?_
  rintro _ (_ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩⟩)
  have r0 := And.intro (l 0) (a 0 (by decide) ▸ h0.1); have r1 := And.intro (l 1) (a 1 (by decide) ▸ h1.1)
  have r2 := And.intro (l 2) (a 2 (by decide) ▸ h2.1); have r3 := And.intro (l 3) (a 3 (by decide) ▸ h3.1)
  have r4 := step (k := 0) rfl m0.1 (.cons r3 (.cons r2 .nil)) (m0.2 ..)
  have r5 := step (k := 1) rfl m1.1 (.cons r2 .nil) (m1.2 ..)
  have r6 := step (k := 2) rfl m2.1 (.cons r0 (.cons r3 (.cons r2 .nil))) (m2.2 ..)
  have r7 := step (k := 3) rfl m3.1 (.cons r0 (.cons r3 (.cons r2 .nil))) (m3.2 ..)
  have r8 := step (k := 4) rfl m4.1 (.cons r6 (.cons r4 .nil)) (m4.2 ..)
  have r9 := step (k := 5) rfl m5.1 (.cons r7 (.cons r1 .nil)) (m5.2 ..)
  have r10 := step (k := 6) rfl m6.1 (.cons r7 .nil) (m6.2 ..)
  have r11 := step (k := 7) rfl m7.1 (.cons r7 (.cons r5 (.cons r6 (.cons r4 .nil)))) (m7.2 ..)
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩) <;> simp only [Out.Holds, Expr.value, List.getD_cons_zero, List.getD_cons_succ, ← sq]
  exacts [c 0 (by decide) ▸ r8.2, c 1 (by decide) ▸ r9.2, c 2 (by decide) ▸ r10.2, c 3 (by decide) ▸ r11.2]

end NistP.Small.A64
