import NistP.GoSmall.Trace.Link.Elements
/-! # Lookups in words, and finished tables -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {lanes : Bool} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums}

theorem look_known {name t d} (hn : name ∈ ["pick.x", "pick.n", "scan.x", "scan.n", "three.x", "three.y", "at.x", "at.y"]) (p : asks C Q sh name [t, d]) : ∃ n, d = [n] := by
  by_contra c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [asks] at p <;> simp_all

/-- Coordinate `y` of entry `i`. -/
theorem entry {d t s i len} (y : ℕ) (hy : y < 2) (k : is F C.p lanes d t) (hs : t.head? = some s) (s1 : s ≤ 1) (hj : 3 + 2 * i < t.length) (hl : t[1]? = some len) :
    d.asTable.length = len ∧ (∀ k ∈ F.place lanes s len i y, k < len) ∧
      rep F C.p (if lanes then F.vec.stored else 34) (if lanes then F.vec.entry d.asTable s i y else (F.place lanes s len i y).map (d.asTable.getD · 0)) (t.getD (2 + y + 2 * i) 0 : ℕ) := by
  have := is_table (j := y + 2 * i) k hs s1 (by omega) hl
  rwa [show (y + 2 * i) / 2 = i by omega, show (y + 2 * i) % 2 = y by omega, ← add_assoc] at this

theorem entryW {d t s i len} (y : ℕ) (hy : y < 2) (k : is F C.p false d t) (hs : t.head? = some s) (s1 : s ≤ 1) (hj : 3 + 2 * i < t.length) (hl : t[1]? = some len) :
    d.asTable.length = len ∧ (∀ k ∈ F.place false s len i y, k < len) ∧ rep F C.p 34 ((F.place false s len i y).map (d.asTable.getD · 0)) (t.getD (2 + y + 2 * i) 0 : ℕ) := entry y hy k hs s1 hj hl

theorem ideal_tab (ι a o k) : Arg.ideal ι (.tab a o k) = ι a := rfl
theorem getD_get {α : Type} (l : List α) (z : α) {i} (h : i < l.length) : l.getD i z = l[i] := by simp [List.getD_eq_getElem?_getD, h]
theorem getD_window (w : List W) {off len k} (hk : k < len) : ((w.drop off).take len).getD k 0 = w.getD (off + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]

theorem words_pos (h : Pair C F) : F.words = 6 ∨ F.words = 9 := by rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> simp [forms384, forms521]
theorem weaken (h : Pair C F) {c x v} (hc : c = 32 ∨ c = 33) (r : rep F C.p 34 x v) : rep F C.p c x v :=
  rep_mono h (by rcases hc with rfl | rfl <;> rfl) r

variable {Φ : Call → St (impl h false) → Option (St (impl h false))}

theorem meets_scan {z t off len i f} (l4 : len % (4 * F.words) = 0) (small : len < 2 ^ 32)
    (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "scan", [.cell z, .tab t off len, .dat i], f, 0⟩ ⟨.scan (len / F.words), [.table t off len, .word (.dat i)], [span z F.words], 0, []⟩) :
    Meets (impl h false) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "scan", [.cell z, .tab t off len, .dat i], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : (off = 0 ∨ off = len) ∧ a = { lanes := [(F.flat z 33, .cast (if off = 0 then "at.x" else "at.y") [.tab t 0 0, .dat i])], needs := [("length", [.tab t 0 0, .int (2 * len : Nat)])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact ⟨e.1, e.2.symm⟩
  obtain ⟨ho, rfl⟩ := this
  have p := b.lanes _ _ _ (.inl List.mem_cons_self)
  have hl : (ι t)[1]? = some (2 * len) := b.needs _ List.mem_cons_self
  obtain ⟨n, en⟩ : ∃ n, ι i = [n] := look_known (by split <;> simp) p
  obtain ⟨x, -⟩ := number (C := C) b.data (a := .dat i) (by simp) rfl en
  simp only [List.map, Arg.ideal, en, ideal] at p
  have p : (ι t).head? = some 1 ∧ 3 + 2 * n < (ι t).length := by split at p <;> exact p
  have k := b.data t (.inr ⟨off, len, by simp⟩)
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero l4
  have w := words_pos h
  obtain ⟨l0, in1, -⟩ := entryW 1 (by decide) k p.1 le_rfl p.2 hl
  have n4 : n / 4 < q := by
    have := in1 _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)
    simp only [if_true, Nat.mul_div_cancel_left _ two_pos] at this
    rcases w with w | w <;> rw [w] at this <;> omega
  have groups : (4 * F.words * q / F.words + 3) / 4 * 4 * F.words = 4 * F.words * q := by rcases w with w | w <;> rw [w] <;> omega
  have lw : (((s.env t).asTable.drop off).take (4 * F.words * q)).length = 4 * F.words * q := by rw [List.length_take, List.length_drop, l0]; omega
  refine ⟨rfl, by simp only [Rel.pre, List.map, In.read, List.flatten_cons, List.flatten_nil, List.length_append, lw, groups]; rfl,
    fun m r => ⟨?_, fun i _ => frame1⟩⟩
  simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  have nn : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by rcases w with w | w <;> rw [w] at small <;> omega)
  have r := r _ _ rfl (lw.trans groups.symm) (by rw [nn]; rcases w with w | w <;> rw [w] <;> omega)
  rw [nn] at r
  simp only [List.forall_mem_singleton, Elem.value, Ideal.cast, List.map, Arg.ideal, en, ideal]
  have key (y) (hy : y < 2) (o : off = y * (4 * F.words * q)) : rep F C.p 33 ((F.flat z 33).cells.map m) ((ι t).getD (2 + y + 2 * n) 0 : ℕ) := by
    refine weaken h (.inr rfl) ?_
    refine Eq.mpr (congrArg (rep F C.p 34 · _) ?_) (entryW y hy k p.1 le_rfl p.2 hl).2.2
    rw [show List.map m (F.flat z 33).cells = _ from r, Forms.place, if_neg (by simp), List.map_map, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, if_true, Nat.mul_div_cancel_left _ two_pos]
    rw [getD_window _ (by have := List.mem_range.1 hj; rcases w with w | w <;> rw [w] at this ⊢ <;> omega), o]
    congr 1; ring
  split
  · exact key 0 (by decide) (by omega)
  · exact key 1 (by decide) (by omega)

theorem range_getD (w : List W) {a n} (l : a + n ≤ w.length) : (List.range n).map (fun j => w.getD (a + j) 0) = (w.drop a).take n :=
  List.ext_getElem (by simp; omega) fun j h1 _ => by simp at h1; simp [List.getD_eq_getElem?_getD, show a + j < w.length by omega]

theorem meets_pick {x y t len d f} (sd : Small d) (l2 : len % (2 * F.words) = 0) (small : len < 2 ^ 32)
    (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "pick", [.cell x, .cell y, .tab t 0 len, d], f, 0⟩
      ⟨.pick (len / (2 * F.words)), [.table t 0 len, .word d], [span x F.words, span y F.words], 0, []⟩) :
    Meets (impl h false) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "pick", [.cell x, .cell y, .tab t 0 len, d], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : a = { lanes := [(F.flat x 33, .cast "pick.x" [.tab t 0 len, d]), (F.flat y 32, .cast "pick.n" [.tab t 0 len, d])], needs := [("length", [.tab t 0 0, .int len])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.2.symm
  subst this
  have p := b.lanes _ _ _ (.inl List.mem_cons_self)
  have hl : (ι t)[1]? = some len := b.needs _ List.mem_cons_self
  obtain ⟨n, en⟩ : ∃ n, d.ideal ι = [n] := look_known (by simp) p
  obtain ⟨hx, -⟩ := number (C := C) b.data (a := d) (by simp) sd en
  simp only [List.map, ideal_tab, en, ideal] at p
  have k := b.data t (.inr ⟨0, len, by simp⟩)
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero l2
  have w := words_pos h
  obtain ⟨l0, in1, r1⟩ := entryW 1 (by decide) k p.1 (by decide) p.2 hl
  obtain ⟨-, -, r0⟩ := entryW 0 (by decide) k p.1 (by decide) p.2 hl
  have n2 : n / 2 < q := by
    have := in1 _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)
    simp only [zero_ne_one, if_false] at this
    rcases w with w | w <;> rw [w] at this <;> omega
  have qq : 2 * F.words * q / (2 * F.words) = q := Nat.mul_div_cancel_left _ (by omega)
  have nn : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by rcases w with w | w <;> rw [w] at small <;> omega)
  have inp : ([In.table t 0 (2 * F.words * q), .word d].map (·.read s.mem s.env)).flatten = (s.env t).asTable ++ [BitVec.ofNat 64 n] := by
    simp [In.read, hx, ← l0]
  generalize (s.env t).asTable = T at *
  have last : (T ++ [BitVec.ofNat 64 n]).getD (2 * F.words * q) 0 = BitVec.ofNat 64 n := by simp [← l0]
  have dig : Digit F.words q (T ++ [BitVec.ofNat 64 n]) := ⟨by simp [l0], by rw [last, nn]; omega⟩
  refine ⟨rfl, by simp only [Rel.pre, inp, qq]; exact dig, fun m r => ⟨?_, fun i _ h2 c => ?_⟩⟩
  · simp only [Rel.holds, Rel.flat, inp, qq] at r
    simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil] at r
    obtain ⟨Y, e1, e2⟩ := r dig
    rw [last, nn] at e1 e2
    have le : 2 * F.words * (n / 2) + 2 * F.words ≤ T.length := by rw [l0, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ n2
    have pl (y) (hy : y < 2) : (F.place false 0 (2 * F.words * q) (n / 2) y).map (T.getD · 0) = (((T ++ [BitVec.ofNat 64 n]).drop (2 * F.words * (n / 2))).drop (y * F.words)).take F.words := by
      have : y * F.words ≤ F.words := by nlinarith
      rw [List.drop_drop, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ← range_getD _ (by omega)]
      simp only [Forms.place, Bool.false_eq_true, if_false, zero_ne_one, List.map_map]
      exact List.map_congr_left fun j _ => by simp only [Function.comp]; congr 2; ring
    rw [pl _ (by decide)] at r0 r1
    simp only [zero_mul, one_mul, List.drop_zero] at r0 r1
    obtain ⟨ex, ey⟩ := List.append_inj e1 (by rw [length_span, List.length_take, List.length_drop, List.length_append]; omega)
    have r1 := (rep_whole (by decide)).1 (weaken h (.inl rfl) r1)
    have := e2 _ _ rfl r1.1
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Elem.value, Ideal.cast, List.map, ideal_tab, en, ideal, gives,
      List.getD_cons_zero, List.headD_cons, ZMod.natCast_zmod_val]
    refine ⟨(show List.map m _ = _ from ex) ▸ weaken h (.inr rfl) r0, (rep_whole (c := 32) (by decide)).2 ((show List.map m _ = _ from ey) ▸ ⟨this.1, this.2.trans ?_, nofun⟩)⟩
    rw [r1.2.1]
    split <;> simp [*]; ring
  · simp only [List.not_mem_nil, false_or, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at c
    exact c.elim (absurd · (h2 _ List.mem_cons_self)) (absurd · (h2 _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem val_inj {b : ℕ} : ∀ {x y : List W}, x.length = y.length → (∀ w ∈ x, w.toNat < 2 ^ b) → (∀ w ∈ y, w.toNat < 2 ^ b) → val b x = val b y → x = y
  | [], [], _, _, _, _ => rfl
  | a :: x, c :: y, l, hx, hy, e => by
    have h1 := hx a List.mem_cons_self; have h2 := hy c List.mem_cons_self
    have := congrArg (· % 2 ^ b) e
    simp only [val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this e
    rw [BitVec.eq_of_toNat_eq this, val_inj (by simpa using l) (fun w h => hx w (List.mem_cons_of_mem _ h)) (fun w h => hy w (List.mem_cons_of_mem _ h))
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (by omega))]

theorem whole_length (h : Pair C F) {x v} (a : whole F C.p 34 x v) : x.length = F.words := by rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> exact a.1.1

theorem canonical (h : Pair C F) {x y v} (a : whole F C.p 34 x v) (b : whole F C.p 34 y v) : x = y := by
  have e : val (radix F) x = val (radix F) y := by rw [← ZMod.val_cast_of_lt (a.2.2 rfl), ← ZMod.val_cast_of_lt (b.2.2 rfl), a.2.1, b.2.1]
  have t {x} (a : Tight x) : ∀ w ∈ x, w.toNat < 2 ^ 58 := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := a.2 i (a.1 ▸ hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    split at this <;> omega
  refine val_inj ((whole_length h a).trans (whole_length h b).symm) ?_ ?_ e <;> rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
  exacts [fun w _ => w.isLt, t a.1, fun w _ => w.isLt, t b.1]

theorem digit_pack (L : Asm.Look) (pre : List W) (l : pre.length = L.digits) (a b c d j : ℕ) (hj : j < 4) (hw : L.width = 16 ∨ L.width = 15 := by simp [Asm.threeLook]) :
    L.digit (pre ++ pack [a, b, c, d]) j = [a, b, c, d].getD j 0 % 2 ^ L.width := by
  simp only [Asm.Look.digit, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero, ← l, pack, List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rcases hw with w | w <;> rw [w] <;> simp <;> omega

theorem flatten_getD {α : Type} {n : ℕ} (z : α) : ∀ (l : List (List α)) (r : List α), (∀ x ∈ l, x.length = n) → ∀ j k, j < l.length → k < n →
    (l.flatten ++ r).getD (n * j + k) z = (l.getD j []).getD k z
  | x :: l, r, h, 0, k, _, hk => by
    have := h x List.mem_cons_self
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < x.length by omega)]
  | x :: l, r, h, j + 1, k, hj, hk => by
    have := h x List.mem_cons_self
    have ih := flatten_getD z l r (fun y hy => h y (List.mem_cons_of_mem _ hy)) j k (by simpa using hj) hk
    rw [List.flatten_cons, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [this, Nat.mul_succ]; omega),
      show n * (j + 1) + k - x.length = n * j + k by rw [this, Nat.mul_succ]; omega, ← List.getD_eq_getElem?_getD, ih, List.getD_cons_succ]

theorem meets_three {z t off len limbs groups a0 a1 a2 a3 f} (g0 : 0 < groups) (sm : ∀ a ∈ [a0, a1, a2, a3], Small a)
    (B : Behaves Φ ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat limbs), .int (.ofNat groups), .items 4, a0, a1, a2, a3], f, 0⟩
      ⟨.three groups, .cells ((List.range 4).map fun j => span (z + limbs * j) 3).flatten :: (List.range groups).map (fun g => .table t (off + 4 * limbs * g) 12) ++
        [.halves [a0, a1, a2, a3]], (List.range 4).map fun j => span (z + limbs * j) 3, 0, []⟩) :
    Meets (impl h false) (ideal C R Q sh) Φ ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat limbs), .int (.ofNat groups), .items 4, a0, a1, a2, a3], f, 0⟩ := by
  refine meets_cells' rfl B fun known a ι ν s e b => ?_
  obtain ⟨k, hk⟩ : ∃ k, off % (4 * limbs * groups) / 4 = k := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, (if off < 4 * limbs * groups then 0 else 1) = y := ⟨_, rfl⟩
  obtain ⟨nm, hn⟩ : ∃ y, (if off < 4 * limbs * groups then "three.x" else "three.y") = y := ⟨_, rfl⟩
  let lane (x : Arg × ℕ) : Src × Elem := if k + 3 < limbs then (⟨[z - k + limbs * x.2 + k, z - k + limbs * x.2 + k + 1, z - k + limbs * x.2 + k + 2], 48 + k⟩, .cast nm [.tab t 0 0, x.1])
    else (F.flat (z - k + limbs * x.2) 33, .join ((List.range (k / 3)).map fun j => ⟨[z - k + limbs * x.2 + 3 * j, z - k + limbs * x.2 + 3 * j + 1, z - k + limbs * x.2 + 3 * j + 2], 48 + 3 * j⟩) nm [.tab t 0 0, x.1])
  have : (limbs = F.words ∧ groups ≤ 64 ∧ off < 2 * (4 * limbs * groups) ∧ off % (4 * limbs * groups) = 4 * k ∧ k % 3 = 0 ∧ k + 3 ≤ limbs ∧ k ≤ z) ∧
      a = { lanes := [a0, a1, a2, a3].zipIdx.map lane, needs := [("length", [.tab t 0 0, .int (2 * (4 * limbs * groups) : ℕ)])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> rw [hk, hn] at e <;> exact ⟨⟨e.1.1, e.1.2.2⟩, e.2.symm⟩
  obtain ⟨⟨rfl, g64, o2, o4, k3, kl, kz⟩, rfl⟩ := this
  have w := words_pos h
  have hl : (ι t)[1]? = some (2 * (4 * F.words * groups)) := b.needs _ List.mem_cons_self
  have K := b.data t (.inr ⟨off, len, by simp⟩)
  have y2 : y < 2 := by split at hy <;> omega
  have oy : off = y * (4 * F.words * groups) + 4 * k := by
    split at hy <;> subst hy
    · rwa [Nat.mod_eq_of_lt ‹_›, ← zero_add (4 * k), ← zero_mul (4 * F.words * groups)] at o4
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at o4; omega
  have mem (j) (hj : j < 4) : lane ([a0, a1, a2, a3].getD j a0, j) ∈ [a0, a1, a2, a3].zipIdx.map lane :=
    List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl))
  -- the entry of each digit
  have each (j) (hj : j < 4) : ∃ n full, (value s.env ([a0, a1, a2, a3].getD j a0)).number % 2 ^ 15 = n ∧ n / 2 < 4 * groups ∧
      whole F C.p 34 full ((ideal C R Q sh).cast ι nm [.tab t 0 0, [a0, a1, a2, a3].getD j a0]) ∧ (s.env t).asTable.length = 2 * (4 * F.words * groups) ∧
      ∀ i < F.words, full.getD i 0 = (s.env t).asTable.getD (y * (4 * F.words * groups) + n / 2 / 4 * (4 * F.words) + 4 * i + n / 2 % 4) 0 := by
    have m : [a0, a1, a2, a3].getD j a0 ∈ [a0, a1, a2, a3] := by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp
    have mj := mem j hj
    generalize [a0, a1, a2, a3].getD j a0 = x at *
    have p : asks C Q sh nm [ι t, x.ideal ι] := by
      by_cases c : k + 3 < F.words
      · rw [show lane (x, j) = _ from if_pos c] at mj; exact b.lanes _ _ _ (.inl mj)
      · rw [show lane (x, j) = _ from if_neg c] at mj; exact b.lanes _ _ _ (.inr (.inr ⟨_, mj⟩))
    obtain ⟨n, e⟩ := look_known (by split at hn <;> simp [← hn]) p
    rw [e] at p
    have p : (ι t).head? = some 1 ∧ 3 + 2 * (n % 2 ^ 15 / 2) < (ι t).length := by split at hn <;> subst hn <;> exact p
    obtain ⟨l0, in1, r⟩ := entry y y2 K p.1 le_rfl p.2 hl
    obtain ⟨-, in1, -⟩ := entryW 1 (by decide) K p.1 le_rfl p.2 hl
    refine ⟨n % 2 ^ 15, _, congrArg (· % 2 ^ 15) (number (C := C) b.data (by simp only [List.mem_cons] at m ⊢; tauto) (sm x m) e).1, ?_, (rep_whole (by decide)).1 (Eq.mpr (congrArg (rep F C.p 34 _) ?_) r), l0, fun i hi => ?_⟩
    · have := in1 _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)
      simp only [if_true, Nat.mul_div_cancel_left _ two_pos] at this
      rcases w with w | w <;> rw [w] at this <;> omega
    · simp only [Ideal.cast, List.map, ideal_tab, e]
      split at hn <;> rename_i c <;> subst hn
      · rw [show y = 0 from hy ▸ if_pos c]; rfl
      · rw [show y = 1 from hy ▸ if_neg c]; rfl
    · simp [Forms.place, List.getD_eq_getElem?_getD, hi]
  refine ⟨rfl, trivial, fun m r fr => ?_⟩
  have new (j) (hj : j < 4) (i) (hi : i < 3) {full} (hf : whole F C.p 34 full ((ideal C R Q sh).cast ι nm [.tab t 0 0, [a0, a1, a2, a3].getD j a0])) :
      m (z + F.words * j + i) = full.getD (k + i) 0 := by
    obtain ⟨n, full', e, lt, hf', l0, at'⟩ := each j hj
    rw [canonical h hf hf', at' _ (by omega)]
    simp only [Rel.holds, Rel.flat, List.map_cons, List.map_append, List.map_map, List.flatten_cons, List.flatten_append, List.map_nil, List.flatten_nil, List.append_nil, Function.comp_def, In.read, List.append_assoc] at r
    obtain ⟨T, hT⟩ : ∃ T, T = (List.range groups).map fun g => ((s.env t).asTable.drop (off + 4 * F.words * g)).take 12 := ⟨_, rfl⟩
    rw [← hT] at r
    have lT : ∀ x ∈ T, x.length = 12 := by
      simp only [hT, List.forall_mem_map, List.mem_range, Function.comp, In.read, List.length_take, List.length_drop, l0]
      intro g hg
      have : 4 * F.words * (g + 1) ≤ 4 * F.words * groups := Nat.mul_le_mul_left _ hg
      have : y * (4 * F.words * groups) ≤ 1 * (4 * F.words * groups) := Nat.mul_le_mul_right _ (by omega)
      rw [mul_add] at *; omega
    have lp : (((List.range 4).map fun j => span (z + F.words * j) 3).flatten.map s.mem).length = 12 := by simp [span, List.range_succ]
    have dg := digit_pack (Asm.threeLook groups) (((List.range 4).map fun j => span (z + F.words * j) 3).flatten.map s.mem ++ T.flatten)
      (by rw [List.length_append, lp, List.length_flatten, List.map_congr_left lT]; simp [Asm.threeLook, hT, mul_comm, Function.comp_def]) (value s.env a0).number (value s.env a1).number (value s.env a2).number (value s.env a3).number j hj
    rw [show [(value s.env a0).number, _, _, _].getD j 0 % 2 ^ (Asm.threeLook groups).width = n by rw [← e]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl, List.append_assoc] at dg
    have := r j hj (by rw [dg]; exact lt) i hi
    rw [dg] at this
    simp only [Asm.threeLook] at this
    rw [← List.append_nil (List.flatten _), flatten_getD 0 _ _ (by simp [span]) j i (by simpa using hj) hi] at this
    rw [List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega), lp, show 12 + 12 * (n / 2 / 4) + 4 * i + n / 2 % 4 - 12 = 12 * (n / 2 / 4) + (4 * i + n / 2 % 4) by omega,
      ← List.getD_eq_getElem?_getD, flatten_getD 0 _ _ lT _ _ (by simp [hT]; omega) (by omega)] at this
    simp only [hT, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hj, List.getElem?_range (show n / 2 / 4 < groups by omega), Option.map_some, Option.getD_some,
      Function.comp, In.read] at this
    rw [getD_window _ (by omega), ← List.getElem?_map, ← List.getD_eq_getElem?_getD, span_getD hi] at this
    rw [this, oy]; congr 1; ring
  refine ⟨fun x' hx' => ?_, fun i _ h2 c => ?_⟩
  · obtain ⟨⟨x, j⟩, hx, rfl⟩ := List.mem_map.1 hx'
    have hx : [a0, a1, a2, a3][j]? = some x := List.mem_zipIdx_iff_getElem?.1 hx
    have hj : j < 4 := (List.getElem?_eq_some_iff.1 hx).1
    obtain rfl : x = [a0, a1, a2, a3].getD j a0 := by rw [List.getD_eq_getElem?_getD, hx]; rfl
    obtain ⟨n, full, -, -, hf, -⟩ := each j hj
    have mj := mem j hj
    by_cases c : k + 3 < F.words
    · rw [show lane (_, j) = _ from if_pos c]
      dsimp only
      rw [rep, if_neg (by omega), if_pos (by omega)]
      refine ⟨full, hf, ?_⟩
      have a := new j hj 0 (by decide) hf; have b := new j hj 1 (by decide) hf; have c := new j hj 2 (by decide) hf
      simp only [add_zero] at a
      simp only [List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.add_sub_cancel_left, ← a, ← b, ← c, show z - k + F.words * j + k = z + F.words * j by omega, add_zero]
    · rw [show lane (_, j) = _ from if_neg c] at mj ⊢
      refine weaken h (.inr rfl) ((rep_whole (by decide)).2 (Eq.mpr (congrArg (whole F C.p 34 · _) ?_) hf))
      refine List.ext_getElem (by simp [Forms.flat, whole_length h hf]) fun i h1 h2 => ?_
      rw [← getD_get _ 0 h2]
      have hi : i < F.words := by simpa [Forms.flat] using h1
      simp only [Forms.flat, List.getElem_map, List.getElem_range]
      by_cases c : k ≤ i
      · rw [show z - k + F.words * j + i = z + F.words * j + (i - k) by omega, new j hj _ (by omega) hf, Nat.add_sub_cancel' c]
      · have mp : (⟨[z - k + F.words * j + 3 * (i / 3), z - k + F.words * j + 3 * (i / 3) + 1, z - k + F.words * j + 3 * (i / 3) + 2], 48 + 3 * (i / 3)⟩ : Src) ∈ (List.range (k / 3)).map fun u =>
            (⟨[z - k + F.words * j + 3 * u, z - k + F.words * j + 3 * u + 1, z - k + F.words * j + 3 * u + 2], 48 + 3 * u⟩ : Src) :=
          List.mem_map.2 ⟨i / 3, List.mem_range.2 (by omega), rfl⟩
        have q := b.srcs _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mj, mp⟩))
        rw [b.parts _ _ _ _ mj _ mp] at q
        simp only [rep, if_neg (show ¬ (48 + 3 * (i / 3)) / 16 = 1 by omega), if_pos (Nat.le_add_right 48 _), Nat.add_sub_cancel_left] at q
        obtain ⟨u, hu, q⟩ := q
        rw [canonical h hu hf] at q
        rw [fr _ (by simp) (by
          simp only [List.mem_flatten, List.mem_map, List.mem_range, span]
          rintro ⟨_, ⟨j', _, rfl⟩, c'⟩
          obtain ⟨i', l3, c'⟩ := List.mem_map.1 c'
          rw [List.mem_range] at l3
          have : ¬ k + 3 < F.words := ‹_›
          rcases w with w | w <;> rw [w] at c' this kl <;> omega)]
        have := congrArg (·.getD (i % 3) 0) q
        obtain e | e | e : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        all_goals
          simp only [e, List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ] at this
          convert this using 2 <;> omega
  · simp only [List.not_mem_nil, false_or, List.mem_flatten, List.mem_map, List.mem_range, span] at c
    obtain ⟨_, ⟨j, hj, rfl⟩, c⟩ := c
    obtain ⟨i', hi, rfl⟩ := List.mem_map.1 c
    refine absurd ?_ (h2 _ (mem j hj))
    simp only [lane, List.mem_range] at hi ⊢
    split
    · simp only [List.mem_cons]; omega
    · exact List.mem_map.2 ⟨k + i', List.mem_range.2 (by omega), by omega⟩

theorem act_vec (h : Pair C F) {known} {k : Call} {a} (n : k.name ∈ F.vec.names) (c : k.args.any (· matches .cell _ | .cells ..)) (e : F.act known k = some a) : F.vec.act known k = some a := by
  obtain ⟨n1, n2, n3, n4⟩ := h.fine.names _ n
  have n5 : k.name ≠ "scanThree" ∧ k.name ≠ "lent" := ⟨fun e => n1 (by rw [e]; decide), fun e => n1 (by rw [e]; decide)⟩
  rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;>
    simp only [Forms.act, n2, n3, n4, n5, forms384, forms521, List.headD_cons, List.getD_cons_succ, List.getD_nil, String.reduceAppend, String.reduceEq, if_false, if_true] at e <;> exact (if_neg fun c => c.2.1 n).symm.trans ((if_pos (by exact c)).symm.trans e)

theorem meets_done {lanes} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))} {a n u e v w secret f} (s1 : secret ≤ 1)
    (pl : ∀ j < 2 * e, ∀ k ∈ F.place lanes secret n (j / 2) (j % 2), k < n) {name} (hn : name = (if lanes then F.vec.name else "field" ++ F.name) ++ ".table done")
    (nw : lanes → ¬ (F.vec.woven ∧ secret = 1))
    (B : ∀ s, Φ ⟨name, [.cells a n, u, .int (.ofNat e), v, w, .int (.ofNat secret)], f, 1⟩ s = some ⟨s.mem, fun i => if i = f then .table ((span a n).map s.mem) else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, [.cells a n, u, .int (.ofNat e), v, w, .int (.ofNat secret)], f, 1⟩ := by
  intro known act ι ν s q b
  have : act = { outs := [.table secret n ((List.range e).flatMap fun i => [0, 1].map fun y => ⟨(F.place lanes secret n i y).map (a + ·), if lanes then F.vec.stored else 34⟩)] } := by
    have q : F.act known _ = _ := q
    subst hn
    cases lanes <;> simp only [Bool.false_eq_true, if_false, if_true] at q
    · rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at q <;> exact q.symm
    · have q := act_vec h (by simp [Vector.names]) rfl q
      have ne (x) (hx : x ∈ [".split", ".merge", ".entry"]) : F.vec.name ++ ".table done" ≠ F.vec.format ++ x := fun e => by
        have := congrArg (·.toList.getLast?) e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [String.toList_append, List.getLast?_append] at this
        have := congrArg (·.toList.reverse.take 3) e
        simp [String.toList_append] at this
      simp only [Vector.act, ne _ (.head _), ne _ (.tail _ (.head _)), ne _ (.tail _ (.tail _ (.head _))), if_false, if_true, nw rfl, Option.ite_none_left_eq_some, Option.some.injEq] at q
      exact q.2.symm
  subst this
  refine ⟨_, B s, by simp, fun _ _ _ => rfl, fun j o ho => ?_, fun i hi => if_neg (by simp at hi; omega)⟩
  match j, ho with
  | 0, ho =>
    cases ho
    show is _ _ _ (if f = f then _ else _) _
    rw [if_pos rfl]
    refine ⟨s1, length_span .., fun j hj => ?_⟩
    have fl : ((List.range e).flatMap fun i => [0, 1].map fun y => (⟨(F.place lanes secret n i y).map (a + ·), if lanes then F.vec.stored else 34⟩ : Src)) =
        (List.range (2 * e)).map fun j => ⟨(F.place lanes secret n (j / 2) (j % 2)).map (a + ·), if lanes then F.vec.stored else 34⟩ := by
      clear * -
      induction e with
      | zero => rfl
      | succ e ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]; simp [Nat.mul_add_div, Nat.mul_add_mod]
    have s0 := b.srcs
    simp only [List.flatMap_nil, List.flatMap_singleton, Out.srcs, List.nil_append, fl, List.forall_mem_map, List.mem_range] at s0
    simp only [fl, List.length_map, List.length_range] at hj
    refine ⟨pl j hj, ?_⟩
    simp only [fl, List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val]
    rw [show (if lanes = true then F.vec.entry ((span a n).map s.mem) secret (j / 2) (j % 2) else _) = (F.place lanes secret n (j / 2) (j % 2)).map (((span a n).map s.mem).getD · 0) by
      split; exacts [by simp only [Vector.entry, nw ‹_›, if_false, length_span, Forms.place, ‹lanes = true›, if_true], rfl]]
    convert s0 j hj using 1
    rw [List.map_map]
    exact List.map_congr_left fun k hk => span_getD (pl j hj k hk) _

end NistP.GoSmall.Trace.Link
