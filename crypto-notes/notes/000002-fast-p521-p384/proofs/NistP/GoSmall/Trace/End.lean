import NistP.GoSmall.Trace.Tie
import NistP.GoSmall.Trace.Eqns
import NistP.GoSmall.Check.TraceExpect
/-! # What the expected trees give -/
namespace NistP.GoSmall.Trace
set_option exponentiation.threshold 600
open Classical SmallBase
variable {C : Curve} {R : C.S} {Q : C.Point} {s : Sums} {K : Consts} {ι : ℕ → List ℕ}

instance : NeZero C.p := ⟨C.p_prime.ne_zero⟩

theorem basic : (ideal C R Q s).Basic C.p := ⟨fun _ => rfl, fun _ => rfl, fun a => a.val_lt⟩
theorem free_asks (f : String) (h : free f) (a) : (ideal C R Q s).pre f a := by
  simp only [free, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ideal, asks]

@[simp] theorem head_bytes (b : Bytes) : (bytes b).head? = some 2 := rfl
@[simp] theorem unbytes_bytes (b : Bytes) : unbytes (bytes b) = b := by simp [unbytes, bytes, Function.comp_def]

/-- The inputs from `a` on describe the tables `t`. -/
def Describes (K : Consts) (ι : ℕ → List ℕ) (a secret : ℕ) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < K.shape.count, ∃ len, ι (a + m) = tableOf secret len (t.getD m []) ∧ K.entry * (t.getD m []).length ≤ len

structure Consts.Of (K : Consts) (C : Curve) : Prop where
  p : K.p = C.p
  n : K.n = C.n
  b : K.b = C.b
  size : K.size = C.bytes ∧ C.bytes ≤ 66
  suits : Suits C K.shape
  offset : K.offset = K.shape.offset C.n ∧ K.started = K.shape.ahead C.n ∧ K.offset + C.n < 2 ^ 576 ∧ 3 * C.n < 2 ^ 576 ∧ K.started ≤ K.offset
  entry : 0 < K.entry
  short : ∀ m < K.shape.count, K.entry * 2 ^ (K.shape.first (m + 1) - K.shape.first m - 1) ≤ K.len m ∧ K.shape.first (m + 1) - K.shape.first m ≤ 15
  four : K.style = 2 → 4 ∣ K.shape.columns

theorem Consts.Of.describes (k : K.Of C) {a secret E} {P : C.Point} {t} (ht : Tables K.shape E P t)
    (e : ∀ m < K.shape.count, ι (a + m) = tableOf secret (K.len m) (t.getD m [])) : Describes K ι a secret t :=
  fun m hm => ⟨_, e m hm, (ht m hm).1 ▸ (k.short m hm).1⟩

theorem flat_getD {α : Type} (f g : α → ℕ) : ∀ (l : List α) (i : ℕ) (h : i < l.length),
    (l.flatMap fun q => [f q, g q]).getD (2 * i) 0 = f l[i] ∧ (l.flatMap fun q => [f q, g q]).getD (2 * i + 1) 0 = g l[i]
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | _ :: l, i + 1, h => by simpa [Nat.mul_succ] using flat_getD f g l i (by simpa using h)

theorem length_flat {α : Type} (f g : α → ℕ) (l : List α) : (l.flatMap fun q => [f q, g q]).length = 2 * l.length := by
  induction l <;> simp_all; omega

local notation "S" => real C.p (ideal C R Q s) ι

theorem digit_real {z u m j : ℕ} (hj : j < K.shape.columns) : (S).digit K z [u] m j = [K.shape.mark u m j + 2 ^ 15 * z] := by
  have i (s : Shape) (t) : ∀ lo, Shape.index ⟨s.columns, s.teeth, s.count, 0, 0⟩ u j lo t = s.index u j lo t := by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih => intro lo; simp only [Shape.index, ih]
  have e : Shape.mark ⟨K.shape.columns, K.shape.teeth, K.shape.count, 0, 0⟩ u m j = K.shape.mark u m j := by simp only [Shape.mark, Shape.first, i]; rfl
  simp [Sig.digit, real, ideal, gives_eq, hj, e]

/-- The points that are looked up, and the conditions of the lookups. -/
theorem picks_real (k : K.Of C) {name : String} {secret : ℕ} (hn : name = "pick" ∧ secret = 0 ∧ K.style = 0 ∨ name = "scan" ∧ secret = 1) {P P' : C.Point} {F F' t t'}
    (ht : Tables K.shape F P t) (ht' : Tables K.shape F' P' t') {a a' : ℕ} (d : Describes K ι a secret t) (d' : Describes K ι a' secret t') (sides u u' : ℕ) :
    let l := (S).picks K secret sides (a, [u]) (a', [u'])
    (S).points K name l = (ops C).rows K.shape sides t t' u u' ∧ (∀ x ∈ (S).found K name l, asks C Q s x.1 x.2) ∧
      ∀ x ∈ l, ∃ T e, x = [T, [e + 2 ^ 15 * secret]] ∧ T.head? = some secret ∧ K.entry * (e / 2 + 1) ≤ T.getD 1 0 := by
  have h := k.suits.1
  have short := fun m hm => (k.short m hm).2
  have one {F P t a} (ht : Tables K.shape F P t) (d : Describes K ι a secret t) {m} (hm : m < K.shape.count) (u j : ℕ) :
      (S).points K name [[ι (a + m), [K.shape.mark u m j + 2 ^ 15 * secret]]] = [(ops C).entry (t.getD m []) (K.shape.mark u m j)] ∧
        (∀ y ∈ (S).looks K name [ι (a + m), [K.shape.mark u m j + 2 ^ 15 * secret]], asks C Q s y.1 y.2) ∧ (ι (a + m)).head? = some secret ∧ K.entry * (K.shape.mark u m j / 2 + 1) ≤ (ι (a + m)).getD 1 0 := by
    obtain ⟨len, e, le⟩ := d m hm
    have lt : K.shape.mark u m j / 2 < (t.getD m []).length := (ht m hm).1 ▸ (Shape.mark_lt h u m j)
    have few : K.shape.mark u m j < 2 ^ 15 := by
      have := (Shape.mark_lt h u m j)
      have : 2 ^ (K.shape.first (m + 1) - K.shape.first m - 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos (by have := short m hm; omega)
      omega
    generalize K.shape.mark u m j = k at *
    generalize t.getD m [] = L at *
    have g := flat_getD (fun q : C.F × C.F => q.1.val) (·.2.val) _ _ lt
    have x : (tableOf secret len L).getD (2 + 2 * (k / 2)) 0 = _ := (by rw [add_comm]; rfl : _ = _).trans g.1
    have y : (tableOf secret len L).getD (3 + 2 * (k / 2)) 0 = _ := (by rw [add_comm]; rfl : _ = _).trans g.2
    have z : 3 + 2 * (k / 2) < (tableOf secret len L).length := by simp only [tableOf, List.length_cons, length_flat]; omega
    have w : K.entry * (k / 2 + 1) ≤ (tableOf secret len L).getD 1 0 := (Nat.mul_le_mul_left _ lt).trans le
    have hd : (tableOf secret len L).head? = some secret := rfl
    have m1 : ((C.p - 1 : ℕ) : C.F) = -1 := by rw [Nat.cast_sub C.p_prime.one_le]; simp
    rw [e]
    simp only [List.getD_eq_getElem?_getD] at x y
    generalize tableOf secret len L = T at *
    rw [List.getElem?_eq_getElem z, Option.getD_some] at y
    have sh : k >>> 1 = k / 2 := Nat.shiftRight_eq_div_pow ..
    rcases hn with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, ?_, hd, w⟩ <;> rcases Nat.mod_two_eq_zero_or_one k with c | c <;>
        simp [Sig.points, Sig.looks, hs, real, Sig.f, ideal, gives_eq, asks_eq, x, y, z, hd, c, Ops.entry, Ops.neg, ops, ringOps, lt]
    · have b1 : (k + 32768) &&& 32767 = k := (Nat.and_two_pow_sub_one_eq_mod _ 15).trans (by omega)
      have b2 : (k + 32768) % 32768 = k := by omega
      have b3 : (k + 32768) % 2 = k % 2 := by omega
      refine ⟨?_, ?_, hd, w⟩ <;> simp only [Sig.points, Sig.looks, mul_one, Nat.reducePow] <;> split <;> rcases Nat.mod_two_eq_zero_or_one k with c | c <;>
        simp [b1, b2, b3, real, Sig.f, ideal, gives_eq, asks_eq, x, y, z, hd, c, sh, m1, Ops.entry, Ops.neg, ops, ringOps, lt, -Nat.cast_pred, -Nat.cast_sub]
  have c (k) : k % K.shape.columns < K.shape.columns := Nat.mod_lt _ h.columns
  have r (k) : k % K.shape.count < K.shape.count := Nat.mod_lt _ h.count.1
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Sig.points, Sig.picks, Ops.rows, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp]
    split <;> rw [digit_real (c k)]
    exacts [List.head_eq_of_cons_eq (one ht d (r _) ..).1, List.head_eq_of_cons_eq (one ht' d' (r _) ..).1]
  · simp only [Sig.found, Sig.picks, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨k, -, rfl⟩, hx⟩ := hx
    split at hx <;> rw [digit_real (c k)] at hx
    exacts [(one ht d (r _) ..).2.1 x hx, (one ht' d' (r _) ..).2.1 x hx]
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    simp only
    split <;> rw [digit_real (c k)]
    exacts [⟨_, _, rfl, (one ht d (r _) ..).2.2⟩, ⟨_, _, rfl, (one ht' d' (r _) ..).2.2⟩]

theorem low_bit {a b c d : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) (hd : d < 2 ^ 16) : ∀ r < 4,
    (a ||| b <<< 16 % 2 ^ 64 ||| c <<< 32 % 2 ^ 64 ||| d <<< 48 % 2 ^ 64) >>> (16 * r) &&& 1 = [a, b, c, d].getD r 0 &&& 1 := by
  have far {x : ℕ} (h : x < 2 ^ 16) {i} (hi : 16 ≤ i) : x.testBit i = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hi))
  have one (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by rw [Nat.and_one_is_mod, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e]
  intro r hr
  rw [one, one]
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  interval_cases r <;> simp [far ha, far hb, far hc, -Nat.testBit_zero]

theorem signed_real {m} {l : List (List (List ℕ))} (four : K.style = 2 → 4 ∣ l.length) (h : ∀ x ∈ l, ∃ T e, x = [T, [e]] ∧ e < 2 ^ 16) :
    ((S).signed K l).map ((S).looks K m) = l.map ((S).looks K m) := by
  unfold Sig.signed; split; swap; · rfl
  rename_i st
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  rw [List.length_map] at hi
  obtain ⟨n, hn⟩ := four st
  choose! T e he using fun j (hj : j < l.length) => h _ (List.getElem_mem hj)
  have g (j) (hj : j < 4) : (l.getD (i - i % 4 + j) []).getD 1 [0] = [e (i - i % 4 + j)] ∧ e (i - i % 4 + j) < 2 ^ 16 := by
    have lt : i - i % 4 + j < l.length := by omega
    rw [List.getD_eq_getElem _ _ lt, (he _ lt).1]; exact ⟨rfl, (he _ lt).2⟩
  have b := low_bit (g 0 (by decide)).2 (g 1 (by decide)).2 (g 2 (by decide)).2 (g 3 (by decide)).2 (i % 4) (Nat.mod_lt _ (by decide))
  have c : [e (i - i % 4 + 0), e (i - i % 4 + 1), e (i - i % 4 + 2), e (i - i % 4 + 3)].getD (i % 4) 0 = e i := by
    have : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have k : i - i % 4 + i % 4 = i := by omega
    generalize i % 4 = r at *
    interval_cases r <;> exact congrArg e k
  have o : (S).odd l i = [e i &&& 1] := by
    rw [← c, ← b]
    simp only [Sig.odd, Sig.f, real, ideal, (g 0 (by decide)).1, (g 1 (by decide)).1, (g 2 (by decide)).1, (g 3 (by decide)).1, gives_eq, List.getD_cons_zero]
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, (he i hi).1, o, Sig.looks, st]
  rfl

theorem lengths_real (h : ∀ x ∈ K.lengths, (ι x.1)[1]? = some x.2) : ∀ x ∈ (S).lengths K, asks C Q s x.1 x.2 := by
  intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy

theorem RTree.Holds.needing {D : Ideal} {n r} (h : ∀ x ∈ n, D.pre x.1 x.2) : ∀ {t : RTree (List ℕ)}, t.Holds D r → (t.needing n).Holds D r
  | .ret .., k | .fork .., k => ⟨List.forall_mem_append.2 ⟨h, k.1⟩, k.2⟩
theorem RTree.Holds.bind {D : Ideal} {r r' k} (h : (k r).Holds D r') : ∀ {t : RTree (List ℕ)}, t.Holds D r → (t.bind k).Holds D r'
  | .ret .., g => RTree.Holds.needing g.1 (g.2 ▸ h)
  | .fork .., ⟨n, c, e, g⟩ => ⟨n, c, e, by split at g <;> rename_i z; exacts [(if_pos z).mpr (h.bind g), (if_neg z).mpr (h.bind g)]⟩
theorem RTree.Holds.then {D : Ideal} {r} {t : RTree (List ℕ)} (f : List (List ℕ) → List (List ℕ)) (h : t.Holds D r) : (t.bind fun v => .ret [] (f v)).Holds D (f r) :=
  RTree.Holds.bind (k := fun v => .ret [] (f v)) ⟨by simp, rfl⟩ h

theorem big : 216 < C.p := by
  have := C.n_lower; have := C.bits_large; have := C.n_lt_p
  have : 2 ^ 8 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega
theorem set_real (a : ℕ) : (S).set [a] = a := rfl
theorem set_val (a : C.F) : (S).set [a.val] = a := ZMod.natCast_zmod_val a

theorem head_real {h : Ops.Head C.F} (e : ι K.head = tableOf 0 K.headLen [h.1, h.2]) : ((S).head K).1 = h ∧ ∀ x ∈ ((S).head K).2, asks C Q s x.1 x.2 := by
  simp [Sig.head, Sig.f, real, ideal, e, tableOf, gives_eq, asks_eq, C.p_prime.one_lt]

theorem table_real (secret len) (t : List (C.F × C.F)) : ((S).table secret len t).1 = tableOf secret len t ∧ ∀ x ∈ ((S).table secret len t).2, asks C Q s x.1 x.2 := by
  have fl : (t.flatMap fun q => [(S).get q.1, (S).get q.2]).flatten = t.flatMap fun q => [q.1.val, q.2.val] := by induction t <;> simp_all [real]
  have : ((S).table secret len t).1 = tableOf secret len t := congrArg (secret :: len :: ·) fl
  exact ⟨this, List.forall_mem_singleton.2 (congrArg (·[1]?) this)⟩
theorem starts_real {l : List ℕ} (h : ∀ a ∈ l, a < C.p) : ∀ x ∈ (S).starts (l.map ([·])), asks C Q s x.1 x.2 := by
  have := big (C := C)
  simp only [Sig.starts, List.map_cons, List.forall_mem_cons, List.map_map, List.forall_mem_map]
  exact ⟨this, h⟩

theorem seenAs_real (secret) (x y : ℕ) {a : ℕ} (ha : a < C.p) :
    let c := (ops C).seen 3 216 K.shape x y a
    ((S).seenAs K secret [x] [y] [a]).1 = (c.1, tableOf secret (K.len 0) c.2) ∧ ∀ z ∈ ((S).seenAs K secret [x] [y] [a]).2, asks C Q s z.1 z.2 := by
  refine ⟨?_, List.forall_mem_append.2 ⟨starts_real (l := [a]) (by simp [*]), (table_real ..).2⟩⟩
  simp only [Sig.seenAs, (table_real ..).1, show ∀ n, (S).num n = [n] from fun _ => rfl, set_real, Nat.cast_ofNat]; rfl

/-- What an entry returns of a comb. -/
def made (K : Consts) (secret : ℕ) (h : Ops.Head C.F) (t : List (List (C.F × C.F))) : List (List ℕ) :=
  [K.entry] :: tableOf 0 K.headLen [h.1, h.2] :: [t.length] :: t.zipIdx.map fun x => tableOf secret (K.len x.2) x.1

theorem comb_real (k : K.Of C) (x y : ℕ) (secret : ℕ) {z : Option ℕ} (hz : ∀ a ∈ z, a < C.p) :
    let c := (ops C).kept (·⁻¹) 3 216 K.shape x y (z.map Nat.cast)
    ((S).combOf K secret (z.map ([·])) [x] [y]).Holds (ideal C R Q s) (made K secret c.1 c.2) := by
  have np : ¬ C.p = C.n := C.n_lt_p.ne'
  have o : (S).toOps = ops C := rfl
  have iv : (S).inv K = (·⁻¹) := funext fun a => by simp [Sig.inv, Sig.set, Sig.f, real, ideal, gives_eq, k.p, np]
  have nn (n) : (S).num n = [n] := rfl
  have sz : (z.map ([·])).map (S).set = z.map Nat.cast := by cases z <;> rfl
  simp only [Sig.combOf, nn, sz, set_real, iv, o, Nat.cast_ofNat]
  refine ⟨?_, by simp only [made, List.map_map, Function.comp_def, (table_real ..).1, List.length_map, List.length_zipIdx]⟩
  simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
  refine ⟨⟨⟨?_, fun a _ => ?_⟩, (table_real ..).2⟩, fun a _ => (table_real ..).2⟩
  · rw [Option.toList_map]; exact starts_real (by simpa using hz)
  · simp [Sig.invNeeds, real, Sig.f, ideal, asks_eq, gives_eq, k.p, np, ZMod.val_lt]

theorem onCurve_real (k : K.Of C) {a b} {x y : ℕ} (ha : (S).f "words.setBytes" a = [x] ∧ asks C Q s "words.setBytes" a) (hb : (S).f "words.setBytes" b = [y] ∧ asks C Q s "words.setBytes" b) {no yes r}
    (hy : ∀ P : C.Point, x < C.p → y < C.p → IsAff P (x : C.F) y → (yes [x] [y]).Holds (ideal C R Q s) r)
    (hn : ¬ (x < C.p ∧ y < C.p ∧ ∃ P : C.Point, IsAff P (x : C.F) y) → no.Holds (ideal C R Q s) r) : ((S).onCurve K a b no yes).Holds (ideal C R Q s) r := by
  have := big (C := C)
  simp only [Sig.onCurve, ha.1, hb.1, k.p, k.b, show ∀ n, (S).num n = [n] from fun _ => rfl, set_real]
  refine ⟨by simp [ideal, ha.2, hb.2], if x < C.p ∧ y < C.p then 0 else 1, by by_cases x < C.p <;> by_cases y < C.p <;> simp [Sig.f, real, ideal, gives_eq, *], ?_⟩
  by_cases c : x < C.p ∧ y < C.p
  swap; · rw [if_pos (by simp [c])]; exact hn fun h => c ⟨h.1, h.2.1⟩
  rw [if_neg (by simp [c])]
  have e : ((x : C.F) * x - 3) * x = y * y - C.b ↔ (y : C.F) ^ 2 = x ^ 3 + -3 * x + C.b := ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  have z (u v : C.F) : (u.val + 2 ^ 576 - v.val) % 2 ^ 576 = 0 ↔ u = v := by
    have := C.p_lt_bytes.trans_le ((Nat.pow_le_pow_right (by decide) k.size.2).trans (show 256 ^ 66 ≤ 2 ^ 576 by decide))
    have := u.val_lt; have := v.val_lt; rw [← (ZMod.val_injective _).eq_iff]; omega
  refine ⟨by simp [ideal, asks_eq, c, C.b_lt]; omega, if (y : C.F) ^ 2 = x ^ 3 + -3 * x + C.b then 1 else 0,
    by simp only [Sig.f, real, ideal, gives_eq, List.getD_cons_zero, z, Nat.cast_ofNat, e]; split <;> rfl, ?_⟩
  by_cases q : (y : C.F) ^ 2 = x ^ 3 + -3 * x + C.b
  · rw [if_pos (by simp only [q]; decide)]; exact let ⟨P, i⟩ := C.exists_isAff_of_eqn q; hy P c.1 c.2 i
  · rw [if_neg (by simp only [q]; decide)]; exact hn fun ⟨_, _, _, i⟩ => q i.eqn

theorem decoded_real (k : K.Of C) (q : Bytes) {no yes r} (hy : ∀ (P : C.Point) (x y : C.F), IsAff P x y → q = C.encodeU P → (yes [x.val] [y.val]).Holds (ideal C R Q s) r)
    (hn : ¬ (∃ P ≠ 0, q = C.encodeU P) → no.Holds (ideal C R Q s) r) : ((S).decoded K (bytes q) no yes).Holds (ideal C R Q s) r := by
  have form (h : ∃ P ≠ 0, q = C.encodeU P) : ∃ (P : C.Point) (x y : C.F), IsAff P x y ∧ q = 4 :: (beBytes C.bytes x.val ++ beBytes C.bytes y.val) :=
    let ⟨P, h0, e⟩ := h; let ⟨x, y, i⟩ := exists_isAff h0; ⟨P, x, y, i, e.trans (Curve.encodeU_of_isAff i)⟩
  have nn (n) : (S).num n = [n] := rfl
  have ff (n l) : (S).f n l = (gives C R Q n l).getD 0 [] := rfl
  simp only [Sig.decoded, nn, ff, gives_eq, List.getD_cons_zero, unbytes_bytes, k.size.1]
  refine ⟨List.forall_mem_singleton.2 rfl, _, rfl, ?_⟩
  by_cases l : q.length = 1 + 2 * C.bytes
  swap; · rw [if_pos (by simp [l])]; exact hn fun h => by obtain ⟨_, _, _, -, rfl⟩ := form h; simp at l; omega
  rw [if_neg (by simp [l])]
  obtain ⟨c, u, rfl⟩ := List.exists_cons_of_length_pos (show 0 < q.length by omega)
  refine ⟨by simp [ideal, asks_eq], _, rfl, ?_⟩
  rw [show (bytes (c :: u)).getD (2 + 0) 0 = c.toNat from rfl]
  by_cases h4 : c = 4
  swap; · rw [if_pos (by simp; exact fun e => h4 (UInt8.toNat_inj.1 e))]; exact hn fun h => by obtain ⟨_, _, _, -, e⟩ := form h; exact h4 (List.head_eq_of_cons_eq e)
  subst h4
  rw [if_neg (by decide), List.take_length, add_comm 1 C.bytes, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  have lu : u.length = 2 * C.bytes := by simp at l; omega
  have l1 : (u.take C.bytes).length = C.bytes := by simp; omega
  have l2 : (u.drop C.bytes).length = C.bytes := by simp; omega
  refine RTree.Holds.needing (by simp [ideal, asks_eq]; omega) (onCurve_real k (a := [bytes (u.take C.bytes)]) (b := [bytes (u.drop C.bytes)]) (x := beNat (u.take C.bytes)) (y := beNat (u.drop C.bytes))
    ⟨by simp [ff, gives_eq], rfl, by simpa using l1⟩ ⟨by simp [ff, gives_eq], rfl, by simpa using l2⟩ (fun P hx hy' i => ?_) fun n => hn fun h => n ?_)
  · have := hy P _ _ i (by rw [Curve.encodeU_of_isAff i, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy', beBytes_beNat' l1, beBytes_beNat' l2, List.take_append_drop])
    rwa [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy'] at this
  · obtain ⟨P, x, y, i, e⟩ := form h
    obtain rfl := List.tail_eq_of_cons_eq e
    rw [List.take_left' (by simp), List.drop_left' (by simp), beNat_beBytes (C.val_lt_bytes x), beNat_beBytes (C.val_lt_bytes y), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact ⟨x.val_lt, y.val_lt, P, i⟩

theorem decoded_point (k : K.Of C) {P : C.Point} (h : P ≠ 0) {no yes r} (hy : ∀ x y : C.F, IsAff P x y → (yes [x.val] [y.val]).Holds (ideal C R Q s) r) :
    ((S).decoded K (bytes (C.encodeU P)) no yes).Holds (ideal C R Q s) r :=
  decoded_real k _ (fun _ x y i e => hy x y (C.encodeU_injective e ▸ i)) fun n => absurd ⟨P, h, rfl⟩ n

theorem touches_real {l : List (List (List ℕ))} (he : 0 < K.entry) (hc : 0 < K.shape.columns) {n} (hl : l.length = n * K.shape.columns)
    (same : ∀ i j, j < K.shape.columns → (l.getD (i * K.shape.columns + j) []).head? = (l.getD (i * K.shape.columns) []).head?)
    (h : ∀ x ∈ l, ∃ T e, x = [T, [e]] ∧ T.head? = some 0 ∧ K.entry * (e / 2 + 1) ≤ T.getD 1 0) : ∀ x ∈ (S).touches K l, asks C Q s x.1 x.2 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have lt : i * K.shape.columns < l.length := hl ▸ Nat.mul_lt_mul_of_pos_right (by simpa [hl, hc] using hi) hc
  obtain ⟨T, e, e0, t0, -⟩ := h _ (List.getElem_mem lt)
  have hd : ((l.drop (i * K.shape.columns)).take K.shape.columns).headD [] = [T, [e]] := by
    simp [List.head?_take, hc.ne', List.head?_drop, List.getElem?_eq_getElem lt, e0]
  simp only [hd, List.take_succ_cons, List.take_zero, List.singleton_append, List.cons_append, asks_eq]
  refine ⟨t0, K.entry, by simp [real], he, fun d hd => ?_⟩
  rw [List.append_eq, List.dropLast_concat, List.mem_flatMap] at hd
  obtain ⟨y, hy, hd⟩ := hd
  obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem hy
  simp only [List.length_take, List.length_drop, Nat.lt_min] at j1
  have lt' : i * K.shape.columns + j < l.length := by omega
  obtain ⟨T', e', e1, -, le⟩ := h _ (List.getElem_mem lt')
  have := same i j j1.1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.getD_some, e0, e1, List.head?_cons, Option.some.injEq] at this
  simp only [List.getElem_take, List.getElem_drop, e1, List.drop_succ_cons, List.drop_zero, List.mem_singleton] at hd
  subst hd this; exact ⟨_, rfl, le⟩

theorem touched (k : K.Of C) {z n a b} (h : ∀ x ∈ (S).picks K z n a b, ∃ T e, x = [T, [e]] ∧ T.head? = some 0 ∧ K.entry * (e / 2 + 1) ≤ T.getD 1 0) :
    ∀ x ∈ (S).touches K ((S).picks K z n a b), asks C Q s x.1 x.2 := by
  have hc : 0 < K.shape.columns := k.suits.1.columns
  refine touches_real k.entry hc (n := n * K.shape.count) (by simp [Sig.picks]) (fun i j hj => ?_) h
  by_cases hi : i < n * K.shape.count
  · have l (j) (hj : j < K.shape.columns) : i * K.shape.columns + j < n * K.shape.count * K.shape.columns ∧ (i * K.shape.columns + j) / K.shape.columns = i :=
      ⟨by nlinarith, by rw [add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hj, zero_add]⟩
    have := l 0 hc
    simp only [add_zero] at this
    simp [Sig.picks, List.getD_eq_getElem?_getD, l j hj, this]
  · have : n * K.shape.count * K.shape.columns ≤ i * K.shape.columns := Nat.mul_le_mul_right _ (by omega)
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> simp [Sig.picks] <;> omega

theorem mont (hR : R ≠ 0) (a b : C.S) : (((a * b / R).val : ℕ) : C.S) * R = a * b := by rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hR]
theorem two_S : (2 : C.S) ≠ 0 := fun e => by
  have h : C.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by decide) h
  have := n_odd (C := C); have := C.n_prime.two_le; omega

theorem plus_real {a b : ℕ} (h : a + b < 2 ^ 576) : (S).plus [a] b = [a + b] := congrArg ([·]) (Nat.mod_eq_of_lt h)

/-- The sum of a verification decides, and its calls may be made. -/
def Judges (C : Curve) (R : C.S) (Q : C.Point) (s : Sums) (sum : List ℕ → List ℕ → Ops.Head C.F × Sig.Needs (List ℕ)) : Prop :=
  ∀ e r σ k₁ k₂ w, Halves C e r σ k₁ k₂ w R → Decides C s Q e r σ k₁ k₂ ((sum [k₁] [k₂]).1.1.1, (sum [k₁] [k₂]).1.2.1) ∧ ∀ x ∈ (sum [k₁] [k₂]).2, asks C Q s x.1 x.2

theorem twice_real (k : K.Of C) (hs : s = ⟨K.shape, none⟩) (st : K.style = 0) {g t t'} (hg : Starts 1 C.G g) (e : ι K.head = tableOf 0 K.headLen [g.1, g.2])
    (ht : Tables K.shape 1 C.G t) (ht' : Tables K.shape 1 Q t') (d : Describes K ι K.first 0 t) (d' : Describes K ι 200 0 t') : Judges C R Q s ((S).twice K) := fun _ _ _ k₁ k₂ _ H => by
  have o := k.offset
  have l := H.lt
  obtain ⟨p1, p2, p3⟩ := picks_real (R := R) (Q := Q) (s := s) k (.inl ⟨rfl, rfl, st⟩) ht ht' d d' 2 (k₁ + K.started) (k₂ + K.offset)
  obtain ⟨h1, h2⟩ := head_real (R := R) (Q := Q) (s := s) e
  simp only [Sig.twice, plus_real (show k₁ + K.started < _ by omega), plus_real (show k₂ + K.offset < _ by omega), p1, h1, List.forall_mem_append]
  refine ⟨?_, ⟨h2, p2⟩, touched k p3⟩
  rw [o.1, o.2.1, hs]; exact verify_spec k.suits hg ht ht' H

theorem once_real {K'} (k : K.Of C) (k' : K'.Of C) (hs : s = ⟨K.shape, K'.shape⟩) (st : K.style = 0 ∧ K'.style = 0)
    (fit : 2 ≤ K.shape.count ∧ K'.shape.count = 1 ∧ K.shape.columns < K'.shape.columns) {x y : C.F} (hQ : IsAff Q x y) {t}
    (ht : Tables K.shape 1 C.G t) (d : Describes K ι K.first 0 t) : Judges C R Q s ((S).once K K' [x.val] [y.val]) := fun _ _ _ k₁ k₂ _ H => by
  have o := k.offset
  have o' := k'.offset
  have l := H.lt
  obtain ⟨c1, c2⟩ := seenAs_real (R := R) (Q := Q) (s := s) (ι := ι) (K := K') 0 x.val y.val C.p_prime.one_lt
  obtain ⟨E, E0, hg, ht'⟩ := seen_spec k'.suits fit.2.1 hQ one_ne_zero
  simp only [ZMod.natCast_zmod_val, Nat.cast_one] at c1
  obtain ⟨p1, p2, p3⟩ := picks_real (R := R) (Q := Q) (s := s) k (.inl ⟨rfl, rfl, st.1⟩) ht ht d d 1 (k₁ + K.offset) (k₁ + K.offset)
  have d' : Describes K' ((S).given [(200, tableOf 0 (K'.len 0) ((ops C).seen 3 216 K'.shape x y 1).2)]).inp 200 0 _ := k'.describes ht' fun m hm => by
    obtain rfl : m = 0 := by omega
    rfl
  obtain ⟨q1, q2, q3⟩ := picks_real (R := R) (Q := Q) (s := s) k' (.inl ⟨rfl, rfl, st.2⟩) ht' ht' d' d' 1 (k₂ + K'.started) (k₂ + K'.started)
  have q4 := touched k' q3
  simp only [Sig.once, show (S).num 1 = [1] from rfl, c1, plus_real (show k₁ + K.offset < _ by omega), plus_real (show k₂ + K'.started < _ by omega), p1, List.forall_mem_append]
  refine ⟨?_, ⟨⟨⟨c2, p2⟩, touched k p3⟩, q2⟩, q4⟩
  have := verifyOnce_spec k.suits k'.suits fit hQ.ne_zero E0 ht hg ht' H
  rw [verifyOnce, ← o.1, ← o'.2.1, ← q1, ← hs] at this
  exact this

/-- If the key is good, the result of such a sum is handed on; if not, the signature is refused. -/
def Hands (C : Curve) (R : C.S) (Q : C.Point) (s : Sums) (good : Prop) (sum : List ℕ → List ℕ → (Ops.Head C.F × Sig.Needs (List ℕ) → RTree (List ℕ)) → RTree (List ℕ)) : Prop :=
  ∀ u v k out, (¬ good → out = [[0]]) → (good → ∀ f, Judges C R Q s f → (k (f u v)).Holds (ideal C R Q s) out) → (sum u v k).Holds (ideal C R Q s) out

theorem verify_real (k : K.Of C) (hR : R ≠ 0) {good} [Decidable good] {sum} (J : Hands C R Q s good sum) {q} (hq : good → q = C.encodeU Q)
    (hl : ∀ x ∈ K.lengths, (ι x.1)[1]? = some x.2) {digest sig : Bytes} (e0 : ι 0 = bytes digest) (e1 : ι 1 = bytes sig) (e6 : ι 6 = bytes q) (short : digest.length ≤ 128) :
    ((S).verify K sum).Holds (ideal C R Q s) [[if good ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0]] := by
  have i0 : (S).inp 0 = bytes digest := e0
  have i1 : (S).inp 1 = bytes sig := e1
  have i6 : (S).inp 6 = _ := e6
  have nn (n) : (S).num n = [n] := rfl
  have ff (n l) : (S).f n l = (gives C R Q n l).getD 0 [] := rfl
  have pn := C.n_lt_p
  have o := k.offset
  simp only [Sig.verify, i0, i1, i6, nn, ff, gives_eq, List.getD_cons_zero, unbytes_bytes, k.n, k.size.1, List.drop_zero, List.take_length, if_true]
  refine ⟨List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, lengths_real hl⟩⟩, _, rfl, ?_⟩
  by_cases c0 : digest = []
  · simp [c0, RTree.Holds]
  rw [if_neg (by simpa using c0)]
  refine ⟨by simp, _, rfl, ?_⟩
  by_cases c1 : sig.length = 2 * C.bytes
  swap; · simp [c1, RTree.Holds]
  rw [if_neg (by simp [c1])]
  refine ⟨by have := k.size.2; simp [ideal, asks_eq, c1]; omega, _, rfl, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, beNat (sig.take C.bytes) = r := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ r, beNat (sig.drop C.bytes) = r := ⟨_, rfl⟩
  simp only [Valid, hr, hσ]
  by_cases c2 : (0 < r ∧ r < C.n) ∧ 0 < σ ∧ σ < C.n
  swap
  · have : ¬ (r < C.n ∧ σ < C.n ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ) := fun h =>
      c2 ⟨⟨(Curve.natCast_S_ne_zero_iff h.1).1 h.2.2.1, h.1⟩, (Curve.natCast_S_ne_zero_iff h.2.1).1 h.2.2.2.1, h.2.1⟩
    rw [if_pos (by rw [not_and_or] at c2; rcases c2 with c | c <;> simp [c])]
    simp [RTree.Holds, this]
  rw [if_neg (by simp [c2])]
  obtain ⟨⟨r0, r1⟩, s0, s1⟩ := c2
  have e2 : Exec.bits2int C.toParams digest < 2 * C.n := by
    have := (Exec.bits2int_spec C.toParams digest).1; have := C.n_lower; have := C.bits_large
    have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have e3 : 1 ≤ digest.length := List.length_pos_iff.2 c0
  set e := Exec.bits2int C.toParams digest
  set w := (R / 2 / (σ : C.S)).val with hw
  have sz := (Curve.natCast_S_ne_zero_iff s1).2 s0
  have w2 : 2 * (w : C.S) * σ = R := by rw [hw, ZMod.natCast_zmod_val]; field_simp [two_S]
  set k₁ := (((e % C.n : ℕ) : C.S) * w / R).val
  set k₂ := ((r : C.S) * w / R).val
  have l₁ : k₁ < C.n := ZMod.val_lt _
  have l₂ : k₂ < C.n := ZMod.val_lt _
  have m₁ : (k₁ : C.S) * R = e * w := by rw [mont hR, ZMod.natCast_mod]
  have m₂ : (k₂ : C.S) * R = r * w := mont hR ..
  refine RTree.Holds.needing (by simp [ideal, asks_eq, e2, e3, short, s1, r1, Nat.mod_lt _ C.n_prime.pos, hw, ZMod.val_lt]) (J _ _ _ _ (fun n => by simp [n]) fun g f J => ?_)
  obtain ⟨⟨v1, v2⟩, p2⟩ := J e r σ k₁ k₂ w ⟨⟨r0, r1⟩, ⟨s0, s1⟩, ⟨hR, w2⟩, ⟨l₁, l₂⟩, m₁, m₂⟩
  obtain rfl := hq g
  simp only [eq_true g, true_and]
  change _ ∧ _
  generalize f [k₁] [k₂] = z at *
  generalize z.1.1.1 = X at *
  generalize z.1.2.1 = ZZ at *
  dsimp only at v1 v2
  have gg (a) : (S).get a = [a.val] := rfl
  simp only [gg, gives_eq, List.getD_cons_zero]
  refine ⟨p2, _, rfl, ?_⟩
  by_cases c3 : ZZ = 0
  · rw [if_pos (by simp [c3])]
    have q (k a : C.S) (e : k * R = a * w) : 2 * k * σ = a := by apply mul_right_cancel₀ hR; linear_combination 2 * σ * e + a * w2
    refine ⟨?_, by simp [c0, c1]⟩
    simp only [List.forall_mem_cons, ideal, asks_eq, unbytes_bytes, hr, hσ]
    exact ⟨⟨trivial, rfl, rfl, c0, c1, sz, k₁, k₂, q _ _ m₁, q _ _ m₂, l₁, l₂, v1 c3⟩, by simp⟩
  rw [if_neg (by simp [c3])]
  have n3 := no_third_turn (C := C) r
  simp only [Sig.compare, Sig.set, nn, ff, gg, gives_eq, List.getD_cons_zero, k.p, k.n, RTree.Holds, v2 c3,
    Nat.mod_eq_of_lt (show r + C.n < 2 ^ 576 by omega), Nat.mod_eq_of_lt (show r + C.n + C.n < 2 ^ 576 by omega)]
  simp only [real, List.headD_cons, ZMod.natCast_zmod_val, ZMod.val_injective _ |>.eq_iff]
  have rp : r < C.p := by omega
  by_cases a : (r : C.F) * ZZ = X <;> by_cases b : r + C.n < C.p <;> by_cases c : ((r + C.n : ℕ) : C.F) * ZZ = X <;>
    simp [ideal, asks_eq, ZMod.val_lt, r0, r1, s1, rp, a, b, c, c0, c1, n3, -Nat.cast_add]

theorem bytes_real (k : K.Of C) (v : ℕ) : (S).bytes K [v] = (beBytes C.bytes v).map ([·.toNat]) :=
  List.ext_getElem (by simp [Sig.bytes, k.size.1]) fun i h _ => by
    simp [Sig.bytes, k.size.1] at h; simp [Sig.bytes, k.size.1, real, ideal, gives_eq, List.getD_eq_getElem?_getD, h]

/-- What the uses of `multiple` have in common; h is the head with the conditions of the calls that made it. -/
structure Secret (K : Consts) (R : C.S) (Q : C.Point) (s : Sums) (ι : ℕ → List ℕ) (F : C.F) (P : C.Point) (h : Ops.Head C.F × Sig.Needs (List ℕ)) (t : List (List (C.F × C.F))) : Prop where
  of : K.Of C
  ne : R ≠ 0
  half : K.half < C.n ∧ 2 * (K.half : C.S) = R
  unit : F ≠ 0
  starts : Starts F P h.1
  met : ∀ x ∈ h.2, asks C Q s x.1 x.2
  tables : Tables K.shape F P t
  describes : Describes K ι K.first 1 t
  lengths : ∀ x ∈ K.lengths, (ι x.1)[1]? = some x.2

theorem times_real {F P h t} (H : Secret K R Q s ι F P h t) (full) {d : ℕ} (hd : d < C.n) :
    let m := GoSmall.product C K.shape h.1 t ((d : C.S) * K.half / R).val
    let q := if full then affinePoint m else (abscissa m, 0)
    ((S).times K h full [d]).1 = ([q.1.val], [q.2.val], [m.2.1.val]) ∧ ∀ x ∈ ((S).times K h full [d]).2, asks C Q s x.1 x.2 := by
  have nn (n) : (S).num n = [n] := rfl
  have ff (n l) : (S).f n l = (gives C R Q n l).getD 0 [] := rfl
  have gg (a) : (S).get a = [a.val] := rfl
  have o := H.of.offset
  simp only [Sig.times, nn, ff, gg, gives_eq, List.getD_cons_zero, H.of.n, H.of.p, if_neg C.n_lt_p.ne', ZMod.natCast_zmod_val (n := C.p), set_val]
  generalize hk : ((d : C.S) * K.half / R).val = k'
  have l : k' < C.n := hk ▸ ZMod.val_lt _
  obtain ⟨p1, p2, -⟩ := picks_real (R := R) (Q := Q) (s := s) H.of (.inr ⟨rfl, rfl⟩) H.tables H.tables H.describes H.describes 1 (k' + K.started) (k' + K.started)
  have sg := signed_real (R := R) (Q := Q) (s := s) (ι := ι) (K := K) (m := "scan") (l := (S).picks K 1 1 (K.first, [k' + K.started]) (K.first, [k' + K.started]))
    (fun e => by simpa [Sig.picks] using (H.of.four e).mul_left _) fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      have m : j / K.shape.columns % K.shape.count < K.shape.count := Nat.mod_lt _ H.of.suits.1.count.1
      have := Shape.mark_lt H.of.suits.1 (k' + K.started) (j / K.shape.columns % K.shape.count) (j % K.shape.columns)
      have : 2 ^ (K.shape.first (j / K.shape.columns % K.shape.count + 1) - K.shape.first (j / K.shape.columns % K.shape.count) - 1) ≤ 2 ^ 14 :=
        Nat.pow_le_pow_right two_pos (by have := (H.of.short _ m).2; omega)
      simp only [ite_self]
      exact ⟨_, _, by rw [digit_real (Nat.mod_lt _ H.of.suits.1.columns)], by omega⟩
  have pt (l) : (S).points K "scan" l = (l.map ((S).looks K "scan")).map fun v => let v := v.map fun y => (S).cast ((S).f y.1 y.2); (v.headD (S).zero, (v.drop 1).foldl (S).mul (S).one) := by
    simp only [Sig.points, List.map_map, Function.comp_def]
  rw [pt, ← sg, ← pt] at p1
  rw [Sig.found, List.flatMap_def, ← sg, ← List.flatMap_def] at p2
  rw [plus_real (show k' + K.started < _ by omega), p1]
  refine ⟨by rw [o.2.1]; cases full <;> rfl, ?_⟩
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨by simp [asks_eq, hd, H.half.1, ZMod.val_lt], H.met⟩, p2⟩, lengths_real H.lengths⟩

theorem room (h : C.bytes ≤ 66) : 256 ^ C.bytes ≤ 2 ^ 540 := (Nat.pow_le_pow_right (by decide) h).trans (by decide)
theorem kept_real {a} (h : a < 2 ^ 540) : (S).kept [a] = [a] ∧ asks C Q s ((S).keeps [a]).1 ((S).keeps [a]).2 :=
  ⟨by simp only [Sig.kept, Sig.f, real, ideal, gives_eq, List.getD_cons_zero, unveil h], a, h, rfl⟩

theorem sign_real {F t} (H : Secret K R Q s ι F C.G ((S).head K) t) {nonce e D : ℕ} {key : C.S} (e0 : ι 0 = [nonce]) (e1 : ι 1 = [e]) (e2 : ι 2 = [D])
    (he : e < C.n) (hD : D < C.n ∧ (D : C.S) = key * R) :
    ∃ out, ((S).sign K).Holds (ideal C R Q s) out ∧
      ((∃ r σ, r < C.n ∧ σ < C.n ∧ 0 < nonce ∧ nonce < C.n ∧ C.EcdsaSigns key nonce e r σ ∧
          out = [2 * C.bytes] :: (beBytes C.bytes r ++ beBytes C.bytes σ).map ([·.toNat]) ++ [[0]]) ∨
        out = [[0], [1]] ∧ ¬ (0 < nonce ∧ nonce < C.n ∧ ∃ r σ, C.EcdsaSigns key nonce e r σ)) := by
  have i0 : (S).inp 0 = [nonce] := e0
  have i1 : (S).inp 1 = [e] := e1
  have i2 : (S).inp 2 = [D] := e2
  have nn (n) : (S).num n = [n] := rfl
  have ff (n l) : (S).f n l = (gives C R Q n l).getD 0 [] := rfl
  have pn := C.n_lt_p
  have p2 := C.p_lt_two_n
  have k := H.of
  have o := k.offset
  have hR := H.ne
  by_cases c0 : 0 < nonce ∧ nonce < C.n
  swap
  · refine ⟨_, ⟨lengths_real H.lengths, 1, by simp [i0, nn, ff, gives_eq, k.n, c0], by simp [RTree.Holds, nn]⟩, .inr ⟨rfl, fun h => c0 ⟨h.1, h.2.1⟩⟩⟩
  have k0 := (Curve.natCast_S_ne_zero_iff c0.2).2 c0.1
  obtain ⟨t1, t2⟩ := times_real H false c0.2
  simp only [Bool.false_eq_true, if_false] at t1
  have kd := kept_real (R := R) (Q := Q) (s := s) (ι := ι) ((hD.1.trans C.n_lt_bytes).trans_le (room k.size.2))
  simp only [Sig.sign, i0, i1, i2, kd.1, t1, nn, ff, gives_eq, List.getD_cons_zero, k.n, k.size.1, if_true, bytes_real k]
  set k' := ((nonce : C.S) * K.half / R).val
  have l : k' < C.n := ZMod.val_lt _
  set x := (abscissa (GoSmall.product C K.shape ((S).head K).1 t k')).val with hx
  have xp : x < C.p := ZMod.val_lt _
  set a := (((x % C.n : ℕ) : C.S) * D / R).val with ha
  have al : a < C.n := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt (show a + e < _ by omega)]
  set w := (R / 2 / (k' : C.S)).val with hw
  set σ := ((((a + e) % C.n : ℕ) : C.S) * w / R).val with hσ
  have m₁ : (k' : C.S) * R = nonce * K.half := mont hR ..
  have kz : (k' : C.S) ≠ 0 := fun z => by
    rw [z, zero_mul] at m₁
    exact hR (by rw [← H.half.2, (mul_eq_zero.1 m₁.symm).resolve_left k0, mul_zero])
  obtain ⟨v1, v2⟩ := sign_values k.suits H.unit k0 hR H.half.2 l m₁ H.starts H.tables (key := key) (e := e) (a := a) (w := w) (σ := σ) hD.2
  rw [← hx, ← ZMod.natCast_mod x C.n] at v1 v2
  have v := v2 (mont hR ..) (by rw [hw, ZMod.natCast_zmod_val]; field_simp [two_S]) (by rw [mont hR, ZMod.natCast_mod]; push_cast; rfl)
  have rl := Nat.mod_lt x C.n_prime.pos
  have sl : σ < C.n := ZMod.val_lt _
  have needs : ∀ y ∈ [("modulus.reduce", [[C.n], [x]]), (S).keeps [D], ("modulus.mul", [[C.n], [x % C.n], [D]]), ("modulus.reduce", [[C.n], [a + e]]),
      ("modulus.inverse", [[C.n], [k'], [0]]), ("modulus.mul", [[C.n], [(a + e) % C.n], [w]])], asks C Q s y.1 y.2 := by
    simp [kd.2, asks_eq, ZMod.val_lt, rl, hD.1, l, hw, Nat.mod_lt _ C.n_prime.pos]; omega
  by_cases c : x % C.n = 0 ∨ σ = 0
  · refine ⟨_, ⟨lengths_real H.lengths, _, rfl, ?_⟩, .inr ⟨rfl, ?_⟩⟩
    · rw [if_neg (by simp [c0])]
      refine ⟨List.forall_mem_append.2 ⟨needs, t2⟩, _, rfl, ?_⟩
      rw [if_pos (by rcases c with c | c <;> simp [c] <;> split <;> simp)]
      simp [RTree.Holds]
    · rintro ⟨-, -, r', σ', ⟨x1, y1, h1, g1⟩, g2, g3, g4⟩
      obtain ⟨x2, y2, h2, g5⟩ := v1
      have : r' = (x % C.n : ℕ) := by rw [← g1, ← g5, (h1.unique h2).1]
      rcases c with c | c
      · exact g3 (by rw [this, c, Nat.cast_zero])
      · exact g4 (by rw [g2, this, ← v, c, Nat.cast_zero])
  · rw [not_or] at c
    refine ⟨_, ⟨lengths_real H.lengths, _, rfl, ?_⟩, .inl ⟨_, _, rl, sl, c0.1, c0.2, ⟨v1, v, (Curve.natCast_S_ne_zero_iff rl).2 (by omega), (Curve.natCast_S_ne_zero_iff sl).2 (by omega)⟩, rfl⟩⟩
    rw [if_neg (by simp [c0])]
    refine ⟨List.forall_mem_append.2 ⟨needs, t2⟩, _, rfl, ?_⟩
    rw [if_neg (by simp [c])]
    have nb := C.n_lt_bytes
    exact ⟨by simp [ideal, asks_eq]; omega, by simp⟩

theorem ecdh_real {F P h t} (H : Secret K R Q s ι F P h t) (hP : P ≠ 0) {key} {d : ℕ} (sb : (S).f "words.setBytes" key = [d])
    (ak : asks C Q s "words.setBytes" key) (h0 : 0 < d) (h1 : d < C.n) : ∃ x : C.F, C.EcdhSecret d P x ∧
      ((S).ecdh K h key).Holds (ideal C R Q s) ([C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [[0]]) := by
  obtain ⟨t1, t2⟩ := times_real H false h1
  simp only [Bool.false_eq_true, if_false] at t1
  obtain ⟨a, b⟩ := ecdh_spec H.of.suits H.unit ((Curve.natCast_S_ne_zero_iff h1).2 h0) H.ne H.half.2 (ZMod.val_lt _) (mont H.ne ..) hP H.starts H.tables
  have kd := kept_real (R := R) (Q := Q) (s := s) (ι := ι) ((h1.trans C.n_lt_bytes).trans_le (room H.of.size.2))
  refine ⟨_, a, ?_⟩
  simp only [Sig.ecdh, sb, kd.1, t1, bytes_real H.of, H.of.size.1]
  refine ⟨List.forall_mem_cons.2 ⟨ak, List.forall_mem_cons.2 ⟨kd.2, List.forall_mem_cons.2 ⟨C.val_lt_bytes _, t2⟩⟩⟩, 0, ?_, (if_neg (by decide)).mpr ⟨by simp, rfl⟩⟩
  simp [Sig.f, real, ideal, gives_eq, b]

theorem point_real {F t} (H : Secret K R Q s ι F C.G ((S).head K) t) (hp : 2 * C.p < 2 ^ 576) {key} {d : ℕ} (sb : (S).f "words.setBytes" key = [d])
    (ak : asks C Q s "words.setBytes" key) (h0 : 0 < d) (h1 : d < C.n) :
    ((S).point K key).Holds (ideal C R Q s) ([1 + 2 * C.bytes] :: (C.encodeU ((d : C.S) • C.G)).map ([·.toNat])) := by
  obtain ⟨t1, t2⟩ := times_real H true h1
  simp only [if_true] at t1
  obtain ⟨y, i, hy⟩ := point_spec H.of.suits H.unit ((Curve.natCast_S_ne_zero_iff h1).2 h0) H.ne H.half.2 (ZMod.val_lt _) (mont H.ne ..) H.starts H.tables
  have nn (n) : (S).num n = [n] := rfl
  have ff (n l) : (S).f n l = (gives C R Q n l).getD 0 [] := rfl
  have kd := kept_real (R := R) (Q := Q) (s := s) (ι := ι) ((h1.trans C.n_lt_bytes).trans_le (room H.of.size.2))
  obtain ⟨-, E, _, _, nz, -, e⟩ := product_spec H.of.suits C.G_ne_zero H.unit H.starts H.tables ((Curve.natCast_S_ne_zero_iff h1).2 h0) H.ne H.half.2 (ZMod.val_lt _) (mont H.ne ..)
  have z := congrArg (·.2.1) e
  simp only [Sig.point, sb, kd.1, t1, H.of.size.1, H.of.p, Curve.encodeU_of_isAff i, z]
  generalize affinePoint _ = m at *
  have ml := ZMod.val_lt m.2
  have yb := C.val_lt_bytes y
  rw [← Nat.mod_eq_of_lt (show (m.2.val + if m.2.val % 2 = 1 then C.p else 0) < 2 ^ 576 by split <;> omega)] at hy
  simp only [nn, ff, gives_eq, List.getD_cons_zero, hy, bytes_real H.of, ZMod.val_eq_zero, pow_ne_zero 2 nz, if_false]
  exact ⟨List.forall_mem_cons.2 ⟨by simp [ideal, asks_eq], List.forall_mem_cons.2 ⟨ak, List.forall_mem_cons.2 ⟨kd.2, List.forall_mem_cons.2 ⟨C.val_lt_bytes _, List.forall_mem_cons.2 ⟨yb, t2⟩⟩⟩⟩⟩, by simp [Curve.encodeXY_of_isAff i]⟩

theorem parse_real (k : K.Of C) {d : Bytes} (e0 : ι 0 = bytes d) (l : d.length ≠ C.bytes) : ((S).parse K).Holds (ideal C R Q s) [[1]] := by
  simp [Sig.parse, RTree.Holds, Sig.f, real, ideal, gives_eq, asks_eq, e0, k.size.1, l]

theorem whole_key {d : Bytes} (e0 : ι 0 = bytes d) (l : d.length = C.bytes) : (S).f "words.setBytes" [(S).inp 0] = [beNat d] ∧ asks C Q s "words.setBytes" [(S).inp 0] :=
  ⟨by simp [Sig.f, real, ideal, gives_eq, e0], by simp [real, asks_eq, e0, l]⟩

end NistP.GoSmall.Trace
