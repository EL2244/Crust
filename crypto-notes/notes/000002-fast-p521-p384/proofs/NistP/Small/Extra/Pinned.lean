import NistP.Small.Pinned
import NistP.Small.Extra.Api
import NistP.Small.Extra.Verifying
import NistP.Small.Extra.Decompress
/-! # The answers of the further calls are those of the executable specification -/
namespace NistP.Small.Extra.Pinned
open Classical Expect
variable {C : Curve} {d k h x y r s : Bytes} {n : ℕ} {out : List (List ℕ)}

/-- All succeed and their outputs lie in a row, or the call is refused. -/
def together (bytes : ℕ) (l : List (Api.Status × Bytes)) : List (List ℕ) := if l.all (·.1 = .ok) then [0] :: shown (l.flatMap (·.2)) else refusal bytes
/-- Keys outside [1, n - 1] are refused. -/
def ranged (c : Params) (d : Bytes) (v : Api.Status × Bytes) : Api.Status × Bytes := if 0 < beNat d ∧ beNat d < c.n then v else (.invalid, [])

/-- 6 multiply, 7 check_point, 8 public_keys8, 9 sign8 on digests of n bytes, 10 multiples, n of them, by the functions of Protocol/ApiExec -/
def answer (c : Params) (n : ℕ) (d k h x y : Bytes) : ℕ → List (List ℕ)
  | 6 => together (2 * c.bytes) [ranged c d (Api.mul c d (x ++ y))]
  | 7 => [[if Api.pointCheck c (x ++ y) = .ok then 0 else 1]]
  | 8 => together (16 * c.bytes) (eight.map fun i => ranged c (part c.bytes d i) (Api.mulBase c (part c.bytes d i)))
  | 9 => if n ≤ 65 then together (16 * c.bytes) (eight.map fun i => Api.ecdsaSign c (part c.bytes d i) (part c.bytes k i) (Api.digestToE c (part n h i))) else refusal (16 * c.bytes)
  | _ => together (2 * c.bytes * n) ((Api.pointCheck c (x ++ y), x ++ y) :: (List.range' 1 (n - 1)).map fun j => Api.mul c (beBytes c.bytes (2 ^ place c.bits n j)) (x ++ y))

/-- [s]G = R + [h]A -/
def claims (c : Params) (A R s h : Bytes) : Bool := match Exec.decodeXY c A, Exec.decodeXY c R with
  | some A, some R => beNat s < c.n && beNat h < c.n && c.mul (beNat s) c.g == c.add (some R) (c.mul (beNat h) (some A))
  | _, _ => false
/-- 13 check_claim, else verification under the first point -/
def accepts (c : Params) (a : ℕ) (m : List (Bytes × Bytes)) (h r s : Bytes) : Bool :=
  let point (j : ℕ) := (m.getD j ([], [])).1 ++ (m.getD j ([], [])).2
  if a = 13 then claims c (point 0) (point 1) r s
  else m.all (fun z => Api.pointCheck c (z.1 ++ z.2) = .ok) && Api.ecdsaVerify c (r ++ s) (point 0) (Api.digestToE c h) = .ok

theorem rows {α β : Type} [Nonempty α] [Nonempty β] {l : List ℕ} {f : ℕ → Api.Status × Bytes} {G : ℕ → Prop} {Q : ℕ → α → β → Prop} {enc : α → β → Bytes} {bytes} (pre : Bytes)
    (bad : ∀ i ∈ l, ¬ G i → (f i).1 ≠ .ok) (some : ∀ i ∈ l, G i → ∃ a b, Q i a b) (val : ∀ i ∈ l, G i → ∀ a b, Q i a b → f i = (.ok, enc a b)) :
    (if ∀ i ∈ l, G i then ∃ (u : ℕ → α) (v : ℕ → β), (∀ i ∈ l, Q i (u i) (v i)) ∧ out = [0] :: shown (pre ++ l.flatMap fun i => enc (u i) (v i)) else out = refusal bytes) ↔
      out = together bytes ((.ok, pre) :: l.map f) := by
  unfold together
  split <;> rename_i g
  · choose! u v q using fun i hi => some i hi (g i hi)
    have e {u : ℕ → α} {v : ℕ → β} (q : ∀ i ∈ l, Q i (u i) (v i)) : (l.map f).flatMap (·.2) = l.flatMap fun i => enc (u i) (v i) := by
      rw [List.flatMap_map]; exact List.flatMap_congr fun i hi => by rw [val i hi (g i hi) _ _ (q i hi)]
    rw [if_pos (by simpa using fun i hi => by rw [val i hi (g i hi) _ _ (q i hi)]), List.flatMap_cons]
    exact ⟨fun ⟨_, _, q', o⟩ => by rw [e q']; exact o, fun o => ⟨u, v, q, by rw [← e q]; exact o⟩⟩
  · rw [if_neg fun z => g fun i hi => by_contra fun c => bad i hi c (by simp only [List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true] at z; simpa using z.2 i hi)]

theorem ranged_in {v} (h : InRange C d) : ranged C.toParams d v = v := if_pos h
theorem ranged_out {v} (h : ¬ InRange C d) : ranged C.toParams d v = (.invalid, []) := if_neg h

theorem together_nil (b l) : together b ((.ok, []) :: l) = together b l := by simp [together]

theorem smul_ne {P : C.Point} (hP : P ≠ 0) {a : ℕ} (h0 : 0 < a) (h1 : a < C.n) : (a : C.S) • P ≠ 0 := fun e =>
  ((C.smul_eq_zero_iff _ _).1 e).elim ((Curve.natCast_S_ne_zero_iff h1).2 h0) hP

theorem result_aff {P : C.Point} {u v} (a : IsAff P u v) : C.result P = (.ok, beBytes C.bytes u.val ++ beBytes C.bytes v.val) := by
  rw [Curve.result, if_neg a.ne_zero, Curve.encodeXY_of_isAff a]

section
variable (lx : x.length = C.bytes) (ly : y.length = C.bytes)
include lx ly
theorem check_iff : (∃ P, Names C x y P) ↔ Api.pointCheck C.toParams (x ++ y) = .ok := by
  simp only [names_iff lx ly, Curve.api_pointCheck, Curve.decodeXY_eq_some_iff]

theorem multiply_exec : Answer C n d k h x y 6 out ↔ out = answer C.toParams n d k h x y 6 := by
  simp only [Answer, answer, ranged, names_iff lx ly, InRange]
  by_cases v : 0 < beNat d ∧ beNat d < C.n; swap
  · rw [if_neg v, if_neg fun z => v z.1]; simp [together]
  rw [if_pos v]
  cases e : C.decodeXY (x ++ y) with
  | none => simp [(Curve.api_invalid e d d).1, together]
  | some Q =>
    obtain ⟨u, z, a⟩ := exists_isAff (smul_ne (Curve.decodeXY_eq_some_iff.1 e).1 v.1 v.2)
    rw [if_pos ⟨v, Q, rfl⟩, Curve.api_mul d e, Curve.scalar, result_aff a]
    refine ⟨fun ⟨P, _, _, p, b, o⟩ => ?_, fun o => ⟨Q, u, z, rfl, a, by simpa [together] using o⟩⟩
    cases p; obtain ⟨rfl, rfl⟩ := a.unique b; simpa [together] using o

theorem multiples_exec (small : ∀ j ∈ List.range' 1 (n - 1), 2 ^ place C.bits n j < C.n) : Answer C n d k h x y 10 out ↔ out = answer C.toParams n d k h x y 10 := by
  simp only [Answer, answer]
  split <;> rename_i v
  · obtain ⟨Q, q⟩ := v
    have e := (names_iff lx ly).1 q
    rw [(check_iff lx ly).1 ⟨Q, q⟩, ← rows (G := fun _ => True) (Q := fun j u v => IsAff ((2 ^ place C.bits n j : C.S) • Q) u v) (enc := fun u v => beBytes C.bytes u.val ++ beBytes C.bytes v.val) (x ++ y) (by simp)
      (fun j hj _ => exists_isAff (by simpa using smul_ne q.2.2.ne_zero (Nat.two_pow_pos _) (small j hj))) fun j hj _ u v a => by
        rw [Curve.api_mul _ e, Curve.scalar, beNat_beBytes ((small j hj).trans C.n_lt_bytes), result_aff (by simpa using a)], if_pos (by simp)]
    exact ⟨fun ⟨P, u, v, p, z⟩ => ⟨u, v, Names.unique p q ▸ z⟩, fun ⟨u, v, z⟩ => ⟨Q, u, v, q, z⟩⟩
  · rw [check_iff lx ly] at v; simp [together, v]
end

theorem keys_exec : Answer C n d k h x y 8 out ↔ out = answer C.toParams n d k h x y 8 := by
  simp only [Answer, answer, ← mem_eight]
  rw [← together_nil, ← rows (G := fun i => InRange C (part C.bytes d i)) (Q := fun i u v => IsAff ((beNat (part C.bytes d i) : C.S) • C.G) u v) (enc := fun u v => beBytes C.bytes u.val ++ beBytes C.bytes v.val) []
    (fun i _ c => by rw [ranged_out c]; nofun) (fun i _ c => exists_isAff (smul_ne C.G_ne_zero c.1 c.2)) fun i _ c u v a => by rw [ranged_in c, Curve.api_mulBase, Curve.scalar, result_aff a]]
  rfl

theorem signs_exec : Answer C n d k h x y 9 out ↔ out = answer C.toParams n d k h x y 9 := by
  simp only [Answer, answer, longest, ← mem_eight]
  by_cases ln : n ≤ 65; swap
  · rw [if_neg ln, if_neg fun z => ln z.1]
  have sc (i) : C.scalar (Api.digestToE C.toParams (part n h i)) = (Exec.bits2int C.toParams (part n h i) : ℕ) := by rw [Curve.scalar, Curve.api_digestToE]
  rw [if_pos ln, ← together_nil, ← rows (G := fun i => InRange C (part C.bytes d i) ∧ InRange C (part C.bytes k i) ∧ ∃ a b : C.S, C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (Exec.bits2int C.toParams (part n h i) : ℕ) a b)
    (Q := fun i (a b : ℕ) => a < C.n ∧ b < C.n ∧ C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (Exec.bits2int C.toParams (part n h i) : ℕ) a b) (enc := fun a b => beBytes C.bytes a ++ beBytes C.bytes b) []
    (fun i _ c => ?_) (fun i _ ⟨_, _, a, b, z⟩ => ⟨a.val, b.val, ZMod.val_lt _, ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val] using z⟩) fun i _ c a b q => by
      rw [Curve.api_ecdsaSign c.1 c.2.1 (sc i ▸ q.2.2), ZMod.val_cast_of_lt q.1, ZMod.val_cast_of_lt q.2.1]]
  · simp only [ln, true_and, List.nil_append]
  · by_cases u : 0 < beNat (part C.bytes d i) ∧ beNat (part C.bytes d i) < C.n ∧ 0 < beNat (part C.bytes k i) ∧ beNat (part C.bytes k i) < C.n
    · rw [Curve.api_ecdsaSign_retry ⟨u.1, u.2.1⟩ u.2.2 fun z => c ⟨⟨u.1, u.2.1⟩, u.2.2, sc i ▸ z⟩]; nofun
    · rw [Curve.api_ecdsaSign_invalid u]; nofun

/-- STATUS: wherever the calls 6 to 10 are proved (`fits`), `Answer` holds of exactly one output, the one that the executable specification of Protocol/ApiExec gives. -/
theorem answer_iff {a} (f : a ∈ [6, 7, 8, 9] ∨ a = 10 ∧ ∀ j ∈ List.range' 1 (n - 1), 2 ^ place C.bits n j < C.n) (l : a ∈ [6, 7, 10] → x.length = C.bytes ∧ y.length = C.bytes) :
    Answer C n d k h x y a out ↔ out = answer C.toParams n d k h x y a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at f l
  rcases f with (rfl | rfl | rfl | rfl) | ⟨rfl, f⟩
  · exact multiply_exec (l (by simp)).1 (l (by simp)).2
  · simp only [Answer, answer, check_iff (l (by simp)).1 (l (by simp)).2]
  · exact keys_exec
  · exact signs_exec
  · exact multiples_exec (l (by simp)).1 (l (by simp)).2 f

/-- STATUS: witness: the multiples are by numbers below n. -/
theorem places_small : ∀ c ∈ [params384, params521], ∀ n ∈ [2, 3, 6], ∀ j ∈ List.range' 1 (n - 1), 2 ^ place c.bits n j < c.n := by decide +kernel

theorem claim_exec {ax ay rx ry : Bytes} (l : ∀ b ∈ [ax, ay, rx, ry], b.length = C.bytes) : Claim C ax ay rx ry s h ↔ claims C.toParams (ax ++ ay) (rx ++ ry) s h := by
  simp only [Claim, names_iff (l ax (by simp)) (l ay (by simp)), names_iff (l rx (by simp)) (l ry (by simp)), claims]
  cases a : C.decodeXY (ax ++ ay) with
  | none => simp [Curve.exec_decodeXY_of_none a]
  | some A =>
    obtain ⟨A', a1, a2⟩ := Curve.exec_decodeXY_of_some a
    cases b : C.decodeXY (rx ++ ry) with
    | none => simp [Curve.exec_decodeXY_of_none b]
    | some R =>
      obtain ⟨R', b1, b2⟩ := Curve.exec_decodeXY_of_some b
      simp only [a1, b1]
      simp only [← a2, ← b2, ← Curve.toExec_G, Curve.toExec_mul, Curve.toExec_add, Curve.natCast_smul]
      simp [Curve.toExec_injective.eq_iff, and_assoc]

variable {K : Consts} {ι : ℕ → List ℕ} {a : ℕ} {m : List (Bytes × Bytes)}

theorem lengths (I : Given C K ι a n m h r s) : (∀ z ∈ m, z.1.length = C.bytes ∧ z.2.length = C.bytes) ∧ 0 < m.length ∧ (a = 13 → 1 < m.length) := by
  refine ⟨fun z hz => ?_, ?_, fun e => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz; exact (I.points j hj).2.2
  · have := I.count; split_ifs at this <;> simp at this <;> omega
  · have := I.count; simp [e] at this; omega

/-- STATUS: on the inputs of these calls, `Accepts` is what the executable specification accepts. -/
theorem accepts_iff (I : Given C K ι a n m h r s) : Accepts C a m h r s ↔ accepts C.toParams a m h r s := by
  obtain ⟨l, p0, p1⟩ := lengths I
  have g (j) (hj : j < m.length) := l _ (List.getD_eq_getElem m ([], []) hj ▸ List.getElem_mem hj)
  simp only [Accepts, accepts]
  split <;> rename_i e
  · exact claim_exec (by simp only [List.forall_mem_cons]; exact ⟨(g 0 p0).1, (g 0 p0).2, (g 1 (p1 e)).1, (g 1 (p1 e)).2, nofun⟩)
  · rw [valid_exec (g 0 p0).1 (g 0 p0).2 I.numbers.1.2 I.numbers.2.2]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact and_congr_left' (forall₂_congr fun z hz => check_iff (l z hz).1 (l z hz).2)

/-- STATUS: `Decompressed` holds of the one output that the executable specification gives. -/
theorem decompressed_iff {cs : List Bytes} : Decompressed C cs out ↔ out = together (2 * C.bytes * cs.length) (cs.map (Api.decompress C.toParams)) := by
  have ok (c) : (Api.decompress C.toParams c).1 = .ok ↔ (C.decodeC c).isSome := by rw [Curve.api_decompress]; cases C.decodeC c <;> simp
  simp only [Decompressed, together, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, ok, List.flatMap_map, expanded]
  split <;> rename_i g
  · rw [List.flatMap_congr fun c hc => ?_]
    obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 (g c hc)
    simp [Curve.api_decompress, e]
  · rfl

/-- The output of multiples, as the points that verify_multiples takes -/
def pairs (size n : ℕ) (b : Bytes) : List (Bytes × Bytes) := (List.range n).map fun j => (part size b (2 * j), part size b (2 * j + 1))

theorem part_rows {size} {f g : ℕ → Bytes} (lf : ∀ j, (f j).length = size) (lg : ∀ j, (g j).length = size) :
    ∀ (l : List ℕ) (j) (hj : j < l.length), part size (l.flatMap fun i => f i ++ g i) (2 * j) = f l[j] ∧ part size (l.flatMap fun i => f i ++ g i) (2 * j + 1) = g l[j]
  | i :: l, 0, _ => by simp [part, List.take_left' (lf i), List.drop_left' (lf i), List.take_left' (lg i)]
  | i :: l, j + 1, hj => by
    have e (t) (b : Bytes) : part size (f i ++ g i ++ b) (t + 2) = part size b t := by
      rw [part, part, show size * (t + 2) = (f i ++ g i).length + size * t by simp [lf, lg]; ring, List.drop_length_add_append]
    rw [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring, e, e]
    exact part_rows lf lg l j (by simpa using hj)

/-- STATUS: what multiples returns with status 0 meets the premise of verify_multiples. -/
theorem multiples_right (bits : K.bits = C.bits) (n0 : 0 < n) (lx : x.length = C.bytes) (ly : y.length = C.bytes) {b} (A : Answer C n d k h x y 10 ([0] :: shown b)) :
    ∃ P, Names C x y P ∧ Multiples C K.across (pairs C.bytes n b) P := by
  simp only [Answer] at A
  split at A; swap
  · simp [refusal] at A
  obtain ⟨P, u, v, p, q, o⟩ := A
  obtain rfl : b = _ := List.map_injective_iff.2 (fun a b e => UInt8.toNat_inj.1 (by simpa using e)) (List.cons.inj o).2
  refine ⟨P, p, fun j hj => ?_⟩
  simp only [pairs, List.length_map, List.length_range] at hj
  let f (i : ℕ) := if i = 0 then x else beBytes C.bytes (u i).val
  let g (i : ℕ) := if i = 0 then y else beBytes C.bytes (v i).val
  have e : x ++ y ++ written C (List.range' 1 (n - 1)) u v = (List.range n).flatMap fun i => f i ++ g i := by
    obtain ⟨n, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [List.range_eq_range', List.range'_succ, List.flatMap_cons, written]
    exact congrArg _ (List.flatMap_congr fun i hi => by have := (List.mem_range'_1.1 hi).1; simp only [f, g, if_neg (show i ≠ 0 by omega)])
  obtain ⟨a1, a2⟩ := part_rows (size := C.bytes) (f := f) (g := g) (fun i => by unfold f; split <;> simp [lx]) (fun i => by unfold g; split <;> simp [ly]) (List.range n) j (by simpa)
  simp only [pairs, List.getElem_map, List.getElem_range, List.length_map, List.length_range, e] at a1 a2 ⊢
  rw [a1, a2]
  by_cases z : j = 0
  · simpa [f, g, z] using p
  · have := q j (List.mem_range'_1.2 (by omega))
    have lt (w : C.F) : beNat (beBytes C.bytes w.val) = w.val := beNat_beBytes (Curve.val_lt_bytes w)
    simp only [f, g, if_neg z, Names, lt, ZMod.natCast_zmod_val, ZMod.val_lt, true_and]
    convert this using 1
    rw [← Curve.natCast_smul, place, Consts.across, bits]; push_cast; congr 2; ring

end NistP.Small.Extra.Pinned
