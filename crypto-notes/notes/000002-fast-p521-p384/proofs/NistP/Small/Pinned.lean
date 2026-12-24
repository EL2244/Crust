import NistP.Small.Witness
import NistP.Protocol.Api
/-! # Answer is the executable specification, and the promises on secrets fix status and bytes -/
namespace NistP.Small
open Classical NistP.SmallBase
open Isa (W)
variable {C : Curve} {d k h x y r s : Bytes} {ok : ℕ}

/-- Both kinds of failure are the status 1. -/
def seen (v : Api.Status × Bytes) : List (List ℕ) := [if v.1 = .ok then 0 else 1] :: shown v.2

/-- The functions of Protocol/ApiExec, with keys outside [1, n - 1] and refused keys and peers (ok = 0) refused. -/
def answer (c : Params) (d k h x y r s : Bytes) (ok : ℕ) : ℕ → List (List ℕ)
  | 0 => if 0 < beNat d ∧ beNat d < c.n then seen (Api.mulBase c d) else refusal (2 * c.bytes)
  | 2 => seen (Api.ecdsaSign c d k (Api.digestToE c h))
  | 3 => [[if Api.ecdsaVerify c (r ++ s) (x ++ y) (Api.digestToE c h) = .ok then 0 else 1]]
  | 4 => [[if ok ≠ 0 ∧ Api.ecdsaVerify c (r ++ s) (x ++ y) (Api.digestToE c h) = .ok then 0 else 1]]
  | a => if (0 < beNat d ∧ beNat d < c.n) ∧ (a = 5 → ok ≠ 0) then seen (Api.ecdh c d (x ++ y)) else refusal c.bytes

theorem shown_zero (n : ℕ) : [1] :: shown (zeros n) = refusal n := by simp [shown, zeros, refusal]

theorem names_iff (lx : x.length = C.bytes) (ly : y.length = C.bytes) {P : C.Point} : Names C x y P ↔ C.decodeXY (x ++ y) = some P := by
  rw [Curve.decodeXY_eq_some_iff]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨c.ne_zero, by rw [Curve.encodeXY_of_isAff c, ZMod.val_cast_of_lt a, ZMod.val_cast_of_lt b, beBytes_beNat' lx, beBytes_beNat' ly]⟩
  · rintro ⟨a, b⟩
    obtain ⟨u, v, c⟩ := exists_isAff a
    rw [Curve.encodeXY_of_isAff c] at b
    obtain ⟨rfl, rfl⟩ := List.append_inj b (by simp [lx])
    have lt (z : C.F) : beNat (beBytes C.bytes z.val) = z.val := beNat_beBytes ((ZMod.val_lt z).trans p_lt_pow)
    simp only [Names, lt, ZMod.natCast_zmod_val]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, c⟩

theorem valid_exec (lx : x.length = C.bytes) (ly : y.length = C.bytes) (lr : r.length = C.bytes) (ls : s.length = C.bytes) :
    (∃ P, Names C x y P ∧ Valid C P h r s) ↔ Api.ecdsaVerify C.toParams (r ++ s) (x ++ y) (Api.digestToE C.toParams h) = .ok := by
  simp only [names_iff lx ly]
  cases e : C.decodeXY (x ++ y) with
  | none => simp [(Curve.api_invalid e (r ++ s) (Api.digestToE C.toParams h)).2.2.2.2.2.2]
  | some Q =>
    rw [(Curve.api_ecdsaVerify _ _ e).1, List.take_left' lr, List.drop_left' lr]
    simp only [Option.some.injEq, exists_eq_left', Valid, InRange, Curve.scalar, Curve.api_digestToE, List.length_append, lr, ls, two_mul, true_and]
    exact ⟨fun z => ⟨z.1.2, z.2.1.2, z.2.2⟩, fun z => ⟨⟨(Curve.natCast_S_ne_zero_iff z.1).1 z.2.2.1, z.1⟩, ⟨(Curve.natCast_S_ne_zero_iff z.2.1).1 z.2.2.2.1, z.2.1⟩, z.2.2⟩⟩

theorem key_exec {out} : Answer C d k h x y r s ok 0 out ↔ out = answer C.toParams d k h x y r s ok 0 := by
  simp only [Answer, answer]
  by_cases v : InRange C d
  · rw [if_pos v, if_pos (show 0 < beNat d ∧ beNat d < C.n from v)]
    have nz : (beNat d : C.S) • C.G ≠ 0 := fun e => by
      rw [Curve.natCast_smul, ← natCast_zsmul, C.zsmul_eq_zero_iff C.G_ne_zero] at e
      have := Nat.le_of_dvd v.1 (Int.natCast_dvd_natCast.1 e); have := v.2; omega
    obtain ⟨u, z, a⟩ := exists_isAff nz
    rw [Curve.api_mulBase, Curve.scalar, Curve.result, if_neg nz, Curve.encodeXY_of_isAff a]
    exact ⟨fun ⟨_, _, b, e⟩ => by obtain ⟨rfl, rfl⟩ := a.unique b; exact e, fun e => ⟨u, z, a, e⟩⟩
  · rw [if_neg v, if_neg (show ¬ (0 < beNat d ∧ beNat d < C.n) from v)]

theorem sign_exec {out} : Answer C d k h x y r s ok 2 out ↔ out = answer C.toParams d k h x y r s ok 2 := by
  simp only [Answer, answer]
  have sc : C.scalar (Api.digestToE C.toParams h) = (Exec.bits2int C.toParams h : ℕ) := by rw [Curve.scalar, Curve.api_digestToE]
  split <;> rename_i v
  · obtain ⟨vd, vk, a, b, z⟩ := v
    rw [Curve.api_ecdsaSign vd vk (r := a) (s := b) (sc ▸ z)]
    refine ⟨fun ⟨a', b', la, lb, z', e⟩ => ?_, fun e => ⟨a.val, b.val, ZMod.val_lt _, ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val] using z, e⟩⟩
    have q := (Curve.api_ecdsaSign vd vk (sc ▸ z)).symm.trans (Curve.api_ecdsaSign vd vk (sc ▸ z'))
    rw [q, ZMod.val_cast_of_lt la, ZMod.val_cast_of_lt lb]; exact e
  · by_cases u : 0 < beNat d ∧ beNat d < C.n ∧ 0 < beNat k ∧ beNat k < C.n
    · rw [Curve.api_ecdsaSign_retry ⟨u.1, u.2.1⟩ u.2.2 fun z => v ⟨⟨u.1, u.2.1⟩, u.2.2, sc ▸ z⟩]
      simp [seen, shown_zero]
    · rw [Curve.api_ecdsaSign_invalid u]; simp [seen, shown_zero]

theorem ecdh_exec (lx : x.length = C.bytes) (ly : y.length = C.bytes) {out} {p : Prop} [Decidable p] :
    (if InRange C d ∧ p ∧ ∃ P, Names C x y P then ∃ P u, Names C x y P ∧ C.EcdhSecret (beNat d) P u ∧ out = [0] :: shown (beBytes C.bytes u.val) else out = refusal C.bytes) ↔
      out = if (0 < beNat d ∧ beNat d < C.n) ∧ p then seen (Api.ecdh C.toParams d (x ++ y)) else refusal C.bytes := by
  simp only [names_iff lx ly, InRange]
  by_cases v : (0 < beNat d ∧ beNat d < C.n) ∧ p; swap
  · rw [if_neg v, if_neg fun z => v ⟨z.1, z.2.1⟩]
  rw [if_pos v]
  cases e : C.decodeXY (x ++ y) with
  | none => simp [(Curve.api_invalid e d d).2.1, seen, shown_zero]
  | some Q =>
    rw [if_pos ⟨v.1, v.2, Q, rfl⟩]
    have nz : (beNat d : C.S) • Q ≠ 0 := fun z => by
      rw [Curve.natCast_smul, ← natCast_zsmul, C.zsmul_eq_zero_iff (Curve.decodeXY_eq_some_iff.1 e).1] at z
      have := Nat.le_of_dvd v.1.1 (Int.natCast_dvd_natCast.1 z); omega
    obtain ⟨u, z, a⟩ := exists_isAff nz
    refine ⟨fun ⟨P, u', p, q, o⟩ => ?_, fun o => ⟨Q, u, rfl, ⟨z, a⟩, by rw [o, Curve.api_ecdh d e ⟨z, a⟩]; rfl⟩⟩
    cases p; rw [o, Curve.api_ecdh d e q]; rfl

/-- STATUS: for strings of the size of the curve, `Answer` holds of exactly one output, the one that the executable specification of Protocol/ApiExec gives
(which Protocol/Standards ties to SEC 1 and which runs on the test vectors). -/
theorem answer_iff (l : ∀ b ∈ [x, y, r, s], b.length = C.bytes) (a : ℕ) {out} : Answer C d k h x y r s ok a out ↔ out = answer C.toParams d k h x y r s ok a := by
  simp only [List.forall_mem_cons] at l
  obtain ⟨lx, ly, lr, ls, -⟩ := l
  match a with
  | 0 => exact key_exec
  | 1 => exact ecdh_exec lx ly
  | 2 => exact sign_exec
  | 3 => simp only [Answer, answer, valid_exec lx ly lr ls]
  | 4 => simp only [Answer, answer, valid_exec lx ly lr ls]
  | a + 5 => exact ecdh_exec lx ly

/-! ## Edges, evaluated -/
/-- Each line is an input on which a variant of the specification would differ. q is a point with [r]q = (n + r, ·), z a root of b, t the x-coordinate of [2]G modulo n. -/
def edges (c : Params) (r qx qy z t : ℕ) : Bool :=
  let b := beBytes c.bytes
  let e (v : ℕ) := b (v * 2 ^ (8 * c.bytes - c.bits))      -- a digest with the number v
  let key (d) := answer c (b d) [] [] [] [] [] [] 0 0
  let dh (d x y) := answer c (b d) [] [] (b x) (b y) [] [] 0 1
  let sign (d k h) := answer c (b d) (b k) h [] [] [] [] 0 2
  let ver (h x y r s) := answer c [] [] h (b x) (b y) (b r) (b s) 0 3
  key 1 == [0] :: shown (b c.gx ++ b c.gy) && key 0 == refusal (2 * c.bytes) && key c.n == refusal (2 * c.bytes) && key (c.n + 1) == refusal (2 * c.bytes) &&
  dh 1 0 z == [0] :: shown (b 0) && dh 1 c.p z == refusal c.bytes && dh 1 0 0 == refusal c.bytes && dh 1 c.gx (c.gy + 1) == refusal c.bytes && dh (c.n + 1) 0 z == refusal c.bytes &&
  sign 1 1 [] == [0] :: shown (b (c.gx % c.n) ++ b (c.gx % c.n)) && sign 1 1 (e (c.n - c.gx % c.n)) == refusal (2 * c.bytes) && sign 1 (c.n + 1) [] == refusal (2 * c.bytes) &&
    sign (c.n + 1) 1 [] == refusal (2 * c.bytes) && sign 1 1 (e c.n) == sign 1 1 [] && sign 1 1 (e 1 ++ [7]) == sign 1 1 [1] && sign 1 1 [1] != sign 1 1 [] &&
  ver [] qx qy r 1 == [[0]] && ver [] qx qy (r + c.n) 1 == [[1]] && ver [] qx qy r (1 + c.n) == [[1]] && ver [] qx qy r 0 == [[1]] && ver [] qx qy 0 1 == [[1]] &&      -- x ≥ n, e = 0
    ver (e t) c.gx c.gy t t == [[0]] && ver [1] c.gx (c.p - c.gy) 1 1 == [[1]] &&      -- equal and opposite multiples
    answer c [] [] [] (b qx) (b qy) (b r) (b 1) 0 4 == [[1]] && answer c [] [] [] (b qx) (b qy) (b r) (b 1) 1 4 == [[0]] &&
    answer c (b 1) [] [] (b 0) (b z) [] [] 0 5 == refusal c.bytes && answer c (b 1) [] [] (b 0) (b z) [] [] 1 5 == dh 1 0 z

/-- STATUS: control: the edges on P-384. -/
theorem edges384 : edges params384 2 0xcd9bce751308912b0ef495c6b6b41c61c21bf0d08d74761f6c90dd1aafa4bdb71456d571cb606d081ca725ef3732b722
    0xb1c571c09089ad6add6149271a4075961422700cd68b0b79f108a874c76fd5e0e35e2f4f4e96635ed1b5429216e0a806
    0xc306610fb0ae5a159cf45c06069f22a6c5eb3641c602d42dea2c4b4f75550793406d80d2b91ad54f9048bd487af1ade1
    0x8d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61 = true := by decide +kernel

/-- STATUS: control: the edges on P-521. -/
theorem edges521 : edges params521 1 (params521.n + 1)
    0x15c0208e578fd60af518df71031fbef12ced63df0aebf52d4a67eb460f7907f4e77748ed5dfa44f49035bad05d07d119cae1e855c8a9723eaff862aa896fbae2a8d
    0x12df13601594a883ef2d935e44bb90bf4d6619b74e52af7552f97769011c0719eb439cfab2a88d40fe59a2bed1f43557169a2d0a2ccd280c607b92bbf51ffe0b078
    0x433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d = true := by decide +kernel

/-! ## Promises on secrets -/
variable {D : Dump} {X : Format C.p} {ι : ℕ → List ℕ}

/-- The status and n bytes of output, as a call leaves them. -/
def readOut (y : List W) (n : ℕ) : List (List ℕ) := [(y.getD 0 0).toNat] :: (List.range n).map fun j => [(y.getD (1 + j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8]

theorem shows_out {y : List W} {n out} (e : Shows X y (resultWant n) out) : out = readOut y n := by
  obtain ⟨vs, f, rfl⟩ := e
  obtain ⟨v, l, a, b, rfl⟩ := List.forall₂_cons_left_iff.1 f
  simp only [Arg.Holds, Format.has, if_true, words, List.map, number, mul_zero, add_zero] at a
  rw [List.map_cons, a, readOut]; congr 1
  rw [List.forall₂_map_left_iff] at b
  clear f
  generalize List.range n = L at b
  induction b with
  | nil => rfl
  | cons p _ ih => rw [List.map_cons, List.map_cons, ih]; congr 1

theorem want_secret {i} (hi : i ∈ [0, 1, 2, 12]) : (D.run i).want = resultWant (if i = 0 ∨ i = 2 then 2 * D.form.size else D.form.size) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [Dump.run, Dump.plain] <;> cases D.has 2 <;> cases D.has 3 <;> simp [Dump.make, Dump.places, resultWant]

theorem Promise.says {i x y} (h : Promise C D X i x y) (G : ∀ g ∈ (D.run i).given, g.Holds X ι x) (ne : ¬ Says C D.consts ι i []) (hi : i ∈ [0, 1, 2, 12]) (sz : D.form.size = C.bytes) :
    Says C D.consts ι i (readOut y (if i = 0 ∨ i = 2 then 2 * C.bytes else C.bytes)) := by
  obtain ⟨r, a, b⟩ := (h ι G).1 fun z => ne (z _)
  rw [want_secret hi, sz] at a
  exact shows_out a ▸ b

/-- STATUS: in every format, the promise of PUBLIC_KEY leaves one status and one output: those of the executable specification. -/
theorem Promise.key {w z} (p : Promise C D X 0 w z) (sz : D.form.size = C.bytes) (G : ∀ g ∈ (D.run 0).given, g.Holds X ι w) (e : ι 0 = values d) (l : d.length = C.bytes)
    (c : HasComb D.consts 1 ι C.G) : readOut z (2 * C.bytes) = answer C.toParams d [] [] [] [] [] [] 0 0 :=
  key_exec.1 (p.says G (fun q => by have := q d e l c; split at this <;> simp [refusal] at this) (by simp) sz d e l c)

/-- STATUS: the same for SIGN, given the number of the digest h. -/
theorem Promise.sign {w z} (p : Promise C D X 2 w z) (sz : D.form.size = C.bytes) (G : ∀ g ∈ (D.run 2).given, g.Holds X ι w) (e : ι 0 = values d) (e' : ι 1 = values k)
    (e2 : ι 12 = [Exec.bits2int C.toParams h]) (l : d.length = C.bytes) (l' : k.length = C.bytes) (c : HasComb D.consts 1 ι C.G) :
    readOut z (2 * C.bytes) = answer C.toParams d k h [] [] [] [] 0 2 :=
  sign_exec.1 (p.says G (fun q => by have := q d k _ e e' e2 l l' (bits2int_lt C h) c; split at this <;> simp [refusal] at this) (by simp) sz d k _ e e' e2 l l' (bits2int_lt C h) c)

/-- STATUS: the same for the two forms of ECDH (i = 1 as `Offered`, i = 12 on comb 3), for the point that x and y name. -/
theorem Promise.ecdh {i w z} (hi : i = 1 ∨ i = 12) (p : Promise C D X i w z) (sz : D.form.size = C.bytes) (G : ∀ g ∈ (D.run i).given, g.Holds X ι w) (e : ι 0 = values d) (l : d.length = C.bytes)
    (lx : x.length = C.bytes) (ly : y.length = C.bytes) {P} (n : Names C x y P) (c : if i = 1 then Offered C D.consts ι P else HasComb D.consts 3 ι P) :
    readOut z C.bytes = answer C.toParams d [] [] x y [] [] 1 1 := by
  refine (answer_iff (r := x) (s := x) (k := []) (h := []) (ok := 1) (by simp [lx, ly]) 1).1 ?_
  have q : if InRange C d then ∃ u : C.F, C.EcdhSecret (beNat d) P u ∧ readOut z C.bytes = [0] :: shown (beBytes C.bytes u.val) else readOut z C.bytes = refusal C.bytes := by
    rcases hi with rfl | rfl <;>
      exact p.says G (fun q => by have := q d P e l n.2.2.ne_zero c; split at this <;> simp [refusal] at this) (by simp) sz d P e l n.2.2.ne_zero c
  simp only [Answer]
  split at q <;> rename_i v
  · rw [if_pos ⟨v, nofun, P, n⟩]; exact let ⟨u, a, b⟩ := q; ⟨P, u, n, a, b⟩
  · rw [if_neg fun z => v z.1]; exact q

/-! ## Words that meet all premises of a run at once -/

def cellOf : List ℕ → ℕ
  | [] => 0
  | b :: r => b + 2 ^ 8 * cellOf r

theorem fields_cellOf : ∀ l : Bytes, Fields (cellOf (values l)) (l.map fun b => (8, [b.toNat])) ∧ cellOf (values l) < 2 ^ (8 * l.length)
  | [] => ⟨trivial, by simp [cellOf, values]⟩
  | b :: r => by
    have := b.toNat_lt
    obtain ⟨f, lt⟩ := fields_cellOf r
    simp only [values, List.map_cons, cellOf, Fields, List.length_cons, Nat.mul_succ, pow_add] at *
    exact ⟨⟨by congr 1; omega, by convert f using 1; omega⟩, by omega⟩

/-- A string in cells of eight bytes. -/
def cellsFrom (b : Bytes) : List W := (List.range (cellsOf b.length)).map fun j => .ofNat 64 (cellOf (values ((b.drop (8 * j)).take 8)))

theorem bytes_hold {pre post : List W} {b : Bytes} {i pos} (e : ι i = values b) (l : pre.length = pos) : ∀ g ∈ Dump.bytesGiven pos i b.length, g.Holds X ι (pre ++ cellsFrom b ++ post) := by
  simp only [Dump.bytesGiven, List.forall_mem_map, List.mem_range]
  intro j hj
  obtain ⟨f, lt⟩ := fields_cellOf ((b.drop (8 * j)).take 8)
  have c : (pre ++ cellsFrom b ++ post).getD (pos + j) 0 = .ofNat 64 (cellOf (values ((b.drop (8 * j)).take 8))) := by
    subst l; simp [cellsFrom, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, hj]
  rw [Given.Holds, c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right two_pos (by simp; omega)))]
  convert f using 1
  refine List.ext_getElem (by simp) fun t a _ => ?_
  simp only [List.length_map, List.length_range] at a
  simp [e, values, List.getD_eq_getElem?_getD, show 8 * j + t < b.length by omega]

theorem half_shift (F : Form) (p a size j : ℕ) : F.half (p + a) size j = (F.half (0 + a) size j).map (p + ·) := by
  unfold Form.half; split <;> simp [List.map_add_range', List.map_flatMap, add_assoc]

/-- The tables of comb 1 lie within their words, and a peer's comb has the same layout. -/
def Dump.tidy (D : Dump) : Bool := (D.tablesGiven 0 (D.comb 1)).all (Given.below ((D.comb 1).at'.getLastD 0)) && (D.comb 3).at' == (D.comb 1).at' &&
  decide ((D.comb 3).shape = (D.comb 1).shape)

theorem tables_hold (t : D.tidy) {u : List W} (I : ∀ g ∈ D.tablesGiven 0 (D.comb 1), g.Holds X ι u) {ι'} (e : ∀ i, 100 ≤ i → ι' i = ι i) (pre post : List W) :
    ∀ g ∈ D.tablesGiven pre.length (D.comb 1), g.Holds X ι' (pre ++ (List.range ((D.comb 1).at'.getLastD 0)).map (u.getD · 0) ++ post) := by
  simp only [Dump.tidy, Bool.and_eq_true, List.all_eq_true] at t
  have t := t.1.1
  simp only [Dump.tablesGiven, List.forall_mem_flatMap, List.forall_mem_map, Given.below, List.all_eq_true, decide_eq_true_eq, Given.Holds] at t I ⊢
  intro m hm j hj
  rw [e _ (by omega), half_shift]
  convert I m hm j hj using 1
  simp only [words, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have := t m hm j hj q hq
  simp only [Function.comp, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using this)]
  rw [List.getElem?_map, List.getElem?_range this]; rfl

theorem number_nine {e : ℕ} (lt : e < 2 ^ 576) (post : List W) : let l := (List.range 9).map fun j => BitVec.ofNat 64 (e / 2 ^ (64 * j)); number (words (l ++ post) (List.range' 0 9)) = e := by
  simp [words, number, List.range, List.range.loop, List.range', BitVec.toNat_ofNat]
  omega

/-- STATUS: witness: from the dumped comb of G, for all keys, nonces and digests there are words that meet all premises of the promises of PUBLIC_KEY (0), SIGN (2) and,
with the peer G at scale 1, ECDH on stored tables (12) at once. -/
theorem Image.joint {u} (I : Image C D X u) (t : D.tidy) (plain : D.has 2 = false) (sz : D.form.size = C.bytes) (l : d.length = C.bytes) (l' : k.length = C.bytes) {e : ℕ} (lt : e < 2 ^ 576) {i} (hi : i ∈ [0, 2, 12]) :
    ∃ w ι, (∀ g ∈ (D.run i).given, g.Holds X ι w) ∧ ι 0 = values d ∧ ι 1 = values k ∧ ι 12 = [if i = 12 then 1 else e] ∧ HasComb D.consts (if i = 12 then 3 else 1) ι C.G := by
  obtain ⟨ι, ⟨F, tb, F0, B, c⟩, I⟩ := I
  simp only [show ¬ 1 = 2 by decide, show ¬ 1 = 3 by decide, if_false] at c
  obtain ⟨c, rfl⟩ := c
  let v := if i = 12 then 1 else e
  have lv : v < 2 ^ 576 := by unfold v; split <;> omega
  let ι' := laid [(0, values d), (1, values k), (12, [v])] ι
  have hi' (j) (h : 100 ≤ j) : ι' j = ι j := by simp only [ι', laid]; rw [List.lookup_eq_none_iff.2 (by simp; omega)]; rfl
  have de : Describes ((D.consts.shape 1).count + (D.consts.shape 1).starts) ι' tb := fun m hm => by rw [hi' _ (by omega), hi' _ (by omega)]; exact c m hm
  have t' := t
  simp only [Dump.tidy, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at t'
  have sh : D.consts.shape 3 = D.consts.shape 1 := of_decide_eq_true t'.2
  have tg (p) : D.tablesGiven p (D.comb 3) = D.tablesGiven p (D.comb 1) := by simp only [Dump.tablesGiven, t'.1.2]
  let n9 : List W := (List.range 9).map fun j => BitVec.ofNat 64 (v / 2 ^ (64 * j))
  let T := (List.range ((D.comb 1).at'.getLastD 0)).map (u.getD · 0)
  haveI := Fact.mk C.p_prime.one_lt
  have hc : HasComb D.consts (if i = 12 then 3 else 1) ι' C.G := by
    split <;> rename_i q
    · exact ⟨1, tb, F0, sh ▸ B, by simp only [show ¬ 3 = 2 by decide, if_false, if_true, sh]; exact ⟨de, by simp [ι', laid, v, q, ZMod.val_one, List.lookup]⟩⟩
    · exact ⟨1, tb, F0, B, by simpa using de⟩
  have nm (post) : Given.Holds X ι' (n9 ++ post) (.data 0 (List.range' 0 9) 12) := by
    simp only [Given.Holds, Format.has, if_true]; rw [number_nine lv]; rfl
  have ln : n9.length = 9 := by simp [n9]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · refine ⟨[] ++ T ++ cellsFrom d ++ [], ι', ?_, rfl, rfl, rfl, hc⟩
    simp only [Dump.run, Dump.plain, plain, Bool.false_eq_true, if_false, Dump.make, Dump.places, List.flatMap_nil, List.nil_append, List.forall_mem_append, Option.map, Option.getD, Run.in0At, Run.tableAt, List.length_nil, sz, ← l]
    refine ⟨⟨by simpa [T] using tables_hold t I hi' [] (cellsFrom d), by simpa using bytes_hold (pre := T) (post := []) (i := 0) rfl (by simp [T])⟩, by simp [Dump.bytesGiven, cellsOf]⟩
  · refine ⟨n9 ++ T ++ cellsFrom d ++ cellsFrom k ++ [], ι', ?_, rfl, rfl, rfl, hc⟩
    simp only [Dump.run, Dump.plain, plain, Bool.false_eq_true, if_false, Dump.make, Dump.places, Dump.cells, number9, List.flatMap_nil, List.flatMap_cons, List.append_nil, List.forall_mem_append, Option.map, Option.getD, Run.in0At, Run.in1At, Run.tableAt,
      List.length_range', sz, List.forall_mem_singleton]
    refine ⟨⟨⟨by simpa using nm _, by simpa [ln, T] using tables_hold t I hi' n9 (cellsFrom d ++ cellsFrom k)⟩, l ▸ bytes_hold (i := 0) rfl (by simp [T, ln])⟩, ?_⟩
    simpa [l'] using bytes_hold (X := X) (ι := ι') (pre := n9 ++ T ++ cellsFrom d) (post := []) (b := k) (i := 1) (pos := 9 + (D.comb 1).at'.getLastD 0 + cellsOf C.bytes) rfl (by simp [T, ln, cellsFrom, l, add_assoc])
  · refine ⟨n9 ++ T ++ cellsFrom d ++ [], ι', ?_, rfl, rfl, rfl, hc⟩
    simp only [Dump.run, Dump.plain, plain, Bool.false_eq_true, if_false, Dump.make, Dump.places, Dump.cells, number9, List.flatMap_nil, List.flatMap_cons, List.forall_mem_append, Option.map, Option.getD, Run.in0At, Run.in1At, Run.tableAt,
      List.length_range', sz, List.forall_mem_singleton, tg, t'.1.2, List.length_append, List.length_nil, List.append_nil]
    refine ⟨⟨⟨by simpa using nm _, by simpa [ln, T] using tables_hold t I hi' n9 (cellsFrom d)⟩, ?_⟩, by simp [Dump.bytesGiven, cellsOf]⟩
    simpa [l] using bytes_hold (X := X) (ι := ι') (pre := n9 ++ T) (post := []) (b := d) (i := 0) (pos := 9 + (D.comb 1).at'.getLastD 0) rfl (by simp [T, ln])

end NistP.Small
