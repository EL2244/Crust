import NistP.Small.Init.Whole
import NistP.Small.Across.MetBoth
import NistP.Small.Text.Mulx384RefusedStamp
import NistP.Small.Dump.ImagePortable384
import NistP.Small.Dump.PublicPortable384
import NistP.Small.Dump.ImagePortable521
import NistP.Small.Dump.PublicPortable521
/-! # The premises of the statements on the six functions hold together -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep NistP.SmallBase
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
variable {C : Curve} {D : Dump} {X : Format C.p}
section
variable [Routines]

/-- STATUS: witness: for any program and any words of the right number, some memory and arguments hold them. -/
theorem lies (P : Program) {u : Sum} {a b : ℕ} (ho : u.objs = [⟨8, 8 * a, false⟩, ⟨8, 8 * b, true⟩]) (hp : u.params = [.arr 0 true false, .arr 1 false true]) (x : List W) (l : x.length = a) :
    ∃ m args, P.Loaded m ∧ Sym.Ins m u.objs u.params args x ∧ (u.params.zip args).Pairwise (PairOk u) := by
  let n := P.data.length
  let A : Block := ⟨(cellsFor x).toArray, true, 8, none⟩
  let B : Block := ⟨.replicate (8 * b) .unset, true, 8, none⟩
  let m := Taint.laidOut P [A, B]
  have e0 : m[n]? = some A := by simp [m, n, Taint.laidOut]
  have e1 : m[n + 1]? = some B := by simp [m, n, Taint.laidOut]
  refine ⟨m, [.ptr ⟨n, 0, 8 * a, 0⟩, .ptr ⟨n + 1, 0, 8 * b, 0⟩], fun g d e => ?_, ?_, ?_⟩
  · have lt := (List.getElem?_eq_some_iff.1 e).1
    simp only [m, Taint.laidOut, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, e]; rfl
  · rw [ho, hp]
    refine ⟨_, _, x, [], rfl, rfl, ?_, nofun, nofun, by simp [Sym.width, l], fun i w e => ⟨w.isLt, fun t ht => ?_⟩, by simp, _, _, [], [], rfl, rfl, ?_, fun _ => ?_, fun _ => rfl, rfl, nofun, rfl, rfl⟩
    · simp [Mem.ok, e0, A, cellsFor_length, l, Block.aligned]
    · rw [← cellsFor_get x i w e t ht]
      simp [Mem.cell, e0, A, List.getD_eq_getElem?_getD]
    · simp [Mem.ok, e1, B, Block.aligned]
    · simp [Mem.opened, e1, B]
  · rw [hp]
    refine .cons (fun z hz => ?_) (.cons nofun .nil)
    obtain rfl := List.mem_singleton.1 hz
    rintro i r w j r' w' p q h h' ⟨⟩ ⟨⟩ - -
    exact ⟨nofun, fun _ _ _ => by simp [Ptr.apart]⟩

def low : Bytes → ℕ
  | [] => 0
  | a :: r => a.toNat + 256 * low r
theorem low_lt : ∀ l : Bytes, low l < 256 ^ l.length
  | [] => by simp [low]
  | a :: r => by have := low_lt r; have := a.toNat_lt; simp only [low, List.length_cons, pow_succ]; omega
theorem low_fields : ∀ (l : Bytes) (k : ℕ), k ≤ l.length → Fields (low l) ((l.take k).map fun a => (8, [a.toNat]))
  | _, 0, _ => trivial
  | a :: r, k + 1, h => by
    have := a.toNat_lt
    refine ⟨by simp only [low]; congr 1; omega, ?_⟩
    rw [show low (a :: r) / 2 ^ 8 = low r by simp only [low]; omega]
    exact low_fields r k (by simpa using h)
/-- Word k of the string b -/
def word (b : Bytes) (k : ℕ) : W := .ofNat 64 (low ((b.drop (8 * k)).take 8))

theorem packed {p} {X : Format p} {ι w pos h n} {b : Bytes} (e : ι h = values b) (l : n ≤ b.length) (hw : ∀ k < cellsOf n, w.getD (pos + k) 0 = word b k) :
    ∀ g ∈ Dump.bytesGiven pos h n, g.Holds X ι w := by
  simp only [Dump.bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds]
  intro k hk
  have lt : low ((b.drop (8 * k)).take 8) < 2 ^ 64 := (low_lt _).trans_le (by rw [show 2 ^ 64 = 256 ^ 8 by norm_num]; exact Nat.pow_le_pow_right (by decide) (by simp))
  rw [hw k hk, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, e]
  convert low_fields ((b.drop (8 * k)).take 8) (min 8 (n - 8 * k)) (by simp; omega) using 1
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [values, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 * k + i < b.length by omega)]

theorem at_range {N j} (F : ℕ → W) (h : j < N) : ((List.range N).map F).getD j 0 = F j := by simp [h]

theorem made_of {Y P head known} (h : MakesWith Y C X D P head known) : ∃ u, Made C X D head known u := by
  obtain ⟨m, args, a, b, c⟩ := lies P (u := entry D head.length) rfl rfl (.replicate _ 0) (List.length_replicate ..)
  exact (h m args _ a b c).imp fun _ => And.right

theorem prepared_of {Y P i} (h : PreparesWith Y C X D P i) (s : D.form.size = C.bytes) (t : C.bytes ≤ 72) {x y sd : Bytes} (lx : x.length = C.bytes) (ly : y.length = C.bytes) (ls : sd.length = 32) :
    ∃ v, Prepared C X D i x y sd v := by
  let F (j : ℕ) : W := if j < 9 then word x j else if j < 18 then word y (j - 9) else word sd (j - seedAt D i)
  obtain ⟨m, args, a, b, c⟩ := lies P (u := Prep.entry D i) rfl rfl ((List.range (18 + Seam.words D i + 18 + givenWords + 4)).map F) (by simp)
  refine (h (fun j => if j = 3 then values x else if j = 4 then values y else values sd) x y sd rfl rfl rfl lx ly ls m args _ a b c (List.forall_mem_append.2 ⟨?_, ?_⟩) ?_).imp fun _ => And.right
  · exact packed (b := x) rfl (by omega) fun k hk => by unfold cellsOf at hk; rw [at_range F (by omega)]; simp only [F]; rw [if_pos (by omega), Nat.zero_add]
  · exact packed (b := y) rfl (by omega) fun k hk => by unfold cellsOf at hk; rw [at_range F (by omega)]; simp only [F]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · exact packed (b := sd) rfl (by omega) fun k hk => by
      unfold cellsOf at hk; rw [at_range F (by unfold seedAt; omega)]; simp only [F]; rw [if_neg (by unfold seedAt; omega), if_neg (by unfold seedAt; omega), Nat.add_sub_cancel_left]

/-- For all strings of the right lengths and every point of the curve, a call of the function takes place, on words that hold these strings, and gives their answer. -/
def Happens (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (a n : ℕ) : Prop :=
  ∀ d k h x y r s : Bytes, (∀ b ∈ [d, k, x, y, r, s], b.length = C.bytes) → h.length = min n D.form.size → (∃ Q, Names C x y Q) →
    ∃ m args w o out, P.Loaded m ∧ Sym.Ins m (Text.entry D a n).objs (Text.entry D a n).params args w ∧ ((Text.entry D a n).params.zip args).Pairwise (PairOk (Text.entry D a n)) ∧
      (∀ i < 7, ∀ j < 9, w.getD (9 * i + j) 0 = word ([d, k, h, x, y, r, s].getD i []) j) ∧ Edge.Call P Y (Text.entry D a n).name args m ((Text.entry D a n).Gives m args o) ∧
      Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s 1 a out

theorem happens (c : laid D) (sz : D.form.size = C.bytes) (t : 32 ≤ C.bytes ∧ C.bytes ≤ 72) {head known Y0 P0 Y1 P1} (mk : MakesWith Y0 C X D P0 head known)
    (key : PreparesWith Y1 C X D P1 0) {Y P a n} (peer : a = 5 → ∃ Y3 P3, PreparesWith Y3 C X D P3 3) (ha : a < 6) (A : AnswersWith Y C D X P a n) : Happens Y C X D P a n := by
  intro d k h x y r s l lh good
  simp only [List.forall_mem_cons] at l
  obtain ⟨ld, lk, lx, ly, lr, ls, -⟩ := l
  obtain ⟨u, mu⟩ := made_of mk
  obtain ⟨v, pv⟩ : ∃ v, 4 ≤ a → Prepared C X D (3 * (a - 4)) x y (r.take 32) v := by
    have l32 : (r.take 32).length = 32 := by simp; omega
    by_cases q : a = 5
    · obtain ⟨_, _, pe⟩ := peer q; subst q; exact (prepared_of pe sz t.2 lx ly l32).imp fun _ z _ => z
    · rw [show 3 * (a - 4) = 0 by omega]; exact (prepared_of key sz t.2 lx ly l32).imp fun _ z _ => z
  have w3 : Seam.words D 3 = D.words 1 := by
    simp only [laid, Bool.and_eq_true, beq_iff_eq] at c; exact c.1.2.2
  let S : List Bytes := [d, k, h, x, y, r, s, [1]]
  let F (j : ℕ) : W := if j < 72 then word (S.getD (j / 9) []) (j % 9) else if a = 5 then v.getD (j - 72) 0 else if a < 3 then u.getD (head.length + up (Seam.words D 0) + (j - 72)) 0
    else if j < 72 + D.words 0 then u.getD (head.length + (j - 72)) 0 else v.getD (j - (72 + D.words 0)) 0
  let T := tableWords D a
  let w := (List.range (72 + T.1 + T.2.1 + T.2.2 + 17 + givenWords)).map F
  have str (i) (hi : i < 8) (j) (hj : j < 9) : w.getD (9 * i + j) 0 = word (S.getD i []) j := by
    rw [at_range F (by omega)]; simp only [F]; rw [if_pos (by omega), show (9 * i + j) / 9 = i by omega, show (9 * i + j) % 9 = j by omega]
  obtain ⟨m, args, b1, b2, b3⟩ := lies P (u := Text.entry D a n) rfl rfl w (by simp [w, T])
  have w0 : Seam.words D 0 = D.words 0 := rfl
  have w1 : Seam.words D 1 = D.words 1 := rfl
  refine (chained_answer (ι := fun i => values (S.getD i [])) (d := d) (k := k) (h := h) (s := s) (ok := 1) (w := w) c ha A mu (fun q => ⟨pv q, ?_, fun j hj => ?_⟩) (fun q j hj => ?_) (fun q j hj => ?_)
    ⟨fun _ => ⟨rfl, ld⟩, fun _ => ⟨rfl, lk⟩, fun _ => ⟨rfl, lh⟩, fun _ => ⟨⟨rfl, lx⟩, rfl, ly⟩, fun _ => ⟨⟨rfl, lr⟩, rfl, ls⟩, fun _ => rfl, fun _ => ⟨rfl, lr⟩⟩ ?_ b1 b2 b3).elim fun o z => z.elim fun out z =>
      ⟨m, args, w, o, out, b1, b2, b3, fun i hi j hj => (str i (by omega) j hj).trans (by interval_cases i <;> rfl), z⟩
  · have := pv q
    unfold Prepared at this
    rw [if_pos good] at this; exact this.2.1
  · obtain rfl | rfl : a = 4 ∨ a = 5 := by omega
    · simp only [start, Nat.sub_self, Nat.mul_zero, if_true, w0] at hj ⊢
      rw [at_range F (by simp [T, tableWords]; omega)]; simp only [F]
      rw [if_neg (by omega), if_neg (by decide), if_neg (by decide), if_neg (by omega), Nat.add_sub_cancel_left]
    · simp only [start, show 3 * (5 - 4) = 3 from rfl, w3, show ¬ 3 = 0 by decide, if_false] at hj ⊢
      rw [at_range F (by simp [T, tableWords]; omega)]; simp only [F]
      rw [if_neg (by omega), if_pos trivial, Nat.add_sub_cancel_left]
  · rw [at_range F (by simp at q; rcases q with rfl | rfl <;> simp [T, tableWords] <;> omega)]; simp only [F]
    rw [if_neg (by omega), if_neg (by simp at q; omega), if_pos (by simp at q; omega), Nat.add_sub_cancel_left]
  · rw [at_range F (by simp at q; rcases q with rfl | rfl <;> simp [T, tableWords] <;> omega)]; simp only [F]
    rw [if_neg (by omega), if_neg (by simp at q; omega), if_neg (by simp at q; omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [strings, List.forall_mem_flatMap, List.mem_range]
    intro i hi
    refine packed (b := S.getD i []) rfl ?_ fun j hj => str i hi j (by unfold cellsOf at hj; split_ifs at hj <;> omega)
    interval_cases i <;> simp [S] <;> omega

/-- What is shown over functions that obey happens over some of them, for the functions below top. -/
def Met (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (top : ℕ) : Prop := ∃ Y, ∀ P a n, a < top → AnswersOver C D R X P a n → Happens Y C X D P a n

theorem Met.of {env p A call run st R wide all now head known P0 P1 top} (c : laid D) (sz : D.form.size = C.bytes) (t : 32 ≤ C.bytes ∧ C.bytes ≤ 72) (a : Joined env p A call run st C X D wide all now)
    (b : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (e : Text.JoinedAt env p A call C D R X wide pacesOf) (h : Makes C X D P0 head known) (k : Prepares C X D P1 0) (le : top ≤ 6) (q : top = 6 → ∃ P3, Prepares C X D P3 3) : Met C D R X top := by
  obtain ⟨-, g, -, h0⟩ := a
  obtain ⟨-, g1, -, -, h1⟩ := b 0 (by decide)
  obtain ⟨-, g3, -, -, h3⟩ := b 3 (by decide)
  obtain ⟨-, g', -, h'⟩ := e
  exact ⟨_, fun P a n ha z => happens c sz t (h0 (fun _ _ => []) 0 _ _ _ h) (h1 (fun _ _ => []) 0 _ k) (fun e => (q (by omega)).elim fun P3 q => ⟨_, P3, h3 (fun _ _ => []) 0 _ q⟩) (by omega)
    (h' (fun _ _ => .replicate memoryWords 0) 0 (fun _ _ => List.length_replicate ..) P a n z)⟩

/-- STATUS: where the premises are met, a text that refuses or accepts whatever it is given does not answer: the statement on verification fixes the status. -/
theorem Happens.status {Y P n} (h : Happens Y C X D P 3 n) {dg x y r s : Bytes} (l : ∀ b ∈ [x, y, r, s], b.length = C.bytes) (lh : dg.length = min n D.form.size) (q : ∃ Q, Names C x y Q) :
    ∃ m args o, Edge.Call P Y (Text.entry D 3 n).name args m ((Text.entry D 3 n).Gives m args o) ∧ ((o.getLastD 0).toNat = 0 ↔ ∃ Q, Names C x y Q ∧ Valid C Q dg r s) := by
  obtain ⟨m, args, w, o, out, -, -, -, -, c, ⟨vs, sh, e⟩, an⟩ := h x x dg x y r s (by simp_all) lh q
  refine ⟨m, args, o, c, ?_⟩
  simp only [resultWant, outBytes, List.getD_cons_succ, List.getD_cons_zero, List.range_zero, List.map_nil] at sh
  obtain ⟨v, _, hv, t, rfl⟩ := List.forall₂_cons_left_iff.1 sh
  cases t
  simp only [Arg.Holds, Format.has, words, number, if_true, List.map, List.getD_cons_zero] at hv
  simp only [Answer, ← e, List.map, hv] at an
  split_ifs at an with z <;> simp_all

/-- STATUS: a text whose public_key refuses all keys does not answer. -/
theorem Met.refusing {R top P n} (h : Met C D R X top) (pos : 0 < top) (r : SmallBase.Words.Acts P (Text.entry D 0 n) fun _ y => y.getLastD 0 = 1) : ¬ AnswersOver C D R X P 0 n := fun A => by
  obtain ⟨Y, h⟩ := h
  have lt (z : C.F) : beNat (beBytes C.bytes z.val) = z.val := beNat_beBytes ((ZMod.val_lt z).trans p_lt_pow)
  have one := C.n_prime.one_lt
  have ro : InRange C (beBytes C.bytes 1) := by simp [InRange, beNat_beBytes (one.trans (C.n_lt_p.trans p_lt_pow)), one]
  obtain ⟨m, args, w, o, out, ld, I, pw, -, ⟨v, m', ⟨_, r1⟩, -, -, y, rfl, -⟩, ⟨vs, sh, e⟩, an⟩ := h P 0 n pos A (beBytes C.bytes 1) (beBytes C.bytes 1) (.replicate _ 0) (beBytes C.bytes (C.gx : C.F).val) (beBytes C.bytes (C.gy : C.F).val)
    (beBytes C.bytes 1) (beBytes C.bytes 1) (by simp [length_beBytes]) (List.length_replicate ..) ⟨C.G, by simp only [Names, lt, ZMod.natCast_zmod_val]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, C.G_isAff⟩⟩
  obtain ⟨v', m'', ⟨_, r2⟩, -, -, y', e', -⟩ := r Y m args w ld I pw trivial
  obtain rfl : v = v' := by have := r1.symm.trans r2; simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at this; exact this.1
  simp only [Answer, if_pos ro] at an
  obtain ⟨_, _, -, an⟩ := an
  obtain ⟨u, _, hv, -, rfl⟩ := List.forall₂_cons_left_iff.1 sh
  simp only [Text.entry, if_true, List.getLastD_concat] at e' hv
  simp only [Arg.Holds, Format.has, words, number, if_true, List.map, List.getD_cons_zero, e'] at hv
  rw [an, List.map_cons, hv] at e
  simp at e
end

/-- STATUS: witness: over mulx384 the premises of the theorems on functions 0 to 4 hold together, for all strings and points; those on function 5 too, given a theorem on prepare_peer. -/
theorem met_mulx384 {top} (le : top ≤ 6) (q : top = 6 → ∃ P, Prepares P384 formatMulx384 (Text.Mulx384.dump 2) P 3) : Met P384 (Text.Mulx384.dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 top :=
  let ⟨_, hl, _⟩ := Across.met_x86
  .of (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) (by kernel_decide) (by decide +kernel) (joined_mulx384 hl 2) (Prep.joined_mulx384 hl 2) (Text.joined_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.key_2_0_none le q

/-- STATUS: witness: the same over ifma384. -/
theorem met_ifma384 {top} (le : top ≤ 6) (q : top = 6 → ∃ P, Prepares P384 X86.formatIfma384 (Text.Ifma384.dump 3) P 3) : Met P384 (Text.Ifma384.dump 3) (2 ^ (64 * 6) : ℕ) X86.formatIfma384 top :=
  let ⟨_, hl, _⟩ := Across.met_x86
  .of (all_laid Seam.Ifma384.D (by simp [dumps]) Seam.Ifma384.D.constants) (by kernel_decide) (by decide +kernel) (joined_ifma384 hl 3) (Prep.joined_ifma384 hl 3) (Text.joined_ifma384 hl 3)
    Ifma384.init3 Clang.Ifma384.key_3_0_none le q

/-- STATUS: witness: the same over neon521. -/
theorem met_neon521 {top} (le : top ≤ 6) (q : top = 6 → ∃ P, Prepares P521 neon521 (Text.Neon521.dump 4) P 3) : Met P521 (Text.Neon521.dump 4) (2 ^ (64 * 9) : ℕ) neon521 top :=
  let ⟨_, hl, _⟩ := Across.met_a64 _ (.head _)
  .of (all_laid Seam.Neon521.D (by simp [dumps]) _) (by kernel_decide) (by decide +kernel) (joined_neon521 hl 4 0 (.head _)) (Prep.joined_neon521 hl 4 0 (.head _)) (Text.joined_neon521 hl 4 0 (.head _))
    Neon521.init4 Clang.Neon521.key_4_0_none le q

/-- STATUS: the statement on public_key is false of the C over a curve with a wrong stamp, which refuses all keys. -/
theorem refusing_fails : ¬ AnswersOver P384 (Text.Mulx384.dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 Text.Mulx384.wrong_stamp 0 0 :=
  (met_mulx384 (top := 5) (by decide) nofun).refusing (by decide) fun Y m args x a b c d => (Text.Mulx384.refused_stamp (0, 0) (.head _) Y m args x a b c d).mono
    fun _ _ ⟨p, q, y, e, z⟩ => ⟨p, q, y, by rw [e]; simp [show (Text.untouched (Text.Mulx384.dump 2) 0).outs.getLast? = some (.c 1) by simp [Text.untouched], Fn.eval, Atom.eval], z⟩

/-! ## The portable C -/

theorem spread_at {L a k h i j : ℕ} (hi : i < k) (hj : j < L) (hk : k ≤ 4 ∨ k % 4 = 0) : inFours L k i j < (Text.spread L a k h).length ∧ (Text.spread L a k h).getD (inFours L k i j) 0 = a + (2 * L * i + h * L + j) := by
  have q : inFours L k i j = (4 * j + i % 4) + 4 * L * (i / 4) := by unfold inFours; ring
  have lt : 4 * j + i % 4 < 4 * L := by omega
  have room : inFours L k i j < L * max k 4 := by
    have : 4 * L * (i / 4 + 1) ≤ L * max k 4 := by rw [show 4 * L * (i / 4 + 1) = L * (4 * (i / 4 + 1)) by ring]; exact Nat.mul_le_mul_left _ (by omega)
    rw [q]; rw [Nat.mul_succ] at this; omega
  refine ⟨by simpa [Text.spread] using room, ?_⟩
  simp only [Text.spread, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range room, Option.map_some, Option.getD_some]
  have m4 : inFours L k i j % 4 = i % 4 := by unfold inFours; omega
  rw [m4, q, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.zero_add, show i / 4 * 4 + i % 4 = i by omega, Nat.mod_eq_of_lt hi,
    show (4 * j + i % 4) / 4 = j by omega]
  ring

def orderly (D : Dump) : Bool := let s := (D.comb 0).shape
  s.count < 50 && (D.comb 1).shape.count + (D.comb 1).shape.starts < 100 && D.form.entry == 2 * D.form.limbs && D.tablesGiven 72 (D.comb 1) == (D.tablesGiven 0 (D.comb 1)).map (shift 72) &&
  (D.tablesGiven 0 (D.comb 1)).all (fun g => isData g && g.below (D.words 1) && 100 ≤ g.input && g.input < 300) &&
  (List.range (s.count + 1)).all fun m => let k := D.entries 0 m
    0 < k && (k ≤ 4 || k % 4 == 0) && (if m = s.count then 1 else 2 ^ (s.first (m + 1) - s.first m - 1)) ≤ k && (D.comb 0).at'.getD m 0 + D.form.entry * k ≤ D.words 0

/-- The premises of Answers hold together, for all strings of the right lengths; the prepared key is G. -/
def Together (C : Curve) (D : Dump) (X : Format C.p) (a : ℕ) : Prop := ∀ (P : Program) (n : ℕ) (d k h x y r s : Bytes), (∀ b ∈ [d, k, x, y, r, s], b.length = C.bytes) → h.length = min n D.form.size → (a = 4 → Names C x y C.G) →
  ∃ ι m args w, Strings C D.consts ι (min n D.form.size) d k h x y r s 1 a ∧ P.Loaded m ∧ Sym.Ins m (Text.entry D a n).objs (Text.entry D a n).params args w ∧
    ((Text.entry D a n).params.zip args).Pairwise (PairOk (Text.entry D a n)) ∧ ∀ g ∈ Text.given D a (min n D.form.size), g.Holds X ι w

theorem together {cls} (c : orderly D) (lm : (cls 0).most.length = D.form.limbs) (sz : D.form.size = C.bytes) (t : C.bytes ≤ 72) {img pub}
    (I : Image C D (limbFormat C.p cls (inFours D.form.limbs)) img) (J : PublicImage C D (limbFormat C.p cls (inFours D.form.limbs)) pub) {a} (ha : a < 5) : Together C D (limbFormat C.p cls (inFours D.form.limbs)) a := by
  intro P n d k h x y r s l lh gk
  simp only [List.forall_mem_cons] at l
  obtain ⟨ld, lk, lx, ly, lr, ls, -⟩ := l
  simp only [orderly, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range, Bool.or_eq_true] at c
  obtain ⟨⟨⟨⟨⟨n0, n1⟩, en⟩, sh⟩, c1⟩, c0⟩ := c
  obtain ⟨ιS, ⟨F1, t1, f1, f2, f3, f4⟩, gS⟩ := I
  obtain ⟨ιP, ⟨t0, p1, p2⟩, gP⟩ := J
  let S : List Bytes := [d, k, h, x, y, r, s, [1]]
  let ι (i : ℕ) := if i < 100 then values (S.getD i []) else if i < 300 then ιS i else if i < 400 then ιP i else ιP (i - 100)
  let F (j : ℕ) : W := if j < 72 then word (S.getD (j / 9) []) (j % 9) else if a < 3 then img.getD (j - 72) 0 else if j < 72 + D.words 0 then pub.getD (j - 72) 0 else pub.getD (j - (72 + D.words 0)) 0
  let T := tableWords D a
  let w := (List.range (72 + T.1 + T.2.1 + T.2.2 + 17 + givenWords)).map F
  have str (i) (hi : i < 8) (j) (hj : j < 9) : w.getD (9 * i + j) 0 = word (S.getD i []) j := by
    rw [at_range F (by omega)]; simp only [F]; rw [if_pos (by omega), show (9 * i + j) / 9 = i by omega, show (9 * i + j) % 9 = j by omega]
  obtain ⟨m, args, b1, b2, b3⟩ := lies P (u := Text.entry D a n) rfl rfl w (by simp [w, T])
  have s0 : D.consts.shape 0 = (D.comb 0).shape := rfl
  have s1 : D.consts.shape 1 = (D.comb 1).shape := rfl
  have pb {b} (hb : b = 300 ∨ b = 400) : HasPublic C D.consts ι b C.G := ⟨t0, p1, fun m hm => by
    have := p2 m hm
    rw [s0] at hm
    simp only [ι] at this ⊢
    rcases hb with rfl | rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact this
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨(congrArg ιP (by omega)).trans this.1, (congrArg ιP (by omega)).trans this.2⟩⟩
  refine ⟨ι, m, args, w, ⟨fun _ => ⟨rfl, ld⟩, fun _ => ⟨rfl, lk⟩, fun _ => ⟨rfl, lh⟩, fun _ => ⟨⟨rfl, lx⟩, rfl, ly⟩, fun _ => ⟨⟨rfl, lr⟩, rfl, ls⟩, fun _ => rfl,
    fun _ => ⟨F1, t1, f1, f2, fun m hm => ?_, f4⟩, fun _ => pb (.inl rfl), fun q _ => ⟨_, gk q, pb (.inr rfl)⟩, fun q => by omega, fun _ => ⟨rfl, lr⟩⟩, b1, b2, b3, ?_⟩
  · have := f3 m hm
    rw [s1] at hm
    simp only [ι]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; exact this
  simp only [Text.given, List.forall_mem_append]
  refine ⟨⟨?_, fun g hg => ?_⟩, ?_⟩
  · simp only [List.forall_mem_flatMap, List.mem_range]
    intro i hi
    refine packed (b := S.getD i []) (if_pos (by omega)) ?_ fun j hj => str i hi j (by unfold cellsOf at hj; split_ifs at hj <;> omega)
    interval_cases i <;> simp [S] <;> omega
  · split at hg
    · cases hg
    rename_i z
    have q : a = 0 ∨ a = 2 := by by_contra q; exact z (by simp only [tableWords]; rw [if_neg (by simp; omega)])
    rw [sh] at hg
    obtain ⟨g, hm, rfl⟩ := List.mem_map.1 hg
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c1 g hm
    refine moved (f := id) (.inl ⟨rfl, by simp only [ι]; rw [if_neg (by omega), if_pos b4]⟩) b1 b2 (fun j hj => ?_) (gS g hm)
    rw [at_range F (by rcases q with rfl | rfl <;> simp [T, tableWords] <;> omega)]; simp only [F]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, Given.Holds]
    intro key hkey j hj
    have q : a = 3 ∧ key = 0 ∨ a = 4 ∧ key < 2 := by split_ifs at hkey <;> omega
    obtain ⟨⟨⟨k0, k4⟩, kl⟩, kw⟩ := c0 (j / 2) (by omega)
    have e : ι (300 + 100 * key + j) = ιP (300 + 2 * (j / 2) + j % 2) := by
      simp only [ι]; split_ifs <;> first | omega | (congr 1; omega)
    have len : (ιP (300 + 2 * (j / 2) + j % 2)).length ≤ D.entries 0 (j / 2) := by
      have d := p2 (j / 2) (by rw [s0]; omega)
      have : (ιP (300 + 2 * (j / 2) + j % 2)).length = (t0.getD (j / 2) []).length := by
        rcases Nat.mod_two_eq_zero_or_one j with z | z
        · rw [show 300 + 2 * (j / 2) + j % 2 = 100 + 2 * (j / 2) + (300 - 100) by omega]; simpa using congrArg List.length d.1
        · rw [show 300 + 2 * (j / 2) + j % 2 = 101 + 2 * (j / 2) + (300 - 100) by omega]; simpa using congrArg List.length d.2
      rw [this]
      refine le_trans (le_of_eq ?_) kl
      split
      · rename_i z; rw [z]; exact p1.2.1
      · exact (p1.1 _ (by rw [s0]; omega)).1
    rw [Format.has, if_neg (by omega), e]
    refine ⟨len, fun i hi => ?_⟩
    have := gP (j / 2) (by omega) (j % 2) (by omega) i hi
    have ik : i < D.entries 0 (j / 2) := hi.trans_le len
    have up : D.form.entry * (i + 1) ≤ D.form.entry * D.entries 0 (j / 2) := Nat.mul_le_mul_left _ ik
    have hL : j % 2 * D.form.limbs ≤ D.form.limbs := by rcases Nat.mod_two_eq_zero_or_one j with z | z <;> simp [z]
    convert this using 1
    suffices z : words (words w (Text.spread D.form.limbs (72 + key * (tableWords D a).2.1 + (D.comb 0).at'.getD (j / 2) 0) (D.entries 0 (j / 2)) (j % 2))) ((List.range (cls 0).most.length).map (inFours D.form.limbs (D.entries 0 (j / 2)) i)) =
      words pub (List.range' ((D.comb 0).at'.getD (j / 2) 0 + D.form.entry * i + j % 2 * D.form.limbs) D.form.limbs) by simp only [z, limbFormat]
    rw [lm, List.range'_eq_map_range]
    simp only [words, List.map_map, Function.comp_def]
    refine List.map_congr_left fun u hu => ?_
    have hu := List.mem_range.1 hu
    obtain ⟨z1, z2⟩ := spread_at (a := 72 + key * (tableWords D a).2.1 + (D.comb 0).at'.getD (j / 2) 0) (h := j % 2) ik hu k4
    rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_eq_getElem z1, Option.map_some, Option.getD_some, ← List.getD_eq_getElem _ 0 z1, z2, ← en]
    rw [Nat.mul_succ] at up
    have tw : (tableWords D a).2.1 = D.words 0 := by rcases q with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rw [tw]
    obtain rfl | rfl : key = 0 ∨ key = 1 := by omega
    · rw [at_range F (by simp only [T, tw]; omega)]; simp only [F]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · obtain rfl : a = 4 := by omega
      rw [at_range F (by have : T.2.2 = D.words 0 := rfl; have : T.2.1 = D.words 0 := rfl; omega)]; simp only [F]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega

/-- STATUS: witness: in the portable C the premises of the theorems on functions 0 to 4 hold together. -/
theorem together_portable : (∀ a < 5, Together P384 C384.portable384 format384 a) ∧ ∀ a < 5, Together P521 C521.portable521 format521 a :=
  ⟨fun _ => together (C := P384) (D := Dumps.portable384) (cls := class384) (by kernel_decide) (by kernel_decide) (by kernel_decide) (by decide +kernel) Dumps.portable384_image Dumps.portable384_public,
   fun _ => together (C := P521) (D := Dumps.portable521) (cls := class521) (by kernel_decide) (by kernel_decide) (by kernel_decide) (by decide +kernel) Dumps.portable521_image Dumps.portable521_public⟩

end NistP.Small.Init
