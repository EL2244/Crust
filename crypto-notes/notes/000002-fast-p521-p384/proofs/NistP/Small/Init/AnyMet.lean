import NistP.Small.Init.Chain
import NistP.Small.Init.Joins
import NistP.Small.Text.AnyJoined
import NistP.Small.Across.MetBoth
import NistP.Small.Clang.Mulx384Key
import NistP.Small.Clang.Mulx384Peer
import NistP.Small.Text.Mulx384AnyRefused
/-! # The premises of the statements for all values of cpu and all lengths hold together -/
namespace NistP.Small.Init.AnyMet
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep NistP.SmallBase
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
variable {C : Curve} {D : Dump} {X : Format C.p}
section
variable [Routines]

/-- for any program and any words of the right number, some memory and arguments hold them. -/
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

/-- The premises that chained_answer hands to the theorem on a call -/
theorem chained_given (c : laid D) {a n head known u v ι d k h x y r s ok} {w : List W} (ha : a < 6) (mk : Made C X D head known u)
    (pr : 4 ≤ a → Prepared C X D (3 * (a - 4)) x y (r.take 32) v ∧ v.getD (Seam.words D (3 * (a - 4)) + 17) 0 ≠ 0 ∧ ∀ j < Seam.words D (3 * (a - 4)), w.getD (start D (3 * (a - 4)) + j) 0 = v.getD j 0)
    (g1 : a ∈ [0, 2] → ∀ j < Seam.words D 1, w.getD (72 + j) 0 = u.getD (head.length + up (Seam.words D 0) + j) 0) (g0 : a ∈ [3, 4] → ∀ j < Seam.words D 0, w.getD (72 + j) 0 = u.getD (head.length + j) 0)
    (St : Plain C ι n d k h x y r s ok a) :
    ∃ ι', (∀ i < 100, ι' i = ι i) ∧ Strings C D.consts ι' n d k h x y r s ok a ∧ ∀ z, ∀ g ∈ tables D a, g.Holds (Seam.flat X D.form.limbs) (padded ι' z) w := by
  simp only [laid, Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons, decide_eq_true_eq, beq_iff_eq, List.mem_range] at c
  obtain ⟨⟨⟨⟨n0, c0⟩, ⟨n1, c1⟩, -⟩, ⟨n3, t3⟩, w3⟩, c⟩ := c
  obtain ⟨-, -, ⟨ιG, pG, tG⟩, ιS, pS, tS⟩ := mk
  obtain ⟨Q, ιK, pK⟩ : ∃ Q ιK, 4 ≤ a → Names C x y Q ∧ (if 3 * (a - 4) = 0 then HasPublic C D.consts ιK 400 Q else HasComb D.consts 3 ιK Q ∧ ιK 12 = [factorFor true (r.take 32)]) ∧ ∀ g ∈ tablesGiven D (3 * (a - 4)), g.Holds (Seam.flat X D.form.limbs) ιK v := by
    by_cases q : 4 ≤ a
    · obtain ⟨p1, p2, -⟩ := pr q
      unfold Prepared at p1
      split at p1
      · obtain ⟨-, -, -, -, Q, ιK, z⟩ := p1; exact ⟨Q, ιK, fun _ => z⟩
      · exact absurd p1.2.1 p2
    · exact ⟨C.G, ι, fun z => absurd z q⟩
  let ι' (i : ℕ) := if i < 100 then ι i else if a = 5 then ιK i else if i < 300 then ιS i else if i < 400 then ιG (i + 100) else ιK i
  have comb {κ} {P : C.Point} (e : ∀ i, 100 ≤ i → i < 200 → ι' i = κ i) : HasComb D.consts 1 κ P → HasComb D.consts 1 ι' P := fun ⟨F, t, f1, f2, f3, f4⟩ =>
    ⟨F, t, f1, f2, fun m hm => by have : m < 50 := hm.trans_le (le_trans (by unfold SmallBase.Shape.starts; split <;> simp [Dump.consts]) n1); rw [e _ (by omega) (by omega), e _ (by omega) (by omega)]; exact f3 m hm, f4⟩
  have pub {κ b} {P : C.Point} (hb : 100 ≤ b) (e : ∀ i < 100, ι' (b + i) = κ (400 + i)) : HasPublic C D.consts κ 400 P → HasPublic C D.consts ι' b P := fun ⟨t, f1, f2⟩ => ⟨t, f1, fun m hm => by
    have : m < 50 := hm.trans_le n0
    have := f2 m hm
    simp only at this ⊢
    rw [show 100 + 2 * m + (b - 100) = b + 2 * m by omega, show 101 + 2 * m + (b - 100) = b + (2 * m + 1) by omega, e _ (by omega), e _ (by omega)]
    exact ⟨(congrArg κ (by omega)).trans this.1, (congrArg κ (by omega)).trans this.2⟩⟩
  have peer (q : a = 5) : HasComb D.consts 3 (Small.laid [(12, [factorFor true r])] ι') Q := by
    subst q
    obtain ⟨⟨F, t, f1, f2, f3, f4⟩, e⟩ : HasComb D.consts 3 ιK Q ∧ ιK 12 = [factorFor true (r.take 32)] := (pK (by decide)).2.1
    refine ⟨F, t, f1, f2, fun m hm => ?_, (show [factorFor true r] = _ by simp only [factorFor, List.take_take, Nat.min_self] at e ⊢; exact e.symm).trans f4⟩
    simp only [Small.laid, List.lookup, show ∀ j, (100 + j == 12) = false from fun j => by simp; omega, show ∀ j, (101 + j == 12) = false from fun j => by simp; omega, Option.getD_none, ι',
      if_neg (show ¬ 100 + 2 * m < 100 by omega), if_neg (show ¬ 101 + 2 * m < 100 by omega), if_true]
    exact f3 m hm
  have dr (l : List W) (a b) : (l.drop a).getD b 0 = l.getD (a + b) 0 := by simp
  refine ⟨ι', fun i hi => if_pos hi, ⟨St.scalar, St.nonce, St.digest, St.point, St.signature, St.bound,
    fun q => comb (fun i h1 h2 => by simp only [ι']; rw [if_neg (by omega), if_neg (by simp at q; omega), if_pos (by omega)]) pS,
    fun q => pub (by decide) (fun i hi => by simp only [ι']; rw [if_neg (by omega), if_neg (by simp at q; omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega) pG,
    fun q _ => ⟨Q, (pK (by omega)).1, pub (by decide) (fun i hi => by simp only [ι']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]) (by simpa [q] using (pK (by omega)).2.1)⟩,
    fun q _ => ⟨Q, (pK (by omega)).1, peer q⟩, St.seed⟩, fun z0 g hg => ?_⟩
  rw [c a ha] at hg
  simp only [List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  all_goals split at hg <;> [skip; cases hg]
  all_goals rename_i q; obtain ⟨g, hm, rfl⟩ := List.mem_map.1 hg
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c1 g hm
    by_cases z : a = 5
    · subst z
      exact moved (f := id) (.inl ⟨rfl, by simp only [padded, ι']; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]⟩) b1 b2 (fun j hj => (pr (by decide)).2.2 j (w3 ▸ hj)) ((pK (by decide)).2.2 g (t3 ▸ hm))
    · exact moved (f := id) (.inl ⟨rfl, by simp only [padded, ι']; rw [if_neg (by omega), if_neg (by omega), if_neg z, if_pos (by omega)]⟩) b1 b2 (fun j hj => (g1 (by simp at q ⊢; omega) j hj).trans (dr ..).symm) (tS g hm)
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c0 g hm
    exact moved (f := lower) (.inr ⟨rfl, by simp only [padded, ι']; rw [if_neg (by omega), if_neg (by omega), if_neg (by simp at q; omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega⟩) b1 b2
      (fun j hj => (g0 q j hj).trans (dr ..).symm) (tG g hm)
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c0 g hm
    subst q
    exact moved (f := id) (.inl ⟨rfl, by simp only [padded, ι']; rw [if_neg (by omega), if_neg (by omega), if_neg (by decide), if_neg (by omega), if_neg (by omega)]⟩) b1 b2 (pr (by decide)).2.2 ((pK (by decide)).2.2 g hm)

/-- For every word cpu, every length n of the kind, all strings and every point of the curve, the call of the driver takes place on words that hold them, and gives their answer. -/
def HappensAny (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (a : ℕ) (short : Bool) : Prop :=
  ∀ (cpu n : W), (a ∈ [2, 3, 4] → if short then n.toNat < D.form.size ∧ n.toNat ≤ unshifted D else D.form.size ≤ n.toNat) →
  ∀ d k h x y r s : Bytes, (∀ b ∈ [d, k, x, y, r, s], b.length = C.bytes) → h.length = min n.toNat D.form.size → (∃ Q, Names C x y Q) →
    let u := anyEntry D a (stated D a short)
    ∃ m args w o out, P.Loaded m ∧ Sym.Ins m u.objs u.params args w ∧ (u.params.zip args).Pairwise (PairOk u) ∧
      w.getD (moreAt D a) 0 = cpu ∧ w.getD (moreAt D a + 1) 0 = n ∧ (∀ j < 9, w.getD (moreAt D a + 2 + j) 0 = word h j) ∧
      (∀ i < 7, ∀ j < 9, w.getD (9 * i + j) 0 = word ([d, k, .replicate (stated D a short - h.length) 0 ++ h, x, y, r, s].getD i []) j) ∧
      Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s 1 a out

theorem happensAny (c : laid D) (sz : D.form.size = C.bytes) (t : 32 ≤ C.bytes ∧ C.bytes ≤ 72) (un : unshifted D ≤ D.form.size) {head known Y0 P0 Y1 P1 Y3 P3} (mk : MakesWith Y0 C X D P0 head known)
    (key : PreparesWith Y1 C X D P1 0) (peer : PreparesWith Y3 C X D P3 3) {Y P a short} (ha : a < 6) (sh : short = true → a ∈ [2, 3, 4]) (A : AnyWith Y C D X P a short) : HappensAny Y C X D P a short := by
  intro cpu n hn d k h x y r s l lh good
  simp only [List.forall_mem_cons] at l
  obtain ⟨ld, lk, lx, ly, lr, ls, -⟩ := l
  obtain ⟨u, mu⟩ := made_of mk
  obtain ⟨v, pv⟩ : ∃ v, 4 ≤ a → Prepared C X D (3 * (a - 4)) x y (r.take 32) v := by
    have l32 : (r.take 32).length = 32 := by simp; omega
    by_cases q : a = 5
    · subst q; exact (prepared_of peer sz t.2 lx ly l32).imp fun _ z _ => z
    · rw [show 3 * (a - 4) = 0 by omega]; exact (prepared_of key sz t.2 lx ly l32).imp fun _ z _ => z
  have w3 : Seam.words D 3 = D.words 1 := by
    simp only [laid, Bool.and_eq_true, beq_iff_eq] at c; exact c.1.2.2
  obtain ⟨N, hN⟩ : ∃ N, N = stated D a short := ⟨_, rfl⟩
  have N72 : N ≤ 72 := by rw [hN, stated]; split_ifs <;> omega
  let h' : Bytes := .replicate (N - h.length) 0 ++ h
  have lh' : N ≤ h'.length := by simp [h']; omega
  let S : List Bytes := [d, k, h', x, y, r, s, [1]]
  let S0 : List Bytes := [d, k, h, x, y, r, s, [1]]
  obtain ⟨M, hM⟩ : ∃ M, M = moreAt D a := ⟨_, rfl⟩
  let T := tableWords D a
  have eM : M = 89 + T.1 + T.2.1 + T.2.2 + givenWords := hM
  let F (j : ℕ) : W := if j < 72 then word (S.getD (j / 9) []) (j % 9) else if j = M then cpu else if j = M + 1 then n else if M + 2 ≤ j then word h (j - (M + 2)) else
    if a = 5 then v.getD (j - 72) 0 else if a < 3 then u.getD (head.length + up (Seam.words D 0) + (j - 72)) 0
    else if j < 72 + D.words 0 then u.getD (head.length + (j - 72)) 0 else v.getD (j - (72 + D.words 0)) 0
  let w := (List.range (M + 11)).map F
  have str (i) (hi : i < 8) (j) (hj : j < 9) : w.getD (9 * i + j) 0 = word (S.getD i []) j := by
    rw [at_range F (by omega)]; simp only [F]; rw [if_pos (by omega), show (9 * i + j) / 9 = i by omega, show (9 * i + j) % 9 = j by omega]
  have e0 : w.getD M 0 = cpu := by rw [at_range F (by omega)]; simp only [F]; rw [if_neg (by omega), if_pos trivial]
  have e1 : w.getD (M + 1) 0 = n := by rw [at_range F (by omega)]; simp only [F]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
  have e2 (j) (hj : j < 9) : w.getD (M + 2 + j) 0 = word h j := by
    rw [at_range F (by omega)]; simp only [F]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have mid (j) (h1 : 72 ≤ j) (h2 : j < M) : w.getD j 0 = if a = 5 then v.getD (j - 72) 0 else if a < 3 then u.getD (head.length + up (Seam.words D 0) + (j - 72)) 0
      else if j < 72 + D.words 0 then u.getD (head.length + (j - 72)) 0 else v.getD (j - (72 + D.words 0)) 0 := by
    rw [at_range F (by omega)]; simp only [F]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨m, args, b1, b2, b3⟩ := lies P (u := anyEntry D a (stated D a short)) (a := moreAt D a + 11) rfl rfl w (by simp [w, hM])
  have w0 : Seam.words D 0 = D.words 0 := rfl
  have w1 : Seam.words D 1 = D.words 1 := rfl
  obtain ⟨ι, low, St, tb⟩ := chained_given (ι := fun i => values (S0.getD i [])) (n := min n.toNat D.form.size) (d := d) (k := k) (h := h) (s := s) (ok := 1) (w := w) c ha mu (fun q => ⟨pv q, by
      have := pv q
      unfold Prepared at this
      rw [if_pos good] at this; exact this.2.1, fun j hj => by
      obtain rfl | rfl : a = 4 ∨ a = 5 := by omega
      · simp only [start, Nat.sub_self, Nat.mul_zero, if_true, w0] at hj ⊢
        rw [mid _ (by omega) (by simp [T, tableWords] at eM; omega), if_neg (by decide), if_neg (by decide), if_neg (by omega), Nat.add_sub_cancel_left]
      · simp only [start, show 3 * (5 - 4) = 3 from rfl, w3, show ¬ 3 = 0 by decide, if_false] at hj ⊢
        rw [mid _ (by omega) (by simp [T, tableWords] at eM; omega), if_pos rfl, Nat.add_sub_cancel_left]⟩)
    (fun q j hj => by
      rw [mid _ (by omega) (by simp at q; rcases q with rfl | rfl <;> simp [T, tableWords] at eM <;> omega), if_neg (by simp at q; omega), if_pos (by simp at q; omega), Nat.add_sub_cancel_left])
    (fun q j hj => by
      rw [mid _ (by omega) (by simp at q; rcases q with rfl | rfl <;> simp [T, tableWords] at eM <;> omega), if_neg (by simp at q; omega), if_neg (by simp at q; omega), if_pos (by omega), Nat.add_sub_cancel_left])
    ⟨fun _ => ⟨rfl, ld⟩, fun _ => ⟨rfl, lk⟩, fun _ => ⟨rfl, lh⟩, fun _ => ⟨⟨rfl, lx⟩, rfl, ly⟩, fun _ => ⟨⟨rfl, lr⟩, rfl, ls⟩, fun _ => rfl, fun _ => ⟨rfl, lr⟩⟩
  obtain ⟨o, out, z⟩ := A n.toNat hn ι d k h x y r s 1 St m args w b1 b2 b3 (by rw [← hM, e1]) (fun g hg => by
      rw [show givenOver D a (stated D a short) = strings D (stated D a short) ++ tables D a from List.append_assoc ..] at hg
      rcases List.mem_append.1 hg with hg | hg
      · simp only [strings, List.mem_flatMap, List.mem_range] at hg
        obtain ⟨i, hi, hg⟩ := hg
        refine packed (b := S.getD i []) ?_ ?_ (fun j hj => str i hi j (by unfold cellsOf at hj; split_ifs at hj <;> omega)) g hg
        · simp only [padded, low i (by omega), low 2 (by omega), ← hN, ← lh]
          interval_cases i <;> simp [S, S0, h', values]
        · rw [← hN]; interval_cases i <;> simp [S, -List.length_append] <;> omega
      · exact tb _ g hg)
    fun q => packed (b := h) (low 2 (by omega)) (by have := hn (sh q); simp only [q, if_true] at this; omega) fun j hj => by
      have := hn (sh q); simp only [q, if_true] at this
      rw [← hM]; exact e2 j (by unfold cellsOf at hj; omega)
  exact ⟨m, args, w, o, out, b1, b2, b3, hM ▸ e0, hM ▸ e1, hM ▸ e2, fun i hi j hj => (str i (by omega) j hj).trans (by rw [← hN]; interval_cases i <;> rfl), z⟩

/-- What is shown for all values of cpu and all lengths happens over some functions that obey. -/
def MetAny (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) : Prop :=
  ∃ Y f, Obeys Y C D R X f ∧ ∀ P a short, a < 6 → (short = true → a ∈ [2, 3, 4]) → AnswersAny C D R X P a short → HappensAny Y C X D P a short

theorem MetAny.of {env p A call run st R wide all now head known P0 P1 P3} (c : laid D) (sz : D.form.size = C.bytes) (t : 32 ≤ C.bytes ∧ C.bytes ≤ 72) (un : unshifted D ≤ D.form.size) (a : Joined env p A call run st C X D wide all now)
    (b : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (e : Text.JoinedAny env p A call C D D R X wide pacesOf) (h : Makes C X D P0 head known) (k : Prepares C X D P1 0) (q : Prepares C X D P3 3) : MetAny C D R X := by
  obtain ⟨-, g, -, h0⟩ := a
  obtain ⟨-, g1, -, -, h1⟩ := b 0 (by decide)
  obtain ⟨-, g3, -, -, h3⟩ := b 3 (by decide)
  obtain ⟨-, g', -, h'⟩ := e
  have h' := h' (fun _ _ => .replicate memoryWords 0) 0 (fun _ _ => List.length_replicate ..)
  exact ⟨_, _, h'.1, fun P a short ha sh z => happensAny c sz t un (h0 (fun _ _ => []) 0 _ _ _ h) (h1 (fun _ _ => []) 0 _ k) (h3 (fun _ _ => []) 0 _ q) ha sh (h'.2 P a short z)⟩
end

/-- STATUS: witness: over mulx384 the premises of the theorems for all values of cpu and all lengths hold together, for all strings, points, lengths and words cpu, given a theorem on fastp_init (Mulx384.init2). -/
theorem met_any_mulx384 {P head known} (i : Makes P384 formatMulx384 (Text.Mulx384.dump 2) P head known) : MetAny P384 (Text.Mulx384.dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 :=
  let ⟨_, hl, _⟩ := Across.met_x86
  .of (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) (by kernel_decide) (by decide +kernel) (by kernel_decide) (joined_mulx384 hl 2) (Prep.joined_mulx384 hl 2) (Text.joined_any_mulx384 hl 2)
    i Clang.Mulx384.key_2_0_none Clang.Mulx384.peer_2_0_none

/-- STATUS: witness: the same over neon521, given theorems on fastp_init, prepare_key and prepare_peer (Neon521.init4, Clang.Neon521.key_4_0_none, peer_4_0_none). -/
theorem met_any_neon521 {P P1 P3 head known} (i : Makes P521 neon521 (Text.Neon521.dump 4) P head known) (k : Prepares P521 neon521 (Text.Neon521.dump 4) P1 0) (q : Prepares P521 neon521 (Text.Neon521.dump 4) P3 3) :
    MetAny P521 (Text.Neon521.dump 4) (2 ^ (64 * 9) : ℕ) neon521 :=
  let ⟨_, hl, _⟩ := Across.met_a64 _ (.head _)
  .of (all_laid Seam.Neon521.D (by simp [dumps]) _) (by kernel_decide) (by decide +kernel) (by kernel_decide) (joined_neon521 hl 4 0 (.head _)) (Prep.joined_neon521 hl 4 0 (.head _)) (Text.joined_any_neon521 hl 4 0 (.head _)) i k q

/-- STATUS: a text whose public_key refuses all keys does not answer. -/
theorem MetAny.refusing [Routines] {R P} (h : MetAny C D R X) (r : SmallBase.Words.Acts P (anyEntry D 0 0) fun _ y => y.getLastD 0 = 1) : ¬ AnswersAny C D R X P 0 false := fun A => by
  obtain ⟨Y, -, -, h⟩ := h
  have lt (z : C.F) : beNat (beBytes C.bytes z.val) = z.val := beNat_beBytes ((ZMod.val_lt z).trans C.p_lt_bytes)
  have one := C.n_prime.one_lt
  have ro : InRange C (beBytes C.bytes 1) := by simp [InRange, beNat_beBytes (one.trans (C.n_lt_p.trans C.p_lt_bytes)), one]
  obtain ⟨m, args, w, o, out, ld, I, pw, -, -, -, -, ⟨v, m', ⟨_, r1⟩, -, -, y, rfl, -⟩, ⟨vs, sh, e⟩, an⟩ := h P 0 false (by decide) nofun A 0 0 (fun q => absurd q (by decide)) (beBytes C.bytes 1) (beBytes C.bytes 1) (.replicate _ 0) (beBytes C.bytes (C.gx : C.F).val) (beBytes C.bytes (C.gy : C.F).val)
    (beBytes C.bytes 1) (beBytes C.bytes 1) (by simp [length_beBytes]) (List.length_replicate ..) ⟨C.G, by simp only [Names, lt, ZMod.natCast_zmod_val]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, C.G_isAff⟩⟩
  obtain ⟨v', m'', ⟨_, r2⟩, -, -, y', e', -⟩ := r Y m args w ld I pw trivial
  obtain rfl : v = v' := by have := r1.symm.trans r2; simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at this; exact this.1
  simp only [Answer, if_pos ro] at an
  obtain ⟨_, _, -, an⟩ := an
  obtain ⟨u, _, hv, -, rfl⟩ := List.forall₂_cons_left_iff.1 sh
  simp only [anyEntry, Text.entry, if_true, List.getLastD_concat] at e' hv
  simp only [Arg.Holds, Format.has, words, number, if_true, List.map, List.getD_cons_zero, e'] at hv
  rw [an, List.map_cons, hv] at e
  simp at e

/-- STATUS: the statement on public_key is false of the same text and stand-in under values of cpu that choose IFMA, where the curve for mulx384 is refused. -/
theorem other_fails {P head known} (i : Makes P384 formatMulx384 (Text.Mulx384.dump 2) P head known) : ¬ AnswersAny P384 (Text.Mulx384.dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (written% (Text.Mulx384.elsewhere 0 16385 1)) 0 false :=
  (met_any_mulx384 i).refusing fun Y m args x a b c d => (Text.Mulx384.other0_1 Y m args x a b c d).mono
    fun _ _ ⟨p, q, y, e, z⟩ => ⟨p, q, y, by rw [e]; simp [show (Text.untouched (Text.Mulx384.dump 2) 0).outs.getLast? = some (.c 1) by simp [Text.untouched], Fn.eval, Atom.eval], z⟩

/-- STATUS: witness: the premises of Makes hold together, of functions outside that do not answer for the driver itself; under them the call ends and makes the curve. -/
theorem makes_met [Routines] {env p A call run st wide all now} (j : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (c : Init.fit D) :
    ∃ Y h control, Serving Y (both D) 0 h control ∧ Builds C X D 0 h ∧ Builds C X D 1 (fun k => h ((D.pieces 0).length + k)) ∧ (∀ p q m, Y "fastp_make" [.ptr p, .ptr q] m = none) ∧
      ∀ P head known, Makes C X D P head known → MakesWith Y C X D P head known := by
  simp only [Init.fit, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨-, pos⟩ := c
  obtain ⟨-, g0, -, b0, -⟩ := j 0 (by decide)
  obtain ⟨-, g1, -, b1, -⟩ := j 1 (by decide)
  let h (k : ℕ) := merged st (if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length)) ((fun _ _ => []) k)
  have s : Serving (Prep.outside ((both D).pieces 0).length h 0) (both D) 0 h 0 := Prep.outside_serves (Prep.named_all _) fun _ _ => by simp [h, merged, Nat.add_comm 1]
  have e0 : Builds C X D 0 h := Init.Builds.congr (b0 fun _ _ => []) pos fun k hk => by simp only [h, hk, if_true]
  have e1 : Builds C X D 1 fun k => h ((D.pieces 0).length + k) := by
    simp only [h, Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]; exact b1 fun _ _ => []
  refine ⟨_, h, 0, s, e0, e1, fun p q m => ?_, fun P head known m => m _ _ _ s e0 e1⟩
  simp only [Prep.outside, Option.map_eq_none_iff, List.find?_eq_none, pieceSum, toString, beq_iff_eq]
  intro k _ e
  have := congrArg (·.toList[6]?) e
  simp [String.toList_append] at this

end NistP.Small.Init.AnyMet
