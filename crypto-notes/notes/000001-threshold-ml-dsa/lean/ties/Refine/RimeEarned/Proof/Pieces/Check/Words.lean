import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Pieces.Base
import Refine.RimeEarned.Proof.Frame
import Refine.RimeCapped.Proof.Check.Gram
/-! # Words, reads and lanes for the key check -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable {T : Type} [Inhabited T]
theorem aget {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx => by rw [hx, getElem!_pos a.val i.val (by simpa using h)]
theorem sget (a : Slice T) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun x hx => by rw [hx, getElem!_pos a.val i.val h]
theorem vget (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos a.val i.val h]
theorem lset (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem get_drop (l : List T) (n j : ℕ) : (l.drop n)[j]! = l[n + j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem get_take (l : List T) {n j : ℕ} (h : j < n) : (l.take n)[j]! = l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h]
theorem get_slice (l : List T) (a b : ℕ) {j : ℕ} (h : j < b - a) : (List.slice a b l)[j]! = l[a + j]! := by
  rw [List.slice, get_take _ h, get_drop]
theorem get_append (a b : List T) (j : ℕ) : (a ++ b)[j]! = if j < a.length then a[j]! else b[j - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
theorem setSlice_eq (l s : List T) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  rw [List.setSlice!, min_eq_left (by omega), List.take_of_length_le le_rfl]
theorem get_setSlice (l s : List T) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s)[j]! = if i ≤ j ∧ j < i + s.length then s[j - i]! else l[j]! := by
  have hl : (l.take i).length = i := by simp; omega
  rw [setSlice_eq l s i h, get_append, get_append, List.length_append, hl, get_drop]
  split_ifs with a b c <;> first | omega | rfl | skip
  · exact get_take _ b
  · congr 1; omega
theorem ints_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : ℕ → ℤ} (h : IntsAre' n l f) :
    l.length = n ∧ ∀ i < n, (l[i]!).val = f i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [ints, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i (hl ▸ hi), this]
theorem nats_get {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : ℕ → ℕ} :
    NatsAre n l f ↔ l.length = n ∧ ∀ i < n, (l[i]!).val = f i := by
  refine ⟨fun h => ?_, fun ⟨hl, h⟩ => List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos l i (hl ▸ hi), this]
  · have hi : i < l.length := by simpa using h1
    simp only [nats, List.getElem_map, List.getElem_range, ← h i (hl ▸ hi), getElem!_pos l i hi]

theorem abs_mul_le {x y : ℤ} {A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem roots : spectrum.ROOTS = 128#usize := by unfold spectrum.ROOTS; rfl
theorem lanes : check.LANES = 8#usize := by unfold check.LANES; rfl
theorem corr_split (f : ℕ → ℤ) {j : ℕ} (hj : j ≤ 256) :
    corr f j = ∑ a ∈ Ico j 256, f a * f (a - j) + ∑ a ∈ Ico 0 j, -(f a * f (256 + a - j)) := by
  rw [corr, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le j) hj, add_comm]
  congr 1 <;> refine sum_congr rfl fun a ha => ?_ <;> have := mem_Ico.1 ha <;> unfold rot
  · rw [if_pos this.1]
  · rw [if_neg (by omega), mul_neg]
theorem or_zero {ty : UScalarTy} (a b : UScalar ty) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]
/-- A loop that keeps a word at zero as long as the test p holds. -/
theorem zero_loop {ty : UScalarTy} (body : Span × UScalar ty → Result (ControlFlow (Span × UScalar ty) (UScalar ty))) (p : ℕ → Prop)
    (b : Usize) (s : UScalar ty)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ (x'.val = 0 ↔ x.val = 0 ∧ p i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val = 0 ↔ s.val = 0 ∧ ∀ j < b.val, p j ⦄ := by
  refine index_loop body (fun k x => x.val = 0 ↔ s.val = 0 ∧ ∀ j < k, p j) _ _ b s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h2
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨x', rfl, e'⟩
    exact ⟨_, rfl, by rw [e', h2, Nat.forall_lt_succ_right, and_assoc]⟩
  · intro it it' x e h2
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem top_bit (x y : U64) (hx : x.val < 2 ^ 63) (hy : y.val < 2 ^ 63) :
    (core.num.U64.wrapping_sub x y).val >>> 63 = if x.val < y.val then 1 else 0 := Scalar.top_of_sub (k := 63) rfl hx hy
theorem div_ceil_spec (x y : Usize) (hy : 1 < y.val) : core.num.Usize.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y (by omega)

/-! ## Lanes, and words mod their width -/
instance : Inhabited check.Pair := ⟨⟨default, default, default, default⟩⟩
def coef (p : SignedPoly) (i : ℕ) : ℤ := (p.val[i]!).val
def lane {ty : IScalarTy} (a : Array (IScalar ty) 8#usize) (k : ℕ) : ℤ := (a.val[k]!).val
def cell {ty : IScalarTy} (v : List (Array (IScalar ty) 8#usize)) (j k : ℕ) : ℤ := lane v[j]! k
theorem wadd64 (x y : I64) : (core.num.I64.wrapping_add x y).val ≡ x.val + y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_add_val_eq]; exact Int.bmod_emod
theorem wsub64 (x y : I64) : (core.num.I64.wrapping_sub x y).val ≡ x.val - y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact Int.bmod_emod
theorem wmul64 (x y : I64) : (core.num.I64.wrapping_mul x y).val ≡ x.val * y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact Int.bmod_emod
theorem wadd32 (x y : I32) : (core.num.I32.wrapping_add x y).val ≡ x.val + y.val [ZMOD 2 ^ 32] := by
  rw [core.num.I32.wrapping_add_val_eq]; exact Int.bmod_emod
/-- A word that agrees mod 2^64 with a small integer holds it. -/
theorem exact64 (x : I64) {v : ℤ} (h : x.val ≡ v [ZMOD 2 ^ 64]) (hv : |v| < 2 ^ 63) : x.val = v := by
  have := x.hBounds; rw [abs_lt] at hv; unfold Int.ModEq at h; simp at this; omega
/-- The sum of the entries of a table that plus lists, less those that minus lists, in the window of place u, in 32 bits. -/
def mixed (t : List check.Entry) (x : check.Pair) (u k : ℕ) : ℤ :=
  ((x.plus.val.map fun b => cell t (u + 1 + b.val) k).sum - (x.minus.val.map fun b => cell t (u + 1 + b.val) k).sum).bmod (2 ^ 32)
/-- x holds the sample y. -/
structure IsDrawn (m : ℕ) (x : check.Pair) (y : R × List ℕ) : Prop where
  (ball : Ball y.1) (auto : IntsAre' 128 x.auto.val (auto y.1))
  (plus : nats x.plus.val = ((List.range 256).filter (co y.1 · = 1)).map (255 - ·))
  (minus : nats x.minus.val = ((List.range 256).filter (co y.1 · = -1)).map (255 - ·))
  (sets : y.2 = placesOf m 5 x.sets.val ∧ y.2.Nodup ∧ ∀ p ∈ y.2, 256 ≤ p ∧ p < 1536)
/-- The rows with a key check. -/
def rows : List Row := Pieces.rows.filter (·.nc ≠ 0)
structure Checked (x : params.Row) (ρ : Row) : Prop where (mem : ρ ∈ rows) (base : IsRow x ρ)
theorem Checked.of {x : params.Row} {ρ : Row} (h : IsRow x ρ) (hn : ρ.nc ≠ 0) : Checked x ρ := ⟨by simpa [rows, hn] using h.1, h⟩
theorem Checked.nc {x : params.Row} {ρ : Row} (h : Checked x ρ) : ρ.nc ≠ 0 := by simpa using (List.mem_filter.1 h.1).2
theorem rows_shape : ∀ ρ ∈ rows, (ρ.l = 5 ∧ ρ.k = 6 ∧ ρ.nP = 1536) ∧ (30 ≤ ρ.m ∧ ρ.m ≤ 40) ∧ (ρ.nb2 ≤ 15 ∧ ρ.nb1 ≤ 18) ∧ ρ.nc ≤ 10 ^ 8 := by
  decide +kernel
/-- The integers of a row that the key check reads, and their sizes. -/
structure Reads (x : params.Row) (ρ : Row) : Prop where
  (m : x.m.val = ρ.m) (nc : x.nc.val = ρ.nc) (lv : x.lv.val = ρ.lv) (dl : x.dl.val = ρ.dl) (counts : nats x.counts.val = ρ.counts)
  (x1 : x.x1.val = ρ.X1) (x2 : x.x2.val = ρ.X2) (a1 : x.a1.val = ρ.a1) (a2 : x.a2.val = ρ.a2) (nr : x.nr.val = ρ.nr)
  (nb1 : x.nb1.val = ρ.nb1) (nb2 : x.nb2.val = ρ.nb2) (sm : 30 ≤ ρ.m ∧ ρ.m ≤ 40) (snb : ρ.nb2 ≤ 15 ∧ ρ.nb1 ≤ 18)
  (snc : ρ.nc ≤ 10 ^ 8) (l : ρ.l = 5) (k : ρ.k = 6) (nP : ρ.nP = 1536)
theorem reads {x : params.Row} {ρ : Row} (h : Checked x ρ) : Reads x ρ := let f := h.base; let ⟨s, m, nb, nc⟩ := rows_shape ρ h.1
  ⟨f.m, f.nc, f.lv, f.dl, f.counts, f.x1, f.x2, f.a1, f.a2, f.nr, f.nb1, f.nb2, m, nb, nc, s.1, s.2.1, s.2.2⟩
theorem l1_eq [rime_earned.Ext] {x : params.Row} {ρ : Row} (h : Checked x ρ) : params.Row.l1 x = ok 5#usize := by
  obtain ⟨r, e, q⟩ := spec_imp_exists (l1_spec h.base.first)
  rw [e, UScalar.eq_of_val_eq (j := 5#usize) (q.trans (reads h).l)]
theorem scored_eq [rime_earned.Ext] {x : params.Row} {ρ : Row} (h : Checked x ρ) : params.Row.scored x = ok 5#usize := by
  obtain ⟨r, e, q⟩ := spec_imp_exists (scored_spec h.base.first)
  rw [(reads h).k] at q
  rw [e, UScalar.eq_of_val_eq (i := r) (j := 5#usize) q]
theorem good_iff {x : params.Row} {ρ : Row} (h : Checked x ρ) (X : ℕ → ℤ) : ρ.Good X ↔
    (∀ p < 1280, -2 ^ ρ.nb1 ≤ ρ.rounded X p ∧ ρ.rounded X p < 2 ^ ρ.nb1) ∧
    (∀ p < 1536, -2 ^ ρ.nb2 ≤ ρ.rounded X (1280 + p) ∧ ρ.rounded X (1280 + p) < 2 ^ ρ.nb2) ∧
    ρ.a1 * (ρ.X2 - 1) * ∑ p ∈ range 1280, X p ^ 2 + ρ.a2 * (ρ.X1 - 1) * ∑ p ∈ range 1536, X (1280 + p) ^ 2 ≤
      ρ.nr * (ρ.X1 - 1) * (ρ.X2 - 1) * ρ.den ^ 2 := by
  rw [Row.Good, (reads h).l, (reads h).nP]
/-- The tables hold the first k of the rests xs, each in its lane, and the sums of the other lanes are zero. -/
structure Laid (s : check.Sampled) (ρ : Row) (xs : List (ℕ → ℤ)) (k : ℕ) : Prop where
  (row : Checked s.row ρ) (rests : s.rests.val = xs.length ∧ xs.length ≤ 126) (bad : s.bad.val = 0 ↔ ∀ a < k, ρ.Good xs[a]!)
  (gram : s.gram.val.length = 384 * ((xs.length + 7) / 8) ∧ ∀ a < 8 * ((xs.length + 7) / 8), ∀ j < 128,
    cell s.gram.val (384 * (a / 8) + j) (a % 8) ≡ (if a < k then gram (ρ.rounded xs[a]!) 0 5 j else 0) [ZMOD 2 ^ 64] ∧
    cell s.gram.val (384 * (a / 8) + 128 + j) (a % 8) ≡ (if a < k then gram (ρ.rounded xs[a]!) 5 1 j else 0) [ZMOD 2 ^ 64] ∧
    cell s.gram.val (384 * (a / 8) + 256 + j) (a % 8) ≡ (if a < k then gram (ρ.rounded xs[a]!) 6 5 j else 0) [ZMOD 2 ^ 64])
  (two : s.two.val.length = 2560 * ((xs.length + 7) / 8) ∧ ∀ a < k, ∀ l < 5, ∀ j < 512,
    cell s.two.val (512 * (5 * (a / 8) + l) + j) (a % 8) ≡
      (if j < 256 then -ρ.rounded xs[a]! (1536 + 256 * l + j) else ρ.rounded xs[a]! (1536 + 256 * l + (j - 256))) [ZMOD 2 ^ 32])
/-- The words hold f for each rest that passes line 2. -/
def Tallied (ρ : Row) (xs : List (ℕ → ℤ)) (v : List U64) (f : ℕ → ℕ → ℕ) : Prop :=
  v.length = ρ.counts.length * 8 * ((xs.length + 7) / 8) ∧
    ∀ a < xs.length, ρ.Good xs[a]! → ∀ z < ρ.counts.length, (v[ρ.counts.length * a + z]!).val = f a z
end Refine.RimeEarned.Pieces.Check
