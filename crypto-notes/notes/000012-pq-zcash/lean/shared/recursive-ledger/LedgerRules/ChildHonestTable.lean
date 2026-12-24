import LedgerRules.ChildPlaceEquations
import LedgerRules.ChildHonestSums
import LedgerRules.ChildInnerRows
/-! An honest row for one read, and when a table row is ok: live (live_ok) or dead (dead_ok). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe
/-- one read: gap i of the sorted file ks, in run j -/
structure Rd where
  (prev ka : W4)
  (w lo : Nat)
  ks : List W4
  (i j : Nat)
  (first last : Bool)
namespace Rd
variable (o : Ops W4) (pk : W4) (r : Rd)
def up (l : Nat) : Nat := r.i / 3 / 4^l
def slot (l q : Nat) : W4 := if l = 14 then nodeQuad o r.ks (depQuad r.ks) q else if l = 0 then seqQuad o r.ks (3*(r.i/3) + q)
  else if l ≤ depQuad r.ks then nodeQuad o r.ks (l-1) (4 * r.up l + q) else .z
def grp (O : W4) : Nat → W4
  | 61 => seqQuad o r.ks r.i | 62 => seqQuad o r.ks (r.i+1) | 63 => nodeQuad o r.ks (depQuad r.ks) (r.up (depQuad r.ks))
  | 64 => r.prev | 65 => O | 66 => pk | g => r.slot o (g/4) (g%4)
def pos : U := posC (.ofNat r.w) (.ofNat r.lo) 0
def s2 (k : Nat) : Bool := if k < 16 then k == depQuad r.ks else if k < 20 then k == 16 + r.i % 3 else if k < 24 then k == 20 + r.up (depQuad r.ks)
  else if k = 25 then !r.first else if k = 26 then r.first else k == 24
def one : Nat → U
  | 268 => 0xab05000000000000 | 269 => 0xab04000000000000 | 270 => r.pos | 271 => .ofNat r.w ^^^ (.ofNat r.w : U) <<< (32 : U)
  | 272 => mkW (fun k => k / 4 < depQuad r.ks && k % 4 == r.up (k/4) % 4) 64 | 273 => mkW r.s2 64
  | 274 => eb r.j | 275 => gt r.first (eb r.j) | 276 => gt r.last (eb r.j)
  | 281 => 0x0000000a00000020 | 282 => r.ka.c | 283 => r.ka.d | 284 => r.ka.a | 285 => r.ka.b
  | 286 => 0xA54FF53A3C6EF372 | 287 => 0xBB67AE856A09E667 | _ => 0
def base (O : W4) (w : Nat) : U := if w < 268 then lim (r.grp o pk O (w/4)) (w%4) else r.one w
def row (O : W4) : Nat → U := fill (r.base o pk O) (sums (r.base o pk O))
def link : W4 := linkQuad (val o) r.prev (.ofNat r.w) (.ofNat r.lo) (topQuad o r.ks)
structure Good (X : Nat → U) : Prop where
  rng : r.w < 2^24 ∧ r.lo < 2^24 ∧ r.j < 8 ∧ r.i ≤ r.ks.length ∧ r.ks.length / 3 < 4^14
  lo : W4.lt (seqQuad o r.ks r.i) (finB r.ka (.ofNat r.w)) = true
  hi : W4.lt (finB r.ka (.ofNat r.w)) (seqQuad o r.ks (r.i+1)) = true
  key : w4 X (6+6*r.j) = r.ka
  fin : r.last = true → X (10+6*r.j) = .ofNat r.lo
  hr : r.first = true → w4 X 0 = r.link o
theorem row_one (O) {w} (h : 268 ≤ w ∧ w < 288) : r.row o pk O w = r.one w := by rw [row, fill_b _ _ (by omega), base, if_neg (by omega)]
theorem row_lim (O) {g j} (h : g < 67 ∧ g ≠ 60) (hj : j < 4) : r.row o pk O (4*g+j) = lim (r.grp o pk O g) j := by
  rw [row, fill_b _ _ (by omega), base, if_pos (by omega), show (4*g+j)/4 = g by omega, show (4*g+j)%4 = j by omega]
theorem row_grp (O) {g} (h : g < 67 ∧ g ≠ 60) : w4 (r.row o pk O) (4*g) = r.grp o pk O g := w4_eq fun _ hj => row_lim o pk r O h hj
theorem grp_slot (O) {l q} (h : l < 15) (hq : q < 4) : r.grp o pk O (4*l+q) = r.slot o l q := by
  unfold grp; split <;> first | omega | rw [show (4*l+q)/4 = l by omega, show (4*l+q)%4 = q by omega]
theorem row_slot (O) {l q} (h : l < 15) (hq : q < 4) : w4 (r.row o pk O) (16*l+4*q) = r.slot o l q := by
  rw [← grp_slot o pk r O h hq, ← row_grp o pk r O (by omega)]; congr 1; omega
theorem top_shift (y : U) : y &&& (0xff00000000000000 : U) = (y >>> (56 : U)) <<< (56 : U) :=
  ext (and_lin _) ((shl_lin _).comp (shr_lin _)) (by decide +kernel) y
theorem cut3 {y w lo : Nat} (h : w < 2^24 ∧ lo < 2^24) (a : y = w + lo * 2^24 + 0 * 2^48 + 0xac * 2^56) :
    y / 2^56 = 0xac ∧ y % 2^24 = w ∧ y / 2^24 % 2^24 = lo := by omega
theorem cutU {y w lo : U} (a : y.toNat / 2^56 = 0xac ∧ y.toNat % 2^24 = w.toNat ∧ y.toNat / 2^24 % 2^24 = lo.toNat) :
    y &&& 0xff00000000000000 = 0xac00000000000000 ∧ y &&& 0xffffff = w ∧ y >>> 24 &&& 0xffffff = lo := by
  have m : ∀ x : U, (x &&& 0xffffff).toNat = x.toNat % 2^24 := fun x =>
    (UInt64.toNat_and ..).trans (Nat.and_two_pow_sub_one_eq_mod x.toNat 24)
  have s : ∀ k : U, (y >>> k).toNat = y.toNat / 2^(k.toNat % 64) := fun k => (UInt64.toNat_shiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)
  have u : y >>> 56 = 0xac := UInt64.toNat_inj.1 ((s 56).trans a.1)
  exact ⟨by rw [top_shift, u]; decide +kernel, UInt64.toNat_inj.1 ((m y).trans a.2.1), UInt64.toNat_inj.1 (by rw [m, s]; exact a.2.2)⟩
theorem pos_ok (h : r.w < 2^24 ∧ r.lo < 2^24) : r.pos &&& 0xff00000000000000 = 0xac00000000000000 ∧
    r.pos &&& 0xffffff = .ofNat r.w ∧ r.pos >>> 24 &&& 0xffffff = .ofNat r.lo :=
  have k : ∀ n, n < 2^24 → (UInt64.ofNat n).toNat < 2^24 := fun n _ => by rw [UInt64.toNat_ofNat']; omega
  cutU (cut3 ⟨k _ h.1, k _ h.2⟩ (posC_nat (f := 0) ⟨k _ h.1, k _ h.2, by decide⟩))
end Rd
theorem dep_ok (ks : List W4) (h : ks.length / 3 < 4^14) : depQuad ks ≤ 13 ∧ ks.length / 3 < 4^(depQuad ks + 1) := by
  refine ⟨?_, Nat.lt_of_lt_of_le Nat.lt_log2_self ?_⟩
  · unfold depQuad
    by_cases z : ks.length / 3 = 0
    · simp [z]
    · have := (Nat.log2_lt z).2 (show _ < 2^28 from h); omega
  · rw [show 4^(depQuad ks + 1) = 2^(2*(depQuad ks + 1)) from (Nat.pow_mul 2 2 _).symm]
    exact Nat.pow_le_pow_right (by omega) (by unfold depQuad; omega)

variable {o : Ops W4} {L : Tab} {i : Nat}
theorem live_ok (w : WiredQuad o L.pk L.Kp finB) {r : Rd} {O} (e : L.T i = r.row o L.pk O) (g : r.Good o L.X)
    (ct : r.first = false → O = r.link o) (pv : r.prev = w4 (L.nx i) 260)
    (nx : eb r.j = gt r.last (eb r.j) ^^^ (L.nx i 274 ^^^ L.nx i 275)) : RowOk L i := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := g.rng
  obtain ⟨d1, d2⟩ := dep_ok _ r5
  obtain ⟨p1, p2, p3⟩ := r.pos_ok ⟨r1, r2⟩
  have on : ∀ w, 268 ≤ w → w < 288 → L.T i w = r.one w := fun w a b => e ▸ r.row_one o _ O ⟨a, b⟩
  have sl : ∀ l q, l < 15 → q < 4 → w4 (L.T i) (16*l+4*q) = r.slot o l q := fun l q a b => e ▸ r.row_slot o _ O a b
  have gr : ∀ g, 60 < g → g < 67 → w4 (L.T i) (4*g) = r.grp o L.pk O g := fun g a b => e ▸ r.row_grp o _ O (by omega)
  have s2 : ∀ k, k < 64 → L.s2 i k = r.s2 k := fun k h => by rw [Tab.s2, on 273 (by omega) (by omega)]; exact tb_W _ h
  have lv : L.s2 i 24 = true := s2 24 (by omega)
  have se : ∀ a q, a < 14 → q < 4 → tb (L.T i 272) (4*a+q) = (decide (a < depQuad r.ks) && q == r.up a % 4) := fun a q h k => by
    rw [on 272 (by omega) (by omega)]
    exact (tb_W _ (by omega)).trans (by rw [show (4*a+q)/4 = a by omega, show (4*a+q)%4 = q by omega])
  have pa : ∀ a, a < 14 → par4 (L.T i 272) (4*a) = decide (a < depQuad r.ks) := fun a h => by
    have k : ∀ c : Bool, ∀ y < 4, ((c && 0 == y) ^^ ((c && 1 == y) ^^ ((c && 2 == y) ^^ (c && 3 == y)))) = c := by decide
    rw [par4, se a 1 h (by omega), se a 2 h (by omega), se a 3 h (by omega), ← Nat.add_zero (4*a), se a 0 h (by omega)]
    exact k _ _ (Nat.mod_lt _ (by omega))
  have bl : ∀ l, l < 15 → L.blk i l = [r.slot o l 0, r.slot o l 1, r.slot o l 2, r.slot o l 3] := fun l h => by
    rw [← sl l 0 h (by omega), ← sl l 1 h (by omega), ← sl l 2 h (by omega), ← sl l 3 h (by omega)]; rfl
  have ou : ∀ l, l ≤ depQuad r.ks → L.out i l = nodeQuad o r.ks l (r.up l) := fun l h => by
    have := Nat.div_mul_le_self (r.i/3) (4^l)
    rw [nodeQuad_eq, if_pos (by unfold Rd.up; omega), tagQuad, w.tree, out_tree i l (by omega), gr 66 (by omega) (by omega), bl l (by omega)]
    cases l with
    | zero => rw [if_pos rfl, on 269 (by omega) (by omega)]; simp [Rd.slot, blkQuad, four, Rd.up, Rd.grp, Rd.one, posL]
    | succ l =>
      rw [if_neg (by omega), on 268 (by omega) (by omega)]
      simp only [Rd.slot, show l + 1 ≠ 14 by omega, h, Nat.succ_ne_zero, ite_true, ite_false]; rfl
  have ol : L.out i 14 = r.link o := by
    rw [out_link, Rd.link, w.link, gr 64 (by omega) (by omega), bl 14 (by omega), on 270 (by omega) (by omega)]; rfl
  have u4 : r.up (depQuad r.ks) < 4 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).2 (by rw [Nat.pow_succ] at d2; omega)
  have id : ∀ a, tb (eb r.j) a = true → a = r.j := fun a h => by rw [tb_eb (by omega)] at h; exact (of_decide_eq_true h).symm
  have gi : ∀ b a, tb (gt b (eb r.j)) a = true → b = true ∧ tb (eb r.j) a = true := fun b a => by cases b <;> simp [gt, tb_zero]
  have ka : L.ka i = r.ka := by
    rw [Tab.ka, on 284 (by omega) (by omega), on 285 (by omega) (by omega), on 282 (by omega) (by omega), on 283 (by omega) (by omega)]; rfl
  have fg := fill_g (r.base o L.pk O) (sums (r.base o L.pk O))
  have fb := fill_bor (r.base o L.pk O) (sums (r.base o L.pk O))
  have fa := fill_adds (r.base o L.pk O)
  simp only [show fill (r.base o L.pk O) (sums (r.base o L.pk O)) = L.T i from e.symm] at fg fb fa
  have tg : w4 (L.T i) 240 = finB r.ka (.ofNat r.w) := ka ▸ tag_ok _ _ (by rw [UInt64.toNat_ofNat']; omega) fa
    (on 280 (by omega) (by omega)) (on 281 (by omega) (by omega)) (on 286 (by omega) (by omega)) (on 287 (by omega) (by omega))
    (on 271 (by omega) (by omega)) fg.1 fg.2.1 (fg.2.2 0 (by omega)) (fg.2.2 1 (by omega))
  refine ⟨fun a h q k s => ?_, fun a h s => ?_, fun a h => ?_, fun s => ?_, fun s => ?_, fun j h => ?_, ?_, ?_,
    (gr 64 (by omega) (by omega)).trans pv, ?_, fun q k s => ?_, fun a h s => ?_, fun a h s => ?_, fun a h s => ?_,
    fun a h s j k => ?_, fg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [se a q (by omega) k, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at s
    have : r.up (a+1) = r.up a / 4 := by rw [Rd.up, Rd.up, Nat.pow_succ, Nat.div_div_eq_div_mul (r.i/3)]
    rw [sl _ q (by omega) k, ou a (by omega), Rd.slot, if_neg (by omega), if_neg (by omega), if_pos (by omega), this]
    congr 1; omega
  · rw [s2 a (by omega), Rd.s2, if_pos (by omega), beq_iff_eq] at s
    rw [s, ou _ (Nat.le_refl _)]; exact gr 63 (by omega) (by omega)
  · rw [pa a h, pa _ (by omega), lv, s2 a (by omega), Rd.s2, if_pos (by omega)]
    have k : ∀ a < 14, ∀ e < 14, ((decide (a < 13) && decide (a < e)) ^^ (a == e)) = if a = 0 then true else decide (a - 1 < e) := by decide
    exact k a h _ (by omega)
  · rw [s2 25 (by omega)] at s
    rw [ol, ← ct (by simpa [Rd.s2] using s)]; exact gr 65 (by omega) (by omega)
  · rw [s2 26 (by omega)] at s; exact ol ▸ g.hr s
  · rw [lv, ← lim_w4 (L.T i) 264 h, gr 66 (by omega) (by omega)]; rfl
  · rw [lv, on 270 (by omega) (by omega)]
    exact ⟨on 268 (by omega) (by omega), on 269 (by omega) (by omega), p1, by rw [show r.one 270 = r.pos from rfl, p2]; exact on 271 (by omega) (by omega)⟩
  · rw [lv]; exact ⟨on 280 (by omega) (by omega), on 281 (by omega) (by omega), on 286 (by omega) (by omega), on 287 (by omega) (by omega)⟩
  · rw [on 274 (by omega) (by omega), on 276 (by omega) (by omega)]; exact nx
  · rw [s2 _ (by omega), Rd.s2, if_neg (by omega), if_neg (by omega), if_pos (by omega), beq_iff_eq] at s
    rw [sl 14 q (by omega) k, show q = r.up (depQuad r.ks) by omega]; exact gr 63 (by omega) (by omega)
  · rw [on 274 (by omega) (by omega)] at s; rw [id a s, ka]; exact ⟨g.key, lv⟩
  · rw [on 276 (by omega) (by omega)] at s
    rw [id a (gi _ _ s).2, g.fin (gi _ _ s).1, on 270 (by omega) (by omega)]; exact p3.symm
  · rw [on 275 (by omega) (by omega)] at s
    rw [on 274 (by omega) (by omega), s2 26 (by omega)]; exact (gi _ _ s).symm
  · rw [s2 _ (by omega), Rd.s2, if_neg (by omega), if_pos (by omega), beq_iff_eq] at s
    have a1 := sl 0 a (by omega) (by omega); have a2 := sl 0 (a+1) (by omega) (by omega)
    simp only [Rd.slot, Nat.mul_zero, Nat.zero_add, ite_true, Nat.reduceEqDiff, ite_false, ← Nat.add_assoc,
      show 3 * (r.i/3) + a = r.i by omega] at a1 a2
    by_cases c : j < 4
    · rw [← lim_w4 (L.T i) 244 c, ← lim_w4 (L.T i) (4*a) c, a1, gr 61 (by omega) (by omega)]; rfl
    · obtain ⟨j, rfl⟩ : ∃ y, j = 4 + y := ⟨j - 4, by omega⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc, ← lim_w4 (L.T i) 248 (by omega), ← lim_w4 (L.T i) (4*a+4) (by omega), show w4 (L.T i) (4*a+4) = _ from a2,
        gr 62 (by omega) (by omega)]; rfl
  · have k : ∀ y < 3, true = ((16 == 16 + y) ^^ ((17 == 16 + y) ^^ (18 == 16 + y))) := by decide
    rw [lv, s2 16 (by omega), s2 17 (by omega), s2 18 (by omega)]; exact k _ (Nat.mod_lt _ (by omega))
  · have k : ∀ y < 4, true = ((20 == 20 + y) ^^ ((21 == 20 + y) ^^ ((22 == 20 + y) ^^ (23 == 20 + y)))) := by decide
    show _ = (L.s2 i 20 ^^ (L.s2 i 21 ^^ (L.s2 i 22 ^^ L.s2 i 23)))
    rw [lv, s2 20 (by omega), s2 21 (by omega), s2 22 (by omega), s2 23 (by omega)]; exact k _ u4
  · rw [lv, s2 25 (by omega), s2 26 (by omega)]; simp [Rd.s2]
  · exact lv ▸ lt4' (x := w4 (L.T i) 244) (y := w4 (L.T i) 240) (D := w4 (L.T i) 408) (fb 0 (by omega) 0 (by omega)) (fb 0 (by omega) 1 (by omega))
      (fb 0 (by omega) 2 (by omega)) (fb 0 (by omega) 3 (by omega)) (by rw [tg, gr 61 (by omega) (by omega)]; exact g.lo)
  · exact lv ▸ lt4' (x := w4 (L.T i) 240) (y := w4 (L.T i) 248) (D := w4 (L.T i) 412) (fb 1 (by omega) 0 (by omega)) (fb 1 (by omega) 1 (by omega))
      (fb 1 (by omega) 2 (by omega)) (fb 1 (by omega) 3 (by omega)) (by rw [tg, gr 62 (by omega) (by omega)]; exact g.hi)

/-- a dead row: zero but for o -/
theorem dead_ok (z : ∀ w, w < 260 ∨ 264 ≤ w → L.T i w = 0) (n : ∀ w, L.nx i w = 0) : RowOk L i := by
  have s : ∀ k, L.s2 i k = false := fun k => by rw [Tab.s2, z _ (by omega), tb_zero]
  constructor <;> simp (disch := omega) [s, z, n, tb_zero, gt, par4, w4]
  exact fun a h => z _ (by omega)
end LedgerRules.ChainCircuits.ChildWeights
