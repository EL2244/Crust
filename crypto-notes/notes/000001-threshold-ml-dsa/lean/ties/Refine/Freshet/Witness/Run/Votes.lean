import Refine.Freshet.Witness.Run.Field
import Refine.Freshet.Proof.HoldingVote
import Fips204.Proof.Model
/-! # The two votes on natural numbers -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Finset
open Fips204.Twin hiding cut first pack mix
open Refine.Nilas (field)
open Refine.Flurry (div_pair mod_pair)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points)

def four : Setting := ⟨4⟩
/-- A table of two views from 100 on, each with its own key. -/
def tableAt (tab keys x : Bytes) : Table := ⟨four, tab, ⟨be 4 0x6e6f7465, 100, 2, 1, keys⟩, [1, 2, 3], x, 3990⟩
def blank : List Bytes := [zeros 64, zeros 64]
def checkT (dg : Bytes) (lock i y : ℕ) : Bytes :=
  if lock = 0 then gB "freshet/check" (dg ++ le 1 i ++ encT y) 32 else gB "freshet/key" (dg ++ le 1 i ++ encT y) 24
def ballotT (dg seed : Bytes) (me lock : ℕ) (row col : List ℕ) : Bytes :=
  forceB (gB "freshet/spice" (seed ++ le 1 lock ++ dg) 16) fun sp => checkT dg lock me (acrossT col 0) ++ sp ++ row.flatMap encT ++
    [1, 2, 3, 4].flatMap fun j => gB "freshet/tag" (dg ++ le 1 lock ++ sp ++ le 1 me ++ le 1 j ++ encT (acrossT col j)) 10
def mixT (l : List ℕ) (n a b : ℕ) : List ℕ := (List.range n).map fun k => mulAdd (mulAdd l[k]! l[n + k]! a) l[2 * n + k]! b
/-- The holding X of party i gives the notarize vote v. -/
def firstT (dg : Bytes) (X i : ℕ) (v : Bytes) : Bool := forceB dg fun dg => now X fun X =>
  now (gV "freshet/multipliers" dg 1 24) fun K => now (mkE fun j => dig 24 K (9 * 0 + j)) fun a =>
  now (mkE fun j => dig 24 K (9 * 1 + j)) fun b => force (pieces X 7241 6) fun rows => force (pieces X 7449 9) fun cols =>
  force (mixT rows 2 a b) fun row => force (mixT cols 3 a b) fun col =>
  holds 18 K && rows.all canon && cols.all canon && ballotT dg (le 32 (piece X 65 32)) i 0 row col == v
def polyN (X a : ℕ) : ℕ := now (piece X a 736) fun Y => mkq (dig 23 Y)
def padN (dg : Bytes) (i y : ℕ) : ℕ := gV "freshet/pad" (dg ++ le 1 i ++ encT y) 18 800
/-- The holding X of party i gives the finalize vote V on the commitment hash ct. -/
def secondT (Z : ℕ) (dg ct : Bytes) (X i V : ℕ) : Bool := forceB dg fun dg => now X fun X => now V fun V => ball Fips204.ml65 Z ct fun C =>
  force (pieces X 7397 2) fun row => force (pieces X 7683 3) fun col => now (padN dg i (acrossT col 0)) fun R =>
  tab 3 (fun g => addN (polyN X (7761 + 736 * g)) (inttN Z (mulN C (nttN Z (polyN X (2305 + 736 * g)))))) fun z =>
  row.all canon && col.all canon && holds 768 R && ballotT dg (le 32 (piece X 65 32)) i 1 row col == le 132 (piece V 0 132) &&
    Nat.beq (mk 23 (fun k => Nat.mod (Nat.add (dig 24 R k) (dig 24 (z (k / 256)) (k % 256))) 8380417) 768 % 256 ^ 2208)
      (piece V 132 2208 % 256 ^ 2208)

theorem pure_ok {α β ε : Type} {a b : α} {y : β} (h : a = b) : (pure (a, y) : Except ε _) = .ok (b, y) := h ▸ rfl
theorem key_for (tab keys t : Bytes) : (tableAt tab keys t).terms.keyFor 1 = keyAt keys 1 := by simp only [Terms.keyFor, tableAt]
theorem canon_across (c : List ℕ) (x : ℕ) : canon (acrossT c x) = true := by rw [acrossT, force_eq]; exact canon_mkE _
theorem canon_at (p : List ℕ) (i : ℕ) : canon (atT p i) = true := by rw [atT, lin]; exact canon_mkE _
theorem canon_mix (l : List ℕ) (n a b : ℕ) : (mixT l n a b).all canon = true := List.all_eq_true.2 fun N h => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  rw [mulAdd, now_eq, now_eq]; exact canon_mkE _
theorem dig_mod {c m k : ℕ} (h : k < m) (N : ℕ) : dig c (N % 2 ^ (c * m)) k = dig c N k := by
  rw [← joined_dig, dig_eq]
  exact Fips204.joined_digit (fun i _ => by rw [dig_eq]; exact Nat.mod_lt _ (by positivity)) h
theorem dig_piece (x : Bytes) (a : ℕ) {c m n k : ℕ} (h : k < m) (e : 8 * n = c * m) :
    dig c (piece (number x) a n) k = field c (x.drop a) k := by
  rw [piece, Fips204.Pack.pow256, e, dig_mod h, dig_eq, field, show number (x.drop a) = _ from (number_split x a).2,
    Fips204.Pack.pow256, ← Nat.shiftRight_eq_div_pow (Fips204.Pack.number x)]
  rfl
theorem P_poly (x : Bytes) (a : ℕ) : P (polyN (number x) a) = polyAt x a := Vector.ext fun k hk => by
  rw [polyN, now_eq, P_getElem, dig_mkq _ hk, dig_piece x a hk (by rfl), polyAt, Vector.getElem_ofFn]
theorem scale_ntt {n : ℕ} (c : Fips204.R) (v : Vec n Fq) (g : Fin n) (p : Fips204.Rq) (hp : ∀ k, v (finProdFinEquiv (g, k)) = p[k])
    (j : Fin 256) : scale c.get v (finProdFinEquiv (g, j)) =
      (Fips204.intt (Fips204.multiplyNTT (Fips204.ntt (Fips204.toRq c)) (Fips204.ntt p)))[j] := by
  rw [Fips204.intt_multiply]
  simp only [scale, ringMul, div_pair, mod_pair, Fips204.ringProduct, Fin.getElem_fin, Vector.getElem_ofFn, hp, Fips204.toRq,
    Vector.getElem_map, Vector.get_eq_getElem]
theorem pack_eq {n m l : ℕ} (v : Fin n → Fq) (f : ℕ → ℕ) (hn : n = m) (hl : (23 * m + 7) / 8 = l) (h : ∀ i : Fin n, (f i : Fq) = v i) :
    pack (List.ofFn v) = le l (mk 23 (fun k => Nat.mod (f k) 8380417) m) := by
  subst hn hl
  rw [pack, List.length_ofFn, mk_eq, Nat.ofDigits_eq_sum_mapIdx, List.map_ofFn, List.mapIdx_eq_ofFn, List.sum_ofFn,
    Fips204.Pack.joined, ← Fin.sum_univ_eq_sum_range fun i => Nat.mod (f i) 8380417 * 2 ^ (23 * i)]
  refine congrArg _ (Fintype.sum_equiv (finCongr (List.length_ofFn ..)) _ _ fun i => ?_)
  simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp, ← h, ZMod.val_natCast, ← pow_mul, finCongr_apply, Fin.val_cast]
  rfl

variable [Lock] {O : Oracles} (hO : Real O) {tab keys t dg M x : Bytes}
include hO
theorem check_eq (dg : Bytes) (lock i : ℕ) {y : ℕ} (h : canon y = true) : check O dg lock i (el y) = checkT dg lock i y := by
  rw [check, checkT, enc_el h, bytesG_eq hO "freshet/check" _ 32, bytesG_eq hO "freshet/key" _ 24]
theorem ballot_eq (h : Holding) (lock : ℕ) {row : List ℕ} (col : List ℕ) (hr : row.all canon = true) :
    h.ballot O (tableAt tab keys t) lock dg (els row) (els col) = ballotT dg (cut h.bytes 65 32) h.me lock row col := by
  have e (j : ℕ) : (tableAt tab keys t).across (els col) j = el (acrossT col j) := carry_eq col j
  have e0 : (tableAt tab keys t).across (els col) 0 = el (acrossT col 0) := e 0
  rw [ballotT, forceB_eq, ← bytesG_eq hO "freshet/spice" _ 16, Holding.ballot, e0, check_eq hO _ _ _ (canon_across ..), encs_els hr]
  refine congrArg _ (List.flatMap_congr fun j _ => ?_)
  rw [e, Spec.tag, enc_el (canon_across ..), bytesG_eq hO "freshet/tag" _ 10]; rfl
omit hO in
theorem parts_eq (lk : keys.length = 3904) (h : Holding) (lx : h.bytes.length = 9969) (a c : ℕ) {r m u n : ℕ}
    (h1 : (pieces (number h.bytes) r m).all canon = true) (h2 : (pieces (number h.bytes) u n).all canon = true)
    (hc : a + c ≤ 4 ∧ 7241 + 52 * a = r ∧ 2 * c = m ∧ 7449 + 78 * a = u ∧ 3 * c = n := by omega) :
    h.parts (tableAt tab keys t) 1 a c = .ok (els (pieces (number h.bytes) r m), els (pieces (number h.bytes) u n)) := by
  obtain ⟨hc, rfl, rfl, rfl, rfl⟩ := hc
  have e : (tableAt tab keys t).recordAt 1 = 7241 := by simp only [Table.recordAt, tableAt, Terms.count, lk]; rfl
  rw [Holding.parts, e, show (tableAt tab keys t).s = four from rfl, show four.rowLen = 52 from rfl, show four.f + 1 = 2 from rfl,
    show four.t = 3 from rfl, readElems_eq _ (by omega) h1, readElems_eq _ (by omega) h2]; rfl
theorem notarize_eq (lk : keys.length = 3904) (hp : (tableAt tab keys t).placeOf M = .ok 1) (hd : digest O tab M = dg)
    (lx : x.length = 9969) {i v} (c : firstT dg (number x) i v = true) : Plenty "freshet/multipliers" dg 18 ∧
      (⟨i, tab, x, blank, blank⟩ : Holding).notarize O (tableAt tab keys t) M = .ok (v, ⟨i, tab, x, blank.set 1 dg, blank⟩) := by
  simp only [firstT, forceB_eq, now_eq, force_eq, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  obtain ⟨p, e⟩ := valsG_eq hO c1
  have m (k : ℕ) (hk : k < 2) : multiplier O dg k = el (mkE fun j => dig 24 (gV "freshet/multipliers" dg 1 24) (9 * k + j)) := by
    rw [multiplier, e, el_mkE]
    refine sum_congr rfl fun j hj => ?_
    rw [Refine.RangeKeys.range_map_get _ (by have := mem_range.1 hj; omega)]
    exact congrArg (· * _) (inF_cast _)
  have m0 := m 0 (by omega)
  have m1 := m 1 (by omega)
  generalize mkE _ = a at c4 m0
  generalize mkE _ = b at c4 m1
  have mx (l : List ℕ) (n : ℕ) : mix O (els l) n dg = els (mixT l n a b) := by
    rw [mix, m0, m1, mixT, els.eq_1 (List.map ..), List.map_map]
    exact List.map_congr_left fun k _ => by simp only [Function.comp, el_mulAdd, els_get]
  refine ⟨p, ?_⟩
  rw [Holding.notarize, Holding.on, if_pos (by rfl), ok_bind, hp, ok_bind]
  dsimp only
  rw [hd, parts_eq lk ⟨i, tab, x, blank, blank⟩ lx 0 3 c2 c3, ok_bind, show (tableAt tab keys t).s = four from rfl,
    show four.f + 1 = 2 from rfl, show four.t = 3 from rfl]
  dsimp only
  rw [mark, if_neg fun c => c.1 rfl, ok_bind, mx, mx, ballot_eq hO _ _ _ (canon_mix ..), cut_le x (by omega)]
  dsimp only
  rw [c4]; rfl
theorem finalize_eq (lk : keys.length = 3904) (lx : x.length = 9969) {i v ct salt marks} {ch : Challenge} (lv : v.length = 2340)
    (hc : (⟨tab, dg, salt, M⟩ : Opened).challenge O (tableAt tab keys t) = .ok ch) (hp : ch.place = 1)
    (hb : ch.c = sampleInBall (O.h ct)) (c : secondT zetasN dg ct (number x) i (number v) = true) :
    (⟨i, tab, x, marks, blank⟩ : Holding).finalize O (tableAt tab keys t) M ⟨tab, dg, salt, M⟩ =
      .ok (v, ⟨i, tab, x, marks, blank.set 1 ch.mu⟩) ∧
      ∀ row column, (⟨i, tab, x, marks, blank⟩ : Holding).parts (tableAt tab keys t) 1 3 1 = .ok (row, column) →
        Plenty "freshet/pad" (dg ++ le 1 i ++ enc ((tableAt tab keys t).across column 0)) 768 := by
  simp only [secondT, forceB_eq, now_eq] at c
  obtain ⟨u, C, hu, eu, c⟩ := ball_spec c
  simp only [force_eq, tab_eq, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  obtain ⟨p, e⟩ := valsG_eq hO c3
  have pt := parts_eq (tab := tab) (t := t) lk ⟨i, tab, x, marks, blank⟩ lx 3 1 c1 c2
  have e0 : (tableAt tab keys t).across (els (pieces (number x) 7683 3)) 0 = el (acrossT _ 0) := carry_eq _ 0
  refine ⟨?_, fun row column e => ?_⟩
  swap
  · cases pt.symm.trans e
    exact (e0 ▸ enc_el (canon_across ..)) ▸ p
  rw [show O.h ct = Fips204.real.out ct from funext (hO.real.h ct), Fips204.ball_out (by decide) hu] at hb
  have r2 : (tableAt tab keys t).recordAt (1 + 1) - (tableAt tab keys t).s.shareLen = 7761 := by
    simp only [Table.recordAt, tableAt, Terms.count, lk]; rfl
  rw [Holding.finalize, Holding.on, if_pos (by rfl), ok_bind, if_neg fun c => c rfl, hc, ok_bind, hp, pt, ok_bind]
  dsimp only
  rw [mark, if_neg fun c => c.1 rfl, ok_bind, ballot_eq hO _ _ _ c1, cut_le x (by omega)]
  dsimp only
  rw [c4, ← cut_le v (by omega), cut_zero]
  refine pure_ok (Eq.trans (congrArg _ ?_) (List.take_append_drop 132 v))
  rw [show v.drop 132 = cut v 132 2208 from (List.take_of_length_le (by rw [List.length_drop, lv])).symm, cut_le v (by omega), ← le_eq c5]
  refine pack_eq _ _ (show four.groups * 256 = 768 from rfl) (by norm_num) fun k => ?_
  obtain ⟨⟨g, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hg : g.val < 3 := g.isLt.trans_eq (show four.groups = 3 from rfl)
  have ek : (finProdFinEquiv (g, j)).val = j.val + 256 * g.val := rfl
  have sh (a : ℕ) (ha : a ≤ 7761) (k : Fin 256) : shareAt x a _ (finProdFinEquiv (g, k)) = (P (polyN (number x) (a + 736 * g)))[k] := by
    rw [P_poly]; exact shareAt_pair _ _ _ _ _ (by omega)
  rw [pad, show (tableAt tab keys t).across _ 0 = _ from e0, enc_el (canon_across ..),
    show (tableAt tab keys t).s.width = four.width from rfl, show four.width = 768 from rfl, e,
    Refine.RangeKeys.range_map_get _ (by omega), Pi.add_apply, hb, Holding.keyShare,
    show 97 + (tableAt tab keys t).s.shareLen * (1 / (tableAt tab keys t).terms.span) = 2305 from
      (rfl : 97 + four.shareLen * (1 / 1) = 2305), scale_ntt u _ g _ (sh 2305 (by omega)), Holding.nonceShare, r2,
    sh 7761 le_rfl, eu, ← P_ntt, ek, show (j.val + 256 * g.val) / 256 = g by omega, show (j.val + 256 * g.val) % 256 = j by omega,
    cut_eq _ hg, Nat.add_eq, Nat.cast_add, ← P_getElem _ _ j.isLt, addN, P_map2 (f := Nat.add) (fun x y => Nat.cast_add x y), P_intt,
    mulN, P_map2 (f := Nat.mul) (fun x y => Nat.cast_mul x y), Vector.getElem_zipWith, Fips204.multiplyNTT_form]
  rfl

end Refine.Freshet.Run
