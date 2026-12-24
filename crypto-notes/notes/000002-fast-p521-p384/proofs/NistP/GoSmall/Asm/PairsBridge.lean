import NistP.GoSmall.Asm.Units
import NistP.GoSmall.Asm.Turns
import NistP.GoSmall.Check.VectorPairs
import NistP.GoSmall.Check.Pairs
import NistP.Arith.LanesLink
import NistP.Cert.Inv.Bridge
import Mathlib.Data.List.GetD
/-! # From the checker of lanes to the elements of `pairs` -/
namespace NistP.GoSmall.Asm.Pairs
open Isa NistP.Arith NistP.Cert.Inv NistP.Word Isa.Word Isa.Sym Trace
set_option exponentiation.threshold 600

abbrev Span := List (ℤ × ℤ)
def planesOf (big : Bool) : ℕ := if big then 10 else 8
def shift (big : Bool) (i : ℕ) : ℕ := if big then 26 * i + 1 else 24 * i
def limb (n : ℕ) (x : List W) (i : ℕ) : ℤ := ((if i < n then Lanes.Part.lo else .hi).get (x.getD (i % n) 0)).toInt

/-- `Vector.Holds` with any ranges. -/
def Fit (big : Bool) (p : ℕ) (r : Span) (x : List W) (v : ZMod p) : Prop :=
  x.length = planesOf big ∧ (∀ i < 2 * planesOf big, (r.getD i default).1 ≤ limb (planesOf big) x i ∧ limb (planesOf big) x i ≤ (r.getD i default).2) ∧
    ((((List.range (2 * planesOf big)).map fun i => 2 ^ shift big i * limb (planesOf big) x i).sum : ℤ) : ZMod p) = v

theorem get_lo (w : W) : (Lanes.Part.lo.get w).toInt = (w.setWidth 32).toInt := by
  have : -2 ^ 31 ≤ (w.setWidth 32).toInt ∧ (w.setWidth 32).toInt < 2 ^ 31 := ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  have e : W.sval w 32 = (w.setWidth 32).toInt := by simp [W.sval, BitVec.toInt_eq_toNat_bmod, Int.bmod_def, BitVec.toNat_setWidth]; omega
  rw [Lanes.Part.get, e, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem read_eq (big) {x : List W} (l : x.length = planesOf big) : (pairs big).read x = (List.range (2 * planesOf big)).map (limb (planesOf big) x) := by
  refine List.ext_getElem (by simp [Vector.read, pairs, l]; omega) fun i a b => ?_
  simp only [List.length_map, List.length_range] at b
  simp only [Vector.read, pairs, List.getElem_map, List.getElem_range, limb]
  by_cases h : i < planesOf big
  · rw [List.getElem_append_left (by simpa [l] using h), if_pos h, get_lo, Nat.mod_eq_of_lt h, List.getElem_map, List.getD_eq_getElem _ _ (l ▸ h)]
  · rw [List.getElem_append_right (by simpa [l] using h), if_neg h, List.getElem_map, show ∀ w : W, Lanes.Part.hi.get w = Lanes.Part.lo.get (w >>> 32) from fun _ => rfl, get_lo,
      List.getD_eq_getElem _ _ (l ▸ Nat.mod_lt _ (by omega))]
    simp only [List.length_map, l, show i % planesOf big = i - planesOf big by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]

theorem holds_iff {big p c x v} : (pairs big).Holds p c x v ↔ Fit big p (Pairs.range big c) x v := by
  have n : (Pairs.range big c).length = 2 * planesOf big := by unfold Pairs.range; split <;> cases big <;> rfl
  refine and_congr_right_iff.2 (fun l => ?_) |>.trans (and_congr_left' (by cases big <;> rfl))
  replace l : x.length = planesOf big := l.trans (by cases big <;> rfl)
  rw [read_eq big l]
  refine and_congr ⟨fun h i hi => ?_, fun h => List.forall₂_iff_get.2 ⟨by simp [pairs, n], fun i a b => ?_⟩⟩ (Eq.congr_left ?_)
  · have := (List.forall₂_iff_get.1 h).2 i (by simpa using hi) (n ▸ hi)
    simpa [pairs, n, hi] using this
  · have := h i (by simpa using a)
    simpa [pairs, show i < (Pairs.range big c).length from b] using this
  · cases big <;> simp [pairs, planesOf, shift, List.range_succ] <;> ring

def parts (n k : ℕ) : List (ℕ × Lanes.Part) := (List.range (2 * n * k)).map fun j => (n * (j / (2 * n)) + j % (2 * n) % n, if j % (2 * n) < n then .lo else .hi)
def side (big : Bool) (rs : List Span) : Side :=
  let m := 2 * planesOf big
  ⟨(List.range (m * rs.length)).map fun j => let r := (rs.getD (j / m) []).getD (j % m) default; (j, ⟨r.1, r.2⟩), [],
    (List.range rs.length).map fun j => (List.range m).map fun i => (m * j + i, 2 ^ shift big i), [], []⟩
def good (big : Bool) (rs : List Span) : Bool := signedOk (side big rs).words && (side big rs).elems.all (allRanged (side big rs).words)

/-- Element number i of a list of words. -/
def el (n : ℕ) (x : List W) (i : ℕ) : List W := (List.range n).map fun k => x.getD (n * i + k) 0

theorem place {m k j i : ℕ} (hj : j < k) (hi : i < m) : m * j + i < m * k ∧ (m * j + i) / m = j ∧ (m * j + i) % m = i :=
  ⟨by nlinarith, by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩

theorem sAt_parts {n k j i : ℕ} (hj : j < k) (hi : i < 2 * n) (x : List W) : sAt (Lanes.pick (parts n k) x) (2 * n * j + i) = limb n (el n x j) i := by
  obtain ⟨a, b, c⟩ := place hj hi
  have e : (el n x j).getD (i % n) 0 = x.getD (n * j + i % n) 0 := getD_range_map _ _ _ _ (Nat.mod_lt _ (by omega))
  rw [limb, e]
  simp only [sAt, Lanes.pick, parts, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, Option.map_some, Option.getD_some, Function.comp, b, c]

theorem valWith_map (v : ℕ → ℤ) (s : ℕ) (c : ℕ → ℤ) : ∀ l : List ℕ, valWith v (l.map fun i => (s + i, c i)) = (l.map fun i => c i * v (s + i)).sum
  | [] => rfl
  | _ :: l => by simp [valWith, valWith_map v s c l]

variable {big : Bool} {p : ℕ}
local notation "n" => planesOf big

theorem side_iff {rs : List Span} (ok : good big rs) (x : List W) (vs : List (ZMod p)) (l : vs.length = rs.length) :
    (side big rs).InRange (Lanes.pick (parts n rs.length) x) ∧ (side big rs).res p (Lanes.pick (parts n rs.length) x) = vs ↔ ∀ j < rs.length, Fit big p (rs.getD j []) (el n x j) (vs.getD j 0) := by
  simp only [good, Bool.and_eq_true] at ok
  have n0 : 0 < n := by cases big <;> decide
  generalize hy : Lanes.pick (parts n rs.length) x = y
  have w : (side big rs).InRange y ↔ Cert.Inv.Within (side big rs).words y := by
    rw [← within_iff ok.1]; simp [Side.InRange, side]
  have v (h : (side big rs).InRange y) : (side big rs).res p y = (List.range rs.length).map fun j => ((((List.range (2 * n)).map fun i => 2 ^ shift big i * limb n (el n x j) i).sum : ℤ) : ZMod p) := by
    simp only [Side.res, Side.vals, val_eq, int_eq ok.1 (w.1 h)]
    rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.2 e he)]
    simp only [side, List.map_map, Function.comp_def, valWith_map]
    exact List.map_congr_left fun j hj => congrArg _ (congrArg _ (List.map_congr_left fun i hi => by rw [← hy, sAt_parts (List.mem_range.1 hj) (List.mem_range.1 hi)]))
  constructor
  · rintro ⟨h, e⟩ j hj
    refine ⟨by simp [el], fun i hi => ?_, by rw [← e, v h, getD_range_map _ _ _ _ hj]⟩
    have := w.1 h _ (List.mem_map.2 ⟨2 * n * j + i, List.mem_range.2 (place hj hi).1, rfl⟩)
    simp only [(place hj hi).2] at this
    rwa [← hy, sAt_parts hj hi] at this
  · intro h
    have r := w.2 fun e he => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
      have a : m / (2 * n) < rs.length := Nat.div_lt_of_lt_mul (List.mem_range.1 hm)
      have b : m % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
      have := (h _ a).2.1 _ b
      rwa [← sAt_parts a b, hy, Nat.div_add_mod] at this
    refine ⟨r, (v r).trans (List.ext_getElem (by simp [l]) fun j s t => ?_)⟩
    have := (h j (l ▸ t)).2.2
    simpa [t] using this

theorem el_flatten : ∀ (xs : List (List W)) (j : ℕ), (∀ x ∈ xs, x.length = n) → j < xs.length → el n xs.flatten j = xs.getD j []
  | x :: r, 0, h, _ => List.ext_getElem (by simp [el, h]) fun i a b => by
    have : i < x.length := by simpa using b
    simp [el, List.getElem?_append_left this, this]
  | x :: r, j + 1, h, l => by
    rw [List.getD_cons_succ, ← el_flatten r j (fun y hy => h y (.tail _ hy)) (by simpa using l)]
    refine List.map_congr_left fun k _ => ?_
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [h x (.head _)]; nlinarith), h x (.head _), Nat.mul_succ]; congr 1; omega

/-- What a certificate says of a lane. -/
theorem lane {rs r ins outs I O f g} (h : Lanes.Refines p ins outs I O f g) (e : (ins, outs, I, O) = (parts n rs.length, parts n 1, side big rs, side big [r]))
    (ok : (good big rs && good big [r]) = true) {xs vs} (s : List.Forall₂ (fun (a : Span × List W) v => Fit big p a.1 a.2 v) (rs.zip xs) vs) (l : xs.length = rs.length) {z} (hz : g vs = [z]) :
    Fit big p r (el n (f xs.flatten) 0) z := by
  cases e
  rw [Bool.and_eq_true] at ok
  have lv : vs.length = rs.length := by simpa [l] using s.length_eq.symm
  have at' (j) (hj : j < rs.length) : Fit big p (rs.getD j []) (xs.getD j []) (vs.getD j 0) := by
    have := List.Forall₂.get s (i := j) (by simpa [l] using hj) (lv ▸ hj)
    simpa [hj, l, lv] using this
  obtain ⟨a, b⟩ := (side_iff ok.1 xs.flatten vs lv).2 fun j hj => by
    rw [el_flatten xs j (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa [hi] using (at' i (l ▸ hi)).1) (l ▸ hj)]; exact at' j hj
  exact (side_iff (rs := [r]) ok.2 _ [z] rfl).1 ⟨(h _ a).1, by rw [← hz, ← b]; exact (h _ a).2⟩ 0 one_pos

theorem Fit.mono {r r' x v} (h : Fit big p r x v) (le : (List.range (2 * n)).all fun i => (r'.getD i default).1 ≤ (r.getD i default).1 ∧ (r.getD i default).2 ≤ (r'.getD i default).2) : Fit big p r' x v :=
  ⟨h.1, fun i hi => by have := of_decide_eq_true (List.all_eq_true.1 le i (List.mem_range.2 hi)); have := h.2.1 i hi; omega, h.2.2⟩

/-- What a part does to the elements. -/
def Half.on (F : Calls) (k : ℕ) (E : ℕ → List W) (H : Half) (i : ℕ) : List W :=
  if H.to ≤ i ∧ i < H.to + 4 then let l := H.lanes.getD (i - H.to) default; el k (F.fn l.1 (l.2.map E).flatten) 0 else E i

theorem Fit.keep {F E H r i v} (h : Fit big p r (E i) v) (c : ¬ (Half.to H ≤ i ∧ i < H.to + 4) := by decide) : Fit big p r (Half.on F n E H i) v := by rwa [Half.on, if_neg c]

theorem apps_sat {F σ k} : ∀ (l : List (ℕ × List Atom)) (i j : ℕ) {x}, Sat F σ i (l.map fun e => .app e.1 e.2 k) → l[j]? = some x →
    ∀ m < k, σ (i + k * j + m) = (F.fn x.1 (x.2.map (·.eval σ))).getD m 0
  | _ :: _, _, 0, _, h, rfl => h.1
  | _ :: l, i, j + 1, _, h, e => fun m hm => by rw [← apps_sat l _ j h.2 e m hm, Stmt.width]; congr 1; ring

theorem apps_wf {k N} : ∀ (l : List (ℕ × List Atom)) (i : ℕ), N ≤ i → (∀ e ∈ l, ∀ a ∈ e.2, a.lt N) → wfBody i (l.map fun e => .app e.1 e.2 k) = true
  | [], _, _, _ => rfl
  | e :: l, i, h, a => by
    simp only [List.map_cons, wfBody, Bool.and_eq_true, Stmt.atoms, List.all_eq_true]
    refine ⟨fun x hx => ?_, apps_wf l _ (h.trans (Nat.le_add_right ..)) fun y hy => a y (.tail _ hy)⟩
    have := a e (.head _) x hx
    cases x <;> simp_all [Atom.lt]; omega

theorem Half.eval {H : Half} {k state all} (f : H.fine state all) (k0 : 0 < k) (F : Calls) (c : W) (x : List W) {i} (hi : i < state) : el k ((H.fn k state all).eval F (c :: x)) i = H.on F k (el k x) i := by
  simp only [fine, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at f
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := f
  let l := H.lanes.map fun l => (l.1, l.2.flatMap fun e => (List.range k).map fun j => Atom.n (k * e + j + 1))
  have b : (H.fn k state all).body = l.map fun e => .app e.1 e.2 k := by simp [fn, l]
  have sat := (H.fn k state all).nodes_sat F (c :: x) (b ▸ apps_wf l _ le_rfl fun e he a ha => by
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha
    obtain ⟨u, hu, j, hj, rfl⟩ := ha
    exact decide_eq_true (Nat.succ_lt_succ (place (f4 e he' u hu) hj).1))
  have inp (j) (h : j < k * all) : (H.fn k state all).nodes F.fn (c :: x) (j + 1) = x.getD j 0 := (H.fn k state all).nodes_in F (c :: x) _ (Nat.succ_lt_succ h)
  rw [b] at sat
  have out (j) (hj : j < k) : ((H.fn k state all).eval F (c :: x)).getD (k * i + j) 0 = (H.fn k state all).nodes F.fn (c :: x) ((if H.to ≤ i ∧ i < H.to + 4 then k * (all - H.to) + (k * i + j) else k * i + j) + 1) := by
    simp only [Fn.eval]
    generalize Fn.nodes _ _ _ = σ
    simp only [fn, List.map_map]
    rw [getD_range_map _ _ _ _ (place hi hj).1]
    simp only [Function.comp, Atom.eval, (place hi hj).2.1]
  generalize Fn.nodes _ _ _ = σ at sat inp out
  rw [on]
  split <;> rename_i c <;> refine List.map_congr_left fun j hj => ?_ <;> have hj := List.mem_range.1 hj <;> rw [out j hj]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c.1
    have hm : m < H.lanes.length := by omega
    have := apps_sat l _ m sat (x := _) (by simp only [l, List.getElem?_map, List.getElem?_eq_getElem hm]; rfl) j hj
    rw [if_pos c, show k * (all - H.to) + (k * (H.to + m) + j) + 1 = (H.fn k state all).nIn + k * m + j by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show H.to ≤ all by omega); simp [fn]; ring, this]
    simp only [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hm, Nat.mul_zero, Nat.zero_add, List.map_flatMap, List.map_map, List.flatMap_def]
    congr 3
    rw [List.map_flatten, List.map_map]; congr 1
    simp only [Function.comp_def, List.map_map]
    exact List.map_congr_left fun e he => List.map_congr_left fun j hj => inp _ (place (f4 _ (List.getElem_mem hm) e he) (List.mem_range.1 hj)).1
  · rw [if_neg c]; exact inp _ (place (by omega) hj).1

def noCalls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
def calls (t : List (Option Fn)) : Calls := ⟨fun i => (fnAt t i).eval noCalls, fun _ _ => True⟩
theorem calls_fn {t i g} (h : List.getD t i none = some g) : (calls t).fn i = g.eval noCalls := by simp only [calls, fnAt, h]; rfl

theorem el_self {k} {x : List W} (l : x.length = k) : el k x 0 = x := List.ext_getElem (by simp [el, l]) fun i _ h => by simp [el, h]
theorem holds_two {c v} {f : List W → List W} {a b} (l : (f (a ++ b)).length = n) (h : Fit big p (Pairs.range big c) (el n (f [a, b].flatten) 0) v) : (pairs big).Holds p c (f (a ++ b)) v := by
  rw [List.flatten_cons, List.flatten_singleton, el_self l] at h; exact holds_iff.2 h

def ones (big : Bool) : ℤ := ((List.range (2 * planesOf big)).map fun i => 2 ^ shift big i).sum
theorem Fit.flip {r x v} (h : Fit big p r x v) (l : r.length = 2 * n) : Fit big p (r.map fun e => (-e.2 - 1, -e.1 - 1)) (x.map (· ^^^ (-1))) (-v - (ones big : ℤ)) := by
  have n0 : 0 < n := by cases big <;> decide
  have half (w : W) : ((w ^^^ (-1)).setWidth 32).toInt = -(w.setWidth 32).toInt - 1 ∧ (((w ^^^ (-1)) >>> 32).setWidth 32).toInt = -((w >>> 32).setWidth 32).toInt - 1 := by
    have a (z : BitVec 32) : (~~~z).toInt = -z.toInt - 1 := by
      have := z.isLt
      simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]; split <;> split <;> omega
    rw [← a, ← a, show (-1 : W) = .allOnes 64 from rfl, BitVec.xor_allOnes]
    constructor <;> congr 1 <;> ext i hi <;> simp <;> omega
  have e (i) : limb n (x.map (· ^^^ (-1))) i = -limb n x i - 1 := by
    have : i % n < x.length := (Nat.mod_lt _ n0).trans_eq h.1.symm
    simp only [limb, List.getD_eq_getElem _ _ this, List.getD_eq_getElem (x.map _) _ (by simpa using this), List.getElem_map]
    split
    · rw [get_lo, get_lo, (half _).1]
    · exact (get_lo _).trans ((half _).2.trans (by rw [← get_lo]; rfl))
  refine ⟨by simp [h.1], fun i hi => ?_, ?_⟩
  · have := h.2.1 i hi
    rw [List.getD_eq_getElem _ _ (l ▸ hi)] at this
    rw [e, List.getD_eq_getElem _ _ (by simpa [l] using hi), List.getElem_map]; dsimp only; omega
  · rw [← h.2.2, ← Int.cast_neg, ← Int.cast_sub, ones]; congr 1
    simp only [e, mul_sub, mul_neg, mul_one]
    generalize List.range _ = t
    induction t with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem xors_sat {F σ k} : ∀ (l : List ℕ) (i : ℕ) {r}, Sat F σ i (l.map (fun j => Stmt.op .xor (.n (k + j)) (.c (-1)) (.c 0)) ++ r) →
    (∀ j (h : j < l.length), σ (i + j) = σ (k + l[j]) ^^^ (-1)) ∧ Sat F σ (i + l.length) r
  | [], _, _, h => ⟨nofun, h⟩
  | a :: l, i, _, h => by
    obtain ⟨u, v⟩ := xors_sat l (i + 1) h.2
    refine ⟨fun j hj => ?_, by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]⟩
    cases j with
    | zero => exact h.1
    | succ j => rw [← Nat.add_assoc, Nat.add_right_comm]; exact u j (by simpa using hj)

theorem flips_eval (F : Calls) {a b : List W} (la : a.length = n) (lb : b.length = n) : (flips n).eval F (a ++ b) = el n (F.fn 0 [a, b.map (· ^^^ (-1))].flatten) 0 := by
  have sat := (flips n).nodes_sat F (a ++ b) (by cases big <;> decide +kernel)
  have inp := (flips n).nodes_in F (a ++ b)
  simp only [Fn.eval]
  generalize Fn.nodes _ _ _ = σ at sat inp
  obtain ⟨u, v, -⟩ := xors_sat _ _ sat
  simp only [flips, List.length_range, List.getElem_range, List.map_append, List.map_map, Function.comp_def, Atom.eval, Stmt.Sat] at u v inp ⊢
  rw [show (List.range n).map (fun i => σ i) = a from List.ext_getElem (by simp [la]) fun i _ h => by simp [inp i (by omega), List.getElem?_append_left h, h],
    show (List.range n).map (fun i => σ (2 * n + i)) = b.map (· ^^^ (-1)) from List.ext_getElem (by simp [lb]) fun i _ h => by
      have h : i < b.length := by simpa using h
      simp [u i (lb ▸ h), inp (n + i) (by omega), List.getElem?_append_right, la, h]] at v
  refine List.map_congr_left fun i hi => ?_
  rw [List.flatten_cons, List.flatten_singleton, Nat.mul_zero, Nat.zero_add, ← v i (List.mem_range.1 hi)]; congr 1; omega

theorem holds_sub {f g : Fn} (s : (noAsserts f && noAsserts g && g.outs.length == n && sameFn (Sym.Trie.nil.set 0 g) 8 f (flips n)) = true) {F a b u v z}
    (ha : Fit big p (Pairs.range big 19) a u) (hb : Fit big p (Pairs.range big 19) b v)
    (h : Fit big p ((Pairs.range big 19).map fun e => (-e.2 - 1, -e.1 - 1)) (b.map (· ^^^ (-1))) (-v - (ones big : ℤ)) → Fit big p (Pairs.range big 16) (el n (g.eval noCalls [a, b.map (· ^^^ (-1))].flatten) 0) z) :
    (pairs big).Holds p 16 (f.eval F (a ++ b)) z := by
  simp only [Bool.and_eq_true, beq_iff_eq] at s
  have := h (hb.flip (by cases big <;> rfl))
  rw [noAsserts_eval s.1.1.1 F (total g), sameFn_sound (inlines_lane s.1.1.2) s.2, holds_iff]
  rwa [flips_eval _ ha.1 hb.1]

/-- What a part does to words. -/
def Half.Does (t : List (Option Fn)) (k state : ℕ) (H : Half) (x y : List W) : Prop := ∀ c a, x = c :: a → ∀ i < state, el k y i = H.on (calls t) k (el k a) i

theorem Found.relates {x : Found} {q k step t i H} (h : x.part q k step t i H) (k0 : 0 < k) (F : Calls) :
    (x.loop q k step).Relates q F ((x.loop q k step).part i) (H.Does t k (sizes step).1) := by
  simp only [part, Bool.and_eq_true, List.all_eq_true] at h
  have I : Inlines (calls t) (table t H) := by
    have := h.1.2
    unfold table; generalize H.lanes = l at this
    induction l with
    | nil => exact .nil _
    | cons a l ih =>
      intro j g e y
      rw [List.foldr_cons, Sym.Trie.get_set] at e
      split at e
      · cases e; subst_vars; exact noAsserts_eval (this _ (.head _)) _ _ y
      · exact ih (fun b hb => this b (.tail _ hb)) j g e y
  refine ⟨_, _, h.2, fun f e y => ?_⟩
  rw [Bool.and_eq_true] at e
  refine ⟨noAsserts_pre e.1 F y, ?_⟩
  rintro c a rfl j hj
  rw [noAsserts_eval e.1 F (calls t), sameFn_sound I e.2, Half.eval h.1.1 k0 _ _ _ hj]

theorem through {t k state all cols} : ∀ (Hs : List Half) (a b : List W) (E : ℕ → List W), (∀ H ∈ Hs, H.fine state all) → a.length = k * state →
    Turns.Through 1 (k * state) cols (Hs.map (Half.Does t k state)) a b → (∀ i < all, el k (a ++ cols) i = E i) →
    b.length = k * state ∧ ∀ i < all, el k (b ++ cols) i = Hs.foldl (Half.on (calls t) k) E i
  | [], _, _, _, _, l, rfl, e => ⟨l, e⟩
  | H :: Hs, a, b, E, f, l, ⟨c, y, lc, r, h⟩, e => through Hs _ b _ (fun G hG => f G (.tail _ hG)) (by simp [Turns.fit]) h fun i hi => by
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 lc
    have f := f H (.head _)
    simp only [Half.fine, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at f
    by_cases s : i < state
    · have : el k (Turns.fit (k * state) y ++ cols) i = el k y i := List.map_congr_left fun j hj => by
        have := (place s (List.mem_range.1 hj)).1
        rw [List.getD_append _ _ _ _ (by simpa [Turns.fit] using this), Turns.fit, getD_range_map _ _ _ _ this]
      rw [this, r c (a ++ cols) (by simp) i s, Half.on, Half.on, e i hi]
      split
      · rename_i m
        have hm : i - H.to < H.lanes.length := by omega
        simp only [List.getD_eq_getElem _ _ hm]
        rw [List.map_congr_left fun u hu => e u (f.2 _ (List.getElem_mem hm) u hu)]
      · rfl
    · rw [Half.on, if_neg (by omega), ← e i hi]
      refine List.map_congr_left fun j _ => ?_
      have : k * state ≤ k * i + j := (Nat.mul_le_mul_left k (not_lt.1 s)).trans (Nat.le_add_right ..)
      rw [List.getD_append_right _ _ _ _ (by simpa [Turns.fit] using this), List.getD_append_right _ _ _ _ (l ▸ this), l]; simp [Turns.fit]

end NistP.GoSmall.Asm.Pairs
