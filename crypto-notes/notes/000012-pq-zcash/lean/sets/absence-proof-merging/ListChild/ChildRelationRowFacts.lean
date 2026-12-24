import ListChild.ChildTermsByPlace
import ListChild.BinaryFieldWordArithmetic
import ListChild.ChildTagHashBlock
/-! The relation of the hidden child and what it says of a row. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildRowRelation
def bU (b : Bool) : U := if b then 1 else 0
/-- byte mask -/
def bm (j : Nat) : U := (List.range 8).foldr (fun i s => (if j.testBit i then (255 : U) <<< UInt64.ofNat (8*i) else 0) ||| s) 0
def lim (x : W4) : Nat → U | 0 => x.a | 1 => x.b | 2 => x.c | 3 => x.d | _ => 0
def w4 (f : Nat → U) (w : Nat) : W4 := ⟨f w, f (w+1), f (w+2), f (w+3)⟩
def inSrc (lam ln : Nat) : Option Nat :=
  if 14 < lam then none else if ln = 20 then some (if lam = 0 then 269 else if lam < 14 then 268 else 270)
  else if ln < 4 then some (ln + if lam = 14 then 256 else 264) else some (16*lam + (ln - 4))
/-- R rows of 480 words, the port words (hr 0, run j at 6 + 6j: ka, lo, be), chain id word, the permutation cut to four lanes -/
structure Tab where
  R : Nat
  T : Nat → Nat → U
  X : Nat → U
  pk : W4
  Kp : List U → W4
namespace Tab
variable (L : Tab)
def nx (i w : Nat) : U := if i + 1 < L.R then L.T (i+1) w else 0
def word (i w : Nat) : Nat → U | 0 => L.T i w | 1 => L.nx i w | 3 => L.X w | 4 => 1 | 5 => lim L.pk w | _ => 0
def term (i : Nat) (e : Pd) : U :=
  km (.ofNat e.co) (if e.vw = 0 then L.word i e.w e.src &&& bm e.j else bU (tb (L.word i e.w e.src) e.j))
def sum (i : Nat) (l : List Pd) : U := l.foldr (fun e s => L.term i e ^^^ s) 0
def out (i lam : Nat) : W4 := L.Kp ((List.range 21).map fun ln => match inSrc lam ln with | some w => L.T i w | none => 0)
def Eqn (i lam q ka : Nat) (a b c : List Pd) : Prop :=
  (if L.sum i a = 1 then L.sum i b ^^^ (if q ≤ 4 then lim (L.out i lam) ka else 0) else 0) = L.sum i c
def stSum : Nat → U | 0 => 0 | n+1 => L.T n 275 ^^^ stSum n
def be (j : Nat) : Bool := L.X (11+6*j) == 1
/-- sum X^j be_j, for be_j bits (V's rows) -/
def beW : Nat → U | 0 => 0 | n+1 => (if L.be n then eb n else 0) ^^^ beW n
structure Holds : Prop where
  eqn : ∀ i, i < L.R → ∀ lam, lam < 16 → ∀ q, q < 8 → ∀ ka, ka < 8 → L.Eqn i lam q ka (pl 0 lam q 0) (pl 1 lam q ka) (pl 2 lam q ka)
  sum : L.stSum L.R = L.beW 8
  add : ∀ i, i < L.R → Adds (L.T i)
  bor : ∀ i, i < L.R → ∀ s, s < 2 → ∀ h, h < 4 →
    Bor (L.T i (244-4*s+h)) (L.T i (240+8*s+h)) (L.T i (408+4*s+h)) (if h = 0 then 0 else L.T i (407+4*s+h))
def s2 (i j : Nat) : Bool := tb (L.T i 273) j
def ka (i : Nat) : W4 := ⟨L.T i 284, L.T i 285, L.T i 282, L.T i 283⟩
end Tab
theorem Tab.Holds.at {L : Tab} (H : L.Holds) {i lam q ka a b c} (hi : i < L.R) (p : P3 lam q ka a b c)
    (h : lam < 16 ∧ q < 8 ∧ ka < 8 := by omega) : L.Eqn i lam q ka a b c :=
  p.1 ▸ p.2.1 ▸ p.2.2 ▸ H.eqn i hi lam h.1 q h.2.1 ka h.2.2
theorem xor0 {a b : U} : a ^^^ b = 0 ↔ a = b := UInt64.xor_eq_zero_iff
theorem xor0' {a b : U} : 0 = a ^^^ b ↔ a = b := eq_comm.trans xor0
theorem bU_xor (a b) : bU a ^^^ bU b = bU (a ^^ b) := by cases a <;> cases b <;> decide
theorem bU_one (a) : bU a = 1 ↔ a = true := by cases a <;> decide
theorem one_bU (a) : 1 = bU a ↔ a = true := by cases a <;> decide
theorem bU_zero (a) : 0 = bU a ↔ a = false := by cases a <;> decide
theorem t_bt (L : Tab) (i w j) : L.term i (bt w j) = bU (tb (L.T i w) j) := km_1 _
theorem t_m (L : Tab) (i w j s c) : L.term i ⟨w, 0, j, s, c⟩ = km (.ofNat c) (L.word i w s &&& bm j) := rfl
theorem bms : bm 255 = -1 ∧ bm 56 = 0x0000ffffff000000 ∧ bm 128 = 0xff00000000000000 ∧ bm 7 = 0xffffff ∧
  bm 51 = 0x0000ffff0000ffff ∧ bm 204 = 0xffff0000ffff0000 := by decide +kernel
theorem zero_one : ((0 : U) = 1) = False := by decide
macro "eqn " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [Tab.Eqn, Tab.sum, s4,
  List.cons_append, List.nil_append, List.foldr, t_bt, wd, cs, t_m, bms, UInt64.and_neg_one, km_1, km_c, km_w, km_l, km_r, Tab.word,
  UInt64.xor_zero, UInt64.zero_xor, bU_xor, bU_one, one_bU,
  bU_zero, zero_one, ite_true, ite_false, ite_self, Nat.reduceLeDiff, Nat.le_refl, xor0, xor0', UInt64.reduceOfNat, Nat.zero_le,
  $ts,*] at $h:ident)
theorem w4_eq {f : Nat → U} {w} {x : W4} (h : ∀ j, j < 4 → f (w+j) = lim x j) : w4 f w = x := by
  have a := h 0 (by omega); have b := h 1 (by omega); have c := h 2 (by omega); have d := h 3 (by omega)
  simp only [lim, Nat.add_zero] at a b c d; simp only [w4, a, b, c, d]
theorem w4_congr {f g : Nat → U} {w v} (h : ∀ j, j < 4 → f (w+j) = g (v+j)) : w4 f w = w4 g v := by
  have a := h 0 (by omega); simp only [Nat.add_zero] at a
  simp only [w4, a, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
def par4 (x : U) (k : Nat) : Bool := tb x k ^^ (tb x (k+1) ^^ (tb x (k+2) ^^ tb x (k+3)))

variable {L : Tab} (H : L.Holds) {i : Nat} (hi : i < L.R)
include H hi
theorem f_sel {a q} (ha : a < 13) (hq : q < 4) (s : tb (L.T i 272) (4*a+q) = true) : w4 (L.T i) (16*(a+1)+4*q) = L.out i a :=
  w4_eq fun j hj => by have e := H.at hi (q1 a ha q hq j hj); eqn e [s, show q ≤ 4 by omega]; exact e
theorem f_ex {a} (ha : a < 14) (s : L.s2 i a = true) : w4 (L.T i) 252 = L.out i a :=
  w4_eq fun j hj => by have e := H.at hi (q2 a ha j hj); eqn e [show tb _ a = true from s]; exact e
theorem f_par (a) (ha : a < 14) (x : L.s2 i a = false) (p : (if a = 0 then L.s2 i 24 else par4 (L.T i 272) (4*(a-1))) = true) :
    a < 13 ∧ par4 (L.T i 272) (4*a) = true := by
  unfold Tab.s2 par4 at *
  have k : ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ (d ^^ false)))) = (a ^^ (b ^^ (c ^^ d))) := by decide
  have k2 : ∀ a b c d e : Bool, (a ^^ (b ^^ (c ^^ d))) = true → (a ^^ (b ^^ (c ^^ (d ^^ e)))) = false → e = true := by decide
  have k3 : ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ (d ^^ (false ^^ true))))) = false → (a ^^ (b ^^ (c ^^ d))) = true := by decide
  cases a with
  | zero => have e := H.at hi q3.1; eqn e [x, show tb _ 24 = true from p]; exact ⟨by omega, k3 _ _ _ _ e⟩
  | succ a =>
    by_cases l : a < 12
    · have e := H.at hi (q3.2.2 a l); eqn e [x, k]; exact ⟨by omega, k2 _ _ _ _ _ p e⟩
    · obtain rfl : a = 12 := by omega
      have e := H.at hi q3.2.1; eqn e [x]; exact absurd (k2 _ _ _ _ _ p e) nofun
theorem f_top {q} (hq : q < 4) (s : L.s2 i (20+q) = true) : w4 (L.T i) 252 = w4 (L.T i) (224+4*q) :=
  w4_congr fun j hj => by have e := H.at hi ((q4 j hj).2.2.2.2 q hq); eqn e [show tb _ (20+q) = true from s]; exact e
theorem f_ct (s : L.s2 i 25 = true) : w4 (L.T i) 260 = L.out i 14 :=
  w4_eq fun j hj => by have e := H.at hi (q4 j hj).1; eqn e [show tb _ 25 = true from s]; exact e
theorem f_sa (s : L.s2 i 26 = true) : w4 L.X 0 = L.out i 14 :=
  w4_eq fun j hj => by have e := H.at hi (q4 j hj).2.1; eqn e [show tb _ 26 = true from s]; simpa using e
theorem f_prev : w4 (L.T i) 256 = w4 (L.nx i) 260 :=
  w4_congr fun j hj => by have e := H.at hi (q4 j hj).2.2.2.1; eqn e []; exact e
theorem f_rid {a} (ha : a < 8) (s : tb (L.T i 274) a = true) : L.s2 i 24 = true := by
  have e := H.at hi (q5 a ha).2.1; eqn e [s]; exact e
theorem f_en {a} (ha : a < 8) (s : tb (L.T i 276) a = true) : L.T i 270 >>> 24 &&& 0xffffff = L.X (10+6*a) ∧ w4 (L.T i) 476 = w4 L.X (6+6*a) :=
  ⟨by have e := H.at hi (q5 a ha).2.2.1; eqn e [s]; exact km_lo e, w4_congr fun j hj => by have e := H.at hi ((q5 a ha).1 j hj); eqn e [s]; exact e⟩
theorem f_st {a} (ha : a < 8) (s : tb (L.T i 275) a = true) : tb (L.T i 274) a = true ∧ L.s2 i 26 = true := by
  have a1 := H.at hi (q5 a ha).2.2.2.1; have a2 := H.at hi (q5 a ha).2.2.2.2
  eqn a1 [s]; eqn a2 [s]; exact ⟨a1, a2⟩
theorem f_key (s : L.s2 i 25 = true) : w4 (L.T i) 404 = w4 (L.T i) 472 :=
  w4_congr fun j hj => by have e := H.at hi (q9 j hj).1; eqn e [show tb _ 25 = true from s, show lim _ (4+j) = 0 by rw [Nat.add_comm]; rfl]; exact e
theorem f_so {a} (ha : a < 4) (s : tb (L.T i 275) a = true) : w4 (L.T i) 404 = w4 L.X (30+6*a) :=
  w4_congr fun j hj => by have e := H.at hi ((q9 j hj).2.2.2 a ha); eqn e [s]; exact e
theorem f_rs {a} (ha : a < 8) (r : tb (L.T i 274) a = true) (s : L.s2 i 26 = true) : tb (L.T i 275) a = true := by
  have e := H.at hi (qTag a ha); eqn e [r, show tb _ 26 = true from s]; revert e; cases tb (L.T i 275) a <;> decide
theorem f_ka0 (s : L.s2 i 24 = true) : L.ka i = ⟨.ofNat (ka0 0), .ofNat (ka0 1), .ofNat (ka0 2), .ofNat (ka0 3)⟩ := by
  have a := H.at hi (q9 0 (by omega)).2.1; have b := H.at hi (q9 1 (by omega)).2.1; have c := H.at hi (q9 2 (by omega)).2.1; have d := H.at hi (q9 3 (by omega)).2.1
  replace s : tb (L.T i 273) 24 = true := s
  eqn a [s, lim]; eqn b [s, lim]; eqn c [s, lim]; eqn d [s, lim]; simp only [Tab.ka, a, b, c, d]
theorem f_out : w4 (L.T i) 476 = w4 (L.nx i) 472 :=
  w4_congr fun j hj => by have e := H.at hi (q9 j hj).2.2.1; eqn e []; exact e
theorem f_gap {a} (ha : a < 3) (s : L.s2 i (16+a) = true) : w4 (L.T i) 244 = w4 (L.T i) (4*a) ∧ w4 (L.T i) 248 = w4 (L.T i) (4*a+4) := by
  have k : ∀ j, j < 8 → L.T i (244+j) = L.T i (4*a+j) := fun j hj => by
    have e := H.at hi (q6 a ha j hj); eqn e [show tb _ (16+a) = true from s]; exact e
  exact ⟨w4_congr fun j hj => k j (by omega), w4_congr fun j hj => by
    have := k (4+j) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this⟩
theorem f_next (a) : tb (L.T i 274) a = (tb (L.T i 276) a ^^ (tb (L.nx i 274) a ^^ tb (L.nx i 275) a)) := by
  have e := H.at hi q8.2.2.2.2.2; eqn e []; rw [e, tb_xor, tb_xor]
theorem f_live (s : L.s2 i 24 = true) : w4 (L.T i) 264 = L.pk ∧ L.T i 268 = posN ∧ L.T i 269 = posL ∧
    posC (L.T i 270 &&& 0xffffff) (L.T i 270 >>> 24 &&& 0xffffff) (L.T i 270 >>> 48 &&& 0xff) = L.T i 270 ∧
    w4 (L.T i) 404 = dgB (L.ka i) (w4 (L.T i) 240) (w4 (L.T i) 476) ∧ (L.s2 i 17 = false → L.s2 i 18 = false → L.s2 i 16 = true) ∧
    par4 (L.T i 273) 20 = true ∧ (L.s2 i 26 = false → L.s2 i 25 = true) ∧
    W4.lt (w4 (L.T i) 244) (w4 (L.T i) 240) = true ∧ W4.lt (w4 (L.T i) 240) (w4 (L.T i) 248) = true := by
  unfold Tab.s2 par4 at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a0, ag⟩ := q7
  obtain ⟨b1, b2, b3, b4, b5, _⟩ := q8
  replace a1 := H.at hi a1; replace a2 := H.at hi a2; replace a3 := H.at hi a3; replace a4 := H.at hi a4; replace a5 := H.at hi a5
  replace a6 := H.at hi a6; replace a7 := H.at hi a7; replace a8 := H.at hi a8; replace a9 := H.at hi a9; replace a0 := H.at hi a0
  replace b1 := H.at hi b1; replace b2 := H.at hi b2; replace b3 := H.at hi b3; replace b4 := H.at hi b4; replace b5 := H.at hi b5
  eqn a1 [s]; eqn a2 [s]; eqn a3 [s]; eqn a4 [s]; eqn a5 [s]; eqn a6 [s]; eqn a7 [s]; eqn a8 [s]; eqn a9 []; eqn a0 []
  eqn b1 [s]; eqn b2 [s]; eqn b3 [s]; eqn b4 [s]; eqn b5 [s]
  have g : ∀ a, a < 2 → L.T i (406+a) = ((L.T i (402+a) &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((L.T i (402+a) &&& 0xffff0000ffff0000) >>> 16) :=
    fun a h => by have e := H.at hi (ag a h); eqn e []; exact e
  have br := H.bor i hi
  refine ⟨w4_eq fun j hj => ?_, a1.symm, a2.symm, pos_eq a3.symm,
    tag_ok _ (H.add i hi) a5.symm a6.symm a7.symm a8.symm a9 a0
      (g 0 (by omega)) (g 1 (by omega)), fun x y => by simpa [x, y] using b1, ?_, fun x => by simpa [x] using b3,
    lt4 (D := w4 (L.T i) 408) (br 0 (by omega) 0 (by omega)) (br 0 (by omega) 1 (by omega)) (br 0 (by omega) 2 (by omega))
      (br 0 (by omega) 3 (by omega)) (by simpa [w4] using b4),
    lt4 (D := w4 (L.T i) 412) (br 1 (by omega) 0 (by omega)) (br 1 (by omega) 1 (by omega)) (br 1 (by omega) 2 (by omega))
      (br 1 (by omega) 3 (by omega)) (by simpa [w4] using b5)⟩
  · have e := H.at hi (q4 j hj).2.2.1; eqn e [s]; exact e.symm
  · have k : ∀ a b : Bool, (a ^^ (true ^^ b)) = false → (a ^^ b) = true := by decide
    exact k _ _ b2
end LedgerRules.ChainCircuits.ChildRowRelation
