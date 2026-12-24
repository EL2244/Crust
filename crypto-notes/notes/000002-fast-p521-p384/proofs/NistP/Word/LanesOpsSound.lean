import NistP.Word.LanesBitsSound
import NistP.Word.NormSound
/-! # Operations on lanes -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

/-- The planes of bit `i` of lane `c`. -/
def col (S : Shape) (c X i : Nat) : Nat → Bool := fun p => X.testBit (S.w * c + (64 * p + i))

def Lab (K : Nat) (f : Nat → Bool) (l : Nat) : Prop := l < 2 ^ K ∧ ∀ t, t < K → f (t + 3) = l.testBit t

/-- What the planes `f` say of a bit `b`, if it is needed; `x l` is the input bit with the number `l`. -/
structure Col (K : Nat) (x f : Nat → Bool) (nd b : Bool) : Prop where
  good : f 2 = false → ∀ t, t < K → f (t + 3) = false
  con : nd = true → f 1 = false → f 2 = false → b = f 0
  sym : nd = true → f 1 = false → f 2 = true → ∀ l, Lab K f l → b = (f 0 ^^ x l)

def Rel (S : Shape) (x : Nat → Bool) (c need X : Nat) (w : W) : Prop :=
  ∀ i, i < 64 → Col S.K x (col S c X i) (need.testBit i) (w.getLsbD i)

variable {K : Nat} {x f g r : Nat → Bool} {nd a b : Bool}

theorem Col.congr (h : Col K x f nd b) (e : ∀ p, p < K + 3 → g p = f p) : Col K x g nd b := by
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
  refine ⟨fun k t ht => ?_, fun n k1 k2 => ?_, fun n k1 k2 l hl => ?_⟩
  · rw [e _ (by omega)]; exact h.good (e2 ▸ k) t ht
  · rw [e0]; exact h.con n (e1 ▸ k1) (e2 ▸ k2)
  · rw [e0]; exact h.sym n (e1 ▸ k1) (e2 ▸ k2) l ⟨hl.1, fun t ht => by rw [← e _ (by omega)]; exact hl.2 t ht⟩

theorem Col.weaken {nd' b'} (h : Col K x f nd b) (e : nd' = true → nd = true ∧ b' = b) : Col K x f nd' b' :=
  ⟨h.good, fun n => (e n).2 ▸ h.con (e n).1, fun n => (e n).2 ▸ h.sym (e n).1⟩

theorem Col.plain (z : ∀ p, p < K + 1 → f (p + 2) = false) (e : nd = true → f 1 = false → b = f 0) : Col K x f nd b :=
  ⟨fun _ t ht => z (t + 1) (by omega), fun n k _ => e n k, fun _ _ k => by rw [z 0 (by omega)] at k; cases k⟩

/-- Planes that are joined, where at most one side has a label. -/
theorem Col.join {o : Bool → Bool → Bool} (hf : Col K x f nd a) (hg : Col K x g nd b)
    (e2 : r 2 = (f 2 || g 2)) (e3 : ∀ t, t < K → r (t + 3) = (f (t + 3) || g (t + 3)))
    (e1 : r 1 = false → f 1 = false ∧ g 1 = false ∧ (f 2 && g 2) = false)
    (cc : r 1 = false → f 2 = false → g 2 = false → o (f 0) (g 0) = r 0)
    (sc : r 1 = false → f 2 = true → ∀ y, o (f 0 ^^ y) (g 0) = (r 0 ^^ y))
    (cs : r 1 = false → g 2 = true → ∀ y, o (f 0) (g 0 ^^ y) = (r 0 ^^ y)) : Col K x r nd (o a b) := by
  refine ⟨fun k t ht => ?_, fun n k1 k2 => ?_, fun n k1 k2 l hl => ?_⟩
  · rw [e2, Bool.or_eq_false_iff] at k
    rw [e3 t ht, hf.good k.1 t ht, hg.good k.2 t ht]; rfl
  · rw [e2, Bool.or_eq_false_iff] at k2
    obtain ⟨f1, g1, -⟩ := e1 k1
    rw [hf.con n f1 k2.1, hg.con n g1 k2.2, cc k1 k2.1 k2.2]
  · obtain ⟨f1, g1, fg⟩ := e1 k1
    cases f2 : f 2
    · have g2 : g 2 = true := by simpa [e2, f2] using k2
      rw [hf.con n f1 f2, hg.sym n g1 g2 l ⟨hl.1, fun t ht => by rw [← hl.2 t ht, e3 t ht, hf.good f2 t ht]; rfl⟩, cs k1 g2]
    · have g2 : g 2 = false := by simpa [f2] using fg
      rw [hg.con n g1 g2, hf.sym n f1 f2 l ⟨hl.1, fun t ht => by rw [← hl.2 t ht, e3 t ht, hg.good g2 t ht]; simp⟩, sc k1 f2]

theorem Col.and (hf : Col K x f nd a) (hg : Col K x g nd b)
    (e : ∀ p, p < K + 3 → r p = (f p && (g 0 ^^ (g 0 && (g 1 || g 2))) || g p && (f 0 ^^ (f 0 && (f 1 || f 2))) ||
      decide (p = 1) && ((f 1 || f 2) && (g 1 || g 2)))) : Col K x r nd (a && b) := by
  have one : ∀ {f : Nat → Bool} {a}, Col K x f nd a → (f 0 ^^ (f 0 && (f 1 || f 2))) = true →
      (∀ p, p < K + 3 → f p = decide (p = 0)) ∧ (nd = true → a = true) := fun {f a} h k => by
    have k : f 0 = true ∧ f 1 = false ∧ f 2 = false := by
      revert k; cases f 0 <;> cases f 1 <;> cases f 2 <;> simp
    refine ⟨fun p hp => ?_, fun n => (h.con n k.2.1 k.2.2).trans k.1⟩
    match p with
    | 0 => exact k.1
    | 1 => exact k.2.1
    | 2 => exact k.2.2
    | t + 3 => exact h.good k.2.2 t (by omega)
  have zero : ∀ {f : Nat → Bool} {a}, Col K x f nd a → (f 0 ^^ (f 0 && (f 1 || f 2))) = false → (f 1 || f 2) = false →
      nd = true → a = false := fun {f a} h k z n => by
    have z1 : f 1 = false := by revert z; cases f 1 <;> simp
    have z2 : f 2 = false := by revert z; cases f 1 <;> cases f 2 <;> simp
    rw [h.con n z1 z2]; revert k; rw [z1, z2]; cases f 0 <;> simp
  cases eg : (g 0 ^^ (g 0 && (g 1 || g 2)))
  · cases ef : (f 0 ^^ (f 0 && (f 1 || f 2)))
    · refine .plain (fun p hp => by rw [e _ (by omega), eg, ef]; simp) fun n k => ?_
      have r0 : r 0 = false := by rw [e 0 (by omega), eg, ef]; simp
      rw [e 1 (by omega), eg, ef] at k
      rw [r0]
      cases zf : (f 1 || f 2)
      · rw [zero hf ef zf n]; rfl
      · have zg : (g 1 || g 2) = false := by simpa [zf] using k
        rw [zero hg eg zg n]; simp
    · obtain ⟨p1, v1⟩ := one hf ef
      refine (hg.weaken fun n => ⟨n, by rw [v1 n]; rfl⟩).congr fun p hp => ?_
      rw [e p hp, eg, ef, p1 1 (by omega), p1 2 (by omega)]; simp
  · obtain ⟨p1, v1⟩ := one hg eg
    refine (hf.weaken fun n => ⟨n, by rw [v1 n]; simp⟩).congr fun p hp => ?_
    rw [e p hp, eg, p1 1 (by omega), p1 2 (by omega), p1 p hp]
    by_cases z : p = 0
    · subst z; cases f 0 <;> simp
    · simp [z]

theorem p64 (a i : Nat) : 64 + (a + i) = a + (64 + i) := by omega
theorem p128 (a i : Nat) : 128 + (a + i) = a + (128 + i) := by omega

section
variable {S : Shape} {c : Nat} {X Y Z i need : Nat} {u v w : W}

theorem col1 : (X >>> 64).testBit (S.w * c + i) = col S c X i 1 := by
  rw [Nat.testBit_shiftRight, col]; congr 1; omega
theorem col2 : (X >>> 128).testBit (S.w * c + i) = col S c X i 2 := by
  rw [Nat.testBit_shiftRight, col]; congr 1; omega

theorem Rel.mono {need'} (h : Rel S x c need X w) (e : ∀ i, i < 64 → need'.testBit i = true → need.testBit i = true) :
    Rel S x c need' X w := fun i hi => (h i hi).weaken fun n => ⟨e i hi n, rfl⟩

theorem Rel.all (h : Rel S x c ones X w) : Rel S x c need X w := h.mono fun i hi _ => by simp [ones_bit, hi]

variable (h : S.Ok) (hc : c < S.n)
include h hc

theorem inLane_pos {p} (hp : p < S.K + 3) (hi : i < 64) : 64 * p + i < S.w := by rw [h.w]; omega

theorem fst {p} (hp : p < S.K + 3) (hi : i < 64) :
    (Y &&& S.first).testBit (S.w * c + (64 * p + i)) = (decide (p = 0) && Y.testBit (S.w * c + i)) := by
  rw [Nat.testBit_and, h.first_bit hc (inLane_pos h hc hp hi)]
  by_cases e : p = 0
  · simp [e, hi]
  · simp [e, show ¬ 64 * p + i < 64 by omega]

theorem fst0 (hi : i < 64) : (Y &&& S.first).testBit (S.w * c + i) = Y.testBit (S.w * c + i) := by
  simpa using fst (Y := Y) (p := 0) h hc (by omega) hi

theorem snd {p} (hp : p < S.K + 3) (hi : i < 64) :
    ((Y &&& S.first) <<< 64).testBit (S.w * c + (64 * p + i)) = (decide (p = 1) && Y.testBit (S.w * c + i)) := by
  rw [h.first, h.second_bit hc (by decide) (inLane_pos h hc hp hi), ones_bit]
  match p with
  | 0 => simp [show ¬ 64 ≤ i by omega]
  | 1 => simp [hi]
  | p + 2 => simp [show ¬ 64 * (p + 2) + i - 64 < 64 by omega]

theorem unknown_rel : Rel S x c need S.unknown w := fun i hi => by
  have u : S.unknown = (S.first &&& S.first) <<< 64 := by rw [Nat.and_self]; rfl
  have e : ∀ p, p < S.K + 3 → col S c S.unknown i p = decide (p = 1) := fun p hp => by
    have w := inLane_pos h hc hp hi
    show S.unknown.testBit _ = _
    rw [u, snd h hc hp hi, h.first_bit hc (by omega)]
    by_cases e : p = 1 <;> simp [e, hi]
  exact .plain (fun p hp => by simp [e (p + 2) (by omega)]) fun _ k => by simp [e 1 (by omega)] at k

theorem lane_rel {L : Nat} (e : ∀ r, r < S.w → X.testBit (S.w * c + r) = L.testBit r)
    (k : ∀ i, i < 64 → Col S.K x (fun p => L.testBit (64 * p + i)) true (w.getLsbD i)) : Rel S x c need X w :=
  fun i hi => ((k i hi).weaken fun _ => ⟨rfl, rfl⟩).congr fun p hp => e _ (inLane_pos h hc hp hi)

omit h hc in
theorem word_col (w : W) (i : Nat) (hi : i < 64) : Col K x (fun p => w.toNat.testBit (64 * p + i)) true (w.getLsbD i) :=
  .plain (fun p _ => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))))
    fun _ _ => by simp [BitVec.getLsbD]

theorem const_rel : Rel S x c need (S.const w.toNat) w :=
  lane_rel h hc (fun _ hr => h.const_bit hc (h.small (Nat.lt_trans w.isLt (by decide))) hr) (word_col w)

theorem orL_rel (hx : Rel S x c need X u) (hy : Rel S x c need Y v) : Rel S x c need (S.orL X Y) (u ||| v) := fun i hi => by
  have e : ∀ p, p < S.K + 3 → col S c (S.orL X Y) i p = (col S c X i p || col S c Y i p || decide (p = 1) &&
      (col S c X i 2 && (col S c Y i 0 || col S c Y i 1 || col S c Y i 2) ||
        col S c Y i 2 && (col S c X i 0 || col S c X i 1 || col S c X i 2))) := fun p hp => by
    simp only [col, Shape.orL, force_eq]
    rw [Nat.testBit_or, snd h hc hp hi]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, p64, p128]; simp
  rw [BitVec.getLsbD_or]
  refine Col.join (o := or) (hx i hi) (hy i hi) (by simp [e]) (fun t ht => by simp [e (t + 3) (by omega)]) ?_ ?_ ?_ ?_ <;>
    rw [e 1 (by omega)] <;> try rw [e 0 (by omega)]
  all_goals
    generalize col S c X i = f, col S c Y i = g
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases g 0 <;> cases g 1 <;> cases g 2 <;> simp

theorem xorL_rel (hx : Rel S x c need X u) (hy : Rel S x c need Y v) : Rel S x c need (S.xorL X Y) (u ^^^ v) := fun i hi => by
  have e : ∀ p, p < S.K + 3 → col S c (S.xorL X Y) i p = (((col S c X i p || col S c Y i p) ^^
      (decide (p = 0) && (col S c X i 0 && col S c Y i 0))) || decide (p = 1) && (col S c X i 2 && col S c Y i 2)) := fun p hp => by
    simp only [col, Shape.xorL, force_eq]
    rw [Nat.testBit_or, snd h hc hp hi, Nat.testBit_xor, fst h hc hp hi]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, p64, p128]; simp
  rw [BitVec.getLsbD_xor]
  refine Col.join (o := xor) (hx i hi) (hy i hi) (by simp [e]) (fun t ht => by simp [e (t + 3) (by omega)]) ?_ ?_ ?_ ?_ <;>
    rw [e 1 (by omega)] <;> try rw [e 0 (by omega)]
  all_goals
    generalize col S c X i = f, col S c Y i = g
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases g 0 <;> cases g 1 <;> cases g 2 <;> simp

theorem andL_rel (hx : Rel S x c need X u) (hy : Rel S x c need Y v) : Rel S x c need (S.andL X Y) (u &&& v) := fun i hi => by
  rw [BitVec.getLsbD_and]
  refine Col.and (hx i hi) (hy i hi) fun p hp => ?_
  simp only [col, Shape.andL, force_eq]
  rw [Nat.testBit_or, snd h hc hp hi]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h.spread_bit hc hp hi, Nat.testBit_shiftRight, p64, p128]; simp

theorem choose_rel {B : Nat} (hy : B.testBit (S.w * c) = true → Rel S x c need Y w)
    (hz : B.testBit (S.w * c) = false → Rel S x c need Z w) : Rel S x c need (S.choose B Y Z) w := fun i hi => by
  cases e : B.testBit (S.w * c)
  · exact (hz e i hi).congr fun p hp => by simp [col, h.choose_bit hc (inLane_pos h hc hp hi), e]
  · exact (hy e i hi).congr fun p hp => by simp [col, h.choose_bit hc (inLane_pos h hc hp hi), e]

theorem move_rel {k : Nat} (hk : k ≤ 64) (hx : Rel S x c ones X w) : Rel S x c ones (S.move X k (64 - k) 0) (w >>> k) :=
  fun i hi => by
  rw [BitVec.getLsbD_ushiftRight]
  by_cases e : k + i < 64
  · refine ((hx _ e).weaken fun _ => ⟨by simp [ones_bit, e], rfl⟩).congr fun p hp => ?_
    simp [col, h.move_bit (X := X) (lo := k) (len := 64 - k) (off := 0) hc (by omega) hp hi, show i < 64 - k by omega]
  · have z : ∀ p, p < S.K + 3 → col S c (S.move X k (64 - k) 0) i p = false := fun p hp => by
      simp [col, h.move_bit (X := X) (lo := k) (len := 64 - k) (off := 0) hc (by omega) hp hi, show ¬ i < 64 - k by omega]
    exact .plain (fun p hp => z _ (by omega)) fun _ _ => by rw [z 0 (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem shrL_rel {A a : Nat} (ha : ∀ t, t < 6 → A.testBit (S.w * c + t) = a.testBit t) (hx : Rel S x c ones X w) :
    ∀ t, t ≤ 6 → Rel S x c ones (S.shrL A t X) (w >>> (a % 2 ^ t))
  | 0, _ => by simpa [Shape.shrL, Nat.mod_one] using hx
  | t + 1, ht => by
    have ih := shrL_rel ha hx t (by omega)
    have bt : ((A >>> t) &&& S.starts).testBit (S.w * c) = a.testBit t := by
      have := h.starts_bit hc h.pos
      rw [Nat.add_zero] at this
      rw [Nat.testBit_and, this, Nat.testBit_shiftRight, Nat.add_comm, ha t (by omega)]; simp
    have sp : a % 2 ^ (t + 1) = a % 2 ^ t + if a.testBit t then 2 ^ t else 0 := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ t) with e | e <;> simp [e]
    simp only [Shape.shrL, force_eq]
    cases z : Nat.beq ((A >>> t) &&& S.starts) 0
    · refine choose_rel h hc (fun e => ?_) fun e => ?_ <;> rw [bt] at e <;> rw [sp, e]
      · rw [if_pos rfl, BitVec.shiftRight_add]
        exact move_rel h hc (Nat.pow_le_pow_right (n := 2) (by decide) (show t ≤ 6 by omega)) ih
      · exact ih
    · rw [Nat.eq_of_beq_eq_true z, Nat.zero_testBit] at bt
      rw [sp, ← bt]; exact ih

end
end NistP.Word.Lanes
