import NistP.Cert.Shell.Basic
/-!
# Bits as sums modulo two

Recodings move, complement and add single bits of a number.  Each bit of a node is followed as a sum modulo two of a
constant and of bits of that number.
-/
namespace NistP.Shell
open Isa

/-- A constant plus the variables of a list. -/
structure SBit where
  c : Bool
  vs : List Nat
  deriving DecidableEq, Repr

def parity (ρ : Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: r => ρ v ^^ parity ρ r

def SBit.eval (ρ : Nat → Bool) (b : SBit) : Bool := b.c ^^ parity ρ b.vs

def toggle (v : Nat) : List Nat → List Nat
  | [] => [v]
  | u :: r => if v = u then r else if v < u then v :: u :: r else u :: toggle v r

def SBit.xor (a b : SBit) : SBit := ⟨a.c ^^ b.c, a.vs.foldr toggle b.vs⟩
def SBit.const (c : Bool) : SBit := ⟨c, []⟩
def SBit.var (v : Nat) : SBit := ⟨false, [v]⟩

/-- A product, if one factor is constant. -/
def SBit.and? (a b : SBit) : Option SBit :=
  match a, b with
  | ⟨c, []⟩, _ => some (if c then b else .const false)
  | _, ⟨c, []⟩ => some (if c then a else .const false)
  | _, _ => none

def SBit.scale (k : Bool) (a : SBit) : SBit := if k then a else .const false

/-- A function of three bits, if the third is constant and the rest is a sum. -/
def SBit.tern? (imm : Nat) (a b : SBit) : SBit → Option SBit
  | ⟨c, []⟩ =>
    let t := fun k => imm.testBit (2 * k + c.toNat)
    if (t 0 ^^ t 1 ^^ t 2 ^^ t 3) = false then
      some ((SBit.const (t 0)).xor ((a.scale (t 0 ^^ t 2)).xor (b.scale (t 0 ^^ t 1))))
    else none
  | _ => none

abbrev SWord := List SBit

def SWord.bit (s : SWord) (i : Nat) : SBit := s.getD i (.const false)
def table (n : Nat) (f : Nat → SBit) : SWord := (List.range n).map f
def table? (f : Nat → Option SBit) : Option SWord := (List.range 64).mapM f
def constW (v : Nat) : SWord := table 64 fun i => .const (v.testBit i)
def xorW (a b : SWord) : SWord := table 64 fun i => (a.bit i).xor (b.bit i)

abbrev Wires := List (Nat × SWord)

def Wires.atom (e : Wires) : Atom → Option SWord
  | .c v => some (constW v.toNat)
  | .n i => e.lookup i

def catW (e : Wires) : List Slice → Option SWord
  | [] => some []
  | s :: r => match e.atom s.src, catW e r with
    | some a, some t => some (table s.len (fun i => a.bit (s.lo + i)) ++ t)
    | _, _ => none

def andW (a b : SWord) : Option SWord := table? fun i => (a.bit i).and? (b.bit i)

def stmtW (e : Wires) : Stmt → Option SWord
  | .cat l => (catW e l).map (·.take 64)
  | .op .xor a b _ => match e.atom a, e.atom b with
    | some x, some y => some (xorW x y)
    | _, _ => none
  | .op .and a b _ => match e.atom a, e.atom b with
    | some x, some y => andW x y
    | _, _ => none
  | .op .or a b _ => match e.atom a, e.atom b with
    | some x, some y => (andW x y).map fun z => xorW (xorW x y) z
    | _, _ => none
  | .op .sub (.c z) b _ => match e.atom b with
    | some y => if z = 0 ∧ (List.range 63).all (fun i => y.bit (i + 1) == .const false) then
        some (table 64 fun _ => y.bit 0) else none
    | none => none
  | .op .sar a (.c k) _ => match e.atom a with
    | some x => if 63 ≤ k.toNat then some (table 64 fun _ => x.bit 63) else none
    | none => none
  | .op (.sext w) a _ _ => match e.atom a with
    | some x => if 0 < w ∧ w ≤ 64 then some (table 64 fun i => x.bit (min i (w - 1))) else none
    | none => none
  | .op .add (.n a) (.n b) _ => match e.atom (.n a) with
    | some x => if a = b then some ((SBit.const false :: x).take 64) else none
    | none => none
  | .op (.tern imm) a b c => match e.atom a, e.atom b, e.atom c with
    | some x, some y, some z => table? fun i => SBit.tern? imm (x.bit i) (y.bit i) (z.bit i)
    | _, _, _ => none
  | _ => none

/-! Evaluation before use, so that the kernel does not repeat it. -/

def forceN {α : Type} : Nat → (Nat → α) → α
  | 0, k => k 0
  | n + 1, k => k (n + 1)

def forceL {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | v :: r, k => forceN v fun v => forceL r fun r => k (v :: r)

def forceW {α : Type} : SWord → (SWord → α) → α
  | [], k => k []
  | ⟨true, l⟩ :: r, k => forceL l fun l => forceW r fun r => k (⟨true, l⟩ :: r)
  | ⟨false, l⟩ :: r, k => forceL l fun l => forceW r fun r => k (⟨false, l⟩ :: r)

theorem forceN_eq {α : Type} (n : Nat) (k : Nat → α) : forceN n k = k n := by cases n <;> rfl

theorem forceL_eq {α : Type} (l : List Nat) (k : List Nat → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons v r ih => simp only [forceL, forceN_eq, ih]

theorem forceW_eq {α : Type} (w : SWord) (k : SWord → α) : forceW w k = k w := by
  induction w generalizing k with
  | nil => rfl
  | cons b r ih => obtain ⟨c, l⟩ := b; cases c <;> simp only [forceW, forceL_eq, ih]

def runW : Wires → Nat → List Stmt → Wires
  | e, _, [] => e
  | e, i, s :: r => forceN (i + s.width) fun j =>
    match stmtW e s with
    | some w => forceW w fun w => runW ((i, w) :: e) j r
    | none => runW e j r

/-- The number with these bits. -/
def num (ρ : Nat → Bool) : SWord → Nat
  | [] => 0
  | b :: r => (b.eval ρ).toNat + 2 * num ρ r

def sameW (a b : SWord) : Bool := b.length ≤ 64 && (List.range 64).all fun i => a.bit i == b.bit i

/-- The atoms have the expected bits. -/
def expects (e : Wires) : List Atom → List SWord → Bool
  | a :: r, w :: t => (match e.atom a with | some x => sameW x w | none => false) && expects e r t
  | [], [] => true
  | _, _ => false

variable {ρ : Nat → Bool} {σ : Nat → W}

theorem parity_toggle (v : Nat) (l : List Nat) : parity ρ (toggle v l) = (ρ v ^^ parity ρ l) := by
  induction l with
  | nil => rfl
  | cons u r ih =>
    unfold toggle
    split
    · next h => subst h; simp [parity]
    · split
      · rfl
      · simp only [parity, ih]; cases ρ u <;> cases ρ v <;> simp

theorem SBit.eval_xor (a b : SBit) : (a.xor b).eval ρ = (a.eval ρ ^^ b.eval ρ) := by
  have : ∀ l : List Nat, parity ρ (l.foldr toggle b.vs) = (parity ρ l ^^ parity ρ b.vs) := by
    intro l; induction l with
    | nil => simp [parity]
    | cons v l ih => simp only [List.foldr, parity_toggle, ih, parity, Bool.xor_assoc]
  simp only [SBit.eval, SBit.xor, this]
  cases a.c <;> cases b.c <;> cases parity ρ a.vs <;> cases parity ρ b.vs <;> rfl

@[simp] theorem SBit.eval_const (c : Bool) : (SBit.const c).eval ρ = c := by simp [SBit.eval, SBit.const, parity]
@[simp] theorem SBit.eval_var (v : Nat) : (SBit.var v).eval ρ = ρ v := by simp [SBit.eval, SBit.var, parity]

theorem SBit.eval_and {a b r : SBit} (h : a.and? b = some r) : r.eval ρ = (a.eval ρ && b.eval ρ) := by
  unfold SBit.and? at h
  split at h
  · next c => cases h; cases c <;> simp [SBit.eval, parity, SBit.const]
  · next c _ => cases h; cases c <;> simp [SBit.eval, parity, SBit.const]
  · cases h

theorem SBit.eval_tern {imm : Nat} {a b c r : SBit} (h : SBit.tern? imm a b c = some r) :
    r.eval ρ = imm.testBit (4 * (a.eval ρ).toNat + 2 * (b.eval ρ).toNat + (c.eval ρ).toNat) := by
  unfold SBit.tern? at h
  split at h
  · next k =>
    dsimp only at h
    split at h
    · next e =>
      cases h
      have sc : ∀ (k : Bool) (a : SBit), (a.scale k).eval ρ = (k && a.eval ρ) := fun k a => by cases k <;> simp [SBit.scale]
      rw [SBit.eval_xor, SBit.eval_xor, sc, sc, SBit.eval_const, show (SBit.mk k []).eval ρ = k by simp [SBit.eval, parity]]
      revert e
      cases a.eval ρ <;> cases b.eval ρ <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.reduceMul, Nat.reduceAdd] <;>
        generalize imm.testBit (0 + _) = t0 <;> generalize imm.testBit (2 + _) = t1 <;>
        generalize imm.testBit (4 + _) = t2 <;> generalize imm.testBit (6 + _) = t3 <;>
        cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> simp
    · cases h
  · cases h

theorem testBit_tern (imm : Nat) (a b c : W) {j : Nat} (hj : j < 64) : (Op.eval (.tern imm) a b c).toNat.testBit j =
    imm.testBit (4 * (a.toNat.testBit j).toNat + 2 * (b.toNat.testBit j).toNat + (c.toNat.testBit j).toNat) := by
  have t : ∀ (k : Nat) (m : W), (ternBit imm k m)[j] = (imm.testBit k && m[j]) := by
    intro k m; unfold ternBit; split <;> simp_all
  have g : ∀ w : W, w.toNat.testBit j = w[j] := fun w => (BitVec.getElem_eq_testBit_toNat w j hj).symm
  simp only [g, Op.eval, BitVec.getElem_or, t, BitVec.getElem_and, BitVec.getElem_not]
  cases a[j] <;> cases b[j] <;> cases c[j] <;> simp

theorem Nat.mul_ite_zero_or {m k n : Nat} {p : Prop} [Decidable p] (h : n = m * k) :
    m * (if p then k - 1 else 0) = if p then n - m else 0 := by
  split
  · rw [h, Nat.mul_sub, Nat.mul_one]
  · rfl

theorem testBit_sext (a b c : W) {w j : Nat} (h0 : 0 < w) (hw : w ≤ 64) (hj : j < 64) :
    (Op.eval (.sext w) a b c).toNat.testBit j = a.toNat.testBit (min j (w - 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 64 = u + 1 + d := ⟨64 - (u + 1), by omega⟩
  have p : 2 ^ 64 = 2 ^ (u + 1) * 2 ^ d := by rw [hd, Nat.pow_add]
  have lt : a.toNat % 2 ^ (u + 1) < 2 ^ (u + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have top : a.toNat.testBit u = decide (2 ^ u ≤ a.toNat % 2 ^ (u + 1)) := by
    have : a.toNat.testBit u = (a.toNat % 2 ^ (u + 1)).testBit u := by simp [Nat.testBit_mod_two_pow]
    rw [this]
    by_cases c : 2 ^ u ≤ a.toNat % 2 ^ (u + 1)
    · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt c lt]; simp [c]
    · rw [Nat.testBit_lt_two_pow (by omega)]; simp [c]
  have dpos := Nat.two_pow_pos d
  have e : (Op.eval (.sext (u + 1)) a b c).toNat =
      2 ^ (u + 1) * (if 2 ^ u ≤ a.toNat % 2 ^ (u + 1) then 2 ^ d - 1 else 0) + a.toNat % 2 ^ (u + 1) := by
    have s : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
    have le : 2 ^ (u + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
    simp only [Op.eval, W.sval, BitVec.toNat_ofInt]
    rw [Nat.mul_ite_zero_or p]
    generalize a.toNat % 2 ^ (u + 1) = v at *
    generalize 2 ^ (u + 1) = m at *
    generalize 2 ^ u = h at *
    split <;> split <;> omega
  rw [e, Nat.testBit_two_pow_mul_add _ lt, Nat.add_sub_cancel]
  split
  · next c => rw [Nat.testBit_mod_two_pow, Nat.min_eq_left (by omega)]; simp [c]
  · next c =>
    rw [Nat.min_eq_right (by omega), top]
    split
    · next t => rw [Nat.testBit_two_pow_sub_one]; simp only [t, decide_true, decide_eq_true_eq]; omega
    · next t => simp [t]

theorem bit_table (n : Nat) (f : Nat → SBit) (i : Nat) : (table n f).bit i = if i < n then f i else .const false := by
  simp only [SWord.bit, table, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem bit_append (a b : SWord) (i : Nat) : (a ++ b).bit i = if i < a.length then a.bit i else b.bit (i - a.length) := by
  simp only [SWord.bit, List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl

theorem mapM_some {f : Nat → Option SBit} : ∀ {l : List Nat} {s : SWord}, l.mapM f = some s →
    s.length = l.length ∧ ∀ i, i < l.length → f (l.getD i 0) = some (s.bit i)
  | [], s, h => by cases h; simp
  | a :: l, s, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some x =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some t =>
        obtain rfl : x :: t = s := by simpa [ha, hl] using h
        obtain ⟨h1, h2⟩ := mapM_some hl
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => exact ha
        | succ i => exact h2 i (by simpa using hi)

/-- The word has these bits. -/
def HasBits (ρ : Nat → Bool) (w : W) (s : SWord) : Prop := ∀ i, i < 64 → w.toNat.testBit i = (s.bit i).eval ρ

def Good (ρ : Nat → Bool) (σ : Nat → W) (e : Wires) : Prop := ∀ p ∈ e, HasBits ρ (σ p.1) p.2

theorem hasBits_const (v : W) : HasBits ρ v (constW v.toNat) := fun i hi => by
  simp [constW, bit_table, hi]

theorem Good.atom {e : Wires} (g : Good ρ σ e) {a : Atom} {s : SWord} (h : e.atom a = some s) :
    HasBits ρ (a.eval σ) s := by
  cases a with
  | c v => cases h; exact hasBits_const v
  | n i =>
    obtain ⟨l, t, rfl, -⟩ := List.lookup_eq_some_iff.1 h
    exact g (i, s) (by simp)

theorem high_bit (w : W) {i : Nat} (h : 64 ≤ i) : w.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) h))

/-- All lists of bits in use have at most 64 entries. -/
def Short (e : Wires) : Prop := ∀ p ∈ e, p.2.length ≤ 64

theorem Short.atom {e : Wires} (g : Short e) {a : Atom} {s : SWord} (h : e.atom a = some s) : s.length ≤ 64 := by
  cases a with
  | c v => cases h; simp [constW, table]
  | n i =>
    obtain ⟨l, t, rfl, -⟩ := List.lookup_eq_some_iff.1 h
    exact g (i, s) (by simp)

theorem HasBits.all {w : W} {s : SWord} (h : HasBits ρ w s) (hs : s.length ≤ 64) (i : Nat) :
    w.toNat.testBit i = (s.bit i).eval ρ := by
  by_cases hi : i < 64
  · exact h i hi
  · rw [high_bit w (by omega), SWord.bit, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem catW_sound {e : Wires} (g : Good ρ σ e) (k : Short e) : ∀ {l : List Slice} {s : SWord}, catW e l = some s →
    ∀ i, (catNat σ l).testBit i = (s.bit i).eval ρ
  | [], s, h, i => by cases h; simp [catNat, SWord.bit]
  | x :: r, s, h, i => by
    unfold catW at h
    split at h
    · next a t ha ht =>
      cases h
      have ih := catW_sound g k ht
      rw [catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
      have hl : (table x.len fun i => a.bit (x.lo + i)).length = x.len := by simp [table]
      split
      · next hi =>
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, (g.atom ha).all (k.atom ha), bit_append, hl, bit_table]
        simp [hi]
      · next hi => rw [ih, bit_append, hl, ite_eq_right hi]
    · cases h

theorem xorW_sound {a b : W} {x y : SWord} (ha : HasBits ρ a x) (hb : HasBits ρ b y) : HasBits ρ (a ^^^ b) (xorW x y) :=
  fun i hi => by
    rw [BitVec.toNat_xor, Nat.testBit_xor, ha i hi, hb i hi, xorW, bit_table, ite_eq_left hi, SBit.eval_xor]

theorem andW_sound {a b : W} {x y z : SWord} (ha : HasBits ρ a x) (hb : HasBits ρ b y) (h : andW x y = some z) :
    HasBits ρ (a &&& b) z ∧ z.length ≤ 64 := by
  obtain ⟨h1, h2⟩ := mapM_some h
  refine ⟨fun i hi => ?_, by simp at h1; omega⟩
  have := h2 i (by simpa using hi)
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hi] at this
  rw [BitVec.toNat_and, Nat.testBit_and, ha i hi, hb i hi, SBit.eval_and this]; rfl

theorem stmtW_sound {F : Calls} {e : Wires} (g : Good ρ σ e) (k : Short e) {s : Stmt} {w : SWord} {i : Nat}
    (h : stmtW e s = some w) (hs : s.Sat F σ i) : HasBits ρ (σ i) w ∧ w.length ≤ 64 := by
  have lx : ∀ x y, (xorW x y).length ≤ 64 := fun _ _ => by simp [xorW, table]
  unfold stmtW at h
  split at h
  · next l =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun j hj => ?_, by simp; omega⟩
    rw [show σ i = catEval σ l from hs, catEval, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, catW_sound g k ht]
    simp [SWord.bit, hj]
  · split at h
    · next x y hx hy => cases h; exact ⟨(show σ i = _ from hs) ▸ xorW_sound (g.atom hx) (g.atom hy), lx _ _⟩
    · cases h
  · split at h
    · next x y hx hy => exact (show σ i = _ from hs) ▸ andW_sound (g.atom hx) (g.atom hy) h
    · cases h
  · split at h
    · next a b _ _ _ x y hx hy =>
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have := xorW_sound (xorW_sound (g.atom hx) (g.atom hy)) (andW_sound (g.atom hx) (g.atom hy) hz).1
      refine ⟨?_, lx _ _⟩
      have e : σ i = a.eval σ ^^^ b.eval σ ^^^ (a.eval σ &&& b.eval σ) := by
        rw [show σ i = a.eval σ ||| b.eval σ from hs]
        ext j hj; simp; cases (a.eval σ)[j] <;> cases (b.eval σ)[j] <;> rfl
      exact e ▸ this
    · cases h
  · split at h
    · next z b _ _ y hy =>
      split at h
      · next c =>
        cases h
        obtain ⟨rfl, c⟩ := c
        have hb := g.atom hy
        refine ⟨fun j hj => ?_, by simp [table]⟩
        rw [bit_table, ite_eq_left hj, ← hb 0 (by decide), show σ i = 0 - b.eval σ from hs]
        have : (b.eval σ).toNat = ((b.eval σ).toNat.testBit 0).toNat := by
          apply Nat.eq_of_testBit_eq
          intro t
          cases t with
          | zero => cases (b.eval σ).toNat.testBit 0 <;> rfl
          | succ t =>
            rw [show (Bool.toNat _).testBit (t + 1) = false by cases (b.eval σ).toNat.testBit 0 <;> simp [Nat.testBit_succ]]
            by_cases ht : t < 63
            · rw [hb _ (by omega), beq_iff_eq.1 (List.all_eq_true.1 c t (by simpa using ht))]; simp
            · exact high_bit _ (by omega)
        cases hc : (b.eval σ).toNat.testBit 0 <;> rw [hc] at this
        · rw [zero_of this]; simp
        · rw [show b.eval σ = 1 from BitVec.eq_of_toNat_eq this,
            show ((0 : W) - 1).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hj
      · cases h
    · cases h
  · split at h
    · next a k _ _ x hx =>
      split at h
      · next c =>
        cases h
        refine ⟨fun j hj => ?_, by simp [table]⟩
        rw [bit_table, ite_eq_left hj, ← g.atom hx 63 (by decide), n_sar63 (show σ i = _ from hs) c]
        have := (a.eval σ).isLt
        rw [Nat.testBit_eq_decide_div_mod_eq (i := 63)]
        by_cases t : (a.eval σ).toNat / 9223372036854775808 = 0
        · simp [t]
        · rw [show (a.eval σ).toNat / 9223372036854775808 = 1 by omega, Nat.mul_one,
            show 18446744073709551615 = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
          simp only [hj, decide_true]
      · cases h
    · cases h
  · split at h
    · next x hx =>
      split at h
      · next c =>
        cases h
        refine ⟨fun j hj => ?_, by simp [table]⟩
        rw [bit_table, ite_eq_left hj, show σ i = _ from hs, testBit_sext _ _ _ c.1 c.2 hj, g.atom hx _ (by omega)]
      · cases h
    · cases h
  · split at h
    · next a b _ _ x hx =>
      split at h
      · next c =>
        cases h; subst c
        refine ⟨fun j hj => ?_, by simp; omega⟩
        have e : (σ i).toNat = (σ a).toNat * 2 ^ 1 % 2 ^ 64 := by
          rw [show σ i = σ a + σ a from hs, BitVec.toNat_add]; omega
        rw [e, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
        cases j with
        | zero => simp [SWord.bit]
        | succ j =>
          have := g.atom hx j (by omega)
          simp only [Atom.eval] at this
          simp [this, SWord.bit, hj, show j < 63 by omega]
      · cases h
    · cases h
  · split at h
    · next x y z hx hy hz =>
      obtain ⟨h1, h2⟩ := mapM_some h
      refine ⟨fun j hj => ?_, by simp at h1; omega⟩
      have := h2 j (by simpa using hj)
      rw [List.getD_eq_getElem?_getD, List.getElem?_range hj] at this
      rw [show σ i = _ from hs, testBit_tern _ _ _ _ hj, g.atom hx j hj, g.atom hy j hj, g.atom hz j hj,
        SBit.eval_tern this]; rfl
    · cases h
  · cases h

theorem runW_sound {F : Calls} : ∀ (l : List Stmt) (e : Wires) (i : Nat), Good ρ σ e → Short e → Sat F σ i l →
    Good ρ σ (runW e i l) ∧ Short (runW e i l)
  | [], _, _, g, k, _ => ⟨g, k⟩
  | s :: r, e, i, g, k, h => by
    rw [runW, forceN_eq]
    cases hw : stmtW e s with
    | none => exact runW_sound r e _ g k h.2
    | some w =>
      have := stmtW_sound g k hw h.1
      simp only [forceW_eq]
      exact runW_sound r _ _ (List.forall_mem_cons.2 ⟨this.1, g⟩) (List.forall_mem_cons.2 ⟨this.2, k⟩) h.2

theorem testBit_num (s : SWord) (i : Nat) : (num ρ s).testBit i = (s.bit i).eval ρ := by
  induction s generalizing i with
  | nil => simp [num, SWord.bit]
  | cons b r ih =>
    cases i with
    | zero => simp only [num, SWord.bit, List.getD_cons_zero, Nat.testBit_zero]; cases b.eval ρ <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show num ρ (b :: r) / 2 = num ρ r by simp only [num]; cases b.eval ρ <;> simp <;> omega, ih]
      rfl

theorem expects_sound {e : Wires} (g : Good ρ σ e) : ∀ {l : List Atom} {t : List SWord}, expects e l t = true →
    l.map (fun a => (a.eval σ).toNat) = t.map (num ρ)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: r, w :: t, h => by
    simp only [expects, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, expects_sound g h.2]
    congr 1
    have h1 := h.1
    split at h1
    · next x hx =>
      simp only [sameW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_num]
      exact HasBits.all (fun j hj => by rw [g.atom hx j hj, h1.2 j hj]) h1.1 i
    · cases h1

theorem num_xorW {a b : SWord} (ha : a.length ≤ 64) (hb : b.length ≤ 64) : num ρ (xorW a b) = num ρ a ^^^ num ρ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_num, testBit_num, testBit_num, xorW, bit_table]
  split
  · exact SBit.eval_xor _ _
  · simp [SWord.bit, List.getElem?_eq_none (show a.length ≤ i by omega), List.getElem?_eq_none (show b.length ≤ i by omega)]

theorem num_constW {v : Nat} (h : v < 2 ^ 64) : num ρ (constW v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_num, constW, bit_table]
  split
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

theorem num_same (b : SBit) : num ρ (table 64 fun _ => b) = if b.eval ρ then 18446744073709551615 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_num, bit_table]
  cases h : b.eval ρ
  · split <;> simp [h]
  · rw [ite_eq_left rfl, show 18446744073709551615 = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    split <;> simp [*]

theorem num_append (a b : SWord) : num ρ (a ++ b) = num ρ a + 2 ^ a.length * num ρ b := by
  induction a with
  | nil => simp [num]
  | cons x a ih => simp only [List.cons_append, num, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]; ac_rfl

theorem num_zeros (n : Nat) : num ρ (List.replicate n (.const false)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, num, ih]

theorem num_lt (s : SWord) : num ρ s < 2 ^ s.length := by
  induction s with
  | nil => simp [num]
  | cons b r ih => simp only [num, List.length_cons, Nat.pow_succ]; cases b.eval ρ <;> simp <;> omega

/-- The nodes from `o` on hold the words `j, j + 1, ..` of the number whose bits are the variables. -/
def wordWires : Nat → Nat → Nat → Wires
  | _, _, 0 => []
  | o, j, k + 1 => (o, table 64 fun i => .var (64 * j + i)) :: wordWires (o + 1) (j + 1) k

theorem wordWires_short (o j k : Nat) : Short (wordWires o j k) := by
  induction k generalizing o j with
  | zero => exact fun _ h => nomatch h
  | succ k ih => exact List.forall_mem_cons.2 ⟨by simp [table], ih _ _⟩

theorem wordWires_good (o j k : Nat) (h : ∀ i, ρ (64 * j + i) = (wv (seg σ o k)).testBit i) :
    Good ρ σ (wordWires o j k) := by
  induction k generalizing o j with
  | zero => exact fun _ h => nomatch h
  | succ k ih =>
    have e : ∀ i, ρ (64 * j + i) = if i < 64 then (σ o).toNat.testBit i else (wv (seg σ (o + 1) k)).testBit (i - 64) := by
      intro i
      rw [h, seg, wv, val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (σ o).isLt]
    refine List.forall_mem_cons.2 ⟨fun i hi => ?_, ih _ _ fun i => ?_⟩
    · rw [bit_table, ite_eq_left hi, SBit.eval_var, e, ite_eq_left hi]
    · rw [show 64 * (j + 1) + i = 64 * j + (64 + i) by omega, e, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem Sat.take {F : Calls} : ∀ (n : Nat) {i : Nat} {l : List Stmt}, Sat F σ i l → Sat F σ i (l.take n)
  | 0, _, _, _ => trivial
  | _ + 1, _, [], _ => trivial
  | n + 1, _, _ :: _, h => ⟨h.1, Sat.take n h.2⟩

theorem Sat.drop {F : Calls} : ∀ (n : Nat) {i : Nat} {l : List Stmt}, Sat F σ i l →
    Sat F σ (i + ((l.take n).map Stmt.width).sum) (l.drop n)
  | 0, _, _, h => h
  | _ + 1, _, [], _ => trivial
  | n + 1, _, _ :: _, h => by simpa [Nat.add_assoc] using Sat.drop n h.2

/-- STATUS: if the check accepts, the named nodes are the numbers whose bits are the expected sums of bits of the
number in the `k` nodes from `o` on. -/
theorem wires_sound {F : Calls} {i o k : Nat} {body : List Stmt} {outs : List Atom} {t : List SWord}
    (c : expects (runW (wordWires o 0 k) i body) outs t = true) (h : Sat F σ i body) :
    outs.map (fun a => (a.eval σ).toNat) = t.map (num (wv (seg σ o k)).testBit) :=
  expects_sound (runW_sound body _ i (wordWires_good o 0 k fun _ => by simp) (wordWires_short _ _ _) h).1 c

/-- The listed nodes hold the words `j, j + 1, ..` of the number whose bits are the variables. -/
def listWires : List Nat → Nat → Wires
  | [], _ => []
  | o :: r, j => (o, table 64 fun i => .var (64 * j + i)) :: listWires r (j + 1)

theorem listWires_short (l : List Nat) (j : Nat) : Short (listWires l j) := by
  induction l generalizing j with
  | nil => exact fun _ h => nomatch h
  | cons o r ih => exact List.forall_mem_cons.2 ⟨by simp [table], ih _⟩

theorem listWires_good (l : List Nat) (j : Nat) (h : ∀ i, ρ (64 * j + i) = (wv (l.map σ)).testBit i) :
    Good ρ σ (listWires l j) := by
  induction l generalizing j with
  | nil => exact fun _ h => nomatch h
  | cons o r ih =>
    have e : ∀ i, ρ (64 * j + i) = if i < 64 then (σ o).toNat.testBit i else (wv (r.map σ)).testBit (i - 64) := by
      intro i
      rw [h, List.map_cons, wv, val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (σ o).isLt]
    refine List.forall_mem_cons.2 ⟨fun i hi => ?_, ih _ fun i => ?_⟩
    · rw [bit_table, ite_eq_left hi, SBit.eval_var, e, ite_eq_left hi]
    · rw [show 64 * (j + 1) + i = 64 * j + (64 + i) by omega, e, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- STATUS: the same for a number whose words are any listed nodes. -/
theorem wires_sound_list {F : Calls} {i : Nat} {l : List Nat} {body : List Stmt} {outs : List Atom} {t : List SWord}
    (c : expects (runW (listWires l 0) i body) outs t = true) (h : Sat F σ i body) :
    outs.map (fun a => (a.eval σ).toNat) = t.map (num (wv (l.map σ)).testBit) :=
  expects_sound (runW_sound body _ i (listWires_good l 0 fun _ => by simp) (listWires_short _ _) h).1 c

theorem getD_toNat {l : List Atom} {t : List Nat} (h : l.map (fun a : Atom => (a.eval σ).toNat) = t) (q : Nat) :
    ((l.map fun a : Atom => a.eval σ).getD q 0).toNat = t.getD q 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases l[q]? <;> rfl

end NistP.Shell
