-- Split by tools-kernel/intree.py.
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.P384Sve.Sides
import NistP.Cores.P384Neon.RowsData
import NistP.Models.P384Sve.Progs
import NistP.Kernel.Cert
/-!
# P-384 in SVE lanes: the recoding of the scalar and the choice of the 64 rows of [k]P

A row holds `3 x`, and `9 n` or the complement of its limbs, which the sign makes up to the negative.
-/
set_option exponentiation.threshold 800
set_option maxRecDepth 4000
namespace NistP.Cores.P384Sve
open Isa NistP.Word Isa.Word NistP.Arith NistP.Shell NistP.Cores.P384Adx NistP.Cores.A64P384 NistP.Models.P384Sve
open NistP.Arith.Lanes (noSide)
open NistP.Cores.P384Neon (place digitAt digitAt_val scalar_in)

valued digitsOut : Side := { words := [(6, ⟨-1, 0⟩)], sums := [canon 0], elems := [limbs 64 0 6, [(6, -1)]] }

def Digits (a b : List (ZMod params384.p)) : Prop :=
  let k := (a.getD 0 0).val
  (0 < k ∧ k < params384.n) ∧ (b.getD 0 0).val = (Models.P384Ifma128.recode k).1 >>> 1 + 2 ^ 383 ∧
    b.getD 1 0 = if (Models.P384Ifma128.recode k).2 then 1 else 0

theorem recode_meets (F : Calls) : Meets params384.p (baseIn params384.n fmt384) digitsOut (A64P384.recodeFn.eval F) Digits := by
  intro x hx
  obtain ⟨hk, ea⟩ := scalar_in hx
  obtain ⟨e1, e6⟩ := A64P384.recode_words F x hk.2
  have er : Models.Portable.recode params384.n (wv (sub x 0 6)) = Models.P384Ifma128.recode (wv (sub x 0 6)) :=
    (ite_eq_left (by decide +kernel)).trans (by rw [show badScalar params384.n 6 = params384.n - 102 by decide +kernel]; rfl)
  have le : (Models.P384Ifma128.recode (wv (sub x 0 6))).1 ≤ params384.n + 102 := by
    have := makeOdd_le hk.2
    have : 102 < params384.n := by decide +kernel
    unfold Models.P384Ifma128.recode avoid
    split
    · simp only; omega
    · assumption
  rw [er] at e1 e6
  unfold Digits
  dsimp only
  rw [ea]
  generalize Models.P384Ifma128.recode (wv (sub x 0 6)) = K at e1 e6 le
  generalize A64P384.recodeFn.eval F x = y at e1 e6
  have eK : (limbs 64 0 6).val digitsOut.words y = (K.1 >>> 1 + 2 ^ 383 : Nat) := by
    rw [limbs_val _ (by decide) (by decide), Nat.shiftRight_eq_div_pow]; exact congrArg _ e1
  have hl : K.1 >>> 1 + 2 ^ 383 < params384.p := by
    have : (params384.n + 102) / 2 + 2 ^ 383 < params384.p := by decide +kernel
    rw [Nat.shiftRight_eq_div_pow]; omega
  have i6 : digitsOut.words.int y 6 = if K.2 then -1 else 0 := by
    rw [Ranges.int_lt _ _ (by decide)]; change dec (-1) (y.getD 6 0) = _; rw [e6]; cases K.2 <;> rfl
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, hk, ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 ha
    change digitsOut.words.int y 6 ≤ 0; rw [i6]; split <;> omega
  · obtain rfl := List.mem_singleton.1 ha
    rw [canon, eK]; change (0 : Int) ≤ _ ∧ _ ≤ (params384.p : Int) - 1; omega
  · change (((limbs 64 0 6).val digitsOut.words y : Int) : ZMod params384.p).val = _
    rw [eK, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) hl]
  · change ((-1 * digitsOut.words.int y 6 + 0 : Int) : ZMod params384.p) = _
    rw [i6]; cases K.2 <;> simp

/-- Row `i` is negated for the digit bits `v`: every other row turns its sign. -/
def turns (i v : Nat) : Bool := decide (v < 32) ^^ decide (i % 2 = 1)

def limbBody (b u : Nat) : List Stmt :=
  [.sel (.n (b + 1)) ((List.range 32).map fun v => .n (6 + 8 * v + u)), .cat [⟨.n (b + 4 + 5 * u), 0, 56⟩],
    .sel (.n (b + 1)) ((List.range 32).map fun v => .n (262 + 8 * v + u)), .op .xor (.n (b + 4 + 5 * u + 2)) (.n (b + 2)) (.c 0),
    .cat [⟨.n (b + 4 + 5 * u + 3), 0, 56⟩, ⟨.n (b + 2), 0, 8⟩]]

def rowBody (i b : Nat) : List Stmt :=
  .cat ((digitAt (63 - i)).map (·.slice)) :: .sel (.n b) ((List.range 64).map fun v => .c (.ofNat 64 (slot (place v)))) ::
    .sel (.n b) ((List.range 64).map fun v => .c (A64P384.ones (turns i v))) :: .cat [⟨.n (b + 2), 0, 8⟩] :: (List.range 8).flatMap (limbBody b)

/-- The digits, 32 times `3 x`, 32 times `9 n`; row `i` is that of digit `63 - i`. -/
def select : Fn where
  nIn := 518
  body := (List.range 64).flatMap fun i => rowBody i (518 + 44 * i)
  outs := (List.range 64).flatMap fun i =>
    ((List.range 8).map fun u => .n (518 + 44 * i + 5 + 5 * u)) ++ ((List.range 8).map fun u => .n (518 + 44 * i + 8 + 5 * u)) ++ [.n (518 + 44 * i + 3)]

valued selectCases : List (List Bits × List Nat) := (List.range 64).map fun i => (digitAt (63 - i), (List.range 17).map (17 * i + ·))

theorem slot_lt {v : Nat} (h : v < 64) : slot (place v) < 32 := (by decide : ∀ v < 64, slot (place v) < 32) v h

theorem sel_at {σ : Nat → W} {f : Nat → Atom} {n k : Nat} (h : k < n) : (((List.range n).map f).getD k (.c 0)).eval σ = (f k).eval σ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem low_byte (b : Bool) : (A64P384.ones b).toNat >>> 0 % 2 ^ 8 = if b then 255 else 0 := by cases b <;> decide

theorem turned_word (a : W) (b : Bool) : (Op.eval .xor a (A64P384.ones b) 0).toNat = if b then 2 ^ 64 - 1 - a.toNat else a.toNat := by
  cases b
  · simp [A64P384.ones, Op.eval]
  · have := n_not (r := Op.eval .xor a (-1) 0) rfl rfl
    simp only [A64P384.ones, ite_true]; omega

theorem eval_out {F : Calls} {f : Fn} {x : List W} {j k : Nat} (e : f.outs[j]? = some (.n k)) : (f.eval F x).getD j 0 = f.nodes F.fn x k := by
  rw [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl

theorem limbBody_width (b u : Nat) : bodyWidth (limbBody b u) = 5 := by simp [limbBody, bodyWidth, Stmt.width]
theorem rowBody_width (i b : Nat) : bodyWidth (rowBody i b) = 44 := by simp [rowBody, limbBody, bodyWidth, Stmt.width, List.range_succ]

theorem row_sat {F : Calls} {σ : Nat → W} (h : Sat F σ select.nIn select.body) {i : Nat} (hi : i < 64) : Sat F σ (518 + 44 * i) (rowBody i (518 + 44 * i)) := by
  unfold select at h
  dsimp only at h
  have := P521Neon.sat_blocks (fun i => rowBody_width i (518 + 44 * i)) h i (by simpa using hi)
  rwa [List.getElem_range] at this

theorem digit_word {σ : Nat → W} {x : List W} {i : Nat} (hin : ∀ j, j < 518 → σ j = x.getD j 0) (hi : i < 64) :
    catNat σ ((digitAt (63 - i)).map (·.slice)) = wv (sub x 0 6) / 64 ^ (63 - i) % 64 := by
  refine Eq.trans ?_ (digitAt_val x (show 63 - i < 64 by omega))
  have h : ∀ i < 64, ((digitAt (63 - i)).map (·.slice)).all (·.src.lt 518) = true := by kernel_decide
  exact catNat_eq _ fun s hs => Atom.eval_congr hin (List.all_eq_true.1 (h i hi) s hs)

theorem cat_word {F : Calls} {σ : Nat → W} {b w : Nat} {l} (h : (Stmt.cat l).Sat F σ b) (e : catNat σ l = w) (hw : w < 64) : (σ b).toNat = w := by
  rw [show σ b = catEval σ l from h, catEval, e, BitVec.toNat_ofNat]; omega

theorem sel_word {F : Calls} {σ : Nat → W} {a b n k : Nat} {f : Nat → Atom} (h : (Stmt.sel (.n a) ((List.range n).map f)).Sat F σ b)
    (e : (σ a).toNat = k) (hk : k < n) : σ b = (f k).eval σ := by
  rw [Stmt.Sat, Atom.eval, e] at h; exact h.trans (sel_at hk)

theorem cat_one {F : Calls} {σ : Nat → W} {a b n : Nat} (h : (Stmt.cat [⟨.n a, 0, n⟩]).Sat F σ b) (hn : n ≤ 64) : (σ b).toNat = (σ a).toNat >>> 0 % 2 ^ n := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
  have := Nat.mod_lt ((σ a).toNat >>> 0) (Nat.two_pow_pos n)
  rw [Stmt.Sat] at h
  simp only [h, catEval, catNat, Atom.eval, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)

theorem cat_two {F : Calls} {σ : Nat → W} {a c b A B : Nat} (h : (Stmt.cat [⟨.n a, 0, 56⟩, ⟨.n c, 0, 8⟩]).Sat F σ b)
    (ea : (σ a).toNat = A) (ec : (σ c).toNat >>> 0 % 2 ^ 8 = B) : (σ b).toNat = A % 2 ^ 56 + 2 ^ 56 * B := by
  subst ea ec
  rw [Stmt.Sat] at h
  simp only [h, catEval, catNat, Atom.eval, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mul_zero, Nat.add_zero]; omega

theorem sat_four {F : Calls} {σ : Nat → W} {i : Nat} {a b c d : Stmt} {r} (h : Sat F σ i (a :: b :: c :: d :: r)) (w : a.width = 1 ∧ b.width = 1 ∧ c.width = 1 ∧ d.width = 1) :
    a.Sat F σ i ∧ b.Sat F σ (i + 1) ∧ c.Sat F σ (i + 2) ∧ d.Sat F σ (i + 3) ∧ Sat F σ (i + 4) r := by
  simp only [Sat, w.1, w.2.1, w.2.2.1, w.2.2.2] at h; exact h

theorem xor_word {F : Calls} {σ : Nat → W} {a c b : Nat} {x : W} {t : Bool} (h : (Stmt.op .xor (.n a) (.n c) (.c 0)).Sat F σ b) (ea : σ a = x)
    (ec : σ c = A64P384.ones t) : (σ b).toNat = if t then 2 ^ 64 - 1 - x.toNat else x.toNat := by
  simp only [Stmt.Sat, Atom.eval, ea, ec] at h
  rw [h]; exact turned_word x t

theorem sat_head {F : Calls} {σ : Nat → W} {i : Nat} {a : Stmt} {r} (h : Sat F σ i (a :: r)) : a.Sat F σ i := h.1

theorem select_words (F : Calls) (x : List W) {i w : Nat} (hi : i < 64) (ew : wv (sub x 0 6) / 64 ^ (63 - i) % 64 = w) :
    ((select.eval F x).getD (17 * i + 16) 0).toNat = (if turns i w then 255 else 0) ∧ ∀ u < 8,
      ((select.eval F x).getD (17 * i + u) 0).toNat = (x.getD (6 + 8 * slot (place w) + u) 0).toNat % 2 ^ 56 ∧
      ((select.eval F x).getD (17 * i + 8 + u) 0).toNat = (if turns i w then 2 ^ 64 - 1 - (x.getD (262 + 8 * slot (place w) + u) 0).toNat
        else (x.getD (262 + 8 * slot (place w) + u) 0).toNat) % 2 ^ 56 + 2 ^ 56 * if turns i w then 255 else 0 := by
  have hw : w < 64 := ew ▸ Nat.mod_lt _ (by decide)
  have hs := select.nodes_sat F x (by kernel_decide)
  have hin : ∀ j, j < 518 → _ := select.nodes_in F x
  have o : ∀ i < 64, select.outs[17 * i + 16]? = some (.n (518 + 44 * i + 3)) ∧ ∀ u < 8,
      select.outs[17 * i + u]? = some (.n (518 + 44 * i + 4 + 5 * u + 1)) ∧ select.outs[17 * i + 8 + u]? = some (.n (518 + 44 * i + 4 + 5 * u + 4)) := by kernel_decide
  have out : ∀ j k, select.outs[j]? = some (.n k) → (select.eval F x).getD j 0 = select.nodes F.fn x k := fun j k e => eval_out e
  generalize select.nodes F.fn x = σ at hs hin out
  generalize select.eval F x = y at out
  have hb := row_sat hs hi
  clear hs
  have ⟨o1, o2⟩ := o i hi
  generalize 518 + 44 * i = b at hb o1 o2
  unfold rowBody at hb
  obtain ⟨h0, h1, h2, h3, hr⟩ := sat_four hb ⟨rfl, rfl, rfl, rfl⟩
  clear hb
  have e0 : (σ b).toNat = w := cat_word h0 ((digit_word hin hi).trans ew) hw
  have sl := slot_lt hw
  have e1 : (σ (b + 1)).toNat = slot (place w) := by rw [sel_word h1 e0 hw, Atom.eval, BitVec.toNat_ofNat]; omega
  have e2 : σ (b + 2) = A64P384.ones (turns i w) := by rw [sel_word h2 e0 hw, Atom.eval]
  have lb := low_byte (turns i w)
  refine ⟨by rw [out _ _ o1, cat_one h3 (by decide), e2, lb], fun u hu => ?_⟩
  have ha := P521Neon.sat_blocks (limbBody_width b) hr u (by simpa using hu)
  rw [List.getElem_range, limbBody] at ha
  rw [out _ _ (o2 u hu).1, out _ _ (o2 u hu).2, ← hin _ (show 6 + 8 * slot (place w) + u < 518 by omega), ← hin _ (show 262 + 8 * slot (place w) + u < 518 by omega)]
  generalize b + 4 + 5 * u = c at ha ⊢
  obtain ⟨a0, a1, a2, a3, a4⟩ := sat_four ha ⟨rfl, rfl, rfl, rfl⟩
  have f1 := cat_one a1 (by decide)
  rw [sel_word a0 e1 sl, Atom.eval, Nat.shiftRight_zero] at f1
  have l2 : (σ (b + 2)).toNat >>> 0 % 2 ^ 8 = if turns i w then 255 else 0 := by rw [e2]; exact lb
  have s2 : σ (c + 2) = σ (262 + 8 * slot (place w) + u) := by rw [sel_word a2 e1 sl, Atom.eval]
  have f2 := cat_two (sat_head a4) (xor_word a3 s2 e2) l2
  exact ⟨f1, f2⟩

/-- The number that the limbs `a` stand for. -/
def total (a : Nat → Int) : Int := ((List.range 8).map fun i => 2 ^ (48 * i) * a i).sum
valued allOnes : Int := total fun _ => 1

theorem total_val (rs : Ranges) (y : List W) (s : Nat) : (limbs 48 s 8).val rs y = total fun i => rs.int y (s + i) := by
  simp [limbs, total, List.range_succ, Fe.val]

theorem total_congr {a b : Nat → Int} (h : ∀ i < 8, a i = b i) : total a = total b :=
  congrArg List.sum (List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)])

theorem total_not (a : Nat → Int) : total (fun i => -1 - a i) = -total a - allOnes := by
  simp only [allOnes, total, List.range_succ]; simp; ring

valued pickIn : Side := side (List.replicate 32 (span 0 3) ++ List.replicate 32 (span 0 9)) 6 { noSide with sums := [canon 0], elems := [limbs 64 0 6] }
valued pickOut : Side := side (List.replicate 64 row).flatten

def Picks (a b : List (ZMod params384.p)) : Prop :=
  ∀ i < 64, let w := (a.getD 0 0).val / 64 ^ (63 - i) % 64
    b.getD (3 * i) 0 = a.getD (1 + slot (place w)) 0 ∧ b.getD (3 * i + 2) 0 = (if turns i w then 1 else 0) ∧
      b.getD (3 * i + 1) 0 + allOnes * b.getD (3 * i + 2) 0 = if turns i w then -a.getD (33 + slot (place w)) 0 else a.getD (33 + slot (place w)) 0

theorem res_at {d : Side} {j e} (h : d.elems[j]? = some e) (y : List W) : (d.res params384.p y).getD j 0 = (e.val d.words y : Int) := by
  simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some]

theorem pick_meets (F : Calls) : Meets params384.p pickIn pickOut (select.eval F) Picks := by
  intro x hx
  have gi : ∀ j < 32, ∀ u < 8, ((6 + 8 * j + u, ⟨0, 3 * most⟩) ∈ pickIn.words ∧ pickIn.words.get (6 + 8 * j + u) = ⟨0, 3 * most⟩) ∧
      (262 + 8 * j + u, ⟨0, 9 * most⟩) ∈ pickIn.words ∧ pickIn.words.get (262 + 8 * j + u) = ⟨0, 9 * most⟩ := by kernel_decide
  have go : ∀ i < 64, pickOut.words.get (17 * i + 16) = ⟨0, 255⟩ ∧ ∀ u < 8,
      pickOut.words.get (17 * i + u) = ⟨0, 3 * most⟩ ∧ pickOut.words.get (17 * i + 8 + u) = ⟨-9 * most - 1, 9 * most⟩ := by kernel_decide
  have ei : ∀ j < 32, pickIn.elems[1 + j]? = some (limbs 48 (6 + 8 * j) 8) ∧ pickIn.elems[33 + j]? = some (limbs 48 (262 + 8 * j) 8) := by kernel_decide
  have eo : ∀ i < 64, pickOut.elems[3 * i]? = some (limbs 48 (17 * i) 8) ∧ pickOut.elems[3 * i + 1]? = some (limbs 48 (17 * i + 8) 8) ∧
      pickOut.elems[3 * i + 2]? = some [(17 * i + 16, inv255)] := by kernel_decide
  have all : (∀ e ∈ pickOut.words, e.1 < 17 * 64) ∧ pickOut.sums = [] ∧ pickOut.rels = [] ∧ ∀ e ∈ pickOut.dvds, ∃ i < 64, e = (.var (17 * i + 16), 255) := by kernel_decide
  have e0 : (limbs 64 0 6).val pickIn.words x = (wv (sub x 0 6) : Nat) := limbs_val x (by decide) (by kernel_decide)
  have lt0 : wv (sub x 0 6) < params384.p := by
    have := (hx.2.1 (canon 0) (by kernel_decide)).2
    rw [canon, e0] at this
    change ((wv (sub x 0 6) : Nat) : Int) ≤ (params384.p : Nat) - 1 at this
    omega
  have ea : ((pickIn.res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
    rw [res_at (e := limbs 64 0 6) (by kernel_decide), e0, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) lt0]
  have key : ∀ i < 64, ∀ w, wv (sub x 0 6) / 64 ^ (63 - i) % 64 = w →
      pickOut.words.int (select.eval F x) (17 * i + 16) = (if turns i w then 255 else 0) ∧ ∀ u < 8,
        (pickOut.words.int (select.eval F x) (17 * i + u) = pickIn.words.int x (6 + 8 * slot (place w) + u) ∧ pickIn.words.int x (6 + 8 * slot (place w) + u) ≤ 3 * most) ∧
          pickOut.words.int (select.eval F x) (17 * i + 8 + u) =
            (if turns i w then -1 - pickIn.words.int x (262 + 8 * slot (place w) + u) else pickIn.words.int x (262 + 8 * slot (place w) + u)) ∧
          0 ≤ pickIn.words.int x (262 + 8 * slot (place w) + u) ∧ pickIn.words.int x (262 + 8 * slot (place w) + u) ≤ 9 * most := by
    intro i hi w ew
    obtain ⟨s, r⟩ := select_words F x hi ew
    have sl : slot (place w) < 32 := slot_lt (ew ▸ Nat.mod_lt _ (by decide))
    have v : 2000 < vbase := by decide
    refine ⟨?_, fun u hu => ?_⟩
    · rw [Ranges.int_lt _ _ (by omega), (go i hi).1, dec, s]; cases turns i w <;> rfl
    · obtain ⟨r1, r2⟩ := r u hu
      obtain ⟨⟨m1, g1⟩, m2, g2⟩ := gi _ sl u hu
      have u1 := hx.1 _ m1
      have u2 := hx.1 _ m2
      simp only [g1, g2] at u1 u2
      rw [Ranges.int_lt _ _ (by omega)] at u1 u2
      rw [Ranges.int_lt _ _ (by omega), Ranges.int_lt _ _ (by omega), Ranges.int_lt _ _ (by omega), Ranges.int_lt _ _ (by omega), ((go i hi).2 u hu).1, ((go i hi).2 u hu).2]
      simp only [g1, g2, dec, r1, r2, most] at u1 u2 ⊢
      have := (x.getD (6 + 8 * slot (place w) + u) 0).isLt
      have := (x.getD (262 + 8 * slot (place w) + u) 0).isLt
      generalize (x.getD (6 + 8 * slot (place w) + u) 0).toNat = a at *
      generalize (x.getD (262 + 8 * slot (place w) + u) 0).toNat = b at *
      clear r1 r2 r s
      cases turns i w <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  refine ⟨⟨fun e he => ?_, fun _ h => (by rw [all.2.1] at h; cases h), fun _ h => (by rw [all.2.2.1] at h; cases h), fun e he => ?_⟩, fun i hi => ?_⟩
  · have := all.1 e he
    obtain ⟨k, r⟩ := key (e.1 / 17) (by omega) _ rfl
    obtain ⟨g, g'⟩ := go (e.1 / 17) (by omega)
    by_cases c : e.1 % 17 < 8
    · have := (r _ c).1; have g := (g' _ c).1
      rw [Nat.div_add_mod] at this g
      rw [g, this.1]; exact this.2
    · by_cases c' : e.1 % 17 < 16
      · have := (r (e.1 % 17 - 8) (by omega)).2; have g := (g' (e.1 % 17 - 8) (by omega)).2
        rw [show 17 * (e.1 / 17) + 8 + (e.1 % 17 - 8) = e.1 by omega] at this g
        rw [g, this.1]; have := this.2; have : 0 < most := by decide
        split <;> simp only <;> omega
      · rw [show 17 * (e.1 / 17) + 16 = e.1 by omega] at k g
        rw [g, k]; split <;> decide
  · obtain ⟨i, hi, rfl⟩ := all.2.2.2 e he
    change (255 : Int) ∣ pickOut.words.int _ _
    rw [(key i hi _ rfl).1]; split <;> decide
  · rw [ea]
    have sl := slot_lt (Nat.mod_lt (wv (sub x 0 6) / 64 ^ (63 - i)) (by decide : 0 < 64))
    obtain ⟨k, r⟩ := key i hi _ rfl
    dsimp only
    generalize wv (sub x 0 6) / 64 ^ (63 - i) % 64 = w at sl k r ⊢
    have sg : (pickOut.res params384.p (select.eval F x)).getD (3 * i + 2) 0 = if turns i w then 1 else 0 := by
      rw [res_at (eo i hi).2.2, Fe.val, Fe.val, k]
      have : ((inv255 * 255 - 1 : Int) : ZMod params384.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by decide +kernel)
      cases turns i w <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> push_cast at this ⊢
      · simp
      · linear_combination this
    rw [sg, res_at (eo i hi).1, res_at (eo i hi).2.1, res_at (ei _ sl).1, res_at (ei _ sl).2, total_val, total_val, total_val, total_val,
      total_congr fun u hu => (r u hu).1.1, total_congr fun u hu => (r u hu).2.1]
    refine ⟨rfl, rfl, ?_⟩
    cases turns i w <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · simp
    · rw [total_not]; push_cast; ring

end NistP.Cores.P384Sve
