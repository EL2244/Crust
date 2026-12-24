import NistP.Routines.Doubles.FrontCheck
import NistP.Cores.P521Avx512f.FrontCases
import NistP.Cores.P384Avx2.Recode
import NistP.Models.P384Avx2.Model
/-! # P-384 in doubles: the signs and the look-ups by public digits -/
set_option exponentiation.threshold 400
set_option maxHeartbeats 400000
namespace NistP.Routines.Doubles
open Isa NistP.Arith NistP.Word Isa.Word NistP.Arith.Glue NistP.Cores.P384Avx2 NistP.Models.P384Avx2
open NistP.Cores.P521Avx512f (placeBits casesOk consts fix_val casesOk_sound consts_eval lookup_map testBit_bitsAt)

abbrev K := ZMod params384.p

/-- The first six elements are the words of `s`. -/
def Spell (a : List K) (s : ℕ) : Prop := s < 2 ^ 384 ∧ ∀ i < 6, a.getD i 0 = (wordOf s i : K)

theorem kOf_lt (x : List W) : kOf x < 2 ^ 384 := kOf_eq x ▸ six_lt ..

theorem Spell.unique {a s t} (h : Spell a s) (k : Spell a t) : s = t := Nat.eq_of_testBit_eq fun j => by
  by_cases c : j < 384
  · have e := congrArg ZMod.val ((h.2 (j / 64) (by omega)).symm.trans (k.2 _ (by omega)))
    rw [wordOf, wordOf, val_word (Nat.mod_lt _ (by decide)), val_word (Nat.mod_lt _ (by decide))] at e
    have := congrArg (·.testBit (j % 64)) e
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod] at this
    simpa [Nat.mod_lt] using this
  · have : 2 ^ 384 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (h.1.trans_le this), Nat.testBit_lt_two_pow (k.1.trans_le this)]

theorem spell_words (x : List W) : Spell ((wordSide 6).res params384.p x) (kOf x) :=
  ⟨kOf_lt x, fun i hi => by rw [wordSide_val (by decide) hi, wordOf_kOf x hi]⟩

theorem words_free (x : List W) : (wordSide 6).InRange x := by simp [Side.InRange, wordSide]

theorem bit_kOf (x : List W) {j : ℕ} (h : j < 384) : (wordsVal x).testBit j = (kOf x).testBit j := by
  rw [kOf, testBit_wordsVal, testBit_wordsVal]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (show j / 64 < 6 by omega)]

/-! ## Signs -/

/-- STATUS: the signs of [k]G are those of `k + offset`. -/
theorem addk_meets {g : Fn} (h : sameFn .nil 0 g addPlain = true) (F : Calls) :
    Meets params384.p kSide (wordSide 6) (g.eval F) fun a b => Spell b ((a.getD 0 0).val + offset) := fun x hx => by
  obtain ⟨-, h2, h3⟩ := kSide_val hx
  beta_reduce
  rw [h3, sameFn_sound (Inlines.nil F) h, ← addPlain_val F h2]
  exact ⟨words_free _, spell_words _⟩

theorem halfSum_val (F : Calls) (c : ℕ → W) (x : List W) : kOf ((halfSum c).eval F x) = (kOf x + six c 0 1 2 3 4 5) / 2 := by
  have hs := (halfSum c).nodes_sat F x (by rfl)
  rw [kOf_nodes F (halfSum c) rfl x, kOf_eq]
  simp only [six, Fn.eval, show (halfSum c).outs = [.n 19, .n 20, .n 21, .n 22, .n 23, .n 24] from rfl, List.map, List.getD_cons_succ, List.getD_cons_zero, Atom.eval]
  generalize (halfSum c).nodes F.fn x = σ at hs
  simp only [halfSum, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, add_adc] at hs
  obtain ⟨a0, c0, a1, c1, a2, c2, a3, c3, a4, c4, a5, c5, t, s0, s1, s2, s3, s4, s5, -⟩ := hs
  have e0 := adc_eq (σ 0) (c 0) 0
  have e1 := adc_eq (σ 1) (c 1) (σ 7)
  have e2 := adc_eq (σ 2) (c 2) (σ 9)
  have e3 := adc_eq (σ 3) (c 3) (σ 11)
  have e4 := adc_eq (σ 4) (c 4) (σ 13)
  have e5 := adc_eq (σ 5) (c 5) (σ 15)
  have e6 := sbb_eq 0 0 (σ 17)
  rw [← a0, ← c0] at e0; rw [← a1, ← c1] at e1; rw [← a2, ← c2] at e2; rw [← a3, ← c3] at e3; rw [← a4, ← c4] at e4; rw [← a5, ← c5] at e5; rw [← t] at e6
  rw [carry_mod e0.2] at e1; rw [carry_mod e1.2] at e2; rw [carry_mod e2.2] at e3; rw [carry_mod e3.2] at e4; rw [carry_mod e4.2] at e5; rw [carry_mod e5.2] at e6
  have u : (σ 18).toNat % 2 = (σ 17).toNat := by
    have := e5.2; have := e6.1; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at this; omega
  replace e0 := e0.1; replace e1 := e1.1; replace e2 := e2.1; replace e3 := e3.1; replace e4 := e4.1; replace e5 := e5.1
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero] at e0
  have sum : (σ 0).toNat + 2 ^ 64 * (σ 1).toNat + 2 ^ 128 * (σ 2).toNat + 2 ^ 192 * (σ 3).toNat + 2 ^ 256 * (σ 4).toNat + 2 ^ 320 * (σ 5).toNat +
      ((c 0).toNat + 2 ^ 64 * (c 1).toNat + 2 ^ 128 * (c 2).toNat + 2 ^ 192 * (c 3).toNat + 2 ^ 256 * (c 4).toNat + 2 ^ 320 * (c 5).toNat) =
      six σ 6 8 10 12 14 16 + 2 ^ 384 * (σ 17).toNat := by simp only [six]; clear u e6; omega
  simp only [sum, six, s0, s1, s2, s3, s4, s5, half_eq, Atom.eval, u]
  clear sum e0 e1 e2 e3 e4 e5 e6 u
  omega

/-- STATUS: the signs of [k]P are those of k or k − n, whichever is odd. -/
theorem signs_meets {g : Fn} (e : signsOk g = true) (F : Calls) : Meets params384.p kSide (wordSide 6) (g.eval F) fun a b =>
    Spell b (((a.getD 0 0).val + 2 ^ 384 - 1 - if (a.getD 0 0).val % 2 = 1 then 0 else params384.n) / 2) := fun x hx => by
  obtain ⟨h1, h2, h3⟩ := kSide_val hx
  simp only [signsOk, Bool.and_eq_true, beq_iff_eq] at e
  have c := sameAt_sound (Inlines.nil F) (allBelow_spec e.2 _ (Cores.P521Avx512f.bitsAt_lt x [0])) x
  rw [fix_val, ← e.1, eval_idArgs, e.1] at c
  have b : Cores.P521Avx512f.bitsAt (wordsVal x) [0] = kOf x % 2 := by rw [Cores.P521Avx512f.bitsAt, Cores.P521Avx512f.bitsAt, bit_kOf x (by decide), Nat.toNat_testBit]; simp
  refine ⟨words_free _, ?_⟩
  beta_reduce
  rw [h3, c, b]
  split
  · rw [if_neg (by omega), show Fn.eval F evenSum ((idArgs 6).map (·.val x)) = _ from eval_idArgs F evenSum x,
      show kOf x + 2 ^ 384 - 1 - params384.n = kOf x + six ([0x1313e695333ad68c, 0xa7e5f24db74f5885, 0x389cb27e0bc8d220].getD · 0) 0 1 2 3 4 5 by
        rw [show six _ 0 1 2 3 4 5 = 2 ^ 384 - 1 - params384.n by decide +kernel, n_eq]; omega, ← halfSum_val F]
    exact spell_words _
  · rw [if_pos (by omega), show Fn.eval F oddSum ((idArgs 6).map (·.val x)) = _ from eval_idArgs F oddSum x,
      show kOf x + 2 ^ 384 - 1 - 0 = kOf x + six (fun _ => 0xffffffffffffffff) 0 1 2 3 4 5 by
        rw [show six _ 0 1 2 3 4 5 = 2 ^ 384 - 1 by decide +kernel]; omega, ← halfSum_val F]
    exact spell_words _

/-! ## Places in doubles -/

theorem get_lane {a n k : ℕ} (h : k < 32 * n) : (laneWords a n).get (vnode 1074 (a + k)) = ⟨-unit, unit⟩ := by
  unfold Ranges.get laneWords
  rw [lookup_map (fun i => vnode 1074 (a + i)) (fun _ => (⟨-unit, unit⟩ : Rng)) _ k (List.mem_range.2 h) fun j _ e => by simp only [vnode] at e; omega]
  rfl

theorem int_lane {a n k : ℕ} (y : List W) (h : k < 32 * n) (hb : a + 32 * n ≤ vbase) : (laneWords a n).int y (vnode 1074 (a + k)) = limb (y.getD (a + k) 0) := by
  have e1 : vnode 1074 (a + k) / vbase - 1 = 1074 := by unfold vnode vbase at *; omega
  have e2 : vnode 1074 (a + k) % vbase = a + k := by unfold vnode vbase at *; omega
  rw [Ranges.int, get_lane h, vword, vext_ge (by unfold vnode; omega), e1, e2]; rfl

theorem lanes_in {a n : ℕ} (y : List W) (hb : a + 32 * n ≤ vbase) : (lanes a n).InRange y ↔ ∀ k < 32 * n, limb (y.getD (a + k) 0) ≤ unit := by
  simp only [Side.InRange, lanes, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · intro h k hk
    have := h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    rwa [int_lane y hk hb, get_lane hk] at this
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hk := List.mem_range.1 hk
    rw [int_lane y hk hb, get_lane hk]; exact h k hk

theorem val_lane {a n p l : ℕ} (y : List W) (hb : a + 32 * n ≤ vbase) (hp : p < n) (hl : l < 4) : ∀ s : List ℕ, (∀ i ∈ s, i < 8) →
    Fe.val (laneWords a n) y (s.map fun i => (vnode 1074 (a + wordAt p l i), (2 : ℤ) ^ (48 * i))) = (s.map fun i => 2 ^ (48 * i) * limb (y.getD (a + wordAt p l i) 0)).sum
  | [], _ => rfl
  | i :: s, h => by
    have := h i List.mem_cons_self
    rw [List.map_cons, Fe.val, int_lane y (by unfold wordAt; omega) hb, val_lane y hb hp hl s fun j hj => h j (List.mem_cons_of_mem _ hj), List.map_cons, List.sum_cons]

theorem lanes_elem {a n p l : ℕ} (y : List W) (hb : a + 32 * n ≤ vbase) (hp : p < n) (hl : l < 4) :
    ((lanes a n).res params384.p y).getD (a + (n * l + p)) 0 = (number fun i => y.getD (a + wordAt p l i) 0 : ℤ) := by
  have lt : n * l + p < 4 * n := by nlinarith
  have e1 : (n * l + p) % n = p := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have e2 : (n * l + p) / n = l := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, Nat.add_zero]
  rw [Side.res, Side.vals, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, lanes, List.getElem?_append_right (by simp [wordSide])]
  simp only [wordSide, List.length_map, List.length_range, Nat.add_sub_cancel_left, laneElems, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some,
    Function.comp, e1, e2]
  rw [val_lane y hb hp hl _ fun i => List.mem_range.1]; rfl

theorem spell_lanes {n : ℕ} (x : List W) : Spell ((lanes 6 n).res params384.p x) (kOf x) := ⟨kOf_lt x, fun i hi => by
  have f : ((laneWords 6 n).get i).lo = 0 := by
    unfold Ranges.get
    rw [List.lookup_eq_none_iff.2 fun p hp => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      simp only [vnode, vbase, bne_iff_ne]; omega]
    rfl
  rw [wordOf_kOf x hi, Side.res, Side.vals, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, lanes, List.getElem?_append_left (by simpa [wordSide] using hi)]
  simp [wordSide, hi, Fe.val, int_full (hi.trans (by decide)) f x]⟩

theorem limb_flip {w : W} (h : limb w ≤ unit) : limb (Op.eval .xor w 0x8000000000000000 0) = -limb w := by
  rw [show Op.eval .xor w 0x8000000000000000 0 = w ^^^ 0x8000000000000000 from rfl, Glue.xor_top]
  unfold limb unit at *
  have lo := Net.le_dec (-(2 ^ 47 + 2 ^ 41)) (f2i 1074 w)
  generalize hX : dec (-(2 ^ 47 + 2 ^ 41)) (f2i 1074 w) = X at *
  have e1 : f2i 1074 w = BitVec.ofInt 64 X := by
    apply BitVec.eq_of_toNat_eq
    have := (f2i 1074 w).isLt
    have := ofInt_toNat X
    unfold dec at hX
    omega
  rw [(isF_of_f2i e1 (by omega)).flip.f2i (by omega)]
  have := ofInt_toNat (-X)
  unfold dec
  omega

theorem number_congr {f g : ℕ → W} (h : ∀ i < 8, f i = g i) : number f = number g :=
  congrArg List.sum (List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)])

theorem number_sign {f g : ℕ → W} {s : ℤ} (h : ∀ i < 8, limb (f i) = s * limb (g i)) : number f = s * number g := by
  rw [number, number, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]; ring)

theorem point_word {y z : List W} {p l t : ℕ} (h : z = (pointAt p l).map (y.getD · 0)) (ht : t < 16) : z.getD t 0 = y.getD (wordAt (p + t / 8) l (t % 8)) 0 := by
  simp [h, pointAt, List.getD_eq_getElem?_getD, ht]

/-- STATUS: the indexes of the loads lie in their tables, whatever the arguments are. -/
theorem loads_pre {g n ps} (h : loadsOk g n ps = true) (F : Calls) (x : List W) : g.Pre F x := by
  simp only [loadsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine (ok_iff h.1.1).2 fun a ha => ?_
  obtain ⟨j, hj, e0⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := (·.eval (g.nodes F.fn x))) (List.mem_eraseDups.2 ha) : _ ∈ (assumed g).eval F x)
  have l : ((assumed g).eval F x).length = 2 * n := by rw [Fn.eval, List.length_map, h.1.2]
  obtain ⟨r, h1, h2⟩ := casesOk_sound (h.2 (j / 2) (by omega)) F x
  obtain ⟨ws, hw, nz⟩ := Option.any_eq_true _ _ |>.1 h1
  have e : ws = _ := (consts_eval (σ := r.nodes F.fn x) hw).symm.trans h2
  have := List.all_eq_true.1 nz (((assumed g).eval F x).getD j 0) (by
    rw [e]; rcases Nat.mod_two_eq_zero_or_one j with c | c
    · rw [show 2 * (j / 2) = j by omega]; simp
    · rw [show 2 * (j / 2) + 1 = j by omega]; simp)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, e0, bne_iff_ne] at this

/-! ## The leaves of [k]G -/

theorem index_map {x y : ℕ} {s : Bool} {f g : ℕ → Sched.Sel} : ∀ {l : List ℕ},
    (∀ i ∈ l, (f i).eval x = (g i).eval y) → Sched.index x s (l.map f) = Sched.index y s (l.map g)
  | [], _ => rfl
  | i :: l, h => by simp only [List.map_cons, Sched.index, h i List.mem_cons_self, index_map fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem cast_of_mod {a b : ℤ} (h : ((a - b) % params384.p == 0) = true) : (a : K) = (b : K) :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 (Int.dvd_of_emod_eq_zero (beq_iff_eq.1 h)))

def LeavesRel (L : Tables) (a b : List K) : Prop := ∀ s, Spell a s → ∀ l < 4, ∀ c < 2, ∀ t < 8,
  (b.getD (32 * l + 16 * c + 2 * t) 0, b.getD (32 * l + 16 * c + 2 * t + 1) 0) =
    entry (fun m i => ((((L.getD m []).getD i (0, 0)).1 : ℕ) : K)) (fun m i => ((((L.getD m []).getD i (0, 0)).2 : ℕ) : K)) s (2 * l + c) t

/-- STATUS: the look-ups give the entries of the tables that the bits of the six words name, with limbs in range, whatever the words are. -/
theorem leaves_meets {L g} (h : ∀ q < 64, leavesAt L g q = true) (F : Calls) : Meets params384.p (wordSide 6) (lanes 0 32) (g.eval F) (LeavesRel L) := by
  intro x _
  have case (q) (hq : q < 64) : let v := Cores.P521Avx512f.bitsAt (wordsVal x) (teeth q); let e := (L.getD (q / 4 % 8) []).getD (rowOf v) (0, 0)
      (∀ t < 16, limb ((g.eval F x).getD (wordAt (2 * (q / 4) + t / 8) (q % 4) (t % 8)) 0) ≤ unit) ∧
      ((number fun i => (g.eval F x).getD (wordAt (2 * (q / 4)) (q % 4) i) 0 : ℤ) : K) = ((e.1 : ℤ) : K) ∧
      ((number fun i => (g.eval F x).getD (wordAt (2 * (q / 4) + 1) (q % 4) i) 0 : ℤ) : K) = ((if v.testBit 5 then (e.2 : ℤ) else -e.2 : ℤ) : K) := by
    obtain ⟨r, h1, h2⟩ := casesOk_sound (h q hq) F x
    obtain ⟨ws, hw, ok⟩ := Option.any_eq_true _ _ |>.1 h1
    have e : ws = _ := (consts_eval (σ := r.nodes F.fn x) hw).symm.trans h2
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
    refine ⟨fun t ht => point_word e ht ▸ ok.1.1 t ht, ?_, ?_⟩
    · rw [← cast_of_mod ok.1.2, number_congr fun i hi => ?_]
      rw [point_word e (show i < 16 by omega), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
    · rw [← cast_of_mod ok.2, number_congr fun i hi => ?_]
      rw [point_word e (show 8 + i < 16 by omega), show (8 + i) / 8 = 1 by omega, show (8 + i) % 8 = i by omega]
  refine ⟨(lanes_in _ (by decide)).2 fun k hk => ?_, fun s hs l hl c hc t ht => ?_⟩
  · have := (case (4 * (k / 64) + k % 4) (by omega)).1 (k % 64 / 4) (by omega)
    rwa [show wordAt _ _ _ = 0 + k by unfold wordAt; omega] at this
  obtain rfl := hs.unique (spell_words x)
  obtain ⟨-, a1, a2⟩ := case (4 * (8 * c + t) + l) (by omega)
  have b (u) (hu : u < 6) : (Cores.P521Avx512f.bitsAt (wordsVal x) (teeth (4 * (8 * c + t) + l))).testBit u = (kOf x).testBit (48 * t + 8 * u + (2 * l + c)) := by
    rw [testBit_bitsAt _ _ u (by simpa [teeth] using hu), ← bit_kOf x (by omega)]
    simp only [teeth, List.getElem_map, List.getElem_range, show (4 * (8 * c + t) + l) / 4 % 8 = t by omega, show (4 * (8 * c + t) + l) % 4 = l by omega, show (4 * (8 * c + t) + l) / 32 = c by omega]
  generalize Cores.P521Avx512f.bitsAt (wordsVal x) (teeth (4 * (8 * c + t) + l)) = v at a1 a2 b
  simp only [show (4 * (8 * c + t) + l) / 4 = 8 * c + t by omega, show (4 * (8 * c + t) + l) % 4 = l by omega, show (8 * c + t) % 8 = t by omega] at a1 a2
  have e1 := lanes_elem (a := 0) (n := 32) (p := 2 * (8 * c + t)) (g.eval F x) (by decide) (by omega) hl
  have e2 := lanes_elem (a := 0) (n := 32) (p := 2 * (8 * c + t) + 1) (g.eval F x) (by decide) (by omega) hl
  simp only [Nat.zero_add] at e1 e2
  have tp : (top t (2 * l + c)).eval (kOf x) = v.testBit 5 := (b 5 (by omega)).symm
  have row : Sched.index (kOf x) (v.testBit 5) (low t (2 * l + c)) = rowOf v :=
    index_map fun i hi => (b i (by have := List.mem_range.1 hi; omega)).symm
  rw [show 32 * l + 16 * c + 2 * t + 1 = 32 * l + (2 * (8 * c + t) + 1) by omega, show 32 * l + 16 * c + 2 * t = 32 * l + 2 * (8 * c + t) by omega,
    e1, e2, a1, a2, entry, look, tp, row]
  split <;> simp

/-! ## The entries of [k]P -/

theorem take_eval (F : Calls) (x : List W) {j e : ℕ} (plus : Bool) (hj : j < 4) (he : e < 8) {t : ℕ} (ht : t < 16) :
    ((take j e plus).eval F x).getD t 0 = let w := x.getD (6 + wordAt (2 * e + t / 8) j (t % 8)) 0
      if t < 8 ∨ plus then w else Op.eval .xor w 0x8000000000000000 0 := by
  have lt (p i) (hp : p < 16) (hi : i < 8) : 6 + wordAt p j i < 518 := by unfold wordAt; omega
  have wf : wfBody (take j e plus).nIn (take j e plus).body = true := by
    simp only [take, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      wfBody, Stmt.atoms, Atom.lt, Stmt.width, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact decide_eq_true (by unfold wordAt; omega)
  have s := (take j e plus).nodes_sat F x wf
  have i := fun p i hp hi => (take j e plus).nodes_in F x _ (lt p i hp hi)
  unfold Fn.eval
  generalize (take j e plus).nodes F.fn x = σ at s i
  have u := fun k => i (2 * e) k (by omega)
  have v := fun k => i (2 * e + 1) k (by omega)
  simp only [take, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at s ⊢
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, -⟩ := s
  cases plus <;> interval_cases t <;>
    simp (disch := omega) only [List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte, or_false, or_true, Nat.reduceLT,
      Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.add_zero, s0, s1, s2, s3, s4, s5, s6, s7, u, v]

def PickRel (c : ℕ) (a b : List K) : Prop := ∀ s, Spell a s → ∀ l < 4, ∀ j < 4,
  [b.getD (8 * l + 2 * j) 0, b.getD (8 * l + 2 * j + 1) 0] = pick (a.drop 6) j (digit s j (4 * c + l))

/-- STATUS: the look-ups give the entries of the four tables that the digits of the six words name, for the columns `4 c` to `4 c + 3`. -/
theorem pick_meets {c g} (hc : c < 6) (h : pickOk c g = true) (F : Calls) : Meets params384.p (lanes 6 16) (lanes 0 8) (g.eval F) (PickRel c) := by
  intro x hx
  have hin := (lanes_in x (by decide)).1 hx
  simp only [pickOk, List.all_eq_true, List.mem_range] at h
  have case (j) (hj : j < 4) (l) (hl : l < 4) (t) (ht : t < 16) : let d := digit (kOf x) j (4 * c + l)
      place d < 8 ∧ limb ((g.eval F x).getD (wordAt (2 * j + t / 8) l (t % 8)) 0) =
        let w := limb (x.getD (6 + wordAt (2 * place d + t / 8) j (t % 8)) 0); if t < 8 ∨ 8 ≤ d then w else -w := by
    obtain ⟨r, h1, h2⟩ := casesOk_sound (h (4 * j + l) (by omega)) F x
    have d16 : digit (kOf x) j (4 * c + l) < 16 := by unfold digit; omega
    have b : Cores.P521Avx512f.bitsAt (wordsVal x) (places c (4 * j + l)) = digit (kOf x) j (4 * c + l) := Nat.eq_of_testBit_eq fun u => by
      by_cases hu : u < 4
      · rw [testBit_bitsAt _ _ u (by simpa [places] using hu), digit_testBit _ _ _ hu, ← bit_kOf x (by unfold digitBit; split <;> omega)]
        simp only [places, List.getElem_map, List.getElem_range, show (4 * j + l) / 4 = j by omega, show (4 * j + l) % 4 = l by omega]
      · have p : 2 ^ 4 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow ((Cores.P521Avx512f.bitsAt_lt x (places c (4 * j + l))).trans_le (by exact p)), Nat.testBit_lt_two_pow (d16.trans_le p)]
    rw [b, show (4 * j + l) / 4 = j by omega] at h1
    rw [show (4 * j + l) / 4 = j by omega, show (4 * j + l) % 4 = l by omega] at h2
    generalize digit (kOf x) j (4 * c + l) = d at *
    have pl : place d < 8 := by unfold place; split <;> omega
    refine ⟨pl, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    have e1 := sameAt_sound (Inlines.nil F) h1.2 x
    rw [← h1.1, eval_idArgs, h1.1, show Fn.eval F (take j (place d) (decide (8 ≤ d))) ((idArgs 518).map (·.val x)) = _ from eval_idArgs F (take ..) x] at e1
    rw [← point_word h2 ht, e1, take_eval F x _ hj pl ht]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · exact limb_flip (hin _ (by unfold wordAt; omega))
  refine ⟨(lanes_in _ (by decide)).2 fun k hk => ?_, fun s hs l hl j hj => ?_⟩
  · obtain ⟨pl, e⟩ := case (k / 64) (by omega) (k % 4) (by omega) (k % 64 / 4) (by omega)
    rw [show wordAt _ _ _ = 0 + k by unfold wordAt; omega] at e
    have b := hin (wordAt (2 * place (digit (kOf x) (k / 64) (4 * c + k % 4)) + k % 64 / 4 / 8) (k / 64) (k % 64 / 4 % 8)) (by unfold wordAt; omega)
    have lo := Net.le_dec (-unit) (f2i 1074 (x.getD (6 + wordAt (2 * place (digit (kOf x) (k / 64) (4 * c + k % 4)) + k % 64 / 4 / 8) (k / 64) (k % 64 / 4 % 8)) 0))
    rw [e]; unfold limb at b ⊢; dsimp only; split <;> omega
  obtain rfl := hs.unique (spell_lanes (n := 16) x)
  have pl := (case j hj l hl 0 (by omega)).1
  have k := fun t ht => (case j hj l hl t ht).2
  generalize digit (kOf x) j (4 * c + l) = d at *
  have o (e) (he : e < 2) := lanes_elem (a := 0) (n := 8) (p := 2 * j + e) (g.eval F x) (by decide) (by omega) hl
  have i (e) (he : e < 2) := lanes_elem (a := 6) (n := 16) (p := 2 * place d + e) x (by decide) (by omega) hj
  have o0 := o 0 (by omega); have o1 := o 1 (by omega); have i0 := i 0 (by omega); have i1 := i 1 (by omega)
  simp only [Nat.zero_add, Nat.add_zero] at o0 o1 i0
  have n0 : number (fun i => (g.eval F x).getD (wordAt (2 * j) l i) 0) = 1 * number fun i => x.getD (6 + wordAt (2 * place d) j i) 0 := number_sign fun i hi => by
    have := k i (by omega)
    rwa [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, if_pos (.inl hi), Nat.add_zero, Nat.add_zero, ← one_mul (limb (x.getD _ _))] at this
  have n1 : number (fun i => (g.eval F x).getD (wordAt (2 * j + 1) l i) 0) = (if 8 ≤ d then 1 else -1) * number fun i => x.getD (6 + wordAt (2 * place d + 1) j i) 0 := number_sign fun i hi => by
    have := k (8 + i) (by omega)
    rw [show (8 + i) / 8 = 1 by omega, show (8 + i) % 8 = i by omega] at this
    rw [this]; by_cases c : 8 ≤ d <;> simp [c]
  generalize (lanes 6 16).res params384.p x = A at *
  generalize (lanes 0 8).res params384.p (g.eval F x) = B at *
  have dr (m) : (A.drop 6).getD m 0 = A.getD (6 + m) 0 := by simp [List.getD_eq_getElem?_getD]
  rw [pick, dr, dr, Nat.add_assoc (8 * l), Nat.add_assoc (16 * j), o0, o1, i0, i1, n0, n1, one_mul]
  split <;> simp

end NistP.Routines.Doubles
