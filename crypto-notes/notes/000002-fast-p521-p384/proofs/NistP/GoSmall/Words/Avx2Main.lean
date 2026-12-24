import NistP.GoSmall.Words.UnitsBase
import NistP.GoSmall.Words.Avx2Checked
import NistP.GoSmall.Asm.Divide30Pass
import NistP.Inversion.CountThree
/-! # division30.go: the inversion for AVX2 -/
namespace NistP.GoSmall.Words.Avx2
open Isa NistP.Word Isa.Word NistP.Inversion NistP.GoSmall.Asm.Divide30 NistP.Cert.Inv
open Neon (pad pad_getD nodes mk op cat put bits c1 c2 c1_toNat c2_toNat upW)
open Modulus (Gives isFn isFn_sound maskFn constWords Inverse outsideCall unitsCall)
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {F : Calls}

/-- The division30 after a call: the results replace below and x, and the matrix if n is 8. -/
def after (n : ℕ) (x y : List W) : List W := (List.range 168).map fun i => if i < 80 then y.getD i 0 else if 156 ≤ i ∧ i < 156 + n then y.getD (i - 76) 0 else x.getD i 0

/-- The calls of assembly for public numbers, or for secret ones, with their functions. -/
def calls (divide : Nat → Bool → List W → List W) (update : Nat → List W → List W) (b : Bool) : List (Edge.Sym.Sum × (List W → List W)) :=
  [0, 2 ^ 29].map (fun l => (outsideCall "update30" 168 [l], fun x => after 0 x (update l x))) ++
    [43, 58].map fun n => (outsideCall "divide30" 168 [n, b.toNat], fun x => after 8 x (divide n b x))

theorem after_get {n} {x y : List W} {i} (h : i < 168) : (after n x y).getD i 0 = if i < 80 then y.getD i 0 else if 156 ≤ i ∧ i < 156 + n then y.getD (i - 76) 0 else x.getD i 0 := by
  simp [after, List.getD_eq_getElem?_getD, h]
theorem after_pad (n) (x y : List W) : pad 168 (after n x y) = after n x y := List.map_congr_left fun _ hi => after_get (List.mem_range.1 hi)
theorem after_low {n} (x y : List W) (i) (h : i < 80) : (after n x y).getD i 0 = y.getD i 0 := by rw [after_get (by omega), if_pos h]
theorem modulus_of {x y : ℕ → W} {M} (h : Modulus x 80 164 M) (e : ∀ i, 80 ≤ i ∧ i < 156 ∨ 164 ≤ i ∧ i < 168 → y i = x i) : Modulus y 80 164 M :=
  h.move (fun _ _ => e _ (by omega)) fun _ _ => e _ (by omega)
theorem after_modulus {n} {x y : List W} {M} (l : n ≤ 8) (h : Modulus (x.getD · 0) 80 164 M) : Modulus ((after n x y).getD · 0) 80 164 M :=
  modulus_of h fun i hi => by rw [after_get (by omega), if_neg (by omega), if_neg (by omega)]

def digit (v k : ℕ) : W := .ofNat 64 (if k < 18 then v / 2 ^ (30 * k) % 2 ^ 30 else 0)
theorem digit_lt (v k) : (digit v k).toNat < 2 ^ 30 := by rw [digit, BitVec.toNat_ofNat]; split <;> omega
theorem digits {x : ℕ → W} {a l v} (h : ∀ k < 19, x (a + 4 * k + l) = digit v k) (hv : v < 2 ^ 540) : number x a l = v := by
  have : ∀ n ≤ 18, num 30 (fun k => (digit v k).toInt) 0 n = (v % 2 ^ (30 * n) : ℕ) := fun n hn => by
    induction n with
    | zero => simp [num, Nat.mod_one]
    | succ n ih => rw [num, ih (by omega), small (digit_lt ..), Nat.zero_add, digit, if_pos (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ % _) (by omega), Nat.mul_succ, pow_add, Nat.mod_mul]; push_cast; ring
  rw [number, num_congr (s' := 0) (v' := fun k => (digit v k).toInt) fun k hk => by rw [Nat.zero_add, h k hk], num, this 18 le_rfl, Nat.mod_eq_of_lt hv]; simp [digit]

def first (m c : ℕ) : List W := .replicate 4 0 ++ ((List.range 152).map fun i => digit ([m, 0, 0, c, 0, 0, m, m].getD (i / 76 * 4 + i % 4) 0) (i % 76 / 4)) ++
  (.replicate 4 (2 ^ 30) ++ .replicate 4 0 ++ [0, 0, Modulus.negInv m, Modulus.negInv m])

def cuts : Fn := mk 9 fun x => (List.range 18).mapM fun k =>
  let (q, s) := (30 * k / 64, 30 * k % 64)
  if s ≤ 34 then bits (x q) s 30 else cat [⟨x q, s, 64 - s⟩, ⟨x (q + 1), 0, s - 34⟩]
theorem cuts_ok : Bits.gives cuts 18 (fun j i => if i < 30 then Bits.var (30 * j + i) else Bits.const false) = true := by decide +kernel
theorem cuts_eq (x : List W) {k} (hk : k < 18) : (cuts.eval F x).getD k 0 = digit (val 64 x) k := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [(Bits.gives_sound cuts_ok F x).2 k hk i hi, digit, if_pos hk]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hi, Bool.true_and]
  split
  · rw [Bits.eval_var, decide_eq_true ‹_›, Bool.true_and, Nat.add_comm]
  · rw [Bits.eval_const, decide_eq_false ‹_›, Bool.false_and]

/-- The limbs of d, in nine words. -/
def packed (x : ℕ → Atom) : Neon.B (List Atom) := (List.range 9).mapM fun q => do
  let l ← ((List.range 18).filter fun i => 30 * i / 64 = q ∨ 30 * i / 64 + 1 = q ∧ 30 * i % 64 ≠ 0).mapM fun i =>
    let s := 30 * i % 64
    if 30 * i / 64 = q then cat [⟨.c 0, 0, s⟩, ⟨x i, 0, 64 - s⟩] else bits (x i) (64 - s) s
  l.tail.foldlM (op .or · ·) (l.headD (.c 0))
def masked : Fn := mk 18 fun x => do let l ← (List.range 18).mapM fun i => bits (x i) 0 30; packed (l.getD · (.c 0))
theorem masked_ok : Bits.gives masked 9 (fun j i => if 64 * j + i < 540 then Bits.var (64 * ((64 * j + i) / 30) + (64 * j + i) % 30) else Bits.const false) = true := by decide +kernel

theorem packed_spec {y : ℕ → W} (t : Fitted y) {n : ℕ} (h : number y 4 2 = n) (hn : n < 2 ^ 540) : val 64 ((mk 18 packed).eval F ((List.range 18).map fun k => y (4 + 4 * k + 2))) = n := by
  have e (z : ℕ → W) : masked.eval F ((List.range 18).map z) = (mk 18 packed).eval F ((List.range 18).map fun k => c1 (z k) 0 30) := by kernel_rfl
  have go : ∀ j ≤ 18, ∃ a : ℕ, num 30 (fun k => (y (4 + 4 * k + 2)).toInt) 0 j = a ∧ a < 2 ^ (30 * j) ∧ ∀ p < 30 * j, a.testBit p = (y (4 + 4 * (p / 30) + 2)).toNat.testBit (p % 30) := fun j hj => by
    induction j with
    | zero => exact ⟨0, rfl, by simp, nofun⟩
    | succ j ih =>
      obtain ⟨a, e, b, c⟩ := ih (by omega)
      have l := t 2 (by omega) j hj
      refine ⟨2 ^ (30 * j) * (y (4 + 4 * j + 2)).toNat + a, by rw [num, e, Nat.zero_add, small l]; push_cast; ring, by rw [Nat.mul_succ, pow_add]; nlinarith, fun p hp => ?_⟩
      rw [Nat.testBit_two_pow_mul_add _ b]
      split
      · exact c p ‹_›
      · rw [show p / 30 = j by omega, show p - 30 * j = p % 30 by omega]
  obtain ⟨a, ea, b, c⟩ := go 18 le_rfl
  rw [number, num, ea] at h
  obtain rfl : a = n := by norm_num at *; omega
  rw [← List.map_congr_left (f := fun k => c1 (y (4 + 4 * k + 2)) 0 30) fun k hk => BitVec.eq_of_toNat_eq (by
    have := t 2 (by omega) k (List.mem_range.1 hk); rw [c1_toNat _ _ (by omega)]; omega), ← e]
  obtain ⟨l, g⟩ := Bits.gives_sound masked_ok F ((List.range 18).map fun k => y (4 + 4 * k + 2))
  refine Nat.eq_of_testBit_eq fun p => ?_
  rw [Bits.testBit_val]
  by_cases hp : p < 540
  · rw [g _ (by omega) _ (by omega), Nat.div_add_mod, if_pos hp, Bits.eval_var, Bits.testBit_val, c p hp, show (64 * (p / 30) + p % 30) / 64 = p / 30 by omega,
      show (64 * (p / 30) + p % 30) % 64 = p % 30 by omega]
    simp [List.getD_eq_getElem?_getD, show p / 30 < 18 by omega, BitVec.getLsbD]
  · rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
    by_cases h9 : p / 64 < 9
    · rw [g _ h9 _ (by omega), Nat.div_add_mod, if_neg hp, Bits.eval_const]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

def unitsFn (s : List W) (divide reduce : ℕ) : Fn := mk 9 fun _ => do
  let c (a n : ℕ) := (List.range' a n).map fun i => Atom.c (s.getD i 0)
  let a ← put (.app 7 (c 4 76 ++ nodes 0 9) 76)
  let a ← put (.app divide (c 0 4 ++ nodes a 76 ++ c 80 88) 168)
  let a ← put (.app 1 (nodes a 168) 168)
  let u ← Neon.up (← op .sub (.c 1) (← cat [⟨.c 0, 0, 1⟩, ⟨.n (a + 4), 1, 1⟩])) 23 41
  let a ← put (.app 2 (nodes a 156 ++ [u, .c 0, u, .c 0, .c 0, .c 0, .c 0, .c 0] ++ nodes (a + 164) 4) 168)
  pure (nodes (← put (.app reduce (← packed fun k => .n (a + 6 + 4 * k)) 9)) 9)

def last (z : List W) : List W := let u := upW (1 - c2 0 0 1 (z.getD 4 0) 1 1) 23 41; pad 156 z ++ [u, 0, u, 0, 0, 0, 0, 0] ++ (List.range 4).map fun i => z.getD (164 + i) 0

theorem sign_eq {w : W} {f : ℤ} (h : (4 : ℤ) ∣ w.toNat - f) : (upW (1 - c2 0 0 1 w 1 1) 23 41).sval 32 = (1 - f % 4 / 2 * 2) * 2 ^ 23 := by
  have : c2 0 0 1 w 1 1 = word (f % 4 / 2 * 2) := by
    have := word_toNat (f % 4 / 2 * 2)
    apply BitVec.eq_of_toNat_eq
    rw [c2_toNat _ _ _ _ (by omega), show (0 : W).toNat = 0 from rfl]; omega
  rw [this]
  obtain h | h : f % 4 / 2 * 2 = 0 ∨ f % 4 / 2 * 2 = 2 := by omega
  all_goals rw [h]; decide

theorem units_eval (s x : List W) (dv red) : (unitsFn s dv red).eval F x = pad 9 (F.fn red ((mk 18 packed).eval F ((List.range 18).map fun k => (F.fn 2 (last (pad 168 (F.fn 1 (pad 168 (F.fn dv
    (pad 4 s ++ pad 76 (F.fn 7 ((List.range' 4 76).map (s.getD · 0) ++ pad 9 x)) ++ (List.range' 80 88).map (s.getD · 0)))))))).getD (4 + 4 * k + 2) 0))) := by kernel_rfl

theorem enter_eval (z x : List W) : code.enter.eval F ((List.range' 4 76).map (z.getD · 0) ++ pad 9 x) =
    (List.range 76).map fun i => if i % 4 = 1 ∧ i < 72 then (cuts.eval F x).getD (i / 4) 0 else z.getD (4 + i) 0 := by kernel_rfl

theorem start_spec {m c : ℕ} {x : List W} (hm : m < 2 ^ 540) (hc : c < 2 ^ 540) (hx : val 64 x < 2 ^ 540) (inv : (2 : ℤ) ^ 30 ∣ (Modulus.negInv m).toNat * m + 1) {s : List W}
    (hs : s = pad 4 (first m c) ++ pad 76 (code.enter.eval F ((List.range' 4 76).map ((first m c).getD · 0) ++ pad 9 x)) ++ (List.range' 80 88).map ((first m c).getD · 0)) :
    Modulus (s.getD · 0) 80 164 m ∧ Holds (s.getD · 0) m (val 64 x) 0 c ∧ Rows (s.getD · 0) 156 ⟨2 ^ 30, 0, 0, 2 ^ 30⟩ := by
  rw [enter_eval] at hs
  have lo (j) (hj : j < 4) (k) (hk : k < 19) : s.getD (4 + 4 * k + j) 0 = digit ([m, val 64 x, 0, c].getD j 0) k := by
    by_cases q : j = 1 ∧ k < 18
    · obtain ⟨rfl, q⟩ := q
      rw [List.getD_cons_succ, List.getD_cons_zero, ← cuts_eq (F := F) x q, hs]; generalize cuts.eval F x = t; interval_cases k <;> kernel_rfl
    · rw [hs]; generalize val 64 x = v; generalize cuts.eval F x = t
      by_cases j1 : j = 1
      · obtain rfl : k = 18 := by omega
        subst j1; kernel_rfl
      · interval_cases j <;> first | exact absurd rfl j1 | (interval_cases k <;> kernel_rfl)
  have md (j) (hj : j < 4) (k) (hk : k < 19) : s.getD (80 + 4 * k + j) 0 = digit ([0, 0, m, m].getD j 0) k := by
    rw [hs]; generalize cuts.eval F x = t; interval_cases j <;> interval_cases k <;> kernel_rfl
  have iv : s.getD 166 0 = Modulus.negInv m ∧ s.getD 167 0 = Modulus.negInv m := by rw [hs]; constructor <;> kernel_rfl
  refine ⟨⟨fun l hl k hk => (congrArg BitVec.toNat (md l hl k hk)).trans_lt (digit_lt ..), digits (md 0 (by omega)) (by simp), digits (md 1 (by omega)) (by simp), ?_⟩,
    ⟨fun l hl k hk => (congrArg BitVec.toNat (lo l hl k (by omega))).trans_lt (digit_lt ..), digits (lo 0 (by omega)) hm, digits (lo 1 (by omega)) hx, digits (lo 2 (by omega)) (by simp), digits (lo 3 (by omega)) hc⟩, by rw [hs, Rows]; kernel_rfl⟩
  exact List.forall_mem_cons.2 ⟨⟨digits (md 2 (by omega)) hm, by rw [← iv.1] at inv; exact inv⟩, List.forall_mem_singleton.2 ⟨digits (md 3 (by omega)) hm, by rw [← iv.2] at inv; exact inv⟩⟩

theorem inverse_gives (G : Gives F code) {m scale b N dv red : ℕ} (hp : m.Prime) {D U0 U1 : List W → List W} (hD : F.fn dv = fun x => after 8 x (D x)) (h0 : F.fn 1 = fun x => after 0 x (U0 x))
    (h1 : F.fn 2 = fun x => after 0 x (U1 x)) (d : ∀ x, Divides N x (D x)) (u0 : ∀ x, Updates 0 x (U0 x))
    (u1 : ∀ x, Updates (2 ^ 29) x (U1 x)) (R : ∀ x, Modulus.Reduced m x (F.fn red x))
    (ok : m % 2 = 1 ∧ m ≤ 2 ^ b ∧ b ≤ 521 ∧ N ≤ 58 ∧ 188 * b ≤ 71 * (24 * N) + 196 ∧ ((Modulus.negInv m).toNat * m + 1) % 2 ^ 30 = 0) (x : List W) :
    Inverse m scale x ((unitsFn (first m (2 * (64 * scale % m))) dv red).eval F x) := fun l hx => by
  obtain ⟨odd, mb, b521, N58, steps, inv⟩ := ok
  have M : m ≤ 2 ^ 521 := mb.trans (Nat.pow_le_pow_right (by omega) b521)
  have mp := hp.pos
  have := Fact.mk hp
  have bc := Nat.mod_lt (64 * scale) mp
  rw [units_eval, hD, h0, h1, G 7 code.enter rfl]
  simp only [after_pad]
  generalize hs : pad 4 _ ++ _ ++ _ = s
  obtain ⟨has, hd, rows⟩ := start_spec (by omega) (by omega) (by omega) (by exact_mod_cast Nat.dvd_of_mod_eq_zero inv) hs.symm
  clear hs
  obtain ⟨i, hi, f, g, d0, e0, P, V, ⟨bf, bg⟩, hd, rows, fin⟩ := d s m _ (val 64 x) (by omega) (by exact_mod_cast M) (by omega) (by omega) (by rw [abs_le]; omega) has hd rows
  have big {z t : ℤ} (h : |z| ≤ t * m) (ht : t ≤ 64) : |z| ≤ 2 ^ 560 := h.trans (by nlinarith)
  have has1 := after_modulus (n := 8) (y := D s) le_rfl has
  obtain ⟨t, a0, a1, j, k, bj, bk, e2, e3⟩ := u0 _ m P f g d0 e0 has1 (hd.congr (after_low _ _)) ⟨by omega, by omega, big V.sd (by omega), big V.se (by omega)⟩
    ((List.map_congr_left fun j hj => congrArg (W.sval · 32) (by
      have := List.mem_range.1 hj
      show List.getD _ _ _ = List.getD _ _ _
      rw [after_get (by omega), if_neg (by omega), if_pos (by omega), show 156 + j - 76 = 80 + j by omega])).trans rows) V.rows
  have V' := V.pass (by omega) (by omega) (by omega) (j := j) (k := k) (by rw [abs_le]; omega) (by rw [abs_le]; omega) e2 e3
  have bb := after_le (r := periodThree) (M := m) (X := val 64 x) (n := 24) (i := i) (by omega) (by omega) (by omega)
  have has2 := after_modulus (y := U0 (after 8 s (D s))) (n := 0) (by omega) has1
  have hd2 := Holds.congr ⟨t, a0 _ V.row_f, a1 _ V.row_g, rfl, rfl⟩ (after_low (n := 0) (after 8 s (D s)) _)
  generalize number _ 4 2 = d1 at *; generalize number _ 4 3 = e1 at *
  generalize after 0 (after 8 s (D s)) (U0 (after 8 s (D s))) = z at *
  have keep (i) (h : i < 156 ∨ 164 ≤ i ∧ i < 168) : (last z).getD i 0 = z.getD i 0 := by
    rcases h with h | h
    · rw [last, List.append_assoc, List.getD_append _ _ _ _ (by simpa [pad] using h), pad_getD _ h]
    · obtain ⟨h, h'⟩ := h; interval_cases i <;> kernel_rfl
  obtain ⟨r, er⟩ := low_two hd2.1 (l := 0) (by omega)
  rw [hd2.2.1] at er
  set f1 := (Inversion.after periodThree m (val 64 x) 24 i).f with hf
  have sg := sign_eq (w := z.getD 4 0) (f := f1) (by simp only [Nat.add_zero] at er; omega)
  obtain ⟨t', -, -, k', -, bz, -, hz, -⟩ := u1 (last z) m ⟨(1 - f1 % 4 / 2 * 2) * 2 ^ 23, 0, 0, 0⟩ _ _ d1 e1 (modulus_of has2 fun i hi => keep i (by omega)) (hd2.congr fun i hi => keep i (by omega))
    ⟨by omega, by omega, big V'.sd (by push_cast; omega), big V'.se (by push_cast; omega)⟩ (by rw [← sg, Rows]; kernel_rfl) (by simp only [Mat.RowsLe, abs_zero, add_zero, abs_le]; omega)
  obtain ⟨z0, z1, zz⟩ := V.last (scale := scale) (L := 7) odd hx (by push_cast; convert (Int.dvd_self_sub_emod (x := 64 * scale) (m := m)).mul_left (-2) using 1; ring)
    (fin.imp_left fun e q => periodThree_unit (e ▸ steps) (.of_le (by omega) (by omega) (by omega) (by exact_mod_cast mb)) q) (s := 1 - f1 % 4 / 2 * 2) (k := k')
    (by rw [abs_le]; omega) e2 (by omega) (by omega) (by omega) (by push_cast at bz; omega) (by rw [hz]; simp)
  obtain ⟨n, en⟩ := Int.eq_ofNat_of_zero_le z0
  rw [en] at z1 zz
  have v := packed_spec (F := F) t' en (by omega)
  rw [List.map_congr_left fun k hk => after_low _ _ _ (by have := List.mem_range.1 hk; omega)]
  obtain ⟨l', v'⟩ := R ((mk 18 packed).eval F _) (by rw [Fn.eval, List.length_map]; decide +kernel) (v.trans_lt (by omega))
  rw [show ∀ w : List W, w.length = 9 → pad 9 w = w from fun w h => List.ext_getElem (by simp [pad, h]) fun i _ h => by simp [pad, h]]; swap; · exact l'
  exact ⟨l', v' ▸ Nat.mod_lt _ mp, by rw [v', v, ZMod.natCast_mod]; exact_mod_cast zz⟩

/-- The moduli: variable, number, scale. -/
def moduli : List (String × ℕ × ℕ) := [("p384a", params384.p, 1), ("n384a", params384.n, 2 ^ 383), ("p521a", params521.p, 1), ("n521a", params521.n, 2 ^ 575)]

theorem calls_met (b) (φ : Nat → List W → List W) (h : ∀ i x, (φ i x).length = 168) :
    ∃ X, ∀ e ∈ ((outside b).map (·.sum)).map fun u => (u, φ u.id), ActsWith text X e.1 fun x y => y = e.2 x := by
  have a : text.funcs.lookup "update30" = none ∧ text.funcs.lookup "divide30" = none := by rw [text_eq]; decide +kernel
  obtain ⟨X, k⟩ := Modulus.outside_met (P := text) (n := 168) (us := [(("update30", [0]), φ 1), (("update30", [2 ^ 29]), φ 2), (("divide30", [43, b.toNat]), φ (3 + b.toNat)), (("divide30", [58, b.toNat]), φ (5 + b.toNat))])
    (by cases b <;> simp only [List.forall_mem_cons] <;> exact ⟨rfl, rfl, rfl, rfl, nofun⟩) (by simp only [List.forall_mem_cons]; exact ⟨⟨a.1, h _⟩, ⟨a.1, h _⟩, ⟨a.2, h _⟩, ⟨a.2, h _⟩, nofun⟩)
  simp only [List.forall_mem_cons] at k
  cases b <;> simp only [outside, List.map, List.forall_mem_cons] <;> exact ⟨X, k.1, k.2.1, k.2.2.1, k.2.2.2.1, nofun⟩

theorem served {divide update} (d : ∀ N ∈ [43, 58], ∀ b x, Divides N x (divide N b x)) (u : ∀ l ∈ [0, 2 ^ 29], ∀ x, Updates l x (update l x)) :
    ∀ v ∈ moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served text (calls divide update f.2) (unitsCall (f.1 ++ v.1)) (Inverse v.2.1 v.2.2) := by
  have one {j : Edge.Sym.Job} {s : Bool} (hj : j ∈ jobs s) {m scale b N red : Nat} {name} (hp : m.Prime) (e : j.sum = unitsCall name j.sum.id) (hN : N = 43 ∨ N = 58)
      (ok : (m % 2 = 1 ∧ m ≤ 2 ^ b ∧ b ≤ 521 ∧ N ≤ 58 ∧ 188 * b ≤ 71 * (24 * N) + 196 ∧ ((Modulus.negInv m).toNat * m + 1) % 2 ^ 30 = 0) ∧ val 64 (constWords 64 9 m) = m ∧
        isFn code [] j.sum.id (unitsFn (first m (2 * (64 * scale % m))) (N / 14 * 2 - 3 + s.toNat) red) ∧ isFn code [] red (maskFn m 0) ∧ isFn code [] 0 Modulus.code.sub) :
      Served text (calls divide update s) (unitsCall name) (Inverse m scale) := by
    let φ (i : Nat) (x : List W) := if i < 3 then after 0 x (update (if i = 1 then 0 else 2 ^ 29) x) else after 8 x (divide (if i < 5 then 43 else 58) s x)
    have := Served.of φ (checked s) hj (R := Inverse m scale) (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; rfl)
      (calls_met s φ fun i x => by simp only [φ]; split <;> simp [after]) fun F G o x => by
      rw [isFn_sound G ok.2.2.1]
      refine inverse_gives G hp (D := divide N s) ?_ (o job.update0.sum (by cases s <;> decide)) (o job.update1.sum (by cases s <;> decide)) (d N (by simpa using hN) s) (u 0 (by simp)) (u _ (by simp))
        (Modulus.reduced (isFn_sound G ok.2.2.2.2) (isFn_sound G ok.2.2.2.1) ok.2.1) ok.1 x
      rcases hN with rfl | rfl <;> cases s
      exacts [o job.divide43_0.sum (by decide), o job.divide43_1.sum (by decide), o job.divide58_0.sum (by decide), o job.divide58_1.sum (by decide)]
    rw [e] at this
    exact this.ids (by cases s <;> rfl)
  simp only [moduli, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨one (j := job.units_p384a) (b := 384) (N := 43) (red := 8) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.p_prime ?_ ?_ ?_, one (j := job.unitsPublic_p384a) (b := 384) (N := 43) (red := 8) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.p_prime ?_ ?_ ?_⟩,
    ⟨one (j := job.units_n384a) (b := 384) (N := 43) (red := 11) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.n_prime ?_ ?_ ?_, one (j := job.unitsPublic_n384a) (b := 384) (N := 43) (red := 11) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.n_prime ?_ ?_ ?_⟩,
    ⟨one (j := job.units_p521a) (b := 521) (N := 58) (red := 14) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.p_prime ?_ ?_ ?_, one (j := job.unitsPublic_p521a) (b := 521) (N := 58) (red := 14) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.p_prime ?_ ?_ ?_⟩,
    one (j := job.units_n521a) (b := 521) (N := 58) (red := 17) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.n_prime ?_ ?_ ?_, one (j := job.unitsPublic_n521a) (b := 521) (N := 58) (red := 17) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.n_prime ?_ ?_ ?_⟩
  all_goals decide +kernel

end NistP.GoSmall.Words.Avx2
