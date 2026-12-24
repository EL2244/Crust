import NistP.GoSmall.Words.UnitsBase
import NistP.GoSmall.Words.NeonChecked
import NistP.GoSmall.Asm.Lag
/-! # invert_arm64.go: the inversion with NEON -/
namespace NistP.GoSmall.Words.Neon
open Isa NistP.Word Isa.Word NistP.Inversion NistP.GoSmall.Asm.Lag NistP.Cert.Inv
open NistP.Cert.Inv.Neon hiding num step group Rep Shape
open Modulus hiding code text jobs table checked
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
set_option maxHeartbeats 2000000
variable {F : Calls}

/-- The calls of assembly for public numbers, or for secret ones, with their functions. -/
def lagCall (count : Nat) (shown : Bool) (id := 0) : Edge.Sym.Sum :=
  ⟨if shown then "divideNEON#4=1" else "divideNEON#4=0", [.arr 0 true true, .arr 1 true false, .word, .num count], [⟨8, 304, true⟩, ⟨4, 76, false⟩], false, false, id, none⟩
def calls (divide : Nat → Bool → List W → List W) (b : Bool) : List (Edge.Sym.Sum × (List W → List W)) := [31, 41].map fun n => (lagCall n b, onCall (divide n b))

def part (w : W) (k : Nat) : W := if k % 2 = 0 then c1 w 0 30 else sar w 30
/-- The arguments of the call, with g = 0. -/
def first (p : Cert.Inv.Shape) (c : Int) : List W :=
  let at' (v : Int) (k : Nat) := (constWords 60 p.n v).getD (k / 2) 0
  [0, 0] ++ (List.range 18).flatMap (fun k => [Asm.Lag.veiled (c2 (part (at' (-p.m) k) k) 0 32 0 0 32), Asm.Lag.veiled (c2 0 0 32 (part (2 * at' c k) k) 0 32)]) ++
    (List.range 18).map (fun k => part (at' p.m k) k) ++ [0, Modulus.negInv p.m]

def unitsFn (n : Nat) (K M : List W) (dv up' rd : Nat) : Fn := mk 9 fun _ => do
  let s ← Asm.Divide.app 1 (nodes 0 9) 9
  let flip (a : Atom) := op .xor a (.c Modulus.veil)
  let a ← (List.range 58).mapM fun k => if 2 ≤ k ∧ k < 38 ∧ k % 2 = 0 then do
      let t ← flip (s ((k / 2 - 1) / 2))
      flip (← cat [⟨.c (Asm.Lag.veiled (K.getD k 0)), 0, 32⟩, ⟨← if k / 2 % 2 = 1 then bits t 0 30 else op .sar t (.c 30), 0, 32⟩])
    else pure (.c (K.getD k 0))
  let r ← Asm.Divide.app dv a 38
  let bare (k : Nat) := do t32 (← flip (r k))
  let d ← (List.range 9).mapM fun i => do
    let w ← flip (← op .or (← bare (4 * i + 3)) (← up (← bare (4 * i + 5)) 30 32))
    if i + 1 = n then flip (← op .sar (← up (← flip w) 4 60) (.c 4)) else pure w
  let u ← up (← op .sub (.c 1) (← cat [⟨.c 0, 0, 1⟩, ⟨← bare 2, 1, 1⟩])) 53 11
  let z ← Asm.Divide.app up' (d ++ (List.range 9).map (fun i => .c (M.getD i 0)) ++ [u, .c (word (2 ^ 59)), .c 0, .c 0, .c (K.getD 57 0)]) 18
  let w ← Asm.Divide.app 2 (Asm.Divide.run z 0 9) 9
  pure (Asm.Divide.run (← Asm.Divide.app rd (Asm.Divide.run w 0 9) 9) 0 9)

def laid (K s : List W) : List W := (List.range 58).map fun k =>
  if 2 ≤ k ∧ k < 38 ∧ k % 2 = 0 then Asm.Lag.veiled (c2 (Asm.Lag.veiled (K.getD k 0)) 0 32 (part (s.getD ((k / 2 - 1) / 2) 0 ^^^ Modulus.veil) (k / 2 - 1)) 0 32) else K.getD k 0
def bareW (b : List W) (k : Nat) : W := Asm.Lag.half (Asm.Lag.veiled (b.getD k 0)) 0
def pairW (b : List W) (i : Nat) : W := bareW b (4 * i + 3) ||| upW (bareW b (4 * i + 5)) 30 32
def back (n : Nat) (b : List W) : List W := (List.range 9).map fun i => if i + 1 = n then sar (upW (pairW b i ^^^ Modulus.veil ^^^ Modulus.veil) 4 60) 4 else pairW b i

theorem units_eval {n} (hn : n = 7 ∨ n = 9) (K M dv up' rd) (x : List W) : (unitsFn n K M dv up' rd).eval F x =
    let b := F.fn dv (laid K (F.fn 1 (pad 9 x)))
    pad 9 (F.fn rd (pad 9 (F.fn 2 (pad 9 (F.fn up' (cover (back n b) ++ pad 9 M ++ [upW (1 - c2 0 0 1 (bareW b 2) 1 1) 53 11, word (2 ^ 59), 0, 0, K.getD 57 0])))))) := by
  rcases hn with rfl | rfl <;> kernel_rfl

/-- The limbs from n on are not read. -/
def blind (n up' : Nat) : Fn := ⟨23, [.app up' ((List.range 23).map fun i => if n ≤ i ∧ i < 9 then .c Modulus.veil else .n i) 18], nodes 23 18⟩

theorem num_digits (X : Nat) : ∀ n, num 30 (fun k => ((X / 2 ^ (30 * k) % 2 ^ 30 : Nat) : Int)) 0 n = (X % 2 ^ (30 * n) : Nat)
  | 0 => by simp [num, Nat.mod_one]
  | n + 1 => by rw [num, num_digits X n, Nat.zero_add, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]; push_cast; ring
theorem num_pairs (v : Nat → Int) : ∀ n, num 30 v 0 (2 * n) = num 60 (fun i => v (2 * i) + 2 ^ 30 * v (2 * i + 1)) 0 n
  | 0 => rfl
  | n + 1 => by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, num, num, num_pairs v n, num]; simp only [Nat.zero_add]; ring
theorem num_cut (v : Nat → Int) (n : Nat) : ∀ k, (2 : Int) ^ (60 * n) ∣ num 60 v 0 (n + k) - num 60 v 0 n
  | 0 => by simp
  | k + 1 => by
    have := (num_cut v n k).add (Dvd.intro (v (0 + (n + k)) * 2 ^ (60 * k)) rfl)
    convert this using 1; rw [← Nat.add_assoc, num]; ring

theorem bare_md (b : List W) {j : Nat} (h : j = 0 ∨ j = 2) (i : Nat) : Md 32 (bareW b (2 * i + 2 + j / 2)) (limbAt (Asm.Lag.halves b) j i) ∧ (bareW b (2 * i + 2 + j / 2)).toNat < 2 ^ 32 := by
  rw [limb_halves _ (by omega), show j % 2 = 0 by omega]; exact ⟨md_sval _, by rw [bareW, Asm.Lag.half, c1_toNat _ _ (by omega)]; omega⟩

theorem spread_length (a : List W) : (Asm.Lag.halves (pad 38 a)).length = 76 := by simp [pad, Asm.Lag.halves, List.range, List.range.loop]
theorem limb_spread (a : List W) {j i : Nat} (hj : j < 4) (hi : i < 18) : limbAt (Asm.Lag.spread a) j i = (Asm.Lag.half (Asm.Lag.veiled (a.getD (2 * i + 2 + j / 2) 0)) (j % 2)).sval 32 := by
  rw [← pad_getD (k := 38) a (by omega), ← limb_halves _ hj]; exact congrArg (fun w : W => W.sval (w ^^^ 0x55555555) 32) (List.getD_append _ _ _ _ (spread_length a ▸ by omega))
theorem modulus_spread {m} {a : List W} : Asm.Lag.Modulus m (a.drop 38) (a.getD 57 0) → Asm.Lag.Modulus m ((Asm.Lag.spread a).drop 76) ((Asm.Lag.spread a).getD 95 0) := by
  rw [show (Asm.Lag.spread a).drop 76 = a.drop 38 from List.drop_left' (spread_length a),
    show (Asm.Lag.spread a).getD 95 0 = a.getD 57 0 from (List.getD_append_right _ _ _ _ (spread_length a ▸ by omega)).trans (by erw [spread_length]; simp)]; exact id

theorem back_long {n b} (hn : 2 ≤ n ∧ n ≤ 9) (t : Asm.Lag.Tight (Asm.Lag.halves b) 2 17) (h : |Asm.Lag.val (Asm.Lag.halves b) 2| < 2 ^ (60 * n - 1)) :
    Long n ((List.range 9).map fun i => if n ≤ i then 0 else (back n b).getD i 0) (Asm.Lag.val (Asm.Lag.halves b) 2) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have pr (i) (hi : i < 9) : Md 60 (pairW b i) (limbAt (Asm.Lag.halves b) 2 (2 * i) + 2 ^ 30 * limbAt (Asm.Lag.halves b) 2 (2 * i + 1)) ∧ (i < 8 → (pairW b i).toInt = limbAt (Asm.Lag.halves b) 2 (2 * i) + 2 ^ 30 * limbAt (Asm.Lag.halves b) 2 (2 * i + 1)) := by
    obtain ⟨a1, a2⟩ := bare_md b (.inr rfl) (2 * i); obtain ⟨b1, b2⟩ := bare_md b (.inr rfl) (2 * i + 1)
    have t1 := t (2 * i) (by omega); have t2 := t (2 * i + 1)
    rw [show 2 * (2 * i) + 2 + 2 / 2 = 4 * i + 3 by omega] at a1 a2; rw [show 2 * (2 * i + 1) + 2 + 2 / 2 = 4 * i + 5 by omega] at b1 b2
    unfold Md at *
    have : (pairW b i).toNat = 2 ^ 30 * (bareW b (4 * i + 5)).toNat + (bareW b (4 * i + 3)).toNat := by
      rw [pairW, BitVec.toNat_or, upW, c2_toNat _ _ _ _ (by omega), show (0 : W).toNat / 2 ^ 0 % 2 ^ 30 = 0 from rfl, Nat.zero_add, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
    exact ⟨by omega, fun c => by have := t2 (by omega); rw [BitVec.toInt_eq_toNat_cond]; split <;> omega⟩
  have at' (i) (hi : i ≤ n) : sAt ((List.range 9).map fun i => if n + 1 ≤ i then 0 else (back (n + 1) b).getD i 0) i =
      (if i = n then sar (upW (pairW b i) 4 60) 4 else pairW b i).toInt := by
    simp [sAt, back, List.getD_eq_getElem?_getD, show i < 9 by omega, show ¬ n < i by omega, Modulus.flip_flip]
  have lo (i) (hi : i < n) := (at' i hi.le).trans ((congrArg _ (if_neg hi.ne)).trans ((pr i (by omega)).2 (by omega)))
  have low : Low ((List.range 9).map fun i => if n + 1 ≤ i then 0 else (back (n + 1) b).getD i 0) 0 (n + 1) := fun i hi => by
    have := t (2 * i) (by omega); have := t (2 * i + 1) (by omega); rw [Nat.zero_add, lo i hi]; omega
  refine ⟨by simp, low, ?_, fun i hi => by by_cases c : i < 9 <;> simp [List.getD_eq_getElem?_getD, c, show ¬ i ≤ n by omega]⟩
  obtain ⟨b0, b1⟩ := num_bounds (b := 60) low
  have top : ∀ w : W, (2 : Int) ^ 60 ∣ (sar (upW w 4 60) 4).toInt - w.toNat ∧ -2 ^ 59 ≤ (sar (upW w 4 60) 4).toInt ∧ (sar (upW w 4 60) 4).toInt < 2 ^ 59 := fun w => by
    rw [sar, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, upW, c2_toNat _ _ _ _ (by omega), show (0 : W).toNat = 0 from rfl]; split <;> omega
  obtain ⟨⟨c, hc⟩, t1, t2⟩ := top (pairW b n)
  obtain ⟨c', hc'⟩ := (pr n (by omega)).1
  have cut := num_cut (fun i => limbAt (Asm.Lag.halves b) 2 (2 * i) + 2 ^ 30 * limbAt (Asm.Lag.halves b) 2 (2 * i + 1)) (n + 1) (8 - n)
  rw [show n + 1 + (8 - n) = 9 by omega, ← num_pairs, num.eq_2 60 _ 0 n] at cut
  have lv := num_congr (b := 60) (s := 0) (s' := 0) (n := n) (v' := fun i => limbAt (Asm.Lag.halves b) 2 (2 * i) + 2 ^ 30 * limbAt (Asm.Lag.halves b) 2 (2 * i + 1)) fun i hi => lo (0 + i) (by omega)
  simp only [Nat.add_sub_cancel, Nat.zero_add] at b0 b1 cut
  rw [num, Nat.zero_add, at' n le_rfl, if_pos rfl]
  rw [lv] at b0 b1 ⊢
  rw [show 60 * (n + 1) - 1 = 60 * n + 59 by omega, pow_add] at h
  have hp : (0 : Int) < 2 ^ (60 * n) := by positivity
  refine eq_of_dvd (m := 2 ^ (60 * n) * 2 ^ 59) ?_ ⟨by nlinarith, by nlinarith⟩ h
  obtain ⟨e, he⟩ := cut
  exact ⟨c + c' - e, by change Asm.Lag.val (Asm.Lag.halves b) 2 - _ = _ at he; rw [Nat.mul_succ, pow_add] at he; linear_combination 2 ^ (60 * n) * hc + 2 ^ (60 * n) * hc' - he⟩

theorem sign_eq (b) : ∃ s : Int, (s = 1 ∨ s = -1) ∧ upW (1 - c2 0 0 1 (bareW b 2) 1 1) 53 11 = word (s * 2 ^ 53) ∧ (Asm.Lag.val (Asm.Lag.halves b) 0 = 1 ∨ Asm.Lag.val (Asm.Lag.halves b) 0 = -1 → s = Asm.Lag.val (Asm.Lag.halves b) 0) := by
  obtain ⟨a, -⟩ := bare_md b (.inl rfl) 0
  obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 16) (v := limbAt (Asm.Lag.halves b) 0)
  have c : (c2 0 0 1 (bareW b 2) 1 1).toNat = 2 * ((bareW b 2).toNat / 2 % 2) := by rw [c2_toNat _ _ _ _ (by omega)]; simp
  change Md 32 (bareW b 2) _ at a
  rw [Asm.Lag.val, e]; unfold Md at a
  rcases Nat.mod_two_eq_zero_or_one ((bareW b 2).toNat / 2) with h | h <;> rw [h] at c
  · exact ⟨1, .inl rfl, by rw [show c2 0 0 1 (bareW b 2) 1 1 = 0 from BitVec.eq_of_toNat_eq c]; decide, by omega⟩
  · exact ⟨-1, .inr rfl, by rw [show c2 0 0 1 (bareW b 2) 1 1 = 2 from BitVec.eq_of_toNat_eq c]; decide, by omega⟩

def Fine (q : Parts) : Prop := let (m, K) := (q.p.m, first q.p (64 * q.scale % q.p.m))
  q.fine = true ∧ (q.p.n = 7 ∨ q.p.n = 9) ∧ q.passes ≤ 29 ∧ 128 * m < 2 ^ (60 * q.p.n) ∧ Asm.Lag.Modulus m (K.drop 38) (K.getD 57 0) ∧ K.getD 57 0 = q.inv ∧ Loose (Asm.Lag.spread K) ∧ Asm.Lag.Tight (Asm.Lag.spread K) 0 2 ∧
    Asm.Lag.val (Asm.Lag.spread K) 0 = -m ∧ Asm.Lag.val (Asm.Lag.spread K) 2 = 0 ∧ Asm.Lag.val (Asm.Lag.spread K) 3 = 2 * (64 * q.scale % m)
instance {q} : Decidable (Fine q) := by unfold Fine Asm.Lag.Modulus Loose Asm.Lag.Tight; infer_instance

theorem inverse_gives {q : Parts} {dv up' rd : Nat} (ok : Fine q) (hp : q.p.m.Prime) (d : ∀ a, Lags (2 * q.passes + 1) (Asm.Lag.spread a) (Asm.Lag.halves (F.fn dv a)))
    (h1 : ∀ x, F.fn 1 x = veilWords (val 64 x)) (h2 : ∀ x : List W, x.length = 9 → (∀ i < 9, uAt x i < 2 ^ 60) → (F.fn 2 (cover x)).length = 9 ∧ (val 64 (F.fn 2 (cover x)) : Int) = num 60 (uAt x) 0 9)
    (U : Updates q.p (F.fn up') q.inv) (hb : ∀ x, (blind q.p.n up').eval F x = (blind 9 up').eval F x) (R : ∀ x, Reduced q.p.m x (F.fn rd x)) (x : List W) :
    Inverse q.p.m q.scale x ((unitsFn q.p.n (first q.p (64 * q.scale % q.p.m)) (cover (constWords 60 q.p.n q.p.m)) dv up' rd).eval F x) := fun l hx => by
  obtain ⟨fine, hn, p29, room, md, ki, ls, t0, v0, v2, v3⟩ := ok
  simp only [Parts.fine, Bool.and_eq_true, decide_eq_true_eq] at fine
  obtain ⟨⟨⟨⟨⟨⟨sf, -⟩, km⟩, -⟩, -⟩, -⟩, hN⟩ := fine
  obtain ⟨n2, n9, odd, m1, -, m540⟩ := Shape.sizes sf
  have big := md.2.1
  have room : 128 * (q.p.m : Int) < 2 ^ (60 * q.p.n) := by exact_mod_cast room
  have mp : (0 : Int) < q.p.m := by omega
  have := Fact.mk hp
  have c0 := Int.emod_nonneg (64 * q.scale) mp.ne'; have c1' := Int.emod_lt_of_pos (64 * q.scale) mp
  rw [units_eval hn, pad_self l, h1, ki]
  generalize first q.p _ = K at *
  generalize val 64 x = X at *
  have same (k) (h : k < 58) (c : ¬(2 ≤ k ∧ k < 38 ∧ k % 2 = 0)) : (laid K (veilWords X)).getD k 0 = K.getD k 0 := by simp [laid, List.getD_eq_getElem?_getD, h, -not_and, c]
  have both (i) (hi : i < 18) : Asm.Lag.veiled ((laid K (veilWords X)).getD (2 * i + 2) 0) = c2 (Asm.Lag.veiled (K.getD (2 * i + 2) 0)) 0 32 (part (BitVec.ofNat 64 (X / 2 ^ (60 * (i / 2)) % 2 ^ 60)) i) 0 32 := by
    rw [laid, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, if_pos (by omega), show (2 * i + 2) / 2 - 1 = i by omega, veilWords,
      List.getD_eq_getElem ((List.range 9).map _) _ (by simp; omega), List.getElem_map, List.getElem_range, Asm.Lag.veiled, Asm.Lag.veiled, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact congrArg (fun w => c2 _ 0 32 (part w i) 0 32) (Modulus.flip_flip _)
  have t32 (w : W) : (t32W w).sval 32 = w.sval 32 := by simp only [W.sval, t32W, c1_toNat _ _ (show 32 ≤ 64 by omega), Nat.pow_zero, Nat.div_one, Nat.mod_mod]
  have other (j) (hj : j < 4) (c : j ≠ 1) (i) (hi : i < 18) : limbAt (Asm.Lag.spread (laid K (veilWords X))) j i = limbAt (Asm.Lag.spread K) j i := by
    rw [limb_spread _ hj hi, limb_spread _ hj hi]
    by_cases z : j = 0
    · subst z; erw [both i hi, (half_pair ..).1]; rfl
    · rw [same _ (by omega) (by omega)]
  have g (i) (hi : i < 18) : limbAt (Asm.Lag.spread (laid K (veilWords X))) 1 i = (X / 2 ^ (30 * i) % 2 ^ 30 : Nat) := by
    have w : BitVec.ofNat 64 (X / 2 ^ (60 * (i / 2)) % 2 ^ 60) = word (X / 2 ^ (60 * (i / 2)) % 2 ^ 60 : Nat) := rfl
    rw [limb_spread _ (by omega) hi]; erw [both i hi, (half_pair ..).2]
    rw [t32, part, w]
    split
    · rw [(Md.word (by omega) _).cut, sval_word (by rw [abs_lt]; omega), show 60 * (i / 2) = 30 * i by omega]; omega
    · rw [sar_word (by omega) (by omega), sval_word (by rw [abs_lt]; omega), show 30 * i = 60 * (i / 2) + 30 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]; omega
  have vals (j) (hj : j < 4) (c : j ≠ 1) : Asm.Lag.val (Asm.Lag.spread (laid K (veilWords X))) j = Asm.Lag.val (Asm.Lag.spread K) j := num_congr fun i hi => other j hj c _ (by omega)
  have lag := d (laid K (veilWords X))
  obtain ⟨j, hj, fin, s0, s2, f, td, sd, z⟩ := lag q.p.m X (2 * (64 * q.scale % q.p.m)) (modulus_spread <| by
      have e (i) (hi : i < 18) : ((laid K (veilWords X)).drop 38).getD i 0 = (K.drop 38).getD i 0 := by simpa [List.getD_eq_getElem?_getD] using same (38 + i) (by omega) (by omega)
      exact ⟨md.1, big, fun i hi => e i hi ▸ md.2.2.1 i hi, md.2.2.2.1 ▸ num_congr fun i hi => by rw [Nat.zero_add, e i hi], same 57 (by omega) (by omega) ▸ md.2.2.2.2⟩)
    (by omega) (by omega) (by rw [abs_le]; omega)
    (fun j hj => if c : j = 1 then by subst c; exact ⟨fun i hi => by rw [g i (by omega)]; omega, by rw [g 17 (by omega), abs_le]; omega⟩
      else ⟨fun i hi => other j hj c i (by omega) ▸ (ls j hj).1 i hi, other j hj c 17 (by omega) ▸ (ls j hj).2⟩)
    (fun i hi => other 0 (by omega) (by omega) i (by omega) ▸ t0 i hi) (fun i hi => by rw [g i (by omega)]; omega) ((vals 0 (by omega) (by omega)).trans v0)
    ((num_congr fun i hi => by rw [Nat.zero_add, g i hi]).trans ((num_digits X 18).trans (by rw [Nat.mod_eq_of_lt (by omega)]))) ((vals 2 (by omega) (by omega)).trans v2) ((vals 3 (by omega) (by omega)).trans v3)
  generalize F.fn dv _ = b at *
  have sd : |Asm.Lag.val (Asm.Lag.halves b) 2| ≤ 63 * q.p.m := sd.trans (mul_le_mul_of_nonneg_right (by omega) mp.le)
  have ld := back_long ⟨n2, n9⟩ s2 (by rw [show 60 * q.p.n = 60 * q.p.n - 1 + 1 by omega, pow_succ] at room; omega)
  obtain ⟨s, hs, e, k⟩ := sign_eq b
  obtain ⟨d', e', D1, _, i, _, y, ld', -, hi, -, r, -⟩ := U.mod (T := ⟨s * 2 ^ 53, 2 ^ 59, 0, 0⟩) ld (.of km) sd (by rw [abs_le]; omega) (by rcases hs with rfl | rfl <;> simp [Mat.RowsLe])
  have via (A B : List W) (u : W) : F.fn up' (cover (pad 9 A) ++ pad 9 B ++ [u, word (2 ^ 59), 0, 0, q.inv]) =
      F.fn up' (cover ((List.range 9).map fun i => if q.p.n ≤ i then 0 else A.getD i 0) ++ pad 9 B ++ [u, word (2 ^ 59), 0, 0] ++ [q.inv]) := by
    have := hb (cover (pad 9 A) ++ pad 9 B ++ [u, word (2 ^ 59), 0, 0, q.inv])
    rw [← pad_self (U.len _), ← pad_self (U.len (_ ++ [_]))]
    refine .trans (by kernel_rfl) (this.symm.trans ?_)
    rcases hn with h | h <;> rw [h] <;> kernel_rfl
  simp only []
  rw [e, ← pad_self (n := 9) (x := back _ b) (by simp [back]), via, pad_self (n := 9) (x := cover _) (by simp)]
  simp only [Mat.words, word_zero] at y
  have l' : (cover d').length = 9 := by simp [ld'.len]
  rw [y, show pad 9 (cover d' ++ cover e') = cover d' from .trans (List.map_congr_left fun i hi => List.getD_append _ _ _ _ (l' ▸ List.mem_range.1 hi)) (pad_self l')]
  simp only at r
  rw [abs_le] at sd
  have : 0 ≤ i * q.p.m ∧ i * q.p.m + q.p.m ≤ 2 ^ 60 * q.p.m := by constructor <;> nlinarith
  have d0 : 0 ≤ D1 ∧ D1 < 2 * q.p.m := by rcases hs with rfl | rfl <;> constructor <;> linarith
  obtain ⟨u1, u2⟩ := ld'.unsigned (by omega) d0.1 (by omega)
  obtain ⟨l9, v⟩ := h2 d' ld'.len u1
  rw [u2] at v
  obtain ⟨l'', v'⟩ := R _ l9 (by omega)
  rw [pad_self l9, pad_self l'']
  refine ⟨l'', v' ▸ Nat.mod_lt _ (by omega), ?_⟩
  rw [v', ZMod.natCast_mod]
  generalize val 64 (F.fn 2 _) = Y at *
  subst v
  have y2 : (q.p.m : Int) ∣ 128 * Y - s * Asm.Lag.val (Asm.Lag.halves b) 2 := odd_dvd_of_dvd_pow_mul (by omega) 53 ⟨2 ^ 59 + i, by linear_combination r⟩
  have cast : ∀ {a : Int}, (q.p.m : Int) ∣ a → (a : ZMod q.p.m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := q.p.m) (a := Y) (by omega) 7 (by convert y2.add ((z (by omega)).mul_left s) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd q.p.m X = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : Asm.Lag.val (Asm.Lag.halves b) 0 = 1 ∨ Asm.Lag.val (Asm.Lag.halves b) 0 = -1 := by
      rw [f]
      rcases fin with fin | fin
      · have := halfDelta_unit hN.2.1 (Input.of_le (b := q.bits) (f := q.p.m) (g := X) (by omega) (by omega) (by omega) (by exact_mod_cast hN.2.2)) gcd
        rw [show 30 * j = 60 * q.passes by omega]; omega
      · have := run_gcd halfDelta (Inversion.start q.p.m X) (show (q.p.m : Int) % 2 = 1 by omega) (30 * j)
        rw [fin, Int.gcd_zero_right] at this
        replace this := this.trans gcd
        omega
    rw [← k unit] at td
    have ss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have c' : (q.p.m : Int) ∣ 64 * q.scale - 64 * q.scale % q.p.m := Int.dvd_self_sub_emod
    have := cast (odd_dvd_of_dvd_pow_mul (M := q.p.m) (a := Y * X - q.scale) (by omega) 7 (by
      convert ((y2.mul_left X).add (td.mul_left s)).sub (c'.mul_left 2) using 1
      linear_combination (2 * (64 * q.scale % q.p.m) : Int) * ss))
    have nz : (X : ZMod q.p.m) ≠ 0 := fun h => by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_mul_inv_iff_mul_eq₀ nz]; exact sub_eq_zero.1 this

/-- What is checked of the table for a modulus: u is its update in the table of modulus.go. -/
def tied (q : Parts) (u : Fn) (i dv up' rd : Nat) : Bool :=
  isFn code [2] i (unitsFn q.p.n (first q.p (64 * q.scale % q.p.m)) (cover (constWords 60 q.p.n q.p.m)) dv up' rd) && isFn code [] rd (maskFn q.p.m 0) && isFn code [] 0 Modulus.code.sub &&
    isFn code [] 1 Modulus.code.setWords && isFn code [] 2 Modulus.code.setLimbs && isFn code [] up' u && callsBelow 0 u.body && u.outs.length == 18 &&
    sameFn (pickTable [up'].contains code 0) 1 (blind q.p.n up') (blind 9 up')

theorem gives {q : Parts} {g g' u : Fn} {i dv up' rd} (G : Gives F code) (ok : Fine q) (t : tied q u i dv up' rd = true) (hp : q.p.m.Prime)
    (c : (q.ok Modulus.table && clears q.p.n g && clears q.p.n g' && (g.outs.drop 18).take 2 == [.c 0, .c 0]) = true)
    (hg : Modulus.table[q.exact]?.join = some g) (hg' : Modulus.table[q.mod]?.join = some g') (hu : Modulus.table[q.update]?.join = some u)
    {c1 f1 c2 f2 c3 f3} (h : Arith.check (upd q.p) [] g c1 f1 = true) (h' : Arith.check (upd q.p) [] g' c2 f2 = true) (hz : Arith.check (updZero q.p) [] g' c3 f3 = true)
    (d : ∀ a, Lags (2 * q.passes + 1) (Asm.Lag.spread a) (Asm.Lag.halves (F.fn dv a))) (x) : Inverse q.p.m q.scale x (F.fn i x) := by
  simp only [tied, Parts.ok, Bool.and_eq_true, beq_iff_eq (α := Nat), beq_iff_eq (α := List Atom)] at t c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩ := t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, p1⟩, p2⟩, z⟩ := c
  have fine := ok.1
  simp only [Parts.fine, Bool.and_eq_true, beq_iff_eq] at fine
  have I := close_implements F Modulus.table (by decide +kernel)
  have M : Gives (close F 0 Modulus.table) Modulus.table := fun i g e x => (I i g (by simpa [Option.join_eq_some_iff] using e) x).1
  generalize close F 0 Modulus.table = E at M
  have U := updates M fine.1.1.1.1.1.1 (fun y => by rw [M _ _ hu, eval_length, t8]) hg hg' p1 p2 z k1 k2 (cert h) (cert h') (cert hz)
  rw [show E.fn q.update = F.fn up' from funext fun y => by rw [M _ _ hu, isFn_sound G t6, (eval_congr (k := 0) (G := F) t7 nofun _).1]] at U
  rw [isFn_sound G t1]
  refine inverse_gives ok hp d (fun x => (isFn_sound G t4 x).trans (setWords_eval F x)) (fun y l b => ?_) U (sameFn_sound (G.inlines _) t9) (reduced (isFn_sound G t3) (isFn_sound G t2) fine.1.1.1.1.1.2) x
  have ll : ∀ y, (E.fn Modulus.code.leave.id y).length = 9 := fun y => by rw [M _ Modulus.code.leave rfl, eval_length]; rfl
  rw [isFn_sound G t5, (eval_congr (k := 0) (G := E) (by decide +kernel) nofun _).1, ← M Modulus.code.setLimbs.id Modulus.code.setLimbs rfl, isFn_sound M unveil_ok, unveil_eval (by simp [l]) ll, cover_cover]
  exact ⟨ll _, (val_nine (ll _)).trans (leave_fact (holds_of M (i := Modulus.code.leave.id) rfl (cert leave_ok)) b)⟩

/-- The moduli: variable, number, scale. -/
def moduli : List (String × Nat × Nat) := [("p384m", params384.p, 1), ("n384m", params384.n, 2 ^ 383), ("p521m", params521.p, 1), ("n521m", params521.n, 2 ^ 575)]

open Edge Edge.Sym Classical in
theorem calls_met {divide : Nat → Bool → List W → List W} (h : ∀ N ∈ [31, 41], ∀ b a, (divide N b a).length = 38) :
    ∃ X, ∀ N ∈ [31, 41], ∀ b, ActsWith Neon.text X (lagCall N b) fun x y => y = divide N b x := by
  have far : ∀ b, Neon.text.funcs.lookup (lagCall 0 b).name = none := by rw [text_eq]; decide +kernel
  let cells (y : List W) := (List.range 304).map fun o => Cell.byte (UInt8.ofNat ((y.getD (o / 8) 0).toNat >>> (8 * (o % 8))))
  let read (m : Mem) (p : Ptr) (k n : Nat) := epsilon fun l => l.length = n ∧ Words m p k l
  have same {m p k n l} (len : l.length = n) (w : Words m p k l) : read m p k n = l :=
    have ⟨l1, w1⟩ := epsilon_spec (p := fun l => l.length = n ∧ Words m p k l) ⟨l, len, w⟩
    List.ext_getElem (l1.trans len.symm) fun i a b => BitVec.eq_of_toNat_eq ((w1 i _ (List.getElem?_eq_getElem a)).unique (w i _ (List.getElem?_eq_getElem b)))
  refine ⟨fun f args m => match args with
    | [.ptr p, .ptr q, .int w, .int n] => some (.unset, m.write p (cells (divide n (f == "divideNEON#4=1") (read m p 8 38 ++ (read m q 4 19 ++ [.ofNat 64 w])))))
    | _ => none, ?_⟩
  intro N hN b m args x _ I _
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := args
  · exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  swap; · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  obtain ⟨_, p, l, _, ⟨⟩, rfl, ok, op, -, len, w, rfl, _, q, k, _, ⟨⟩, rfl, -, -, -, len', w', rfl, i, _, rfl, rfl, rfl, rfl⟩ := I
  have room : p.off + 304 ≤ m.extent p.blk := ((Mem.ok_iff ..).1 ok).2.2.1.trans ((Mem.ok_iff ..).1 ok).2.2.2.1
  have h1 := h N hN b (l ++ (k ++ [i]))
  refine ⟨.unset, m.write p (cells (divide N b (l ++ (k ++ [i])))), ⟨[.call (lagCall 0 b).name [.ptr p, .ptr q, .int i.toNat, .int N]], ?_⟩, by simp,
    fun b _ => ⟨Mem.shape_write .., fun o ho => ?_⟩, rfl, _, rfl, ?_⟩
  · have e : divide N b (l ++ (k ++ [i])) = divide N ((lagCall N b).name == "divideNEON#4=1") (read m p 8 38 ++ (read m q 4 19 ++ [.ofNat 64 i.toNat])) := by
      rw [same (k := 8) (n := 38) len w, same (k := 4) (n := 19) len' w', show ((lagCall N b).name == "divideNEON#4=1") = b by cases b <;> rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [Runs, means.call, show Neon.text.funcs.lookup (lagCall N b).name = none from far b, e]; rfl
  · rw [Mem.cell_write, if_neg fun c => ho ⟨0, true, p, _, .head _, rfl, c.1, c.2.1, by have := c.2.2.1; simp [cells] at this ⊢; omega⟩]
  · generalize divide N b _ = y at *
    refine ⟨_, p, y, [], rfl, rfl, by simpa [Mem.ok_iff] using ok, by simpa using op, fun _ => rfl, h1, fun i a ha => ⟨a.isLt, fun j hj => ?_⟩, by simp, rfl⟩
    have := (List.getElem?_eq_some_iff.1 ha).1
    change j < 8 at hj; change Mem.cell _ _ (p.off + 8 * i + j) = _
    rw [Mem.cell_write, if_pos ⟨rfl, by omega, by simp [cells]; omega, by omega⟩, show p.off + 8 * i + j - p.off = 8 * i + j by omega, List.getD_eq_getElem _ _ (by simp [cells]; omega)]
    simp [cells, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, ha]

theorem served {divide} (d : ∀ N ∈ [31, 41], ∀ b a, Lags N (Asm.Lag.spread a) (Asm.Lag.halves (onCall (divide N b) a))) :
    ∀ v ∈ moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served text (calls divide f.2) (unitsCall (f.1 ++ v.1)) (Inverse v.2.1 v.2.2) := by
  have one {j : Edge.Sym.Job} (s : Bool) (hj : j ∈ jobs s) {m scale : Nat} {name} (e : j.sum = unitsCall name j.sum.id)
      (h : ∀ F, Gives F code → (∀ N ∈ [31, 41], F.fn (N / 5 - 3 + s.toNat) = onCall (divide N s)) → ∀ x, Inverse m scale x (F.fn j.sum.id x)) :
      Served text (calls divide s) (unitsCall name) (Inverse m scale) := by
    obtain ⟨X, hX⟩ := calls_met (divide := fun N b => onCall (divide N b)) fun N _ b a => by simp [onCall]
    have := Served.of (fun i => onCall (divide (if i < 5 then 31 else 41) s)) (checked s) hj (R := Inverse m scale) (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; rfl)
      ⟨X, by have a := hX 31 (by decide) s; have b := hX 41 (by decide) s; cases s <;> simp only [outside, List.map, List.forall_mem_cons] <;> exact ⟨a, b, nofun⟩⟩ fun F G o => h F G (by
      simp only [List.forall_mem_cons]
      cases s
      exacts [⟨o job.divide31_0.sum (by decide), o job.divide41_0.sum (by decide), nofun⟩, ⟨o job.divide31_1.sum (by decide), o job.divide41_1.sum (by decide), nofun⟩])
    rw [e] at this
    exact this.ids (by cases s <;> rfl)
  simp only [moduli, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨one (j := job.units_p384m) false (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qp384) (u := Modulus.code.update_p384m) (up' := 7) (rd := 8) G (by decide +kernel) (by decide +kernel) P384.p_prime p384_ok rfl rfl rfl
      exact_p384 mod_p384 zero_p384 (dv := 3) fun a => (congrFun (o 31 (by decide)) a).symm ▸ d 31 (by decide) false a,
    one (j := job.unitsPublic_p384m) true (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qp384) (u := Modulus.code.update_p384m) (up' := 7) (rd := 8) G (by decide +kernel) (by decide +kernel) P384.p_prime p384_ok rfl rfl rfl
      exact_p384 mod_p384 zero_p384 (dv := 4) fun a => (congrFun (o 31 (by decide)) a).symm ▸ d 31 (by decide) true a⟩,
    ⟨one (j := job.units_n384m) false (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qn384) (u := Modulus.code.update_n384m) (up' := 11) (rd := 12) G (by decide +kernel) (by decide +kernel) P384.n_prime n384_ok rfl rfl rfl
      exact_n384 mod_n384 zero_n384 (dv := 3) fun a => (congrFun (o 31 (by decide)) a).symm ▸ d 31 (by decide) false a,
    one (j := job.unitsPublic_n384m) true (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qn384) (u := Modulus.code.update_n384m) (up' := 11) (rd := 12) G (by decide +kernel) (by decide +kernel) P384.n_prime n384_ok rfl rfl rfl
      exact_n384 mod_n384 zero_n384 (dv := 4) fun a => (congrFun (o 31 (by decide)) a).symm ▸ d 31 (by decide) true a⟩,
    ⟨one (j := job.units_p521m) false (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qp521) (u := Modulus.code.update_p521m) (up' := 15) (rd := 16) G (by decide +kernel) (by decide +kernel) P521.p_prime p521_ok rfl rfl rfl
      exact_p521 mod_p521 zero_p521 (dv := 5) fun a => (congrFun (o 41 (by decide)) a).symm ▸ d 41 (by decide) false a,
    one (j := job.unitsPublic_p521m) true (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qp521) (u := Modulus.code.update_p521m) (up' := 15) (rd := 16) G (by decide +kernel) (by decide +kernel) P521.p_prime p521_ok rfl rfl rfl
      exact_p521 mod_p521 zero_p521 (dv := 6) fun a => (congrFun (o 41 (by decide)) a).symm ▸ d 41 (by decide) true a⟩,
    ⟨one (j := job.units_n521m) false (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qn521) (u := Modulus.code.update_n521m) (up' := 19) (rd := 20) G (by decide +kernel) (by decide +kernel) P521.n_prime n521_ok rfl rfl rfl
      exact_n521 mod_n521 zero_n521 (dv := 5) fun a => (congrFun (o 41 (by decide)) a).symm ▸ d 41 (by decide) false a,
    one (j := job.unitsPublic_n521m) true (by simp only [jobs, List.mem_cons, true_or, or_true]) (by decide +kernel) fun _ G o => gives (q := qn521) (u := Modulus.code.update_n521m) (up' := 19) (rd := 20) G (by decide +kernel) (by decide +kernel) P521.n_prime n521_ok rfl rfl rfl
      exact_n521 mod_n521 zero_n521 (dv := 6) fun a => (congrFun (o 41 (by decide)) a).symm ▸ d 41 (by decide) true a⟩⟩

end NistP.GoSmall.Words.Neon
