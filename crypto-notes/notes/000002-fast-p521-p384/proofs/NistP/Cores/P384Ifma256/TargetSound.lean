import NistP.Cores.P384Ifma256.Target
import NistP.Cores.P384Ifma256.Model.Base
import NistP.Cores.P384Ifma256.Model.Mul
import NistP.Cores.P384Ifma256.Model.Large
import NistP.Models.P384Ifma256.TableData
/-! # The flows from digits compute the multiples -/
namespace NistP
open OverScript Sched
set_option linter.unusedSectionVars false

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] (val : R → Nat)

theorem Expr.eval_ren (e : Expr) (ρ : ℕ → ℕ) {env env' : List R}
    (h : ∀ i, env.getD (ρ i) ((0 : ℤ) : R) = env'.getD i ((0 : ℤ) : R)) : (e.ren ρ).eval env = e.eval env' := by
  induction e <;> simp only [Expr.ren, Expr.eval, *]

theorem Flow.run_append (env : List R) (l l' : List Item) :
    Flow.run val env (l ++ l') = Flow.run val (Flow.run val env l) l' := by
  induction l generalizing env with
  | nil => rfl
  | cons t l ih => exact ih _

theorem Chain.place_getD {c : Chain} {ρ : ℕ → ℕ} {env x : List R} (hx : x.length = c.nIn)
    (h : ∀ i < c.nIn, ρ i < env.length ∧ env.getD (ρ i) ((0 : ℤ) : R) = x.getD i ((0 : ℤ) : R)) (t : List R) (i : ℕ) :
    (env ++ t).getD (c.place ρ env.length i) ((0 : ℤ) : R) = (x ++ t).getD i ((0 : ℤ) : R) := by
  unfold Chain.place
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  split
  · rename_i hi
    rw [List.getElem?_append_left (h i hi).1, List.getElem?_append_left (hx ▸ hi), (h i hi).2]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left]

/-- A chain that is placed in a flow appends the same values. -/
theorem Chain.run_itemsAt {c : Chain} {ρ : ℕ → ℕ} {env x : List R} {base : ℕ} (hb : env.length = base) (hx : x.length = c.nIn)
    (h : ∀ i < c.nIn, ρ i < env.length ∧ env.getD (ρ i) ((0 : ℤ) : R) = x.getD i ((0 : ℤ) : R)) :
    ∃ t, Flow.run val env (c.itemsAt ρ base) = env ++ t ∧ t.length = c.width ∧
      (c.outsAt ρ base).map (·.eval (env ++ t)) = c.eval x := by
  subst hb
  have key : ∀ (as : List (Slp × List Expr)) (t : List R), ∃ u, Chain.run (x ++ t) as = x ++ (t ++ u) ∧
      Flow.run val (env ++ t) (as.map fun a => .app a.1 (a.2.map (·.ren (c.place ρ env.length)))) = env ++ (t ++ u) ∧
      u.length = (as.map (·.1.outs.length)).sum := by
    intro as
    induction as with
    | nil => exact fun t => ⟨[], by simp [Chain.run], by simp [Flow.run], rfl⟩
    | cons a as ih =>
      intro t
      obtain ⟨u, h1, h2, h3⟩ := ih (t ++ a.1.eval (a.2.map (·.eval (x ++ t))))
      refine ⟨a.1.eval (a.2.map (·.eval (x ++ t))) ++ u, ?_, ?_, by simp [h3, Slp.eval]⟩
      · simpa only [Chain.run, List.append_assoc] using h1
      · have : (a.2.map (·.ren (c.place ρ env.length))).map (·.eval (env ++ t)) = a.2.map (·.eval (x ++ t)) := by
          rw [List.map_map]
          exact List.map_congr_left fun e _ => e.eval_ren _ (Chain.place_getD hx h t)
        simpa only [List.map_cons, Flow.run, Item.eval, this, List.append_assoc] using h2
  obtain ⟨u, h1, h2, h3⟩ := key c.apps []
  simp only [List.append_nil, List.nil_append] at h1 h2
  refine ⟨u, h2, h3, ?_⟩
  rw [Chain.outsAt, Chain.eval, h1, List.map_map]
  exact List.map_congr_left fun e _ => e.eval_ren _ (Chain.place_getD hx h u)

theorem eval_stable {l : List Expr} {n : ℕ} (h : l.all (fun | .var i => i < n | _ => false) = true) {env : List R}
    (hn : env.length = n) (u : List R) : l.map (·.eval (env ++ u)) = l.map (·.eval env) := by
  refine List.map_congr_left fun e he => ?_
  have := List.all_eq_true.1 h e he
  cases e <;> simp_all [Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left]

theorem Chain.flow_eval (c : Chain) (x : List R) (h : x.length = c.nIn) : c.flow.eval val x = c.eval x := by
  obtain ⟨t, h1, -, h3⟩ := Chain.run_itemsAt val (c := c) (ρ := id) (env := x) h h fun i hi => ⟨h ▸ hi, rfl⟩
  simp only [Chain.flow, Flow.eval, h1, h3]

theorem Flow.run_groups (env : List R) (g : ℕ → List Item) (f : ℕ → List R) (k n : ℕ) (hf : ∀ q, (f q).length = k)
    (h : ∀ q < n, ∀ pre : List R, pre.length = k * q → Flow.run val (env ++ pre) (g q) = env ++ pre ++ f q) :
    Flow.run val env ((List.range n).flatMap g) = env ++ (List.range n).flatMap f ∧
      ((List.range n).flatMap f).length = k * n := by
  induction n with
  | zero => simp [Flow.run]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => h q (by omega)
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, Flow.run_append, h1, List.length_append, h2, hf]
    exact ⟨by rw [h n (by omega) _ h2, List.append_assoc], by ring⟩

theorem getD_groups (f : ℕ → List R) (k n : ℕ) (hf : ∀ q, (f q).length = k) {q r : ℕ} (hq : q < n) (hr : r < k) (d : R) :
    ((List.range n).flatMap f).getD (k * q + r) d = (f q).getD r d := by
  have len : ∀ n, ((List.range n).flatMap f).length = k * n := fun n => by simp [List.length_flatMap, hf, mul_comm]
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD] at ih ⊢
    by_cases e : q = n
    · subst e
      rw [List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel_left]
    · rw [List.getElem?_append_left, ih (by omega)]
      rw [len]
      calc k * q + r < k * (q + 1) := by rw [mul_add]; omega
        _ ≤ k * n := Nat.mul_le_mul_left _ (by omega)
end

namespace P384Ifma256
open Models.P384Ifma256 Models

theorem pick_cast {d len : ℕ} (hd : d < 2 ^ len) (hl : len ≤ 64) (alts : List F) :
    pickOf ZMod.val 0 len (d : F) alts = alts.getD d 0 := by
  have : d < P384.p := lt_trans (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hl)) (by decide +kernel)
  rw [pickOf, ZMod.val_cast_of_lt this, Nat.shiftRight_zero, Nat.mod_eq_of_lt hd, Int.cast_zero]

/-- What a table lookup picks. -/
def picked (Tx Ty : ℕ → ℕ → F) (x : ℕ) (t : ℕ × Sel × List Sel) : List F :=
  picks Tx Ty x [.look t.1 t.2.1 t.2.2]

def noLooks (l : List Step) : Bool := l.all fun | .look .. => false | _ => true

theorem picks_eq (Tx Ty : ℕ → ℕ → F) (x n : ℕ) (f : ℕ → ℕ × Sel × List Sel) {ss : List Step}
    (h : ss.take n = (List.range n).map fun q => .look (f q).1 (f q).2.1 (f q).2.2) (h' : noLooks (ss.drop n) = true) :
    picks Tx Ty x ss = (List.range n).flatMap fun q => picked Tx Ty x (f q) := by
  have e1 : ∀ l, noLooks l = true → picks Tx Ty x l = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih => cases s <;> simp_all [noLooks, picks]
  have e2 : ∀ l : List ℕ, picks Tx Ty x (l.map fun q => .look (f q).1 (f q).2.1 (f q).2.2) =
      l.flatMap fun q => picked Tx Ty x (f q) := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih => simp [picks, picked, ih]
  rw [← List.take_append_drop n ss, picks_append, e1 _ h', h, e2, List.append_nil]

theorem entries_getD {b d : ℕ} (hd : d < 2 ^ (b + 1)) (T : List (List (ℤ × ℤ))) (m : ℕ) (env : List F) :
    ((entriesX b (T.getD m [])).map (·.eval env)).getD d 0 =
      tabX {} T m (if d < 2 ^ b then 2 ^ b - 1 - d else d - 2 ^ b) ∧
    ((entriesY b (T.getD m [])).map (·.eval env)).getD d 0 =
      if d < 2 ^ b then -tabY {} T m (2 ^ b - 1 - d) else tabY {} T m (d - 2 ^ b) := by
  simp only [entriesX, entriesY, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    Option.map_some, Option.getD_some, Function.comp, Expr.eval, tabX, tabY, Word.Scale.x, Word.Scale.y]
  constructor
  · simp
  · split <;> simp

/-! ## [k]G -/

def baseLook (q : ℕ) : ℕ × Sel × List Sel :=
  let p := fun t => sel (q % 4 == 1) (8 * (6 * (q / 4 % 8) + t) + q / 32 + 2 * (q % 4))
  (q / 4 % 8, p 5, [p 0, p 1, p 2, p 3, p 4])

theorem digit6 (x p0 p1 p2 p3 p4 p5 : ℕ) (fl : Bool) :
    let d := bitsOf x [p0, p1, p2, p3, p4, p5] ^^^ (if fl then 63 else 0)
    let s := (sel fl p5).eval x
    d < 64 ∧ s = (!decide (d < 32)) ∧
      index x s [sel fl p0, sel fl p1, sel fl p2, sel fl p3, sel fl p4] = if d < 32 then 31 - d else d - 32 := by
  cases fl <;> simp only [bitsOf, index, sel, Sel.eval, Bool.false_eq_true, ite_true, ite_false] <;>
    generalize x.testBit p0 = b0, x.testBit p1 = b1, x.testBit p2 = b2, x.testBit p3 = b3, x.testBit p4 = b4,
      x.testBit p5 = b5 <;> revert b0 b1 b2 b3 b4 b5 <;> decide

theorem baseDigit_spec (x q : ℕ) : baseDigit x q < 64 ∧ (baseLook q).2.1.eval x = (!decide (baseDigit x q < 32)) ∧
    index x ((baseLook q).2.1.eval x) (baseLook q).2.2 = if baseDigit x q < 32 then 31 - baseDigit x q else baseDigit x q - 32 := by
  have : baseDigit x q = bitsOf x ([0, 1, 2, 3, 4, 5].map fun t =>
      8 * (6 * (q / 4 % 8) + t) + q / 32 + 2 * (q % 4)) ^^^ (if (q % 4 == 1) = true then 63 else 0) := by
    simp only [baseDigit, beq_iff_eq]; rfl
  rw [this]
  exact digit6 x _ _ _ _ _ _ (q % 4 == 1)

theorem flag_even (k : ℕ) : ((1 - k % 2 : ℕ) : F) = flag (k % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, flag]

theorem baseFlow_eval (T : List (List (ℤ × ℤ))) (k : ℕ) :
    (baseFlow T).eval ZMod.val ((baseDigits k).map (Nat.cast : ℕ → F)) = coreBaseF (tabX {} T) (tabY {} T) k := by
  generalize hD : ((baseDigits k).map (Nat.cast : ℕ → F)) = D
  have hl : D.length = 65 := by simp [← hD, baseDigits]
  have hq : ∀ q < 64, ∀ u, (D ++ u).getD q 0 = (baseDigit (signs k) q : F) := fun q hq u => by
    rw [getD_prefix _ _ (by omega), ← hD]
    simp [baseDigits, List.getD_eq_getElem?_getD, List.getElem?_append_left, hq]
  have h64 : ∀ u, (D ++ u).getD 64 0 = flag (k % 2 == 0) := fun u => by
    rw [getD_prefix _ _ (by omega), ← hD, ← flag_even]
    simp [baseDigits, List.getD_eq_getElem?_getD]
  obtain ⟨r1, l1⟩ := Flow.run_groups ZMod.val D (fun q => [Item.pick 0 6 (.var q) (entriesX 5 (T.getD (q / 4 % 8) [])),
      .pick 0 6 (.var q) (entriesY 5 (T.getD (q / 4 % 8) []))])
    (fun q => picked (tabX {} T) (tabY {} T) (signs k) (baseLook q)) 2 64 (fun _ => rfl) fun q h pre _ => by
      obtain ⟨d1, d2, d3⟩ := baseDigit_spec (signs k) q
      simp only [Flow.run, Item.eval, Expr.eval, Int.cast_zero, List.append_assoc, hq q h]
      rw [pick_cast (len := 6) d1 (by omega), pick_cast (len := 6) d1 (by omega), (entries_getD (b := 5) d1 T _ _).1,
        (entries_getD (b := 5) d1 T _ _).2]
      simp only [picked, picks, d3]
      rw [d2]
      by_cases e : baseDigit (signs k) q < 32 <;> simp [e, baseLook]
  rw [← picks_eq _ _ _ 64 baseLook (ss := p384_ifma256_base_signed.steps) (by decide +kernel) (by decide +kernel)] at r1 l1
  unfold coreBaseF
  generalize picks (tabX {} T) (tabY {} T) (signs k) p384_ifma256_base_signed.steps = pk at r1 l1
  obtain ⟨t, r2, l2, o2⟩ := Chain.run_itemsAt ZMod.val (c := baseChain) (ρ := (65 + ·)) (env := D ++ pk) (x := pk) (base := 193)
    (by simp [hl, l1]) l1 fun i hi => ⟨by have : i < 128 := hi; simp [hl, l1]; omega, by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl]⟩
  simp only [baseFlow, Flow.eval, Flow.run_append, r1, r2, Flow.run, Item.eval, List.map_append, o2, List.map_cons,
    List.map_nil, Expr.eval, Int.cast_zero]
  rw [List.append_assoc D pk t, h64]
  generalize hz : baseFinish.eval (baseChain.eval pk ++ [flag (k % 2 == 0)]) = z
  have : z.length = 4 := by rw [← hz, Slp.eval, List.length_map]; rfl
  have e : (D ++ (pk ++ t)).length = 193 + baseChain.width := by simp [hl, l1, l2]; omega
  rw [← e]
  generalize D ++ (pk ++ t) = en
  match z, this with
  | [_, _, _, _], _ => simp

/-- STATUS: the flow of the P-384 comb for IFMA on 256 bits, with the stored tables, gives [k]G.
The result is stated for 1 ≤ k < n. -/
theorem baseFlow_correct {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := (baseFlow smallTables).eval ZMod.val ((baseDigits k).map (Nat.cast : ℕ → F))
    Rep.xyzz (k • P384.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) (b.getD 3 0) := by
  have : p384_ifma256_base_signed.tables = smallTeeth := by decide +kernel
  rw [baseFlow_eval]
  exact coreBaseF_correct (by rw [TablesAff, this]; exact smallTables_hold) h1 hk

/-! ## [k]P -/

def mulLook (q : ℕ) : ℕ × Sel × List Sel :=
  let p := fun t => sel (q / 4 % 2 == 1) (96 * (q % 4) + 4 * (q / 4) + t)
  (q % 4, p 3, [p 0, p 1, p 2])

theorem four_bits (x p : ℕ) : x >>> p % 16 = bitsOf x [p + 0, p + 1, p + 2, p + 3] := by
  have : ∀ t, x.testBit (p + t) = (x >>> p).testBit t := fun t => Nat.testBit_shiftRight x |>.symm
  simp only [bitsOf, this]
  generalize x >>> p = y
  have h : ∀ t < 4, y.testBit t = (y % 16).testBit t := fun t ht => by
    rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]; simp [ht]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have : y % 16 < 16 := Nat.mod_lt _ (by omega)
  clear h
  generalize y % 16 = z at *
  revert z; decide

theorem digit4 (x p0 p1 p2 p3 : ℕ) (fl : Bool) :
    let d := bitsOf x [p0, p1, p2, p3]
    let s := (sel fl p3).eval x
    (if d < 8 then 7 - d else d - 8) < 8 ∧ ((if d < 8 then 1 else 0) + fl.toNat) % 2 = (!s).toNat ∧
      index x s [sel fl p0, sel fl p1, sel fl p2] = if d < 8 then 7 - d else d - 8 := by
  cases fl <;> cases h0 : x.testBit p0 <;> cases h1 : x.testBit p1 <;> cases h2 : x.testBit p2 <;> cases h3 : x.testBit p3 <;>
    simp [bitsOf, index, sel, Sel.eval, h0, h1, h2, h3]

theorem mulDigit_spec (x q : ℕ) : mulNumber x q < 8 ∧ mulSign x q = (!(mulLook q).2.1.eval x).toNat ∧
    index x ((mulLook q).2.1.eval x) (mulLook q).2.2 = mulNumber x q := by
  obtain ⟨d1, d2, d3⟩ := digit4 x (96 * (q % 4) + 4 * (q / 4) + 0) (96 * (q % 4) + 4 * (q / 4) + 1)
    (96 * (q % 4) + 4 * (q / 4) + 2) (96 * (q % 4) + 4 * (q / 4) + 3) (q / 4 % 2 == 1)
  simp only [mulNumber, mulSign, mulBits, four_bits, mulLook]
  refine ⟨d1, ?_, d3⟩
  rw [← d2]
  rcases Nat.mod_two_eq_zero_or_one (q / 4) with h | h <;> simp only [h] <;> simp <;> omega

theorem table_outs : (tableChain.outsAt (194 + ·) 196).all (fun | .var i => i < 196 + tableChain.width | _ => false) = true := by
  decide +kernel

theorem horner_outs : (hornerChain.outsAt (fun i => if i < 192 then 196 + tableChain.width + 3 * (i / 2) + 2 * (i % 2) else
    196 + tableChain.width + 288 + (i - 192)) (196 + tableChain.width + 292)).all
    (fun | .var i => i < 196 + tableChain.width + 292 + hornerChain.width | _ => false) = true := by
  decide +kernel

theorem mul_picks (Tx Ty : ℕ → ℕ → F) (x : ℕ) : picks Tx Ty x p384_ifma256_mul_signed.steps =
    (List.range 96).flatMap fun q => picked Tx Ty x (mulLook q) :=
  picks_eq Tx Ty x 96 mulLook (by decide +kernel) (by decide +kernel)

theorem mulFlowOf_eval {c1 c2 : Chain} (n1 : c1.nIn = 2) (n2 : c1.outs.length = 68)
    (n3 : (c1.outsAt (194 + ·) 196).all (fun | .var i => i < 196 + c1.width | _ => false) = true)
    (n4 : c2.nIn = 196) (n5 : c2.outs.length = 7)
    (n6 : (c2.outsAt (fun i => if i < 192 then 196 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 196 + c1.width + 288 + (i - 192))
      (196 + c1.width + 292)).all (fun | .var i => i < 196 + c1.width + 292 + c2.width | _ => false) = true)
    {s : ℕ} {sp od : Bool} {D T : List F} {x y : F} (hl : D.length = 194)
    (hq : ∀ q < 96, D.getD q 0 = (mulNumber s q : F) ∧ D.getD (96 + q) 0 = (mulSign s q : F))
    (hf : D.getD 192 0 = (sp.toNat : F) ∧ D.getD 193 0 = (od.toNat : F)) (hT' : T = c1.eval [x, y]) :
    (mulFlowOf c1 c2).eval ZMod.val (D ++ [x, y]) =
      mulFinish.eval (c2.eval (((List.range 96).flatMap fun q => picked (fun j i => T.getD (16 * j + i) 0)
        (fun j i => T.getD (16 * j + 8 + i) 0) s (mulLook q)) ++ T.drop 64) ++ [flag sp, flag od]) := by
  obtain ⟨t, r1, l1, o1⟩ := Chain.run_itemsAt ZMod.val (c := c1) (ρ := (194 + ·)) (env := D ++ [x, y]) (x := [x, y])
    (base := 196) (by simp [hl]) n1.symm fun i hi => ⟨by simp [hl]; omega, by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl]⟩
  have hT : (c1.eval [x, y]).length = 68 := (eval_length _ _).trans n2
  rw [← hT'] at o1 hT
  generalize hE : D ++ [x, y] ++ t = env at r1 o1
  have le : env.length = 196 + c1.width := by simp [← hE, hl, l1]; omega
  have hD' : ∀ i < 194, ∀ u, (env ++ u).getD i 0 = D.getD i 0 := fun i hi u => by
    rw [← hE, List.append_assoc, List.append_assoc, getD_prefix _ _ (by omega)]
  have o1' : ∀ u, (c1.outsAt (194 + ·) 196).map (·.eval (env ++ u)) = T := fun u => by
    rw [← o1]; exact eval_stable n3 le u
  generalize hO : c1.outsAt (194 + ·) 196 = O at o1'
  have part : ∀ u a i, i < 8 → (((O.drop a).take 8).map (·.eval (env ++ u))).getD i 0 = T.getD (a + i) 0 := fun u a i hi => by
    rw [List.map_take, List.map_drop, o1']
    simp [List.getD_eq_getElem?_getD, hi]
  let Tx := fun j i => T.getD (16 * j + i) 0
  let Ty := fun j i => T.getD (16 * j + 8 + i) 0
  obtain ⟨r2, l2⟩ := Flow.run_groups ZMod.val env (fun q =>
      [Item.pick 0 3 (.var q) ((O.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((O.drop (16 * (q % 4) + 8)).take 8),
        .pick 0 1 (.var (96 + q)) [.var (196 + c1.width + 3 * q + 1), .neg (.var (196 + c1.width + 3 * q + 1))]])
    (fun q => [(picked Tx Ty s (mulLook q)).getD 0 0, Ty (q % 4) (mulNumber s q),
      (picked Tx Ty s (mulLook q)).getD 1 0]) 3 96 (fun _ => rfl) fun q h pre hp => by
      obtain ⟨d1, d2, d3⟩ := mulDigit_spec s q
      simp only [Flow.run, Item.eval, Expr.eval, Int.cast_zero, List.append_assoc, hD' q (by omega), hD' (96 + q) (by omega),
        hq q h, List.map_cons, List.map_nil]
      rw [pick_cast (len := 3) d1 (by omega), pick_cast (len := 3) d1 (by omega), part _ _ _ d1, part _ _ _ d1,
        pick_cast (len := 1) (by rw [d2]; cases (mulLook q).2.1.eval s <;> simp) (by omega)]
      have : ∀ a b : F, (env ++ (pre ++ ([a] ++ [b]))).getD (196 + c1.width + 3 * q + 1) 0 = b := fun a b => by
        rw [← le, ← hp]; simp [List.getD_eq_getElem?_getD, add_assoc]
      rw [this, d2]
      simp only [picked, picks, d3]
      cases (mulLook q).2.1.eval s <;> simp [Tx, Ty, mulLook]
  have g3 := fun q r (hq : q < 96) (hr : r < 3) => getD_groups (fun q => [(picked Tx Ty s (mulLook q)).getD 0 0,
    Ty (q % 4) (mulNumber s q), (picked Tx Ty s (mulLook q)).getD 1 0]) 3 96 (fun _ => rfl) hq hr (0 : F)
  have g2 := fun q r (hq : q < 96) (hr : r < 2) =>
    getD_groups (fun q => picked Tx Ty s (mulLook q)) 2 96 (fun _ => rfl) hq hr (0 : F)
  have lp : ((List.range 96).flatMap fun q => picked Tx Ty s (mulLook q)).length = 192 := by
    simp [List.length_flatMap, picked, picks]
  generalize ((List.range 96).flatMap fun q => [(picked Tx Ty s (mulLook q)).getD 0 0, Ty (q % 4) (mulNumber s q),
    (picked Tx Ty s (mulLook q)).getD 1 0]) = u at r2 l2 g3
  generalize ((List.range 96).flatMap fun q => picked Tx Ty s (mulLook q)) = pk at g2 lp ⊢
  have r3 : Flow.run ZMod.val (env ++ u) [Item.app ⟨4, [], [0, 1, 2, 3]⟩ (O.drop 64)] = env ++ u ++ T.drop 64 := by
    simp only [Flow.run, Item.eval, List.map_drop, o1']
    have : (T.drop 64).length = 4 := by simp [hT]
    match T.drop 64, this with
    | [_, _, _, _], _ => rfl
  obtain ⟨v, r4, l4, o4⟩ := Chain.run_itemsAt ZMod.val (c := c2) (ρ := fun i =>
      if i < 192 then 196 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 196 + c1.width + 288 + (i - 192))
    (env := env ++ u ++ T.drop 64) (x := pk ++ T.drop 64) (base := 196 + c1.width + 292)
    (by simp [le, l2, hT]) (by rw [List.length_append, List.length_drop, lp, hT, n4]) fun i hi => by
      rw [n4] at hi
      simp only [Int.cast_zero]
      split
      · refine ⟨by simp [le, l2]; omega, ?_⟩
        rw [getD_prefix pk _ (by omega), getD_prefix _ _ (by simp [le, l2]; omega), ← le, add_assoc,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD, g3 _ _ (by omega) (by omega)]
        conv_rhs => rw [← Nat.div_add_mod i 2, g2 _ _ (by omega) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
      · refine ⟨by simp [le, l2, hT]; omega, ?_⟩
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [le, l2]), List.getElem?_append_right (by omega)]
        simp [le, l2, lp]
  simp only [mulFlowOf, hO, Flow.eval, Flow.run_append, r1, r2, r3, r4]
  have e : (env ++ u ++ T.drop 64 ++ v).length = 196 + c1.width + 292 + c2.width := by
    simp only [List.length_append, List.length_drop, le, l2, l4, hT]
  have o4' := fun w => (eval_stable n6 e w).trans o4
  have hf' : ∀ w, (env ++ u ++ T.drop 64 ++ v ++ w).getD 192 0 = (sp.toNat : F) ∧
      (env ++ u ++ T.drop 64 ++ v ++ w).getD 193 0 = (od.toNat : F) := fun w => by
    simp only [List.append_assoc]
    rw [hD' 192 (by omega), hD' 193 (by omega)]
    exact hf
  have hH : (c2.eval (pk ++ T.drop 64)).length = 7 := (eval_length _ _).trans n5
  rw [← e]
  generalize c2.outsAt _ _ = H at o4'
  generalize env ++ u ++ T.drop 64 ++ v = en at o4' hf'
  generalize c2.eval (pk ++ T.drop 64) = Y at o4' hH
  have hY : ∀ w i, (H.getD i (.const 0)).eval (en ++ w) = Y.getD i 0 := fun w i => by
    rw [← o4' w]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases H[i]? <;> simp [Expr.eval]
  have hb : ∀ (c : Bool) (l : List F), pickOf ZMod.val 0 1 (c.toNat : F) l = l.getD c.toNat 0 := fun c l =>
    pick_cast (by cases c <;> simp) (by omega) l
  have h0 := hf' []; have y0 := hY []
  rw [List.append_nil] at h0 y0
  simp only [Flow.run, Item.eval, List.map_cons, List.map_nil, Expr.eval, Int.cast_zero, List.append_assoc, hf', hY, h0, y0, hb]
  match Y, hH with
  | [_, _, _, _, _, _, _], _ =>
    cases sp <;> cases od <;>
      simp [mulEnd, mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag] <;> ring

theorem mulFlow_eval (k : ℕ) (x y : F) :
    mulFlow.eval ZMod.val (((mulDigits k).map (Nat.cast : ℕ → F)) ++ [x, y]) = coreMulF k x y := by
  unfold coreMulF mulDigits
  simp only [Int.cast_zero, mul_picks]
  generalize signs k = s, (makeOdd params384.n k).1 = k', K0 = c
  refine mulFlowOf_eval rfl tableChain_outs table_outs rfl rfl horner_outs (by simp) (fun q hq => ?_) ?_ rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hq]
  · simp only [List.getD_eq_getElem?_getD, List.map_append]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> by_cases e : k' = c <;> simp [h, e, beq_eq_decide]

/-- STATUS: the flow of the P-384 core for IFMA on 256 bits gives [k]P.
The result is stated for 1 ≤ k < n. It is stated for finite points P of the curve. -/
theorem mulFlow_correct {P : P384.Point} {x y : P384.F} (h : IsAff P x y) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := mulFlow.eval ZMod.val (((mulDigits k).map (Nat.cast : ℕ → F)) ++ [x, y])
    Rep.jac (k • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  rw [mulFlow_eval]
  exact coreMulF_correct h h1 hk

/-! ## [k]G by the large table -/

theorem largeNumber_lt (x q : ℕ) : largeNumber x q < 64 := by
  refine lt_of_lt_of_le (Sched.index_lt _ _ _) (Nat.pow_le_pow_right (n := 2) (by omega) (?_ : _ ≤ 6))
  unfold largeLook; split <;> simp

theorem pick_word {d : ℕ} (hd : d < 64) (c : Bool) (l : List F) :
    pickOf ZMod.val 0 6 ((d + 2 ^ 63 * c.toNat : ℕ) : F) l = l.getD d 0 ∧
    pickOf ZMod.val 63 1 ((d + 2 ^ 63 * c.toNat : ℕ) : F) l = l.getD c.toNat 0 := by
  have : d + 2 ^ 63 * c.toNat < P384.p := lt_trans (b := 2 ^ 64) (by cases c <;> simp <;> omega) (by decide +kernel)
  simp only [pickOf, ZMod.val_cast_of_lt this, Nat.shiftRight_eq_div_pow, Int.cast_zero]
  constructor <;> congr 1 <;> cases c <;> simp <;> omega

theorem largeFlowOf_eval {c : Chain} (n1 : c.nIn = 112) (n2 : c.outs.length = 3)
    (n3 : (c.outsAt (fun i => 113 + 3 * (i / 2) + 2 * (i % 2)) 281).all (fun | .var i => i < 281 + c.width | _ => false) = true)
    (T : List (List (ℤ × ℤ))) {s : ℕ} {od : Bool} {D : List F} (hl : D.length = 113)
    (hq : ∀ q < 56, D.getD q 0 = (largeNumber s q : F) ∧ D.getD (56 + q) 0 = (largeWord s q : F))
    (hf : D.getD 112 0 = (od.toNat : F)) :
    (largeFlowOf c T).eval ZMod.val D = largeFinish.eval (c.eval ((List.range 56).flatMap fun q =>
      picked (tabX {} T) (tabY {} T) s (largeLook q)) ++ [flag od]) := by
  have hD : ∀ i < 113, ∀ u, (D ++ u).getD i 0 = D.getD i 0 := fun i hi u => getD_prefix _ _ (by omega) _
  have tab : ∀ q, (largeLook q).1 = q / 4 := fun q => by unfold largeLook; split <;> simp only; omega
  have ent : ∀ m i env, (((T.getD m []).map fun e => Expr.const e.1).map (·.eval env)).getD i 0 = tabX {} T m i ∧
      (((T.getD m []).map fun e => Expr.const e.2).map (·.eval env)).getD i 0 = tabY {} T m i := fun m i env => by
    simp only [tabX, tabY, Word.Scale.x, Word.Scale.y, List.getD_eq_getElem?_getD (i := i), List.getElem?_map]
    cases (T.getD m [])[i]? <;> simp [Expr.eval]
  obtain ⟨r2, l2⟩ := Flow.run_groups ZMod.val D (fun q =>
      [Item.pick 0 6 (.var q) ((T.getD (q / 4) []).map fun e => .const e.1),
        .pick 0 6 (.var (56 + q)) ((T.getD (q / 4) []).map fun e => .const e.2),
        .pick 63 1 (.var (56 + q)) [.var (113 + 3 * q + 1), .neg (.var (113 + 3 * q + 1))]])
    (fun q => [(picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 0 0, tabY {} T (q / 4) (largeNumber s q),
      (picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 1 0]) 3 56 (fun _ => rfl) fun q h pre hp => by
      have d1 := largeNumber_lt s q
      simp only [Flow.run, Item.eval, Expr.eval, Int.cast_zero, List.append_assoc, hD q (by omega), hD (56 + q) (by omega),
        hq q h, List.map_cons, List.map_nil, largeWord]
      rw [pick_cast (len := 6) d1 (by omega), (pick_word d1 _ _).1, (pick_word d1 _ _).2, (ent _ _ _).1, (ent _ _ _).2]
      have : ∀ a b : F, (D ++ (pre ++ ([a] ++ [b]))).getD (113 + 3 * q + 1) 0 = b := fun a b => by
        rw [← hl, ← hp]; simp [List.getD_eq_getElem?_getD, add_assoc]
      rw [this]
      simp only [picked, picks, tab, largeNumber]
      cases (largeLook q).2.1.eval s <;> simp
  have g3 := fun q r (hq : q < 56) (hr : r < 3) => getD_groups (fun q =>
    [(picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 0 0, tabY {} T (q / 4) (largeNumber s q),
      (picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 1 0]) 3 56 (fun _ => rfl) hq hr (0 : F)
  have g2 := fun q r (hq : q < 56) (hr : r < 2) =>
    getD_groups (fun q => picked (tabX {} T) (tabY {} T) s (largeLook q)) 2 56 (fun _ => rfl) hq hr (0 : F)
  have lp : ((List.range 56).flatMap fun q => picked (tabX {} T) (tabY {} T) s (largeLook q)).length = 112 := by
    simp [List.length_flatMap, picked, picks]
  generalize ((List.range 56).flatMap fun q => [(picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 0 0,
    tabY {} T (q / 4) (largeNumber s q), (picked (tabX {} T) (tabY {} T) s (largeLook q)).getD 1 0]) = u at r2 l2 g3
  generalize ((List.range 56).flatMap fun q => picked (tabX {} T) (tabY {} T) s (largeLook q)) = pk at g2 lp ⊢
  obtain ⟨v, r4, l4, o4⟩ := Chain.run_itemsAt ZMod.val (c := c) (ρ := fun i => 113 + 3 * (i / 2) + 2 * (i % 2))
    (env := D ++ u) (x := pk) (base := 281) (by simp [hl, l2]) (lp.trans n1.symm) fun i hi => by
      rw [n1] at hi
      refine ⟨by simp [hl, l2]; omega, ?_⟩
      rw [Int.cast_zero, ← hl, add_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, g3 _ _ (by omega) (by omega)]
      conv_rhs => rw [← Nat.div_add_mod i 2, g2 _ _ (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  simp only [largeFlowOf, Flow.eval, Flow.run_append, r2, r4]
  have e : (D ++ u ++ v).length = 281 + c.width := by simp only [List.length_append, hl, l2, l4]
  have o4' := fun w => (eval_stable n3 e w).trans o4
  have h0 : (D ++ u ++ v).getD 112 0 = (od.toNat : F) := by rw [List.append_assoc, hD 112 (by omega), hf]
  have hH : (c.eval pk).length = 3 := (eval_length _ _).trans n2
  rw [← e]
  generalize c.outsAt _ _ = H at o4'
  generalize D ++ u ++ v = en at o4' h0
  generalize c.eval pk = Y at o4' hH
  have hY : ∀ w i, (H.getD i (.const 0)).eval (en ++ w) = Y.getD i 0 := fun w i => by
    rw [← o4' w]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases H[i]? <;> simp [Expr.eval]
  have y0 := hY []
  rw [List.append_nil] at y0
  simp only [Flow.run, Item.eval, List.map_cons, List.map_nil, Expr.eval, Int.cast_zero, hY, h0, y0]
  rw [pick_cast (len := 1) (by cases od <;> simp) (by omega)]
  match Y, hH with
  | [_, _, _], _ =>
    cases od <;> simp [largeFinish, largeFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag]; ring

theorem large_picks (Tx Ty : ℕ → ℕ → F) (x : ℕ) : picks Tx Ty x p384_ifma256_large_signed.steps =
    (List.range 56).flatMap fun q => picked Tx Ty x (largeLook q) :=
  picks_eq Tx Ty x 56 largeLook (by decide +kernel) (by decide +kernel)

theorem large_outs : (largeChain.outsAt (fun i => 113 + 3 * (i / 2) + 2 * (i % 2)) 281).all
    (fun | .var i => i < 281 + largeChain.width | _ => false) = true := by decide +kernel

theorem largeFlow_eval (T : List (List (ℤ × ℤ))) (k : ℕ) :
    (largeFlow T).eval ZMod.val ((largeDigits k).map (Nat.cast : ℕ → F)) = coreLargeF (tabX {} T) (tabY {} T) k := by
  unfold coreLargeF largeDigits
  simp only [large_picks]
  generalize (Recoding.triple 384 3).x params384.n k = s
  refine largeFlowOf_eval rfl rfl large_outs T (by simp) (fun q hq => ?_) ?_
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hq]
  · simp only [List.getD_eq_getElem?_getD, List.map_append]
    rw [List.getElem?_append_right (by simp)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- STATUS: the flow of the large P-384 comb for IFMA on 256 bits, with the stored tables, gives [k]G.
The result is stated for 1 ≤ k < n. -/
theorem largeFlow_correct {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := (largeFlow largeTables).eval ZMod.val ((largeDigits k).map (Nat.cast : ℕ → F))
    Rep.jac (k • P384.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  have : p384_ifma256_large_signed.tables = largeTeeth := by decide +kernel
  rw [largeFlow_eval]
  exact coreLargeF_correct (by rw [TablesAff, this]; exact largeTables_hold) h1 hk

end P384Ifma256
end NistP
