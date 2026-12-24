import NistP.GoSmall.Words.UnitsBase
import NistP.GoSmall.Words.IfmaChecked
import NistP.GoSmall.Asm.Divide
import NistP.GoSmall.Words.Sides
import NistP.Inversion.CountThree
/-! # division.go: the inversion with IFMA -/
namespace NistP.GoSmall.Words.Ifma
open Isa NistP.Word Isa.Word NistP.Inversion NistP.GoSmall.Asm.Divide NistP.Cert.Inv.Neon
open Modulus (Gives isFn isFn_sound maskFn constWords Inverse outsideCall unitsCall)
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {F : Calls}

/-- The division after a call: the results replace x, and the matrix if n is 8. -/
def after (n : Nat) (x y : List W) : List W := (List.range 105).map fun i => if i < 48 then y.getD i 0 else if 96 ≤ i ∧ i < 96 + n then y.getD (i - 48) 0 else x.getD i 0

/-- The calls of assembly for public numbers, or for secret ones, with their functions. -/
def calls (divide : Nat → Bool → List W → List W) (update : Nat → List W → List W) (b : Bool) : List (Edge.Sym.Sum × (List W → List W)) :=
  [0, 2 ^ 47].map (fun l => (outsideCall "update" 105 [l], fun x => after 0 x (update l x))) ++
    [22, 29].map fun n => (outsideCall "divide" 105 [n, b.toNat], fun x => after 8 x (divide n b x))

theorem after_get {n} {x y : List W} {i} (h : i < 105) : (after n x y).getD i 0 = if i < 48 then y.getD i 0 else if 96 ≤ i ∧ i < 96 + n then y.getD (i - 48) 0 else x.getD i 0 := by
  simp [after, List.getD_eq_getElem?_getD, h]
theorem after_pad (n) (x y : List W) : pad 105 (after n x y) = after n x y := List.map_congr_left fun _ hi => after_get (List.mem_range.1 hi)
theorem after_lane {n x y l a} (hl : l < 4) (h : Lane y 0 l a) : Lane (after n x y) 0 l a := fun k hk => by rw [after_get (by omega), if_pos (by omega), h k hk]
theorem has_of {x y : List W} {M} (h : Has x M) (e : ∀ i, 48 ≤ i ∧ i < 96 ∨ i = 104 → y.getD i 0 = x.getD i 0) : Has y M :=
  have l {l a} (hl : l < 4) (h : Lane x 48 l a) : Lane y 48 l a := fun k hk => (e _ (by omega)).trans (h k hk)
  ⟨⟨l (by omega) h.1.1, l (by omega) h.1.2.1, l (by omega) h.1.2.2.1, l (by omega) h.1.2.2.2⟩, e 104 (by omega) ▸ h.2⟩
theorem after_has {n x y M} (l : n ≤ 8) (h : Has x M) : Has (after n x y) M := has_of h fun i hi => by rw [after_get (by omega), if_neg (by omega), if_neg (by omega)]

def first (m c : Int) : List W := ((List.range 96).map fun i => limbOf ([m, 0, 0, c, 0, 0, m, m].getD (i / 48 * 4 + i % 4) 0) (i % 48 / 4)) ++
  (List.replicate 4 (word (2 ^ 49)) ++ List.replicate 4 (word (2 ^ 48)) ++ [Modulus.negInv m.toNat])
def unitsFn (s : List W) (divide reduce : Nat) : Fn :=
  let c (a n : Nat) := (List.range' a n).map fun i => Atom.c (s.getD i 0)
  ⟨9, [.app 7 (c 0 48 ++ nodes 0 9) 48, .app divide (nodes 9 48 ++ c 48 57) 105, .app 1 (nodes 57 105) 105, .app 8 (nodes 162 105) 105, .app 2 (nodes 267 105) 105,
    .app 9 (nodes 372 105) 9, .app reduce (nodes 477 9) 9], nodes 486 9⟩

def cut (x : Nat → W) (k : Nat) : W :=
  let (q, s) := (48 * k / 64, 48 * k % 64)
  if s ≤ 16 then c2 0 0 4 (x q) s 48 else catEval (fun i => x (q + i)) [⟨.c 0, 0, 4⟩, ⟨.n 0, s, 64 - s⟩, ⟨.n 1, 0, s - 16⟩]

theorem val_drop : ∀ (q : Nat) (w : List W), val 64 w / 2 ^ (64 * q) = val 64 (w.drop q)
  | 0, _ => by simp
  | _ + 1, [] => by simp [val]
  | q + 1, a :: w => by
    have := a.isLt
    rw [List.drop_succ_cons, ← val_drop q w, Nat.mul_succ, Nat.add_comm, pow_add, ← Nat.div_div_eq_div_mul, val]; congr 1; omega
theorem val_head (w : List W) (q : Nat) : val 64 (w.drop q) = (w.getD q 0).toNat + 2 ^ 64 * val 64 (w.drop (q + 1)) := by
  by_cases h : q < w.length
  · rw [List.drop_eq_getElem_cons h, val, List.getD_eq_getElem _ _ h]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), List.getD_eq_default _ _ (by omega)]; rfl

theorem cut_eq (w : List W) {k} (hk : k < 11) : cut (w.getD · 0) k = limbOf (val 64 w) k := by
  have e : val 64 w / 2 ^ (48 * k) = val 64 (w.drop (48 * k / 64)) / 2 ^ (48 * k % 64) := by rw [← val_drop, Nat.div_div_eq_div_mul, ← pow_add, Nat.div_add_mod]
  have l : (limbOf (val 64 w) k).toNat = 16 * (val 64 w / 2 ^ (48 * k) % 2 ^ 48) := by
    rw [limbOf, if_pos hk, show (val 64 w : Int) / 2 ^ (48 * k) = (val 64 w / 2 ^ (48 * k) : Nat) by push_cast; rfl]
    generalize val 64 w / 2 ^ (48 * k) = z
    have := word_toNat (16 * ((z : Int) % 2 ^ 48)); omega
  apply BitVec.eq_of_toNat_eq
  rw [l, e, val_head, val_head]
  simp only [cut, c2, catEval, catNat, Atom.eval, Nat.add_zero]
  have := (w.getD (48 * k / 64) 0).isLt; have := (w.getD (48 * k / 64 + 1) 0).isLt
  generalize val 64 _ = r, w.getD (48 * k / 64) 0 = a, w.getD (48 * k / 64 + 1) 0 = b at *
  obtain h | h | h | h : 48 * k % 64 = 0 ∨ 48 * k % 64 = 16 ∨ 48 * k % 64 = 32 ∨ 48 * k % 64 = 48 := by omega
  all_goals simp only [h, Nat.reduceLeDiff, reduceIte, Nat.reduceSub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl]; omega

theorem enter_eval (z : List W) : code.enter.eval F z = (List.range 48).map fun i => if i % 4 = 1 ∧ i < 44 then cut (fun q => z.getD (48 + q) 0) (i / 4) else z.getD i 0 := by kernel_rfl

/-- The limbs that are cut out of nine words give back their low 528 bits. -/
def spread : Fn := ⟨57, [.app 7 (nodes 0 57) 48, .app 9 (.c 0 :: nodes 57 48 ++ .replicate 56 (.c 0)) 9], nodes 105 9⟩
theorem spread_ok : sameFn (pickTable (fun _ => true) code 0) 8 spread ⟨57, [.cat [⟨.n 56, 0, 16⟩]], nodes 48 8 ++ [.n 57]⟩ = true := by decide +kernel

theorem leave_spec (G : Gives F code) {z : List W} {n : Nat} (h : Lane z 0 2 n) (hn : n < 2 ^ 528) : (F.fn 9 z).length = 9 ∧ val 64 (F.fn 9 z) = n := by
  have len (z) : (F.fn 9 z).length = 9 := by rw [G 9 code.leave rfl, Modulus.eval_length]; rfl
  obtain ⟨w, lw, vw⟩ : ∃ w : List W, w.length = 9 ∧ val 64 w = n := ⟨(List.range 9).map fun i => .ofNat 64 (n / 2 ^ (64 * i)), by simp, by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, val, BitVec.toNat_ofNat]; omega⟩
  have s := sameFn_sound (G.inlines _) spread_ok (.replicate 48 0 ++ w)
  have e1 (y : List W) : spread.eval F y = pad 9 (F.fn 9 (0 :: pad 48 (F.fn 7 (pad 57 y)) ++ .replicate 56 0)) := by kernel_rfl
  have e2 (y : List W) : code.leave.eval F y = code.leave.eval F ((List.range 44).map fun i => if i % 4 = 2 then y.getD i 0 else 0) := by kernel_rfl
  have e3 : F.fn 9 (0 :: pad 48 (F.fn 7 (pad 57 (.replicate 48 0 ++ w))) ++ .replicate 56 0) = F.fn 9 z := by
    rw [G 9 code.leave rfl, G 9 code.leave rfl, e2, e2 z, G 7 code.enter rfl, enter_eval]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    split; swap; · rfl
    obtain ⟨k, rfl⟩ : ∃ k, i = 0 + 4 * k + 2 := ⟨i / 4, by omega⟩
    rw [h k (by omega), ← vw, ← cut_eq w (by omega)]
    obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine lw
    have hk : k < 11 := by omega
    interval_cases k <;> (show _ = _; kernel_rfl)
  rw [e1, e3, show pad 9 (F.fn 9 z) = F.fn 9 z from List.ext_getElem (by simp [pad, len]) fun i _ h => by simp [pad, h]] at s
  refine ⟨len z, ?_⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine lw
  rw [s, show Fn.eval F _ _ = [a, b, c, d, e, f, g, h, c1 i 0 16] by kernel_rfl]
  have t := val_drop 8 [a, b, c, d, e, f, g, h, i]
  rw [vw, show val 64 (List.drop 8 _) = i.toNat from rfl] at t
  rw [← vw, show c1 i 0 16 = i from BitVec.eq_of_toNat_eq (by rw [c1_toNat _ _ (by omega)]; omega)]

theorem last_eval (z : List W) : code.last.eval F z = let u := upW (1 - c2 0 0 1 (z.getD 0 0) 5 1) 42 22 + word (2 ^ 48)
    pad 96 z ++ [u, word (2 ^ 48), u, word (2 ^ 48), word (2 ^ 48), word (2 ^ 48), word (2 ^ 48), word (2 ^ 48), z.getD 104 0] := by kernel_rfl

theorem sign_eq (f : Int) : upW (1 - c2 0 0 1 (limbOf f 0) 5 1) 42 22 = word ((1 - f % 4 / 2 * 2) * 2 ^ 42) := by
  have a := word_toNat (16 * (f / 2 ^ (48 * 0) % 2 ^ 48))
  have : c2 0 0 1 (limbOf f 0) 5 1 = word (f % 4 / 2 * 2) := by
    have := word_toNat (f % 4 / 2 * 2)
    apply BitVec.eq_of_toNat_eq
    rw [c2_toNat _ _ _ _ (by omega), show (0 : W).toNat = 0 from rfl, show limbOf f 0 = word (16 * (f / 2 ^ (48 * 0) % 2 ^ 48)) from rfl]; omega
  rw [this]
  obtain h | h : f % 4 / 2 * 2 = 0 ∨ f % 4 / 2 * 2 = 2 := by omega
  all_goals rw [h]; decide

/-- The division at the start. -/
def begun (s x : List W) : List W := pad 48 (code.enter.eval F (pad 48 s ++ pad 9 x)) ++ (List.range' 48 57).map (s.getD · 0)

theorem begun_get (s x : List W) {i} (h : i < 105) : (begun (F := F) s x).getD i 0 = if i % 4 = 1 ∧ i < 44 then cut (x.getD · 0) (i / 4) else s.getD i 0 := by
  rw [begun, enter_eval]; interval_cases i <;> kernel_rfl
theorem first_get (m c : Int) {o k j} (ho : o < 2) (hk : k < 12) (hj : j < 4) : (first m c).getD (48 * o + 4 * k + j) 0 = limbOf ([m, 0, 0, c, 0, 0, m, m].getD (4 * o + j) 0) k := by
  rw [first, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  congr 2 <;> omega
theorem first_last (m c : Int) (j) : (first m c).getD (96 + j) 0 = (List.replicate 4 (word (2 ^ 49)) ++ List.replicate 4 (word (2 ^ 48)) ++ [Modulus.negInv m.toNat]).getD j 0 := by
  rw [first, List.getD_append_right _ _ _ _ (by simp)]; simp

theorem units_eval (s x : List W) (dv red) : (unitsFn s dv red).eval F x = pad 9 (F.fn red (pad 9 (F.fn 9 (pad 105 (F.fn 2 (pad 105 (F.fn 8 (pad 105 (F.fn 1 (pad 105 (F.fn dv
    (pad 48 (F.fn 7 (pad 48 s ++ pad 9 x)) ++ (List.range' 48 57).map (s.getD · 0))))))))))))) := by kernel_rfl

theorem inverse_gives (G : Gives F code) {m scale b N dv red : Nat} (hp : m.Prime) {D U0 U1 : List W → List W} (hD : F.fn dv = fun x => after 8 x (D x)) (h0 : F.fn 1 = fun x => after 0 x (U0 x))
    (h1 : F.fn 2 = fun x => after 0 x (U1 x)) (d : ∀ x, Divides N x (D x)) (u0 : ∀ x, Updates (0 : Nat) x (U0 x))
    (u1 : ∀ x, Updates (2 ^ 47 : Nat) x (U1 x)) (R : ∀ x, Modulus.Reduced m x (F.fn red x))
    (ok : m % 2 = 1 ∧ m ≤ 2 ^ b ∧ b ≤ 521 ∧ N ≤ 29 ∧ 188 * b ≤ 71 * (48 * N) + 196 ∧ (m * (Modulus.negInv m).toNat + 1) % 2 ^ 48 = 0) (x : List W) :
    Inverse m scale x ((unitsFn (first m (64 * scale % m)) dv red).eval F x) := fun l hx => by
  obtain ⟨odd, mb, b521, N29, steps, inv⟩ := ok
  have M : (m : Int) ≤ 2 ^ 521 := by exact_mod_cast mb.trans (Nat.pow_le_pow_right (by omega) b521)
  have mp := hp.pos
  have := Fact.mk hp
  set c : Int := 64 * scale % m with hc
  have bc : 0 ≤ c ∧ c < m := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  rw [units_eval, hD, h0, h1, G 7 code.enter rfl, ← begun, G 8 code.last rfl]
  simp only [after_pad]
  generalize hs : begun _ _ = s
  have lo (k) (hk : k < 12) (j) (hj : j < 4) : s.getD (0 + 4 * k + j) 0 = limbOf ([(m : Int), val 64 x, 0, c].getD j 0) k := by
    rw [← hs, begun_get _ _ (by omega)]
    split
    · rw [show j = 1 by omega, show (0 + 4 * k + 1) / 4 = k by omega, cut_eq x (by omega)]; rfl
    · rw [first_get m c (o := 0) (by omega) hk hj]
      by_cases q : j = 1; swap; · interval_cases j <;> first | rfl | exact absurd rfl q
      rw [q, show k = 11 by omega, List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, limbOf, limbOf, if_neg (by omega), if_neg (by omega),
        Int.ediv_eq_zero_of_lt (a := val 64 x) (by omega) (by omega), Int.zero_ediv]
  have md (k) (hk : k < 12) (j) (hj : j < 4) : s.getD (48 + 4 * k + j) 0 = limbOf ([(0 : Int), 0, m, m].getD j 0) k := by
    rw [← hs, begun_get _ _ (by omega), if_neg (by omega), first_get m c (o := 1) (by omega) hk hj]; interval_cases j <;> rfl
  have has : Has s m := ⟨⟨(md · · 0 (by omega)), (md · · 1 (by omega)), (md · · 2 (by omega)), (md · · 3 (by omega))⟩, by
    rw [← hs, begun_get _ _ (by omega), if_neg (by omega), first_last m c 8, Int.toNat_natCast]; exact_mod_cast Nat.dvd_of_mod_eq_zero inv⟩
  obtain ⟨i, hi', ⟨f, g, d0, e0, P, lf, lg, ld, le, rows, W, ⟨bf, bg⟩, -⟩, fin⟩ := d s m c (val 64 x) ⟨by omega, M⟩ ⟨by omega, by omega⟩ (by rw [abs_le]; omega) has
    (lo · · 0 (by omega)) (lo · · 1 (by omega)) (lo · · 2 (by omega)) (lo · · 3 (by omega)) fun j hj => by
      rw [← hs, begun_get _ _ (by omega), if_neg (by omega), first_last]; interval_cases j <;> simp
  have i29 : (i : Int) ≤ 29 := by omega
  have big {z t : Int} (h : |z| ≤ t * m) (ht : t ≤ 32) : |z| ≤ 2 ^ 526 := h.trans (by nlinarith)
  have has1 := after_has (n := 8) (y := D s) le_rfl has
  have rows1 : Rows (after 8 s (D s)) 96 P := fun j hj => by
    rw [after_get (by omega), if_neg (by omega), if_pos (by omega), show 96 + j - 48 = 48 + j by omega, rows j hj]
  obtain ⟨a0, a1, ⟨j, d1, bj, hd, a2⟩, k, e1, bk, he, a3⟩ := u0 _ m f g d0 e0 P ⟨by omega, M⟩ has1 (after_lane (by omega) lf) (after_lane (by omega) lg) (after_lane (by omega) ld)
    (after_lane (by omega) le) rows1 W.rows (by omega) (by omega) (big W.sd (by omega)) (big W.se (by omega))
  have W' := W.pass (by omega) (by omega) le_rfl (j := j) (k := k) (by rw [abs_le]; omega) (by rw [abs_le]; omega) hd he
  have bb := after_le (r := periodThree) (M := m) (X := val 64 x) (n := 48) (i := i) (by omega) (by omega) (by omega)
  have has2 := after_has (y := U0 (after 8 s (D s))) (n := 0) (by omega) has1
  replace a0 := after_lane (n := 0) (x := after 8 s (D s)) (by omega) (a0 _ W.row_f); replace a1 := after_lane (n := 0) (x := after 8 s (D s)) (by omega) (a1 _ W.row_g)
  replace a2 := after_lane (n := 0) (x := after 8 s (D s)) (by omega) a2; replace a3 := after_lane (n := 0) (x := after 8 s (D s)) (by omega) a3
  generalize after 0 (after 8 s (D s)) (U0 (after 8 s (D s))) = t at *
  generalize hy : pad 105 (code.last.eval F t) = y
  have keep (i) (h : i < 96 ∨ i = 104) : y.getD i 0 = t.getD i 0 := by
    rw [← hy, pad_getD _ (by omega), last_eval]
    rcases h with h | rfl
    · rw [List.getD_append _ _ _ _ (by simpa [pad] using h), pad_getD _ h]
    · rw [List.getD_append_right _ _ _ _ (by simp [pad])]; simp [pad]
  have ln {l a} (hl : l < 4) (h : Lane t 0 l a) : Lane y 0 l a := fun k hk => (keep _ (by omega)).trans (h k hk)
  set f1 := (Inversion.after periodThree m (val 64 x) 48 i).f with hf
  obtain ⟨-, -, ⟨k', z, bz, hz, a4⟩, -⟩ := u1 y m _ _ d1 e1 ⟨(1 - f1 % 4 / 2 * 2) * 2 ^ 42, 0, 0, 0⟩ ⟨by omega, M⟩ (has_of has2 fun i hi => keep i (by omega)) (ln (by omega) a0) (ln (by omega) a1)
    (ln (by omega) a2) (ln (by omega) a3) (fun j hj => by
      rw [← hy, pad_getD _ (by omega), last_eval, show t.getD 0 0 = _ from a0 0 (by omega), sign_eq, word_add, List.getD_append_right _ _ _ _ (by simp [pad])]
      interval_cases j <;> simp [pad])
    (by simp only [Mat.RowsLe, abs_zero, add_zero, abs_le]; omega) (by omega) (by omega) (big W'.sd (by push_cast; omega)) (big W'.se (by push_cast; omega))
  obtain ⟨z0, z1, zz⟩ := W.last (scale := scale) (L := 6) odd hx (by rw [hc, ← neg_sub]; exact Int.dvd_self_sub_emod.neg_right)
    (fin.imp_left fun (e : i = N) q => by rw [e]; exact periodThree_unit steps (.of_le (by omega) (by omega) (by omega) (by exact_mod_cast mb)) q) (s := 1 - f1 % 4 / 2 * 2) (z := z) (k := k')
    (by rw [abs_le]; omega) hd (by omega) (by omega) (by omega) (by push_cast at bz; omega) (by rw [hz]; simp)
  lift z to Nat using z0
  obtain ⟨l9, v⟩ := leave_spec G (after_lane (n := 0) (x := y) (by omega) a4) (by omega)
  have p9 {w : List Isa.W} (h : w.length = 9) : pad 9 w = w := List.ext_getElem (by simp [pad, h]) fun i _ h => by simp [pad, h]
  obtain ⟨l', v'⟩ := R _ l9 (by omega)
  rw [p9 l9, p9 l']
  exact ⟨l', v' ▸ Nat.mod_lt _ mp, by rw [v', v, ZMod.natCast_mod]; exact_mod_cast zz⟩

/-- The moduli: variable, number, scale. -/
def moduli : List (String × Nat × Nat) := [("p384i", params384.p, 1), ("n384i", params384.n, 2 ^ 383), ("p521i", params521.p, 1), ("n521i", params521.n, 2 ^ 575)]

theorem calls_met (b) (φ : Nat → List W → List W) (h : ∀ i x, (φ i x).length = 105) :
    ∃ X, ∀ e ∈ ((outside b).map (·.sum)).map fun u => (u, φ u.id), ActsWith text X e.1 fun x y => y = e.2 x := by
  have a : text.funcs.lookup "update" = none ∧ text.funcs.lookup "divide" = none := by rw [text_eq]; decide +kernel
  obtain ⟨X, k⟩ := Modulus.outside_met (P := text) (n := 105) (us := [(("update", [0]), φ 1), (("update", [2 ^ 47]), φ 2), (("divide", [22, b.toNat]), φ (3 + b.toNat)), (("divide", [29, b.toNat]), φ (5 + b.toNat))])
    (by cases b <;> simp only [List.forall_mem_cons] <;> exact ⟨rfl, rfl, rfl, rfl, nofun⟩) (by simp only [List.forall_mem_cons]; exact ⟨⟨a.1, h _⟩, ⟨a.1, h _⟩, ⟨a.2, h _⟩, ⟨a.2, h _⟩, nofun⟩)
  simp only [List.forall_mem_cons] at k
  cases b <;> simp only [outside, List.map, List.forall_mem_cons] <;> exact ⟨X, k.1, k.2.1, k.2.2.1, k.2.2.2.1, nofun⟩

theorem served {divide update} (d : ∀ N ∈ [22, 29], ∀ b x, Divides N x (divide N b x)) (u : ∀ l ∈ [0, 2 ^ 47], ∀ x, Updates (l : Nat) x (update l x)) :
    ∀ v ∈ moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served text (calls divide update f.2) (unitsCall (f.1 ++ v.1)) (Inverse v.2.1 v.2.2) := by
  have one {j : Edge.Sym.Job} {s : Bool} (hj : j ∈ jobs s) {m scale b N red : Nat} {name} (hp : m.Prime) (e : j.sum = unitsCall name j.sum.id) (hN : N = 22 ∨ N = 29)
      (ok : (m % 2 = 1 ∧ m ≤ 2 ^ b ∧ b ≤ 521 ∧ N ≤ 29 ∧ 188 * b ≤ 71 * (48 * N) + 196 ∧ (m * (Modulus.negInv m).toNat + 1) % 2 ^ 48 = 0) ∧ val 64 (constWords 64 9 m) = m ∧
        isFn code [9, red] j.sum.id (unitsFn (first m (64 * scale % m)) (N / 7 * 2 - 3 + s.toNat) red) ∧ isFn code [] red (maskFn m 0) ∧ isFn code [] 0 Modulus.code.sub) :
      Served text (calls divide update s) (unitsCall name) (Inverse m scale) := by
    let φ (i : Nat) (x : List W) := if i < 3 then after 0 x (update (if i = 1 then 0 else 2 ^ 47) x) else after 8 x (divide (if i < 5 then 22 else 29) s x)
    have := Served.of φ (checked s) hj (R := Inverse m scale) (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; rfl)
      (calls_met s φ fun i x => by simp only [φ]; split <;> simp [after]) fun F G o x => by
      rw [isFn_sound G ok.2.2.1]
      refine inverse_gives G hp (D := divide N s) ?_ (o job.update0.sum (by cases s <;> decide)) (o job.update1.sum (by cases s <;> decide)) (d N (by simpa using hN) s) (u 0 (by simp)) (u _ (by simp))
        (Modulus.reduced (isFn_sound G ok.2.2.2.2) (isFn_sound G ok.2.2.2.1) ok.2.1) ok.1 x
      rcases hN with rfl | rfl <;> cases s
      exacts [o job.divide22_0.sum (by decide), o job.divide22_1.sum (by decide), o job.divide29_0.sum (by decide), o job.divide29_1.sum (by decide)]
    rw [e] at this
    exact this.ids (by cases s <;> rfl)
  simp only [moduli, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨one (j := job.units_p384i) (b := 384) (N := 22) (red := 10) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.p_prime ?_ ?_ ?_, one (j := job.unitsPublic_p384i) (b := 384) (N := 22) (red := 10) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.p_prime ?_ ?_ ?_⟩,
    ⟨one (j := job.units_n384i) (b := 384) (N := 22) (red := 13) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.n_prime ?_ ?_ ?_, one (j := job.unitsPublic_n384i) (b := 384) (N := 22) (red := 13) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P384.n_prime ?_ ?_ ?_⟩,
    ⟨one (j := job.units_p521i) (b := 521) (N := 29) (red := 16) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.p_prime ?_ ?_ ?_, one (j := job.unitsPublic_p521i) (b := 521) (N := 29) (red := 16) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.p_prime ?_ ?_ ?_⟩,
    one (j := job.units_n521i) (b := 521) (N := 29) (red := 19) (s := false) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.n_prime ?_ ?_ ?_, one (j := job.unitsPublic_n521i) (b := 521) (N := 29) (red := 19) (s := true) (by simp only [jobs, List.mem_cons, true_or, or_true]) P521.n_prime ?_ ?_ ?_⟩
  all_goals decide +kernel

end NistP.GoSmall.Words.Ifma
