import Small.Bridge.Rel
/-! Vectors of elements: the lanes of the small machine against the words of the model. -/
namespace Small.Bridge
open Isa Isa.Core

/-- The low w bits of g 0, g 1, … side by side. -/
def cat (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => g 0 % 2 ^ w + 2 ^ w * cat w k fun t => g (t + 1)
theorem cat_congr {w : Nat} : ∀ {k} {g g' : Nat → Nat}, (∀ t < k, g t % 2 ^ w = g' t % 2 ^ w) → cat w k g = cat w k g'
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by rw [cat, cat, h 0 (by omega), cat_congr fun t ht => h (t + 1) (by omega)]
theorem cat_add (w j : Nat) : ∀ (k : Nat) (g : Nat → Nat), cat w (j + k) g = cat w j g + 2 ^ (j * w) * cat w k fun t => g (j + t) := by
  induction j with
  | zero => intro k g; simp [cat]
  | succ j ih =>
    intro k g
    rw [Nat.add_right_comm, cat, cat, ih, Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add, Nat.succ_mul, Nat.add_comm w]
    simp only [Nat.add_right_comm j 1, Nat.add_assoc]
theorem lanes_cat (f : Nat → Nat → Nat) (w : Nat) (hf : ∀ x y, x < 2 ^ w → y < 2 ^ w → f x y < 2 ^ w) : ∀ k a b,
    lanes f w k a b = cat w k fun t => f (a / 2 ^ (t * w) % 2 ^ w) (b / 2 ^ (t * w) % 2 ^ w)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    have p := Nat.two_pow_pos w
    rw [lanes, cat, lanes_cat f w hf k]
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hf _ _ (Nat.mod_lt _ p) (Nat.mod_lt _ p)), Nat.div_div_eq_div_mul,
      ← Nat.pow_add, Nat.succ_mul, Nat.add_comm w]
theorem splat_cat {w a : Nat} (h : a < 2 ^ w) : ∀ k, splat w a k = cat w k fun _ => a
  | 0 => rfl
  | k + 1 => by rw [splat, cat, splat_cat h k, Nat.mod_eq_of_lt h]

theorem ext_div (x : W) (lo : Nat) {w : Nat} (h : w ≤ 64) : (x.ext lo w).toNat = x.toNat / 2 ^ lo % 2 ^ w := by
  rw [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) h))
theorem cat_lt (w : Nat) : ∀ k g, cat w k g < 2 ^ (k * w)
  | 0, _ => by simp [cat]
  | k + 1, g => by
    have a := cat_lt w k fun t => g (t + 1)
    have b := Nat.mod_lt (g 0) (Nat.two_pow_pos w)
    rw [cat, Nat.succ_mul, Nat.add_comm _ w, Nat.pow_add]
    calc _ < 2 ^ w * ((cat w k fun t => g (t + 1)) + 1) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ a
def orW (l : List W) : W := l.foldr (· ||| ·) 0
theorem orW_toNat {w : Nat} (hw : 0 < w) (g : Nat → W) : ∀ k s, (s + k) * w ≤ 64 →
    (orW ((List.range' s k).map fun t => Op.eval .shl ((g t).ext 0 w) (.ofNat 64 (t * w)) 0)).toNat =
      2 ^ (s * w) * cat w k fun t => (g (s + t)).toNat
  | 0, _, _ => by simp [orW, cat]
  | k + 1, s, h => by
    have h1 : s * w + w ≤ 64 := by rw [Nat.add_mul, Nat.succ_mul] at h; omega
    have ih := orW_toNat hw g k (s + 1) (by rw [Nat.add_right_comm]; exact h)
    have e : (BitVec.ofNat 64 (s * w)).toNat = s * w := by rw [BitVec.toNat_ofNat]; omega
    have b := Nat.mod_lt (g s).toNat (Nat.two_pow_pos w)
    have c : (g s).toNat % 2 ^ w * 2 ^ (s * w) < 2 ^ 64 :=
      calc _ < 2 ^ w * 2 ^ (s * w) := Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos _)
        _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [List.range'_succ, List.map_cons, orW, List.foldr_cons, BitVec.toNat_or]
    erw [ih]
    simp only [Op.eval, e, if_pos (show s * w < 64 by omega), BitVec.toNat_shiftLeft, ext_div _ 0 (show w ≤ 64 by omega), Nat.pow_zero,
      Nat.div_one, Nat.shiftLeft_eq, Nat.mod_eq_of_lt c, cat, Nat.add_zero, Nat.add_right_comm s 1, Nat.add_assoc]
    rw [Nat.add_comm (_ % _), Nat.two_pow_add_eq_or_of_lt b, Nat.mul_comm (2 ^ (s * w)), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib,
      Nat.or_comm, Nat.shiftLeft_eq (2 ^ w * _), Nat.succ_mul, Nat.pow_add]
    congr 1; ac_rfl

def Elem (w : Nat) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
/-- Word l of the vector with the elements g of w bits. -/
def packW (w : Nat) (g : Nat → W) (l : Nat) : W :=
  if w = 64 then g l else orW ((List.range (64 / w)).map fun t => Op.eval .shl ((g (l * (64 / w) + t)).ext 0 w) (.ofNat 64 (t * w)) 0)
theorem packW_toNat {w : Nat} (hw : Elem w) (g : Nat → W) (l : Nat) :
    (packW w g l).toNat = cat w (64 / w) fun t => (g (l * (64 / w) + t)).toNat := by
  unfold packW
  split
  · next e => subst e; simp [cat, Nat.mod_eq_of_lt (g l).isLt]
  · have := orW_toNat (w := w) (by rcases hw with e | e | e | e <;> omega) (fun t => g (l * (64 / w) + t)) (64 / w) 0
      (by rcases hw with e | e | e | e <;> subst e <;> decide)
    simpa [List.range_eq_range'] using this
/-- Both words. -/
theorem pack_cat {w : Nat} (hw : Elem w) (g : Nat → W) :
    (packW w g 0).toNat + 2 ^ 64 * (packW w g 1).toNat = cat w (128 / w) fun t => (g t).toNat := by
  have a : 128 / w = 64 / w + 64 / w ∧ 64 / w * w = 64 := by rcases hw with e | e | e | e <;> subst e <;> decide
  rw [packW_toNat hw, packW_toNat hw, a.1, cat_add, a.2]; simp
theorem lanes_pack {w : Nat} (hw : Elem w) {f : Nat → Nat → Nat} (hf : ∀ x y, x < 2 ^ w → y < 2 ^ w → f x y < 2 ^ w) {a b : Nat} {g : Nat → W}
    (hg : ∀ j < 128 / w, (g j).toNat % 2 ^ w = f (a / 2 ^ (j * w) % 2 ^ w) (b / 2 ^ (j * w) % 2 ^ w)) :
    (packW w g 0).toNat + 2 ^ 64 * (packW w g 1).toNat = lanes f w (128 / w) a b := by
  have p := Nat.two_pow_pos w
  rw [pack_cat hw, lanes_cat f w hf]
  exact cat_congr fun t ht => by rw [hg t ht, Nat.mod_eq_of_lt (hf _ _ (Nat.mod_lt _ p) (Nat.mod_lt _ p))]
theorem splat_pack {w : Nat} (hw : Elem w) {a : Nat} {g : Nat → W} (hg : ∀ j < 128 / w, (g j).toNat % 2 ^ w = a % 2 ^ w) :
    (packW w g 0).toNat + 2 ^ 64 * (packW w g 1).toNat = splat w (a % 2 ^ w) (128 / w) := by
  rw [pack_cat hw, splat_cat (Nat.mod_lt _ (Nat.two_pow_pos w))]
  exact cat_congr fun t ht => by rw [hg t ht, Nat.mod_mod]

/-- Element j of w bits of vector register v. -/
def elW (ρ : Loc → W) (v w j : Nat) : W := if w = 64 then ρ (.v v j) else (ρ (.v v (j * w / 64))).ext (j * w % 64) w
theorem elW_toNat {w : Nat} (hw : Elem w) (ρ : Loc → W) (v : Nat) {j : Nat} (hj : j < 128 / w) :
    (elW ρ v w j).toNat = wide ρ v / 2 ^ (j * w) % 2 ^ w := by
  have a := (ρ (.v v 0)).isLt
  have b := (ρ (.v v 1)).isLt
  unfold elW wide
  have : ∀ n, j < n → n = 16 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨
    j = 14 ∨ j = 15 := by omega
  have c := this 16 (by rcases hw with e | e | e | e <;> subst e <;> omega) rfl
  rcases hw with e | e | e | e <;> subst e <;> rcases c with c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c <;> subst c <;>
    first | (exfalso; revert hj; decide) | (simp [ext_div] <;> omega)
theorem wide_lt (ρ : Loc → W) (v : Nat) : wide ρ v < 2 ^ 128 := by
  have a := (ρ (.v v 0)).isLt
  have b := (ρ (.v v 1)).isLt
  unfold wide; omega

/-! The expressions of both models -/
variable (sym : Sym → W) (nx : W) (ρ : Loc → W) (ld : Nat → W)
theorem _root_.Small.X64.orAll_eval : ∀ l : List E, (X86.Vec.orAll l).eval sym nx ρ ld = orW (l.map (·.eval sym nx ρ ld))
  | [] => rfl
  | [e] => by simp [X86.Vec.orAll, orW]
  | e :: e' :: r => congrArg (e.eval sym nx ρ ld ||| ·) (X64.orAll_eval (e' :: r))
theorem _root_.Small.A64.orAll_eval : ∀ l : List E, (Isa.A64.orAll l).eval sym nx ρ ld = orW (l.map (·.eval sym nx ρ ld))
  | [] => rfl
  | [e] => by simp [Isa.A64.orAll, orW]
  | e :: e' :: r => congrArg (e.eval sym nx ρ ld ||| ·) (A64.orAll_eval (e' :: r))
theorem _root_.Small.X64.pack_eval (w : Nat) (f : Nat → E) (l : Nat) :
    (X86.Vec.pack w f l).eval sym nx ρ ld = packW w (fun j => (f j).eval sym nx ρ ld) l := by
  unfold X86.Vec.pack packW
  split
  · rfl
  · rw [X64.orAll_eval, List.map_map]; rfl
theorem _root_.Small.A64.pack_eval {w : Nat} (hw : w ≤ 64) (f : Nat → E) (l : Nat) :
    (Isa.A64.pack w f l).eval sym nx ρ ld = packW w (fun j => (f j).eval sym nx ρ ld) l := by
  unfold Isa.A64.pack packW
  by_cases e : w = 64
  · simp [e]
  · rw [if_neg (by simpa using e), if_neg e, A64.orAll_eval, List.map_map]
    simp only [E.trunc, if_pos (show w < 64 by omega)]; rfl
theorem _root_.Small.X64.el_eval (v n w j : Nat) : (X86.Vec.el (.v v n) w j).eval sym nx ρ ld = elW ρ v w j := by
  unfold X86.Vec.el elW; split <;> rfl
theorem _root_.Small.A64.el_eval (v w j : Nat) : (Isa.A64.el v w j).eval sym nx ρ ld = elW ρ v w j := by
  unfold Isa.A64.el elW
  by_cases e : w = 64 <;> simp [e] <;> rfl

/-! Elements -/
theorem mod_pow_mod (x : Nat) {w : Nat} (h : w ≤ 64) : x % 2 ^ 64 % 2 ^ w = x % 2 ^ w := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
theorem elem_add {w : Nat} (h : w ≤ 64) (x y : W) : (x + y).toNat % 2 ^ w = Alu.add.eval w x.toNat y.toNat := by
  rw [BitVec.toNat_add, mod_pow_mod _ h]; rfl
theorem elem_mul {w : Nat} (h : w ≤ 64) (x y : W) : (x * y).toNat % 2 ^ w = Alu.mul.eval w x.toNat y.toNat := by
  rw [BitVec.toNat_mul, mod_pow_mod _ h]; rfl
theorem elem_sub {w : Nat} (h : Elem w) (x y : W) (hy : y.toNat < 2 ^ w) : (x - y).toNat % 2 ^ w = Alu.sub.eval w x.toNat y.toNat := by
  rw [BitVec.toNat_sub, Alu.eval]
  rcases h with e | e | e | e <;> subst e <;> omega
theorem elem_shl {w k : Nat} (h : w ≤ 64) (hk : k < w) (x z : W) :
    (Op.eval .shl x (.ofNat 64 k) z).toNat % 2 ^ w = Alu.shl.eval w x.toNat k := by
  have e : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  simp only [Op.eval, e, if_pos (show k < 64 by omega), BitVec.toNat_shiftLeft, mod_pow_mod _ h, Alu.eval, Nat.mod_eq_of_lt hk]
theorem elem_shr {w k : Nat} (h : w ≤ 64) (hk : k < w) (x z : W) (hx : x.toNat < 2 ^ w) :
    (Op.eval .shr x (.ofNat 64 k) z).toNat % 2 ^ w = Alu.shr.eval w x.toNat k := by
  have e : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  simp only [Op.eval, e, if_pos (show k < 64 by omega), BitVec.toNat_ushiftRight, Alu.eval, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx)
/-- The results of the operations on elements fit. -/
theorem eval_lt {op : Alu} (h : op matches .add | .sub | .mul | .and | .or | .xor | .shl | .shr) {w x y : Nat} (hx : x < 2 ^ w)
    (hy : (op matches .shl | .shr) ∨ y < 2 ^ w) : op.eval w x y < 2 ^ w := by
  have p := Nat.two_pow_pos w
  cases op <;> simp only [Alu.eval] <;> simp at h hy
  · exact Nat.mod_lt _ p
  · exact Nat.mod_lt _ p
  · exact Nat.mod_lt _ p
  · exact Nat.and_lt_two_pow _ hy
  · exact Nat.or_lt_two_pow hx hy
  · exact Nat.xor_lt_two_pow hx hy
  · exact Nat.mod_lt _ p
  · exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx
/-- An operation on the two words of vectors. -/
theorem lanes_two (f : Nat → Nat → Nat) (ρ : Loc → W) (a b : Nat) : lanes f 64 (128 / 64) (wide ρ a) (wide ρ b) =
    f (ρ (.v a 0)).toNat (ρ (.v b 0)).toNat + 2 ^ 64 * f (ρ (.v a 1)).toNat (ρ (.v b 1)).toNat := by
  have low (v) : wide ρ v % 2 ^ 64 = (ρ (.v v 0)).toNat ∧ wide ρ v / 2 ^ 64 % 2 ^ 64 = (ρ (.v v 1)).toNat := by
    have a := (ρ (.v v 0)).isLt
    have b := (ρ (.v v 1)).isLt
    unfold wide; omega
  simp only [show 128 / 64 = 2 from rfl, lanes, (low _).1, (low _).2, Nat.mul_zero, Nat.add_zero]

end Small.Bridge
