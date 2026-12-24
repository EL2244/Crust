import RimeCapped.Levers.Witness.Claims
/-! # The specified offset program, and its value on the path of the witnesses

Centre and the parts of the file are those of specs/glaze-centred.md (sections 4 and 5), and Off is that of specs/rime-capped-levers.md (section 6). Division
rounds down, as the shifts do. A byte past the end of the file reads 0. -/
noncomputable section
namespace RimeCapped.Levers.Wit.File
open Classical Finset Function Common

def sgn (n : ℕ) (a : ℤ) : ℤ := (a + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)
/-- The signed integer of n bytes from the byte s, low byte first. -/
def signed (F : Bytes) (s n : ℕ) : ℤ := sgn (8 * n) (∑ i ∈ range n, 256 ^ i * ((F.getD (s + i) 0).val : ℤ))
def dual (F : Bytes) (j p : ℕ) : ℤ := ((F.getD (128 * j + p / 2) 0).val / 16 ^ (p % 2) % 16 : ℕ)
def mu (F : Bytes) (j i : ℕ) : ℤ := signed F (65536 + 2 * (∑ j' ∈ range j, (511 - j') + (i - (j + 1)))) 2
def basis (F : Bytes) (j p : ℕ) : ℤ := signed F (225088 + 3 * (256 * j + p)) 3
def v0 (F : Bytes) : Vec 1 ℤ := fun p => signed F (618304 + 3 * p) 3
def phase (v : Fq) : ℤ := ((v.val * 2 ^ 16 + q / 2) / q % 2 ^ 16 : ℕ)
/-- Step 3 of Centre at the index j. -/
def sweep (F : Bytes) (g : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  update g j (sgn 16 (g j - 16 * (sgn 32 (512 * g j + ∑ i ∈ Ioo j 512, mu F j i * g i + 4096) / 2 ^ 13)))
def centre (F : Bytes) (w : Fin 256 → Fq) (p : Fin 256) : ℤ :=
  let g := (List.range 192).reverse.foldl (sweep F) fun j => (∑ p : Fin 256, dual F j p * ((phase (w p) + 128) / 2 ^ 8 % 16) + 8) % 16 - 8
  sgn 24 (∑ j ∈ range 512, g j * basis F j p) / 2 ^ 4
/-- Off(F, e, β) on the key k: u = (u₀, X^b, 0, 0, 0). -/
def off (L0 : ℕ+) (k : Public) (F : Bytes) (e : Fin (2 ^ 16)) (β : Fin 256 → ZMod L0) : Vec 5 ℤ :=
  let x : Vec 5 ℤ := fun i => if i.divNat = 1 ∧ i.modNat.val = e.val / 512 then 1 else 0
  let w (p : Fin 256) : Fq := (523776 / L0 * (β p).val : ℕ) + (k.1.2.app (modq x) - scaleUp (high k.2)) (finProdFinEquiv (0, p))
  fun i => if i.divNat = 0 then centre F w i.modNat + rot (e.val : ZMod 512) (v0 F) (finProdFinEquiv (0, i.modNat)) else x i
/-- **The specified Off meets the premise of the runs that sign.** On each file with no entry of v₀ over 2^17 in size, as Rate asks, Off is short at the matrix 0,
the key 0 and β = 0, where Centre gives 0. Nothing is claimed at other keys or values β. -/
def OffShort : Prop := ∀ L0 F, size (v0 F) ≤ 2 ^ 17 → ∀ e, size (off L0 ((0, 0), 0) F e 0) < 524288 - 196
/-- **The honest run can sign at each row with the specified Off,** on each such file. -/
def OffSigns : Prop := ∀ r ∈ rows, ∀ rate F, size (v0 F) ≤ 2 ^ 17 →
  ∃ D : Draws (r.row (widest r (off _) rate)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧
    ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid F msg) (Signed D 55 msg)
end RimeCapped.Levers.Wit.File
