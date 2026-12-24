import RecursiveVerifier.BuiltFieldVerifier
import CircuitAlgebra.WitnessTapes
import LedgerRules.LoadedCircuitFile
/-! The rows of Fr.Rel, for matrices given by lists, are the rows that the row checkers read. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.HiddenFolds TowerField
/-- a 0-1 row from its list of columns -/
def mbL : List ℕ → ℕ → Bool
  | [], _ => false
  | c :: l, y => decide (c = y) ^^ mbL l y
/-- a glue row; columns are moved past o -/
noncomputable def mgL (o : ℕ) : Lc → ℕ → FF
  | [], _ => 0
  | e :: l, y => (if y = e.1 + o then iF e.2 else 0) + mgL o l y
noncomputable def bF (b : Bool) : FF := if b then 1 else 0
theorem bF_xor (a b) : bF (a ^^ b) = bF a + bF b := by cases a <;> cases b <;> simp [bF, CharTwo.add_self_eq_zero]
theorem bF_and {a b c} (h : bF a * bF b = bF c) : (a && b) = c := by cases a <;> cases b <;> cases c <;> simp [bF] at h ⊢
theorem dot_mb (n) (z : ℕ → K) : ∀ l : List ℕ, (∀ c ∈ l, c < n) → dot n (fun y => bF (mbL l y)) (fun y => bF (Bits.col z y)) = bF (Bits.ev z l)
  | [], _ => by simp [dot, mbL, bF, Bits.ev]
  | c :: l, h => by
    rw [Bits.ev, bF_xor, ← dot_mb n z l fun _ m => h _ (.tail _ m)]; simp only [dot, mbL, bF_xor, add_mul, sum_add_distrib]; congr 1
    simp [bF.eq_1 (decide _), h c (.head _)]
theorem ip_mg (n o) (w : ℕ → K) : ∀ l : Lc, (∀ e ∈ l, e.1 + o < 2 ^ n) → ip n (mgL o l) (fun y => ek (w y)) = iF (lcv (fun i => w (i + o)) l)
  | [], _ => by simp [ip, mgL, lcv, iF_zero]
  | e :: l, h => by
    rw [lcv, iF_add, iF_mul, ← ip_mg n o w l fun _ m => h _ (.tail _ m)]; simp only [ip, mgL, add_mul, sum_add_distrib]; congr 1
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, h e (.head _), if_true]; exact congrArg _ (RowChecker.iF_kT _).symm
theorem iF_dotv (w) : ∀ l : List (Lc × Lc), iF (dotv w l) = (l.map fun e => iF (lcv w e.1) * iF (lcv w e.2)).sum
  | [] => iF_zero
  | e :: l => by rw [dotv, iF_add, iF_mul, iF_dotv w l]; rfl
variable {s : Shp} {kl : ℕ → ℕ → List ℕ} {G : ℕ → ℕ → Lc} {w x : ℕ → K}
/-- blocks of the zone -/
abbrev Shp.zb (s : Shp) : ℕ := if s.zk then 2 ^ s.k0 else 0
/-- The rows on words, blocks counted from the end of the zone -/
theorem rows (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ q r, ∀ e ∈ G q r, e.1 + 256 * s.zb < 2 ^ (s.nb + 8))
    (h : ({ s.fr fun q r => mbL (kl q r) with Mg := fun q r => mgL (256 * s.zb) (G q r) } : Fr FF HiddenFolds.Cl).Rel (fun j => ek (x j)) fun y => ek (w y)) : let v := fun i => w (i + 256 * s.zb)
    (∀ j < 8, v (168 + j) = x j) ∧ (∀ j, j + s.zb < 2 ^ s.nb → ∀ r < 16384, (Bits.ev (RowChecker.blk v j) (kl 0 r) && Bits.ev (RowChecker.blk v j) (kl 1 r)) = Bits.ev (RowChecker.blk v j) (kl 2 r)) ∧
    ∀ r < 2 ^ (s.nb + 2), fmul (lcv v (G 0 r)) (lcv v (G 1 r)) = lcv v (G 2 r) ∧ lcv v (G 3 r) = T.zero ∧ dotv v ((List.range 8).map fun i => (G (16 + i) r, G (24 + i) r)) = lcv v (G 8 r) := by
  intro v; obtain ⟨a, b, c⟩ := h
  refine ⟨fun j l => (congrArg w (show 168 + j + 256 * s.zb = 256 * s.zb + 168 + j by omega)).trans (ek_inj (c j l)), fun j l r m => bF_and ?_, fun r m => ?_⟩
  · have := a _ l r m
    have e : ({ s.fr fun q r => mbL (kl q r) with Mg := fun q r => mgL (256 * s.zb) (G q r) } : Fr FF HiddenFolds.Cl).z (fun y => ek (w y)) (j + s.zb) = fun y => bF (Bits.col (RowChecker.blk v j) y) := funext fun y => by
      rw [Fr.z, if_neg (Nat.not_lt.2 (Nat.le_add_left _ _))]; refine (cd_ek _ _).trans ?_
      rw [show y % 256 + 256 * (j + s.zb) = 256 * j + y % 256 + 256 * s.zb by ring]; rfl
    simp only [Fr.bl, e] at this
    simp only [← dot_mb 16384 _ _ (hk _ _)]; exact this
  · have := b r m
    simp only [Fr.gl, ip_mg _ _ _ _ (hG _ _)] at this
    exact ⟨iF_inj (by rw [iF_mul]; exact this.1), (iF_eq_zero _).1 this.2.1, iF_inj (by rw [iF_dotv, ← this.2.2, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl)⟩
/-- for the matrices read from a byte array: no slot has a row from 2^(nb+2) on -/
theorem glue_sat {b : ByteArray} {n} {v : ℕ → K} (e : G = CompiledCircuits.matC b (CompiledCircuits.offs b) (2 ^ min (CompiledCircuits.wd b 4) 13)) (z : ∀ q r, n ≤ r → G q r = [])
    (h : ∀ r < n, fmul (lcv v (G 0 r)) (lcv v (G 1 r)) = lcv v (G 2 r) ∧ lcv v (G 3 r) = T.zero ∧ dotv v ((List.range 8).map fun i => (G (16 + i) r, G (24 + i) r)) = lcv v (G 8 r)) : (CompiledCircuits.glueC b).Sat v := by
  have all : ∀ r, fmul (lcv v (G 0 r)) (lcv v (G 1 r)) = lcv v (G 2 r) ∧ lcv v (G 3 r) = T.zero ∧ dotv v ((List.range 8).map fun i => (G (16 + i) r, G (24 + i) r)) = lcv v (G 8 r) := fun r => by
    by_cases l : r < n; exact h r l
    simp only [z _ r (not_lt.1 l), lcv]
    exact ⟨iF_inj (by rw [iF_mul, iF_zero, mul_zero]), trivial, iF_inj (by simp [iF_dotv, lcv, iF_zero])⟩
  simp only [CompiledCircuits.glueC, Glue.Sat, List.forall_mem_map, ← e]
  exact ⟨fun r _ => (all r).1, fun r _ => (all r).2.1, fun r _ => (all r).2.2⟩
/-- the rows on words for the statement x -/
def RowsW (s : Shp) (kl : ℕ → ℕ → List ℕ) (G : ℕ → ℕ → Lc) (x : List K) (v : ℕ → K) : Prop := (∀ j < 8, v (168 + j) = x.getD j 0) ∧
  (∀ j, j + s.zb < 2 ^ s.nb → ∀ r < 16384, (Bits.ev (RowChecker.blk v j) (kl 0 r) && Bits.ev (RowChecker.blk v j) (kl 1 r)) = Bits.ev (RowChecker.blk v j) (kl 2 r)) ∧
  ∀ r < 2 ^ (s.nb + 2), fmul (lcv v (G 0 r)) (lcv v (G 1 r)) = lcv v (G 2 r) ∧ lcv v (G 3 r) = T.zero ∧ dotv v ((List.range 8).map fun i => (G (16 + i) r, G (24 + i) r)) = lcv v (G 8 r)
/-- the verifier for block lists kl and the glue rows G x of the circuit that x names -/
noncomputable def Shp.VL (s : Shp) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) := (s.builtIop fun q r => mbL (kl q r)).V fun x q r => mgL (256 * s.zb) (G x q r)
/-- a member of the list near the first table holds words that satisfy the rows -/
def Shp.Dec (s : Shp) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) (U : List (Tab (List K))) (o : List K × List K) : Prop := let Z := s.builtIop fun q r => mbL (kl q r)
  ∃ f, Z.Cd (2 ^ s.k0 + 1) (fun x => (U.headD (fun _ => none) x).map (s.dc o.2)) f ∧ ∃ w : ℕ → K, (∀ y, Z.wd f y = ek (w y)) ∧ RowsW s kl (G o.1) o.1 fun i => w (i + 256 * s.zb)
theorem Shp.sound_rows [Fintype HiddenFolds.Cl] (h : s.ok) {G : List K → ℕ → ℕ → Lc} (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * s.zb < 2 ^ (s.nb + 8)) :
    (s.VL kl G).Safe (1 / 2 ^ 132) (s.Dec kl G) [] :=
  IOP.Safe.mono le_rfl (fun _ o _ ⟨f, a, w, e, r⟩ => ⟨f, a, w, e, rows (x := (o.1.getD · 0)) hk (hG o.1) r⟩) (Shp.sound _ h _)
#print axioms Shp.sound_rows
#print axioms rows
#print axioms glue_sat
end RecursiveVerifier
