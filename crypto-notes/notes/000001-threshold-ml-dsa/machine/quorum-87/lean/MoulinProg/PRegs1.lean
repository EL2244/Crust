import Model.Batch.IndexLevels
import MoulinProg.PTable
/-! The packed batch: the tables of the coin program against the forms of the model. -/
namespace Threshold.JPf.Pk
open MM Threshold.JCode
open MM.Index

/-- The register of a result. -/
def regOf (r : Ref) : Nat :=
  (match r.rnd with | 4 => 0 | 5 => 356 | 6 => 515 | 7 => 702 | 8 => 1532 | 9 => 1598 | _ => 1628) + r.idx
def codeOf (x : Int) : Nat := (x + 2).toNat
/-- The row of the form φ, filled up to w terms. -/
def rowN (w : Nat) (φ : CF) : List Nat :=
  (8 * 1642 + codeOf φ.2) :: φ.1.map (fun t => 8 * regOf t.2 + codeOf t.1) ++ List.replicate (w - (φ.1.length + 1)) 2
def rowOk (w : Nat) (φ : CF) : Bool :=
  φ.1.length + 1 ≤ w && -2 ≤ φ.2 && φ.2 ≤ 2 && φ.1.all fun t => -2 ≤ t.1 && t.1 ≤ 2 && t.2.before 11
def rowsOk (o w : Nat) (l : List CF) : Bool := (pcoin.drop o).take (w * l.length) == l.flatMap (rowN w) && l.all (rowOk w)
def prs (n : Nat) : List CF := (single n).flatMap fun p => [p.1, p.2]
/-- The seven small forms of side s in round 11. -/
def ends (s : Nat) : List CF := [(seg (r10 s).2 0).1, (seg (u10 s).2 0).2, (seg (u10 s).2 1).1, (seg (u10 s).2 0).1,
  (seg (a10 s).2 0).2, (seg (a10 s).2 1).1, (seg (a10 s).2 0).1]
theorem pcoin_len : pcoin.length = 11018 := by decide +kernel
theorem pcoin_lt : pcoin.all (· < 65536) = true := by decide +kernel
theorem rows5 : rowsOk 0 2 (prs 5) = true := by decide +kernel
theorem rows6 : rowsOk 636 4 (prs 6) = true := by decide +kernel
theorem rows7 : rowsOk 2132 5 (prs 7) = true := by decide +kernel
theorem rows8 : rowsOk 9792 6 (prs 8) = true := by decide +kernel
theorem rows9 : rowsOk 10248 7 (prs 9) = true := by decide +kernel
theorem rows10 : rowsOk 10668 8 (prs 10) = true := by decide +kernel
theorem rows11 : rowsOk 10892 9 (ends 0 ++ ends 1) = true := by decide +kernel
/-- The register x holds the monomial φ: 1, 0, or a result. -/
def monOk (x : Nat) (φ : CF) : Bool := match φ with
  | ([], c) => (c == 1 && x == 1642) || (c == 0 && x == 1643)
  | ([t], c) => t.1 == 1 && c == 0 && x == regOf t.2 && t.2.before 11
  | _ => false
def monsOk (o n : Nat) (m : Nat → CF) : Bool := o + n ≤ 1248 && ((pmon.drop o).take n).zipIdx.all fun x => monOk x.1 (m x.2)
theorem pmon_len : pmon.length = 1248 ∧ pmon.all (· < 1644) = true := by decide +kernel
theorem mons : monsOk 0 256 mU = true ∧ (∀ k, k < 7 → monsOk (256 + 64 * k) 64 (mD k) = true) ∧ ∀ s, s < 2 →
    monsOk (704 + 16 * s) 16 (mA s) = true ∧ monsOk (992 + 128 * s) 128 (mR s) = true ∧
    ∀ k, k < 16 → monsOk (736 + 128 * s + 8 * k) 8 (mE s k) = true := by decide +kernel
theorem pcut_eq : pcut = (List.range 256).map (fun β => cut Lighter.row87p.F 42 (flip 0 256 β)) ++
    (List.range 256).map (fun β => cut Lighter.row87p.F 42 (flip 1 256 β)) ++ (List.range 16).map (cut Lighter.row87p.A 46) := by decide +kernel
theorem pbase_eq : pbase = (List.range 256).map (fun β => base Lighter.row87p.F 42 (flip 0 256 β)) ++
    (List.range 256).map (fun β => base Lighter.row87p.F 42 (flip 1 256 β)) ++ (List.range 16).map (base Lighter.row87p.A 46) ++
    (List.range 256).map (fun β => if flip 0 256 β < 152 then 1 else 0) ++ (List.range 256).map (fun β => if flip 1 256 β < 152 then 1 else 0) := by
  decide +kernel
theorem pcut_lt : pcut.all (· < 2 ^ 46) = true ∧ pbase.all (· < 64) = true := by decide +kernel

theorem chunk {α : Type} (f : α → List Nat) (c : Nat) : ∀ (l : List α) (x : Nat) (h : x < l.length), (∀ a ∈ l, (f a).length = c) →
    ((l.flatMap f).drop (c * x)).take c = f l[x]
  | a :: l, 0, _, e => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (e a (by simp))]; rfl
  | a :: l, x + 1, h, e => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (e a (by simp))]
    exact chunk f c l x (by simpa using h) fun b hb => e b (by simp [hb])
theorem rowN_len {w : Nat} {φ : CF} (h : rowOk w φ = true) : (rowN w φ).length = w := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [rowN, List.length_append, List.length_cons, List.length_map, List.length_replicate]; omega
theorem rows_at {o w x : Nat} {l : List (CF)} (h : rowsOk o w l = true) (hx : x < l.length) :
    rowOk w l[x] = true ∧ (pcoin.drop (o + w * x)).take w = rowN w l[x] := by
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.2 _ (List.getElem_mem hx), ?_⟩
  rw [← chunk (rowN w) w l x hx fun a ha => rowN_len (h.2 a ha), ← h.1, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left]
  have : w * (x + 1) ≤ w * l.length := Nat.mul_le_mul_left _ hx
  rw [Nat.mul_succ] at this; omega
theorem pairs_at : ∀ (l : List Prd) (x : Nat) (d : Prd), x < l.length → (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length ∧
    (l.flatMap fun p => [p.1, p.2])[2 * x]? = some (l.getD x d).1 ∧ (l.flatMap fun p => [p.1, p.2])[2 * x + 1]? = some (l.getD x d).2
  | a :: l, 0, d, _ => ⟨by simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]; omega, rfl, rfl⟩
  | a :: l, x + 1, d, h => by
    have := pairs_at l x d (by simpa using h)
    exact ⟨by rw [List.flatMap_cons, List.length_append, this.1]; simp only [List.length_cons, List.length_nil]; omega, this.2.1, this.2.2⟩
theorem prs_at {n x : Nat} (hx : x < (single n).length) : ∃ h : 2 * x + 1 < (prs n).length,
    (prs n)[2 * x] = ((single n).getD x (CF.cst 0, CF.cst 0)).1 ∧ (prs n)[2 * x + 1] = ((single n).getD x (CF.cst 0, CF.cst 0)).2 := by
  obtain ⟨a, b⟩ := pairs_at (single n) x (CF.cst 0, CF.cst 0) hx
  have h : 2 * x + 1 < (prs n).length := by unfold prs; omega
  exact ⟨h, (List.getElem_eq_iff _).2 b.1, (List.getElem_eq_iff _).2 b.2⟩
/-- The number of single products of a coin in round n. -/
def mOf (n : Nat) : Nat := if n = 5 then 159 else if n = 6 then 187 else if n = 7 then 766 else if n = 8 then 38 else if n = 9 then 30 else 14
theorem single_len : ∀ n, n < 11 → 5 ≤ n → (single n).length = mOf n := by decide +kernel
theorem regOf_lt {r : Index.Ref} (h : r.before 11 = true) : regOf r < 1642 := by
  obtain ⟨_, b, c, d⟩ := Index.before_iff h
  obtain ⟨n, k⟩ := r
  simp only at b c d
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Index.per, regOf] at * <;> omega
end Threshold.JPf.Pk
