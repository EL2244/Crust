import Model.Lighter.PoChk
import Model.Lighter.Model
/-! The moments of an entry. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
theorem forceI_eq {α : Type} (x : Int) (k : Int → α) : forceI x k = k x := by
  cases x with
  | ofNat n => exact force_eq n fun m => k (Int.ofNat m)
  | negSucc n => exact force_eq n fun m => k (Int.negSucc m)
theorem normI_eq (l : List Int) : ∀ k, normI l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; show forceI x (fun x' => normI l fun t => k (x' :: t)) = _; rw [forceI_eq]; exact ih _
theorem addPow_cons (y a : Nat) (l : List Nat) (c : Nat) : addPow y (a :: l) c = (a + c) :: addPow y l (c * y) := by
  show force (Nat.add a c) (fun s => force (Nat.mul c y) fun p' => s :: addPow y l p') = _
  rw [force_eq, force_eq]; rfl
theorem addPow_spec (y : Nat) (l : List Nat) : ∀ c, (addPow y l c).length = l.length ∧
    ∀ j, j < l.length → (addPow y l c).getD j 0 = l.getD j 0 + c * y ^ j := by
  induction l with
  | nil => intro c; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons a l ih =>
    intro c
    rw [addPow_cons]
    refine ⟨by rw [List.length_cons, List.length_cons, (ih _).1], fun j hj => ?_⟩
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, List.getD_cons_succ, (ih _).2 j (by simpa using hj), Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm y]

def dotL : List Int → (Nat → Bool) → Int
  | [], _ => 0
  | a :: w, s => cond (s 0) a (-a) + dotL w fun i => s (i + 1)
def wL : List (List Int) → List Int → (Nat → Bool) → List Int
  | [], w, _ => w
  | r :: rows, w, t => wL rows (List.zipWith (fun a b => cond (t 0) (a + b) (a - b)) w r) fun i => t (i + 1)
noncomputable def gq (den j : Nat) (x : Int) : ℝ := ((x / den : Int) : ℝ) ^ (2 * j)
noncomputable def inE (den j : Nat) (w : List Int) (x : Int) : ℝ := vecE LawsA.bE false w.length fun s => gq den j (x + dotL w s)

theorem inE_cons (den j : Nat) (a : Int) (w : List Int) (x : Int) :
    inE den j (a :: w) x = (inE den j w (x - a) + inE den j w (x + a)) / 2 := by
  rw [inE, List.length_cons, BasicAux.vecE_succ]
  show (vecE LawsA.bE false w.length (fun s => gq den j (x + (-a + dotL w s)))
    + vecE LawsA.bE false w.length (fun s => gq den j (x + (a + dotL w s)))) / 2 = _
  rw [show (fun s => gq den j (x + (-a + dotL w s))) = fun s => gq den j (x - a + dotL w s) from
      funext fun s => congrArg _ (by omega),
    show (fun s => gq den j (x + (a + dotL w s))) = fun s => gq den j (x + a + dotL w s) from funext fun s => congrArg _ (by omega)]
  rfl

theorem inner_spec (den : Nat) (w : List Int) : ∀ x acc, (inner den w x acc).length = acc.length ∧
    ∀ j, j < acc.length → at' (inner den w x acc) j = at' acc j + 2 ^ w.length * inE den j w x := by
  induction w with
  | nil =>
    intro x acc
    have e : inner den [] x acc = addPow ((x / den).natAbs * (x / den).natAbs) acc 1 := by
      show force (x / den).natAbs (fun z => force (Nat.mul z z) fun y => normL (addPow y acc 1)) = _
      rw [force_eq, force_eq, normL_eq]; rfl
    rw [e]
    refine ⟨(addPow_spec _ _ _).1, fun j hj => ?_⟩
    have e2 : inE den j [] x = ((x / den : Int) : ℝ) ^ (2 * j) := by
      rw [inE, List.length_nil, LawsA.vecE_zero]
      show gq den j (x + 0) = _
      rw [Int.add_zero]; rfl
    rw [at', (addPow_spec _ _ _).2 j hj, Noise.cast_add, Nat.one_mul, cast_pow, ChiAux.natAbs_sq, e2, List.length_nil,
      Semiring.pow_zero, Semiring.one_mul, Noise.pow_mul', Semiring.pow_two]
    rfl
  | cons a w ih =>
    intro x acc
    have e : inner den (a :: w) x acc = inner den w (x + a) (inner den w (x - a) acc) := by
      show forceI (x + a) (fun u => forceI (x - a) fun v => inner den w u (inner den w v acc)) = _
      rw [forceI_eq, forceI_eq]
    have l1 := (ih (x - a) acc).1
    rw [e]
    refine ⟨by rw [(ih _ _).1, l1], fun j hj => ?_⟩
    rw [(ih _ _).2 j (by rw [l1]; exact hj), (ih _ _).2 j hj, inE_cons, List.length_cons, Semiring.pow_succ]
    generalize (2 : ℝ) ^ w.length = t
    grind

theorem zip_len {f : Int → Int → Int} {w r : List Int} (h : r.length = w.length) : (List.zipWith f w r).length = w.length := by
  rw [List.length_zipWith, h, Nat.min_self]
theorem zip_getD (f : Int → Int → Int) (w : List Int) : ∀ (r : List Int) (i : Nat), r.length = w.length → i < w.length →
    (List.zipWith f w r).getD i 0 = f (w.getD i 0) (r.getD i 0) := by
  induction w with
  | nil => intro r i _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a w ih =>
    intro r i h hi
    cases r with
    | nil => exact absurd h (by simp)
    | cons b r =>
      cases i with
      | zero => rfl
      | succ i => exact ih r i (by simpa using h) (by simpa using hi)

noncomputable def outE (den j : Nat) (rows : List (List Int)) (w : List Int) : ℝ :=
  vecE LawsA.bE false rows.length fun t => inE den j (wL rows w t) 0

theorem outer_len (den : Nat) (rows : List (List Int)) : ∀ w acc, (outer den rows w acc).length = acc.length := by
  induction rows with
  | nil => intro w acc; exact (inner_spec den w 0 acc).1
  | cons r rows ih =>
    intro w acc
    show (outer den rows (normI (List.zipWith (· + ·) w r) id) (outer den rows (normI (List.zipWith (· - ·) w r) id) acc)).length = _
    rw [ih, ih]

theorem outer_spec (den : Nat) (rows : List (List Int)) : ∀ (w : List Int) (acc : List Nat), (∀ r ∈ rows, r.length = w.length) →
    ∀ j, j < acc.length → at' (outer den rows w acc) j = at' acc j + 2 ^ rows.length * (2 ^ w.length * outE den j rows w) := by
  induction rows with
  | nil =>
    intro w acc _ j hj
    have e : outE den j [] w = inE den j w 0 := by rw [outE, List.length_nil, LawsA.vecE_zero]; rfl
    rw [e, List.length_nil, Semiring.pow_zero, Semiring.one_mul]
    exact (inner_spec den w 0 acc).2 j hj
  | cons r rows ih =>
    intro w acc h j hj
    have hr := h r List.mem_cons_self
    have e : outer den (r :: rows) w acc = outer den rows (List.zipWith (· + ·) w r) (outer den rows (List.zipWith (· - ·) w r) acc) := by
      show outer den rows (normI (List.zipWith (· + ·) w r) id) (outer den rows (normI (List.zipWith (· - ·) w r) id) acc) = _
      rw [normI_eq, normI_eq]; rfl
    have e2 : outE den j (r :: rows) w
        = (outE den j rows (List.zipWith (· - ·) w r) + outE den j rows (List.zipWith (· + ·) w r)) / 2 := by
      rw [outE, List.length_cons, BasicAux.vecE_succ]; rfl
    rw [e, ih _ _ (fun r' h' => by rw [zip_len hr]; exact h r' (List.mem_cons_of_mem _ h')) j (by rw [outer_len]; exact hj),
      ih _ _ (fun r' h' => by rw [zip_len hr]; exact h r' (List.mem_cons_of_mem _ h')) j hj, e2, zip_len hr, zip_len hr,
      List.length_cons, Semiring.pow_succ]
    generalize (2 : ℝ) ^ w.length = t
    generalize (2 : ℝ) ^ rows.length = u
    grind

theorem dotL_eq (w : List Int) : ∀ s, dotL w s = sumTo w.length fun i => E2E.sgn (s i) * w.getD i 0 := by
  induction w with
  | nil => intro s; exact (sumTo_zero (R := Int) _).symm
  | cons a w ih =>
    intro s
    have := sumTo_succ' (R := Int) w.length fun i => E2E.sgn (s i) * (a :: w).getD i 0
    refine Eq.trans ?_ this.symm
    rw [dotL, ih]
    congr 1
    show _ = E2E.sgn (s 0) * a
    cases s 0 <;> simp [E2E.sgn]

theorem wL_spec (rows : List (List Int)) : ∀ (w : List Int) (t : Nat → Bool), (∀ r ∈ rows, r.length = w.length) →
    (wL rows w t).length = w.length ∧ ∀ i, i < w.length →
      (wL rows w t).getD i 0 = w.getD i 0 + sumTo rows.length fun e => (rows.getD e []).getD i 0 * E2E.sgn (t e) := by
  induction rows with
  | nil =>
    intro w t _
    refine ⟨rfl, fun i _ => ?_⟩
    have := sumTo_zero (R := Int) fun e => (([] : List (List Int)).getD e []).getD i 0 * E2E.sgn (t e)
    exact (Int.add_zero _).symm.trans (congrArg _ this.symm)
  | cons r rows ih =>
    intro w t h
    have hr := h r List.mem_cons_self
    have a := ih (List.zipWith (fun a b => cond (t 0) (a + b) (a - b)) w r) (fun i => t (i + 1))
      (fun r' h' => by rw [zip_len hr]; exact h r' (List.mem_cons_of_mem _ h'))
    rw [zip_len hr] at a
    refine ⟨a.1, fun i hi => ?_⟩
    have := sumTo_succ' (R := Int) rows.length fun e => ((r :: rows).getD e []).getD i 0 * E2E.sgn (t e)
    refine Eq.trans (a.2 i hi) (Eq.trans ?_ (congrArg _ this.symm))
    rw [zip_getD _ w r i hr hi]
    show _ + _ = _ + (r.getD i 0 * E2E.sgn (t 0) + sumTo rows.length fun e => (rows.getD e []).getD i 0 * E2E.sgn (t (e + 1)))
    generalize (sumTo rows.length fun e => (rows.getD e []).getD i 0 * E2E.sgn (t (e + 1))) = S
    cases t 0 <;> simp [E2E.sgn] <;> omega

theorem entry_app {p : Part} (h : ∀ r ∈ p.rows, r.length = p.a.length) (x y : Nat → Bool) :
    p.entry (LawsA.app p.a.length x y) = (0 + dotL (wL p.rows p.a y) x) / p.den := by
  have a := wL_spec p.rows p.a y h
  rw [Part.entry, Int.zero_add, dotL_eq, a.1]
  congr 1
  refine sumTo_congr (R := Int) fun i hi => ?_
  rw [a.2 i hi, show LawsA.app p.a.length x y i = x i from if_pos hi]
  congr 2
  refine sumTo_congr (R := Int) fun e _ => ?_
  rw [show LawsA.app p.a.length x y (p.a.length + e) = y (p.a.length + e - p.a.length) from if_neg (by omega), Nat.add_sub_cancel_left]

theorem mom_length (p : Part) (H : Nat) : (mom p H).length = H := by rw [mom, outer_len, List.length_replicate]
theorem mom_spec {p : Part} {L : Rat} (h : p.Ok L) {H j : Nat} (hj : j < H) :
    p.En (fun e => (e : ℝ) ^ (2 * j)) * 2 ^ p.signs = at' (mom p H) j := by
  have z : at' (List.replicate H 0) j = 0 := by
    rw [at', List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]; exact Noise.cast_zero
  have e : p.En (fun e => (e : ℝ) ^ (2 * j)) = outE p.den j p.rows p.a := by
    rw [Part.En, Part.signs, LawsA.vecE_append,
      (LawsA.comm_bE.vec false p.a.length) _ (vecE LawsA.bE false p.rows.length) (BasicAux.lin_vecE LawsA.lin_bE false _), outE]
    congr 1; funext y
    rw [inE, (wL_spec p.rows p.a y h.len).1]
    congr 1; funext x
    rw [entry_app h.len]; rfl
  rw [mom, outer_spec _ _ _ _ h.len j (by rw [List.length_replicate]; exact hj), z, e, Part.signs, Semiring.pow_add]
  generalize (2 : ℝ) ^ p.a.length = t
  generalize (2 : ℝ) ^ p.rows.length = u
  grind
end Lighter.Po
