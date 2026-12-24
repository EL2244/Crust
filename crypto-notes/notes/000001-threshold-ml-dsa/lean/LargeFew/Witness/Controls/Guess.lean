import LargeFew.Proof.Guess.Game
import LargeFew.Witness.Rings

/-! # Controls on the game of guesses: rules that must not be dropped, and a strategy that nearly meets the bound -/
noncomputable section
namespace LargeFew.Controls.Guessing
open Common Finset Function Classical LargeFew.Guesses LargeFew.Guess
open scoped ENNReal
variable {w s : ℕ} {R : Wide w s} {K ι O : Type} [Field K] [Fintype K] [Fintype O]

/-- A fresh key λ for each kit, and a factor for each owner. -/
inductive Rule | freshKey | ownFactor
/-- The moves with one rule dropped. With one factor for all owners, the sum of a corrupt owner is the bare sum, which the reply shows first. -/
def moveBy (drop : Option Rule) (kept : R.P) : (x : Move R K ι O) → State w s ι O → Prog ι (fun _ => O → Xi w s) (x.Reply × State w s ι O)
  | .answer v kits, S => if v ∈ S.answered then pure (none, S) else do
      let ω ← kits.mapM fun y => (fun key : R.P => key * y.1 + y.2) <$> if drop = some .freshKey then pure kept else sample (unif R.P)
      if drop = some .ownFactor then do
        let terms ← ω.mapM fun y => (· * y) <$> sample (unif R.P)
        let ξ ← call v
        pure (some (terms.sum :: ω, fun l => R.top (ξ l) + terms.sum), answered S v kits)
      else do
        let terms ← ω.mapM fun y => (fun (β : O → R.P) l => β l * y) <$> sample (unif (O → R.P))
        let ξ ← call v
        pure (some (ω, fun l => R.top (ξ l) + terms.sum l), answered S v kits)
  | x, S => move x S
/-- The chance of the event, where a key that may last is drawn at the start. -/
def chanceBy (drop : Option Rule) (A : Prog (Move R K ι O) Move.Reply Unit) : ℝ :=
  (Env.random fun _ => unif (O → Xi w s)).Pr (do let kept ← sample (unif R.P); final False (← A.serve (moveBy drop kept) {}).2)
theorem chanceBy_eq (drop : Option Rule) (A : Prog (Move R K ι O) Move.Reply Unit) : chanceBy drop A = (mean (unif R.P) fun kept =>
    mean (lawWith (keys w s ι O) (do final False (← A.serve (moveBy drop kept) {}).2) fun _ => none) fun r => ind r.1).toReal := by
  rw [chanceBy, Env.pr_eq_mean]; simp only [Env.random, mean_pure, mean_lawWith_sample_seq]; rfl
/-- With no rule dropped this is the game of the statement. -/
theorem chanceBy_none (A : Prog (Move R K ι O) Move.Reply Unit) : chanceBy none A = chance A := by
  have e (kept : R.P) : moveBy (K := K) (ι := ι) (O := O) none kept = move := by funext x S; cases x <;> simp [moveBy, move, answered]
  rw [chanceBy_eq, ← chanceBy_false, Guess.chanceBy, Env.pr_eq_mean]
  have e' : Guess.moveBy (R := R) (K := K) (ι := ι) (O := O) False = move := by funext x S; cases x <;> simp [Guess.moveBy, move]
  simp only [e, e', mean_const, Env.random, mean_pure]; rfl

def ask (x : Move R K ι O) : Prog (Move R K ι O) Move.Reply x.Reply := call (R := Move.Reply) x
/-- The key with this top, if there is one. -/
def read (R : Wide w s) (y : R.P) : Xi w s := invFun R.top y
theorem read_top (ξ : Xi w s) : read R (R.top ξ) = ξ := leftInverse_invFun (top_injective R) ξ
theorem final_one (S : State w s ι O) (T : Keys w s ι O) {v l ξ k} (e : S.guesses = [(v, l, ξ)]) (f : v ∈ S.false) (t : T v = some k) (h : ¬ S.hit) :
    mean (lawWith (keys w s ι O) (final False S) T) (fun r => ind r.1) = ind (k l = ξ) := by
  simp [final, e, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_pure, keys, ro_some _ t, f, h]

/-- The first value and the sum for l in a reply. -/
def first (r : Option (List R.P × (O → R.P))) : R.P := (r.map (·.1.headD 0)).getD 0
def sumOf (r : Option (List R.P × (O → R.P))) (l : O) : R.P := (r.map (·.2 l)).getD 0
section One
variable {S : State w s ι O} {T : Keys w s ι O} {v : ι} (new : v ∉ S.answered) (e : T v = none) (kept δ ε : R.P)
include new e
theorem answer_lasting (φ) : mean (lawWith (keys w s ι O) (moveBy (K := K) (some .freshKey) kept (.answer v [(δ, ε)]) S) T) φ =
    mean (unif (O → R.P)) fun β => mean (unif (O → Xi w s)) fun ξ =>
      φ ((some ([kept * δ + ε], fun l => R.top (ξ l) + β l * (kept * δ + ε)), answered S v [(δ, ε)]), update T v (some ξ)) := by
  simp [moveBy, new, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, lawWith_call, keys, ro_none _ e]
theorem answer_shared (φ) : mean (lawWith (keys w s ι O) (moveBy (K := K) (some .ownFactor) kept (.answer v [(δ, ε)]) S) T) φ =
    mean (unif R.P) fun key => mean (unif R.P) fun β => mean (unif (O → Xi w s)) fun ξ =>
      φ ((some ([β * (key * δ + ε), key * δ + ε], fun l => R.top (ξ l) + β * (key * δ + ε)), answered S v [(δ, ε)]), update T v (some ξ)) := by
  simp [moveBy, new, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, lawWith_call, keys, ro_none _ e]
theorem answer_true (φ) : mean (lawWith (keys w s ι O) (moveBy (K := K) none kept (.answer v [(δ, ε)]) S) T) φ =
    mean (unif R.P) fun key => mean (unif (O → R.P)) fun β => mean (unif (O → Xi w s)) fun ξ =>
      φ ((some ([key * δ + ε], fun l => R.top (ξ l) + β l * (key * δ + ε)), answered S v [(δ, ε)]), update T v (some ξ)) := by
  simp [moveBy, new, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, lawWith_call, keys, ro_none _ e]
end One
theorem guess_eq (drop : Option Rule) (kept : R.P) (v : ι) (l : O) (ξ : Xi w s) (S : State w s ι O) :
    moveBy (K := K) drop kept (.guess v l ξ) S = pure ((), { S with guesses := (v, l, ξ) :: S.guesses }) := rfl

/-! ## A key that lasts -/
/-- A first step shows λ δ, and a second one takes it off. -/
def twice (δ : R.P) (v v' : ι) (l : O) : Prog (Move R K ι O) Move.Reply Unit := do
  let r ← ask (.answer v [(δ, 0)])
  let r' ← ask (.answer v' [(δ, -first r)])
  ask (.guess v' l (read R (sumOf r' l)))
theorem lasting_falls {δ : R.P} (h : R.number δ ≠ 0) {v v' : ι} (ne : v' ≠ v) (l : O) :
    Calls (twice (K := K) δ v v' l) 1 2 ∧ chanceBy (some .freshKey) (twice (K := K) δ v v' l) = 1 ∧
      chance (twice (K := K) δ v v' l) ≤ 2 * (s + 2) / 2 ^ (w * (s + 1)) + 6 / Fintype.card K := by
  have c : Calls (twice (K := K) δ v v' l) 1 2 := by simp [Calls, twice, ask, call, Law.Calls, bind, Prog.bind]
  refine ⟨c, ?_, (rarelyGuessed w s R K ι O _ 1 2 c).trans_eq (by push_cast; ring)⟩
  rw [chanceBy_eq, ENNReal.toReal_eq_one_iff, ← mean_const (unif R.P) 1]
  refine congrArg _ (funext fun kept => ?_)
  simp only [twice, ask, serve_seq, serve_call, bind_assoc, mean_lawWith_seq, guess_eq, mean_lawWith_pure]
  rw [answer_lasting (Set.notMem_empty _) rfl]
  refine (mean_congr _ fun β _ => (mean_congr _ fun ξ _ => ?_).trans (mean_const ..)).trans (mean_const ..)
  rw [answer_lasting (by simp [answered, ne]) (by simp [ne])]
  refine (mean_congr _ fun β' _ => (mean_congr _ fun ξ' _ => ?_).trans (mean_const ..)).trans (mean_const ..)
  rw [final_one _ _ rfl (by simp [answered, h]) (update_self ..) id]
  simp [first, sumOf, read_top]

/-! ## One factor for all owners -/
/-- The bare sum is taken off the sum for l. -/
def bare (δ : R.P) (v : ι) (l : O) : Prog (Move R K ι O) Move.Reply Unit := do
  let r ← ask (.answer v [(δ, 0)])
  ask (.guess v l (read R (sumOf r l - first r)))
theorem shared_falls {δ : R.P} (h : R.number δ ≠ 0) (v : ι) (l : O) :
    Calls (bare (K := K) δ v l) 1 1 ∧ chanceBy (some .ownFactor) (bare (K := K) δ v l) = 1 ∧
      chance (bare (K := K) δ v l) ≤ (s + 2) / 2 ^ (w * (s + 1)) + 3 / Fintype.card K := by
  have c : Calls (bare (K := K) δ v l) 1 1 := by simp [Calls, bare, ask, call, Law.Calls, bind, Prog.bind]
  refine ⟨c, ?_, (rarelyGuessed w s R K ι O _ 1 1 c).trans_eq (by push_cast; ring)⟩
  rw [chanceBy_eq, ENNReal.toReal_eq_one_iff, ← mean_const (unif R.P) 1]
  refine congrArg _ (funext fun kept => ?_)
  simp only [bare, ask, serve_seq, serve_call, bind_assoc, mean_lawWith_seq, guess_eq, mean_lawWith_pure]
  rw [answer_shared (Set.notMem_empty _) rfl]
  refine (mean_congr _ fun key _ => (mean_congr _ fun β _ => (mean_congr _ fun ξ _ => ?_).trans (mean_const ..)).trans (mean_const ..)).trans (mean_const ..)
  rw [final_one _ _ rfl (by simp [answered, h]) (update_self ..) id]
  simp [first, sumOf, read_top]

/-! ## Too few spare digits -/
/-- Guesses all values in a list. -/
def tryAll (v : ι) (l : O) : List (Xi w s) → Prog (Move R K ι O) Move.Reply Unit
  | [] => pure ()
  | ξ :: L => do ask (.guess v l ξ); tryAll v l L
theorem tryAll_serve (kept : R.P) (v : ι) (l : O) (L : List (Xi w s)) (S : State w s ι O) :
    (tryAll (K := K) v l L).serve (moveBy none kept) S = pure ((), { S with guesses := (L.map fun ξ => (v, l, ξ)).reverse ++ S.guesses }) := by
  induction L generalizing S with
  | nil => rfl
  | cons ξ L ih => simp [tryAll, ask, guess_eq, ih]
omit [Field K] [Fintype K] [Fintype O] in
theorem tryAll_calls (v : ι) (l : O) (L : List (Xi w s)) (k : ℕ) : Calls (tryAll (R := R) (K := K) v l L) L.length k := by
  induction L with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons ξ L ih => exact ⟨⟨Nat.le_add_left 1 _, fun _ => ih.1⟩, ⟨Nat.zero_le _, fun _ => ih.2.1⟩, Nat.zero_le _, fun _ => ih.2.2⟩
theorem hits_known (c : ι → Prop) {T : Keys w s ι O} {v k} (t : T v = some k) (G : List (ι × O × Xi w s)) (same : ∀ g ∈ G, g.1 = v) :
    lawWith (keys w s ι O) (G.mapM fun g => (fun ξ => c g.1 ∧ ξ g.2.1 = g.2.2) <$> call g.1) T = .pure (G.map fun g => c v ∧ k g.2.1 = g.2.2, T) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 same
    refine ext_mean fun φ => ?_
    simp only [List.mapM_cons, mean_lawWith_seq, mean_lawWith_map, lawWith_call, mean_lawWith_pure, a, keys, ro_some _ t, mean_pure, ih b, List.map_cons]
/-- One step and a guess for each value of a key win for sure. -/
theorem all_values {δ : R.P} (h : R.number δ ≠ 0) (v : ι) (l : O) : ∃ A : Prog (Move R K ι O) Move.Reply Unit, Calls A (2 ^ (w * (s + 1))) 1 ∧ chance A = 1 := by
  let L := (univ : Finset (Xi w s)).toList
  have len : L.length = 2 ^ (w * (s + 1)) := by simp [L, ← pow_mul, mul_comm]
  obtain ⟨a, b, -⟩ := tryAll_calls (R := R) (K := K) v l L 0
  refine ⟨do let _ ← ask (.answer v [(δ, 0)]); tryAll v l L, ⟨⟨Nat.zero_le _, fun _ => len ▸ a⟩, ⟨le_rfl, fun _ => b⟩, Nat.zero_le _, fun _ => (tryAll_calls v l L 1).2.2⟩, ?_⟩
  rw [← chanceBy_none, chanceBy_eq, ENNReal.toReal_eq_one_iff, ← mean_const (unif R.P) 1]
  refine congrArg _ (funext fun kept => ?_)
  simp only [ask, serve_seq, serve_call, bind_assoc, mean_lawWith_seq, tryAll_serve, mean_lawWith_pure]
  rw [answer_true (Set.notMem_empty _) rfl]
  refine (mean_congr _ fun key _ => (mean_congr _ fun β _ => (mean_congr _ fun ξ _ => ?_).trans (mean_const ..)).trans (mean_const ..)).trans (mean_const ..)
  simp only [final, mean_lawWith_seq, mean_lawWith_pure]
  rw [hits_known (fun u => False ∨ u ∈ (answered ({} : State w s ι O) v [(δ, 0)]).false) (update_self ..) _ (by simp [answered]), mean_pure]
  simp [answered, h, L]
/-- At s = 0 and w = 8, 256 guesses win for sure. -/
theorem no_spare_digits : ∃ (R : Wide 8 0) (A : Prog (Move R K Unit Unit) Move.Reply Unit), Witness.Galois R ∧ Calls A 256 1 ∧ chance A = 1 :=
  let ⟨R, g, _, _, _, h⟩ := Witness.someRing 8 0 (by norm_num); let ⟨A, a⟩ := all_values (K := K) h () ()
  ⟨R, A, g, a⟩

/-! ## One digit of the key -/
/-- With δ = 2^63 u and ε = -2^63 u g for a unit u, such as 1, ω is a multiple of 2^64 exactly if g and λ agree modulo 2. -/
theorem digit_test {u : R.P} (hu : IsUnit u) (key g : R.P) : (2 : R.P) ^ 64 ∣ key * (2 ^ 63 * u) + -(2 ^ 63 * u * g) ↔ 2 ∣ key - g := by
  rw [show key * (2 ^ 63 * u) + -(2 ^ 63 * u * g) = 2 ^ 63 * (u * (key - g)) by ring, ← hu.dvd_mul_left (a := 2)]
  exact ⟨fun d => by simpa using cancel (by norm_num) (Nat.le_add_right 64 s) d, fun d => by rw [pow_succ]; exact mul_dvd_mul_left _ d⟩

/-! ## The bound is nearly met -/
/-- One step with an error in the top digit, and the sum read as the key. -/
def plain (δ : R.P) (v : ι) (l : O) : Prog (Move R K ι O) Move.Reply Unit := do
  let r ← ask (.answer v [(δ, 0)])
  ask (.guess v l (read R (sumOf r l)))
theorem product_vanishes : ENNReal.ofReal ((s + 2) * (1 - 1 / 2 ^ w) / 2 ^ (w * (s + 1))) ≤
    mean (unif R.P) fun key => mean (unif R.P) fun β => ind ((2 : R.P) ^ (s + 1) ∣ β * key) := by
  let E (i : ℕ) (key : R.P) : Prop := (2 : R.P) ^ i ∣ key ∧ ¬ (2 : R.P) ^ (i + 1) ∣ key
  have split (key β : R.P) : ∑ i ∈ range (s + 2), ind (E i key) * ind ((2 : R.P) ^ (s + 1 - i) ∣ β) ≤ ind ((2 : R.P) ^ (s + 1) ∣ β * key) := by
    by_cases x : ∃ i ∈ range (s + 2), E i key ∧ (2 : R.P) ^ (s + 1 - i) ∣ β
    · obtain ⟨i, hi, a, b⟩ := x
      rw [sum_eq_single_of_mem i hi fun j _ ne => ?_, ind_pos a, ind_pos b, ind_pos, one_mul]
      · rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_add]; exact mul_dvd_mul b a.1
      · rw [ind_neg, zero_mul]
        rcases lt_or_gt_of_ne ne with lt | lt
        exacts [fun e => e.2 ((pow_dvd_pow _ lt).trans a.1), fun e => a.2 ((pow_dvd_pow _ lt).trans e.1)]
    · rw [sum_eq_zero fun i hi => by rw [← ind_and]; exact ind_neg fun e => x ⟨i, hi, e⟩]; exact zero_le
  have dvd {m : ℕ} (hm : m ≤ 64 + s) : mean (unif R.P) (fun x => ind ((2 : R.P) ^ m ∣ x)) = .ofReal (1 / 2 ^ (w * m)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← mean_dvd (R := R) hm 0]; simp
  have one (i : ℕ) (hi : i < s + 2) : mean (unif R.P) (fun key => ind (E i key)) = .ofReal (1 / 2 ^ (w * i) - 1 / 2 ^ (w * (i + 1))) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ← dvd (by omega), ← dvd (by omega)]
    refine ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ?_
    rw [← mean_add]
    refine congrArg _ (funext fun key => ?_)
    by_cases a : (2 : R.P) ^ (i + 1) ∣ key
    · rw [ind_neg fun e => e.2 a, ind_pos a, ind_pos ((pow_dvd_pow _ i.le_succ).trans a), zero_add]
    · rw [ind_neg a, add_zero]; exact ind_congr (and_iff_left a)
  refine le_trans (le_of_eq ?_) (mean_mono _ fun key _ => mean_mono _ fun β _ => split key β)
  simp only [mean_sum, mean_mul, mean_mul_const]
  rw [sum_congr rfl (g := fun _ => .ofReal ((1 - 1 / 2 ^ w) / 2 ^ (w * (s + 1)))) fun i hi => ?_, sum_const, card_range, nsmul_eq_mul, mul_div_assoc,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  · push_cast; rfl
  · have hi := mem_range.1 hi
    have p : (1 : ℝ) / 2 ^ (w * (i + 1)) ≤ 1 / 2 ^ (w * i) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by gcongr; omega))
    rw [one i hi, dvd (by omega), ← ENNReal.ofReal_mul (by linarith), show w * (s + 1) = w * i + w * (s + 1 - i) by rw [← mul_add]; congr 1; omega]
    congr 1; rw [mul_add, mul_one, pow_add, pow_add]; field_simp
/-- One step and one guess win with a chance of at least (s + 2)(1 - 2^-w) 2^(-w(s + 1)), so the factor s + 2 of RarelyGuessed is needed. -/
theorem nearly_met {u : R.P} (h : R.number (2 ^ 63 * u) ≠ 0) (v : ι) (l : O) :
    Calls (plain (K := K) (2 ^ 63 * u) v l) 1 1 ∧ (s + 2) * (1 - 1 / 2 ^ w) / 2 ^ (w * (s + 1)) ≤ chance (plain (K := K) (2 ^ 63 * u) v l) := by
  refine ⟨by simp [Calls, plain, ask, call, Law.Calls, bind, Prog.bind], ?_⟩
  rw [← chanceBy_none, chanceBy_eq, ← ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)]
  refine le_mean _ fun kept _ => product_vanishes (R := R).trans ?_
  simp only [plain, ask, serve_seq, serve_call, bind_assoc, mean_lawWith_seq, guess_eq, mean_lawWith_pure]
  rw [answer_true (Set.notMem_empty _) rfl]
  refine mean_mono _ fun key _ => ?_
  rw [← mean_eval l fun β : R.P => ind ((2 : R.P) ^ (s + 1) ∣ β * key)]
  refine mean_mono _ fun β _ => le_mean _ fun ξ _ => ?_
  rw [final_one _ _ rfl (by simp [answered, h]) (update_self ..) id]
  refine ind_mono fun ⟨y, e⟩ => ?_
  have z : β l * (key * (2 ^ 63 * u) + 0) = 0 := by
    calc _ = β l * key * 2 ^ 63 * u := by ring
      _ = 2 ^ (64 + s) * (y * u) := by rw [e]; ring
      _ = 0 := by rw [two_pow_top, zero_mul]
  simp only [sumOf, Option.map_some, Option.getD_some]
  rw [z, add_zero, read_top]

end LargeFew.Controls.Guessing
