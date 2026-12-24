import Aggregate.Decoder.Proof.RootsMap
import Aggregate.Decoder.Proof.Search
import Aggregate.Outer.Proof.Fields.IrreducibleReduce
import Aggregate.Outer.Proof.Fields.Points
open Aggregate.Iop.Fields Aggregate.Iop.RootSearch

/-!
# The search for roots as a routine: a run on words, and smaller bounds that fail
-/

open Polynomial

namespace Aggregate.Roots

open Aggregate.Counted Aggregate.Iop Aggregate.Circuit
open Aggregate.Iop.RootSearch (atZero Weighted)

/-! ## Statements -/

/-- A word of 64 bits. A sum is the exclusive or, and a product is the carry-less product reduced
modulo z^64 + z^4 + z^3 + z + 1, where bit k stands for z^k. -/
structure Word where
  n : ℕ
  lt : n < 2 ^ 64
deriving DecidableEq

instance : Zero Word := ⟨⟨0, by norm_num⟩⟩
instance : One Word := ⟨⟨1, by norm_num⟩⟩
instance : Add Word := ⟨fun a b => ⟨a.n ^^^ b.n, Nat.xor_lt_two_pow a.lt b.lt⟩⟩
instance : Mul Word := ⟨fun a b => ⟨reduce128 (clmul 64 a.n b.n 0), reduce128_lt _⟩⟩

/-- The 64 words with one bit set. -/
def Word.basis : List Word :=
  List.ofFn fun i : Fin 64 => ⟨2 ^ (i : ℕ), Nat.pow_lt_pow_right (by norm_num) i.2⟩

/-- **The routine runs on words.** On rows of words it returns the words of what it returns in the
field, with the same number of products. -/
def WordsStmt : Prop :=
  ∀ [DecidableEq Fields.K] (D : ℕ) (Q : List (List Word)),
    let read : List (List Word) → List (List Fields.K) := List.map (List.map fun a => word a.n)
    let r := search 64 Word.basis D Q
    let r' := search 64 (List.ofFn Fields.β) D (read Q)
    r'.val = read r.val ∧ r'.cost = r.cost

/-- Q meets the premises of the count. -/
def Fits (D B M : ℕ) (Q : List (List Fields.K)) : Prop :=
  ofRows Q ≠ 0 ∧ Q.length ≤ B + 1 ∧ Weighted D M (ofRows Q)

/-- **Runs.** Let c be the word 2^63, s the word of its square, and c + 1 the word of the sum of c
and 1. The rows Q are those of (Y + X) (Y + c) (Y + c + c X). At D = 1 the routine finds the three
roots. At D = 0 it keeps the constant root alone. On Y (Y + d), with d the word 2^58, three rounds
of splitting part nothing and the fourth parts the two roots. With no basis the routine finds no
root of Q. -/
def RunStmt : Prop :=
  ∀ [DecidableEq Fields.K],
    let c := 2 ^ 63
    let s := 0xc00000000000005a
    let read : List (List ℕ) → List (List Fields.K) := List.map (List.map word)
    let Q := read [[0, s, s], [s, s, c], [0, c + 1], [1]]
    let run := fun bs D Q => ((search 64 bs D Q).val, (search 64 bs D Q).cost)
    let β := List.ofFn Fields.β
    Fits 1 3 4 Q ∧ run β 1 Q = (read [[0, 1], [c, 0], [c, c]], 2870) ∧ run β 0 Q = (read [[c]], 1551) ∧
    run β 0 (read [[0], [2 ^ 58], [1]]) = (read [[0], [2 ^ 58]], 2167) ∧ run [] 1 Q = ([], 1022)

/-- **Controls.** The bound (D + 1) B (B + 1)^2 (M + 4097) fails without the term 4097, without
the term M, without the factor D + 1, and without the factors in B. A substitution on full rows
costs shiftBound exactly. -/
def NeedsStmt : Prop :=
  ∀ [DecidableEq Fields.K],
    let cost := fun D Q => (search 64 (List.ofFn Fields.β) D Q).cost
    (∃ D B M Q, Fits D B M Q ∧ (D + 1) * B * (B + 1) ^ 2 * M < cost D Q) ∧
    (∃ D B M Q, Fits D B M Q ∧ (D + 1) * B * (B + 1) ^ 2 * 4097 < cost D Q) ∧
    (∃ D B M Q, Fits D B M Q ∧ B * (B + 1) ^ 2 * (M + 4097) < cost D Q) ∧
    (∃ D B M Q, Fits D B M Q ∧ (D + 1) * (M + 4097) < cost D Q) ∧
    ∀ (B M : ℕ) (a : Fields.K) (Q : List (List Fields.K)), Q.length = B + 1 →
      (∀ c ∈ Q, c.length = M) → (translate a Q).cost = shiftBound B M

/-! ## Words -/

theorem word_emb : Emb fun a : Word => word a.n where
  inj a b h := by
    have := word_injOn a.lt b.lt h
    cases a; cases b; congr
  zero := (word_eq_ev (w := 0) (by norm_num)).trans (ev_zero _)
  one := (word_eq_ev (w := 1) (by norm_num)).trans (ev_one _)
  add a b := by
    rw [word_eq_ev (a + b).lt, word_eq_ev a.lt, word_eq_ev b.lt]
    exact ev_xor _ _ _
  mul a b := by
    rw [word_eq_ev (a * b).lt, word_eq_ev a.lt, word_eq_ev b.lt]
    exact (kmul_correct _ _ a.lt b.lt).1

theorem map_basis : Word.basis.map (fun a => word a.n) = List.ofFn Fields.β := by
  rw [Word.basis, List.map_ofFn]
  congr 1
  funext i
  rw [β_apply, ← ev_two_pow]
  exact word_eq_ev (Nat.pow_lt_pow_right (by norm_num) i.2)

theorem words_stmt : WordsStmt := fun D Q => map_basis ▸ word_emb.search_same 64 Word.basis D Q

/-- The value and the cost in one pass, with each product computed before the run goes on. -/
def exec {α : Type} : Run Word α → ℕ → α × ℕ
  | .done a, n => (a, n)
  | .ask a b k, n =>
      match a * b with
      | ⟨0, h⟩ => exec (k ⟨0, h⟩) (n + 1)
      | ⟨m + 1, h⟩ => exec (k ⟨m + 1, h⟩) (n + 1)

theorem exec_eq {α : Type} (x : Run Word α) : ∀ n, exec x n = (x.val, x.cost + n) := by
  induction x with
  | done a => intro n; simp [exec, Run.val, Run.cost]
  | ask a b k ih =>
    intro n
    rw [exec, Run.val, Run.cost]
    split <;> rename_i h <;> rw [ih, h, add_assoc, add_comm 1]

/-- The word n, for n under 2^64. -/
def toWord (n : ℕ) : Word := ⟨n % 2 ^ 64, Nat.mod_lt _ (by norm_num)⟩

/-- A run on words gives the run in the field. -/
theorem run_of_exec [DecidableEq Fields.K] {bs : List Word} {D n : ℕ} {Q R : List (List ℕ)}
    (h : exec (search 64 bs D (Q.map (List.map toWord))) 0 = (R.map (List.map toWord), n)) :
    let φ := fun a : Word => word a.n
    let r := search 64 (bs.map φ) D ((Q.map (List.map toWord)).map (List.map φ))
    (r.val, r.cost) = ((R.map (List.map toWord)).map (List.map φ), n) := by
  rw [exec_eq, Prod.mk.injEq] at h
  have w := word_emb.search_same 64 bs D (Q.map (List.map toWord))
  exact Prod.ext (w.1.trans (by rw [h.1])) (w.2.trans h.2)

/-- The rows of (Y + X) (Y + c) (Y + c + c X). -/
def cubic : List (List ℕ) := [[0, 0xc00000000000005a, 0xc00000000000005a],
  [0xc00000000000005a, 0xc00000000000005a, 2 ^ 63], [0, 2 ^ 63 + 1], [1]]

theorem run_a : exec (search 64 Word.basis 1 (cubic.map (List.map toWord))) 0 =
    ([[0, 1], [2 ^ 63, 0], [2 ^ 63, 2 ^ 63]].map (List.map toWord), 2870) := by decide +kernel

theorem run_b : exec (search 64 Word.basis 0 (cubic.map (List.map toWord))) 0 =
    ([[2 ^ 63]].map (List.map toWord), 1551) := by decide +kernel

theorem run_c : exec (search 64 Word.basis 0 ([[0], [2 ^ 58], [1]].map (List.map toWord))) 0 =
    ([[0], [2 ^ 58]].map (List.map toWord), 2167) := by decide +kernel

theorem run_d : exec (search 64 [] 1 (cubic.map (List.map toWord))) 0 =
    (([] : List (List ℕ)).map (List.map toWord), 1022) := by decide +kernel

theorem run_e : exec (search 64 Word.basis 0
    ([[3], [5], [7], [9], [11], [13], [15], [1]].map (List.map toWord))) 0 =
    ([[1]].map (List.map toWord), 4465) := by decide +kernel

/-! ## Premises and lower bounds -/

variable {K : Type} [Field K]

theorem weighted_of_lengths {w M : ℕ} {Q : List (List K)}
    (h : ∀ j < Q.length, (Q.getD j []).length + w * j ≤ M) : Weighted w M (poly2 Q) := by
  intro i j hij
  rw [coeff_poly2, coeff_poly] at hij
  have h1 : i < (Q.getD j []).length := by
    by_contra h1; exact hij (List.getD_eq_default _ _ (by omega))
  have h2 : j < Q.length := by
    by_contra h2; rw [List.getD_eq_default _ _ (by omega)] at h1; simp at h1
  have := h j h2
  omega

theorem ne_zero_of_entry {Q : List (List K)} (j i : ℕ) (h : (Q.getD j []).getD i 0 = 1) :
    poly2 Q ≠ 0 := by
  intro h0
  rw [← coeff_poly, ← coeff_poly2, h0] at h
  simp at h

theorem run_stmt : RunStmt := by
  intro _
  have a := run_of_exec run_a
  have b := run_of_exec run_b
  have c := run_of_exec run_c
  simp only [map_basis] at a b c
  refine ⟨⟨?_, by simp, ?_⟩, a, b, c, run_of_exec run_d⟩
  · rw [ofRows_eq]; exact ne_zero_of_entry 3 0 word_emb.one
  · rw [ofRows_eq]
    refine weighted_of_lengths fun j hj => ?_
    have : j < 4 := hj
    interval_cases j <;> simp

variable [DecidableEq K] {e : ℕ} {bs : List K}

theorem cost_roots_ge {f : List K} (h : 0 < (poly f).natDegree) : 2 * (e - 1) ≤ (roots e bs f).cost := by
  have h0 : trim f ≠ [] := fun h0 => by rw [trim_eq_nil.1 h0] at h; simp at h
  have := natDegree_trim h0
  simp only [roots, show ¬ (trim f).length ≤ 1 by omega, if_false, cost_bind, cost_monic]
  omega

variable [CharP K 2]

/-- A polynomial with a root costs one inverse at each depth. -/
theorem cost_level_ge (P : Parts e bs) {Q : List (List K)} (hQ : poly2 Q ≠ 0) {p : K[X]}
    (hp : (poly2 Q).eval p = 0) : ∀ s, s * (2 * (e - 1)) ≤ (level e bs Q s).cost
  | 0 => by simp
  | s + 1 => by
      have ih := cost_level_ge P hQ hp s
      obtain ⟨w, hw, -, h⟩ := path_of_root hQ hp s
      have h0 := level_ne_zero hQ s w hw
      rw [← mem_listed P hQ, ← view_level hQ] at hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      have h1 : 0 < (poly (heads v.2)).natDegree := by
        rw [heads_spec]
        refine natDegree_pos_iff_degree_pos.2 (degree_pos_of_root h0 (a := (tail p s).eval 0) ?_)
        rw [IsRoot, eval_atZero, show (poly2 v.2).eval _ = 0 from h, eval_zero]
      have h2 := cost_roots_ge (e := e) (bs := bs) h1
      have h3 := List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun v => (children e bs v).cost) hv)
      rw [cost_children] at h3
      rw [cost_level_succ, add_mul]
      omega

omit [CharP K 2] in
theorem trim_ones : ∀ n, trim (List.replicate n (1 : K)) = List.replicate n 1
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, trim_cons, trim_ones n]

/-- On (1 + X + ... + X^n) Y the one substitution multiplies n + 1 coefficients. -/
theorem cost_long (P : Parts e bs) (n : ℕ) :
    n + 1 ≤ (search e bs 0 [[], List.replicate (n + 1) (1 : K)]).cost := by
  have hs : strip [[], List.replicate (n + 1) (1 : K)] = [[], List.replicate (n + 1) 1] := by
    rw [strip, lower, if_neg (by simp [heads, List.replicate_succ])]
    simp only [List.map_cons, List.map_nil, trim_ones]; rfl
  have hf : atZero (poly2 [[], List.replicate (n + 1) (1 : K)]) = X := by
    rw [← heads_spec]; simp [heads, List.replicate_succ]
  have h0 : (0 : K) ∈ found e bs X := ((found_spec P X_ne_zero).2.1 0).2 (by simp)
  have h3 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
    (f := fun a => (translate a [[], List.replicate (n + 1) (1 : K)]).cost) h0)
  have h4 : (translate (0 : K) [[], List.replicate (n + 1) (1 : K)]).cost = n + 1 := by
    simp [translate, join]
  simp only [search, cost_bind, cost_pure, zero_add, cost_each, level, val_pure, List.map_cons,
    List.map_nil, List.sum_cons, cost_children, hs, hf]
  omega

omit [DecidableEq K] [CharP K 2] in
theorem translate_full (a : K) (M : ℕ) : ∀ Q : List (List K), (∀ c ∈ Q, c.length = M) →
    (∀ c ∈ (translate a Q).val, c.length = M) ∧
      2 * (translate a Q).cost + Q.length * M = Q.length * Q.length * M
  | [], _ => by simp [translate]
  | c :: Q, h => by
      obtain ⟨h1, h2⟩ := translate_full a M Q fun c hc => h c (by simp [hc])
      simp only [translate, val_bind, cost_bind, val_each, cost_each, val_pure, cost_pure, val_scale,
        cost_scale, List.length_cons]
      refine ⟨forall_join (fun x y hx hy => by rw [length_add]; omega) _ _ ?_ ?_, ?_⟩
      · simpa using ⟨h c (by simp), h1⟩
      · simpa using h1
      · have : ((translate a Q).val.map List.length).sum = Q.length * M := by
          rw [List.map_congr_left h1]; simp [length_translate]
        nlinarith

theorem needs_stmt : NeedsStmt := by
  intro _
  have P := parts_of_basis Fields.β
  have he := run_of_exec run_e
  simp only [map_basis] at he
  refine ⟨⟨1, 3, 4, _, (run_stmt).1, lt_of_lt_of_eq (by norm_num) (congrArg Prod.snd (run_stmt).2.1).symm⟩,
    ⟨0, 1, 16388 + 1, [[], List.replicate (16388 + 1) 1], ⟨?_, le_rfl, ?_⟩, cost_long P 16388⟩,
    ⟨200, 1, 201, [[], [1]], ⟨?_, le_rfl, ?_⟩, ?_⟩,
    ⟨0, 7, 1, _, ⟨?_, le_rfl, ?_⟩, lt_of_lt_of_eq (by norm_num) (congrArg Prod.snd he).symm⟩,
    fun B M a Q hB hM => ?_⟩
  · rw [ofRows_eq]; exact ne_zero_of_entry 1 0 (by rw [List.replicate_succ]; rfl)
  · rw [ofRows_eq]
    refine weighted_of_lengths fun j hj => ?_
    have : j < 2 := hj
    interval_cases j
    · exact Nat.zero_le _
    · exact (List.length_replicate ..).le
  · rw [ofRows_eq]; exact ne_zero_of_entry 1 0 rfl
  · rw [ofRows_eq]
    refine weighted_of_lengths fun j hj => ?_
    have : j < 2 := hj
    interval_cases j <;> simp
  · have := cost_level_ge P (Q := [[], [1]]) (ne_zero_of_entry 1 0 rfl) (p := 0) (by simp) (200 + 1)
    simp only [search, cost_bind, cost_pure]
    omega
  · rw [ofRows_eq]; exact ne_zero_of_entry 7 0 word_emb.one
  · rw [ofRows_eq]
    refine weighted_of_lengths fun j hj => ?_
    have : j < 8 := hj
    interval_cases j <;> simp
  · have h := (translate_full a M Q hM).2
    have h2 : 2 * (B * (B + 1) / 2) = B * (B + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self B)
    have h3 : 2 * shiftBound B M = B * (B + 1) * M := by rw [shiftBound, ← mul_assoc, h2]
    rw [hB] at h
    nlinarith

end Aggregate.Roots
