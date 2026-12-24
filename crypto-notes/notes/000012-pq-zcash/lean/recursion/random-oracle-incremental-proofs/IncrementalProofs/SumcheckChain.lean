import IncrementalProofs.LinMixFragments
/-! SC, queries, the split lemma, the part of Pf_j before the root. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] {V V' : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {m : ℕ}

abbrev Ten (K : Type) (m : ℕ) := Fin m → Bool → K
def tw (th : Ten K m) (t : Fin m → Bool) : K := ∏ i, th i (t i)
/-- sum_t th(t) U(t) -/
def tsum' (th : Ten K m) (U : (Fin m → Bool) → V) : V := ∑ t, tw th t • U t
/-- the pair (1+X, X) (1-X in any characteristic) -/
def ln (X : K) : Bool → K := fun b => if b then X else 1 - X
def foldT (c : Bool → K) (U : (Fin (m+1) → Bool) → V) : (Fin m → Bool) → V :=
  fun y => c false • U (Fin.cons false y) + c true • U (Fin.cons true y)

/-- S(U,q,b,th), by folding the b low coordinates; closed form: S_closed -/
def S (q : V → V') : (m b : ℕ) → ((Fin m → Bool) → V) → Ten K m → V'
  | _, 0, U, th => tsum' th (fun t => q (U t))
  | 0, _+1, U, _ => q (U ![])
  | m+1, b+1, U, th => S q m b (foldT (th 0) U) (Fin.tail th)

theorem tsum_succ (th : Ten K (m+1)) (U : (Fin (m+1) → Bool) → V) :
    tsum' th U = tsum' (Fin.tail th) (foldT (th 0) U) := by
  unfold tsum' foldT
  rw [sum_cons]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [tw, Fin.prod_univ_succ, Fin.tail, smul_smul, mul_comm]
theorem tsum_zero (th : Ten K 0) (U : (Fin 0 → Bool) → V) : tsum' th U = U ![] := by
  simp only [tsum', tw, Finset.univ_unique, Finset.sum_singleton]; simp
  congr
theorem S_zero (q : V → V') (b) (U : (Fin 0 → Bool) → V) (th : Ten K 0) : S q 0 b U th = q (U ![]) := by
  cases b <;> simp [S, tsum_zero]

/-- (lo,hi) as a row of B^m, lo the low coordinates -/
def merge {α : Type} {b n m : ℕ} (h : b + n = m) (lo : Fin b → α) (hi : Fin n → α) : Fin m → α :=
  fun i => if h' : (i:ℕ) < b then lo ⟨i, h'⟩ else hi ⟨i - b, by omega⟩
def low {α : Type} {b n m : ℕ} (h : b + n = m) (x : Fin m → α) : Fin b → α := fun j => x ⟨j, by omega⟩
def high {α : Type} {b n m : ℕ} (h : b + n = m) (x : Fin m → α) : Fin n → α :=
  fun j => x ⟨b + j, by omega⟩

theorem merge_cons {α : Type} {b n m : ℕ} (h : b + n = m) (h' : b + 1 + n = m + 1) (c : α)
    (lo : Fin b → α) (hi : Fin n → α) :
    merge h' (Fin.cons c lo) hi = Fin.cons c (merge h lo hi) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [merge]
  · simp only [merge, Fin.val_succ, Fin.cons_succ, Nat.add_lt_add_iff_right]
    split_ifs with e
    · exact Fin.cons_succ (α := fun _ => α) c lo ⟨i, e⟩
    · congr 2; omega
theorem merge_zero {α : Type} {n : ℕ} (h : 0 + n = n) (lo : Fin 0 → α) (hi : Fin n → α) :
    merge h lo hi = hi := by funext i; simp [merge]
theorem high_zero {α : Type} {n : ℕ} (h : 0 + n = n) (x : Fin n → α) : high h x = x := by
  funext i; simp [high]
theorem high_succ {α : Type} {b n m : ℕ} (h : b + n = m) (h' : b + 1 + n = m + 1) (x : Fin (m+1) → α) :
    high h' x = high h (Fin.tail x) := by
  funext i; simp only [high, Fin.tail]; congr 1; ext; simp; omega
theorem low_tail {α : Type} {b n m : ℕ} (h : b + n = m) (h' : b + 1 + n = m + 1) (x : Fin (m+1) → α) :
    Fin.tail (low h' x) = low h (Fin.tail x) := rfl
theorem fold_merge {b n m : ℕ} (h : b + n = m) (h' : b + 1 + n = m + 1) (c : Bool → K)
    (U : (Fin (m+1) → Bool) → V) (d : Fin n → Bool) :
    foldT c (fun t => U (merge h' t d)) = fun t => foldT c U (merge h t d) := by
  funext t; simp only [foldT, merge_cons h]

/-- split lemma, second case (b ≥ m'): children answer (C-,0,th'), the parent applies S to d ↦ y_d -/
theorem split_hi (q : V → V') (lam b' : ℕ) : ∀ (m' m : ℕ) (h : m' + lam = m)
    (U : (Fin m → Bool) → V) (th : Ten K m),
    S q m (b' + m') U th
      = S q lam b' (fun d => tsum' (low h th) (fun t => U (merge h t d))) (high h th)
  | 0, m, h, U, th => by
      obtain rfl : m = lam := by omega
      simp [tsum_zero, merge_zero, high_zero]
  | m'+1, 0, h, _, _ => by omega
  | m'+1, m+1, h, U, th => by
      have h0 : m' + lam = m := by omega
      rw [← Nat.add_assoc, S, split_hi q lam b' m' m h0, high_succ h0]
      simp only [tsum_succ (low h th), fold_merge h0, low_tail h0]
      rfl

/-- the closed formula for S -/
theorem S_closed (q : V → V') {b n m : ℕ} (h : b + n = m) (U : (Fin m → Bool) → V) (th : Ten K m) :
    S q m b U th = ∑ hi : Fin n → Bool, tw (high h th) hi •
      q (∑ lo : Fin b → Bool, tw (low h th) lo • U (merge h lo hi)) := by
  have := split_hi q n 0 b m h U th
  rw [Nat.zero_add] at this; rw [this, S]; rfl

theorem S_id : ∀ (m b : ℕ) (U : (Fin m → Bool) → V) (th : Ten K m), S id m b U th = tsum' th U
  | _, 0, _, _ => by rw [S]; rfl
  | 0, _+1, _, _ => by simp [S, tsum_zero]
  | m+1, b+1, U, th => by rw [S, S_id, ← tsum_succ]

theorem tsum_split {m' lam m : ℕ} (h : m' + lam = m) (U : (Fin m → Bool) → V) (th : Ten K m) :
    tsum' th U = tsum' (high h th) (fun d => tsum' (low h th) (fun t => U (merge h t d))) := by
  rw [← S_id m (0 + m'), split_hi id lam 0 m' m h, S_id]

/-- split lemma, first case (b ≤ m'): the answer is sum_d th_(>m')(d) y_d -/
theorem split_lo (q : V → V') (lam : ℕ) : ∀ (b m' m : ℕ) (_ : b ≤ m') (h : m' + lam = m)
    (U : (Fin m → Bool) → V) (th : Ten K m),
    S q m b U th = tsum' (high h th) (fun d => S q m' b (fun t => U (merge h t d)) (low h th))
  | 0, m', m, _, h, U, th => by simp only [S]; exact tsum_split h _ th
  | b+1, 0, _, hb, _, _, _ => by omega
  | b+1, m'+1, 0, _, h, _, _ => by omega
  | b+1, m'+1, m+1, hb, h, U, th => by
      have h0 : m' + lam = m := by omega
      rw [S, split_lo q lam b m' m (by omega) h0, high_succ h0]
      simp only [S, fold_merge h0, low_tail h0]
      rfl

/-- a row as a number, coordinate 1 least significant -/
def num : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _+1, t => (if t 0 then 1 else 0) + 2 * num (Fin.tail t)
theorem num_merge (lam : ℕ) : ∀ (m' m : ℕ) (h : m' + lam = m) (t : Fin m' → Bool) (d : Fin lam → Bool),
    num (merge h t d) = num t + num d * 2 ^ m'
  | 0, m, h, t, d => by obtain rfl : m = lam := by omega
                        simp [merge_zero, num]
  | m'+1, 0, h, _, _ => by omega
  | m'+1, m+1, h, t, d => by
      have h0 : m' + lam = m := by omega
      rw [← Fin.cons_self_tail t, merge_cons h0]
      simp only [num, Fin.cons_zero, Fin.tail_cons, num_merge lam m' m h0]; ring
/-- child d runs from c_(d 2^m') -/
theorem run_merge {Cf : Type} (F : Cf → Cf) (c : Cf) {m' lam m : ℕ} (h : m' + lam = m)
    (t : Fin m' → Bool) (d : Fin lam → Bool) :
    F^[num (merge h t d)] c = F^[num t] (F^[num d * 2 ^ m'] c) := by
  rw [num_merge, Function.iterate_add_apply]

/-- q has degree ≤ 2 (on lines) -/
def Quad (K : Type) [Field K] [Module K V] [Module K V'] (q : V → V') : Prop :=
  ∀ v w, PD 2 (fun X : K => q ((1 - X) • v + X • w))
/-- the class: sums of products of two affine forms (times output vectors) -/
theorem quad_of_affine {ι : Type} (s : Finset ι) (f g : ι → V →ₗ[K] K) (c d : ι → K) (e : ι → V') :
    Quad K (fun v => ∑ i ∈ s, ((f i v + c i) * (g i v + d i)) • e i) := by
  intro v w
  refine PD.sum _ fun i _ => ?_
  simp only [map_add, map_smul]
  exact (((PD.line _ _).add (PD.const _)).smul ((PD.line _ _).add (PD.const _))).smul
    (PD.const (d := 0) _)

theorem pd_line {q : V → V'} (hq : Quad K q) : ∀ (m : ℕ) (i : Fin m) (U : (Fin m → Bool) → V)
    (th : Ten K m), PD 2 (fun X : K => S q m (i+1) U (Function.update th i (ln X)))
  | 0, i, _, _ => i.elim0
  | m+1, i, U, th => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.val_zero, S, Function.update_self, Fin.tail_update_zero]
        exact PD.sum _ fun t _ => (PD.const (d := 0) _).smul (hq _ _)
      · simp only [Fin.val_succ, S, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero i).symm]
        exact pd_line hq m i _ _

variable [Fintype K] {ε : ℝ}

/-- SC(.,q,b,th,y): V's side; output (th,G) -/
noncomputable def sc (q : V → V') : (m b : ℕ) → Ten K m → V' → Frag (Ten K m × V)
  | 0, _, th, y => msg V fun G => check (q G = y) (ret (th, G))
  | m+1, b+1, th, y => (sc q m b (Fin.tail th) y).bind fun o => ret (Fin.cons (th 0) o.1, o.2)
  | m+1, 0, th, y => msg (Fin 3 → V') fun p =>
      check (th 0 false • ev p (0:K) + th 0 true • ev p (1:K) = y)
        (coin K fun r => (sc q m 0 (Fin.tail th) (ev p r)).bind
          fun o => ret (Fin.cons (ln r) o.1, o.2))

/-- SC is tight for S(U,q,b,th) = y, claim sum_t th(t)U(t) = G -/
theorem sc_tight (hε : (2:ℝ) / Fintype.card K ≤ ε) {q : V → V'} (hq : Quad K q) :
    ∀ (m b : ℕ) (th : Ten K m) (y : V') (U : (Fin m → Bool) → V),
      TightAt ε (sc q m b th y) (S q m b U th = y) (fun o => tsum' o.1 U = o.2)
  | 0, b, th, y, U => by
      rw [S_zero]; unfold sc
      exact last_tight (U ![]) (fun G => q G = y) (fun G => (th, G)) _
        (fun G => by simp only [tsum_zero]; exact eq_comm)
  | m+1, b+1, th, y, U => by
      rw [S]; unfold sc
      refine TightAt.map _ ?_
      simpa only [tsum_succ, Fin.tail_cons, Fin.cons_zero] using sc_tight hε hq m b _ y _
  | m+1, 0, th, y, U => by
      have hp := pd_line hq (m+1) 0 U th
      simp only [Fin.val_zero, S, Function.update_self, Fin.tail_update_zero] at hp
      have := round_tight (ε := ε) (by exact_mod_cast hε) hp (th 0 false) (th 0 true) y
        (fun r z' => (sc q m 0 (Fin.tail th) z').bind
          fun o => ret ((Fin.cons (ln r) o.1 : Ten K (m+1)), o.2)) (fun o => tsum' o.1 U = o.2)
        (fun r z' => TightAt.map _ (by
          simpa only [tsum_succ, Fin.tail_cons, Fin.cons_zero, S] using
            sc_tight hε hq m 0 (Fin.tail th) z' (foldT (ln r) U)))
      unfold sc
      convert this using 2
      rw [S, tsum_succ]
      simp [tsum', foldT, ln, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, mul_comm]

/-- with b = 0 every output tensor is an eq-tensor: SC as used in Base, output (r,G) -/
noncomputable def sc0 (q : V → V') : (m : ℕ) → Ten K m → V' → Frag ((Fin m → K) × V)
  | 0, _, y => msg V fun G => check (q G = y) (ret (![], G))
  | m+1, th, y => msg (Fin 3 → V') fun p =>
      check (th 0 false • ev p (0:K) + th 0 true • ev p (1:K) = y)
        (coin K fun r => (sc0 q m (Fin.tail th) (ev p r)).bind
          fun o => ret (Fin.cons r o.1, o.2))

theorem sc0_tight (hε : (2:ℝ) / Fintype.card K ≤ ε) {q : V → V'} (hq : Quad K q) :
    ∀ (m : ℕ) (th : Ten K m) (y : V') (U : (Fin m → Bool) → V),
      TightAt ε (sc0 q m th y) (tsum' th (fun t => q (U t)) = y) (fun o => ext U o.1 = o.2)
  | 0, th, y, U => by
      rw [tsum_zero]; unfold sc0
      exact last_tight (U ![]) (fun G => q G = y) (fun G => ((![] : Fin 0 → K), G)) _
        (fun G => by simp only [ext_zero_dim U _ ![]]; exact eq_comm)
  | m+1, th, y, U => by
      have hp := pd_line hq (m+1) 0 U th
      simp only [Fin.val_zero, S, Function.update_self, Fin.tail_update_zero] at hp
      have := round_tight (ε := ε) (by exact_mod_cast hε) hp (th 0 false) (th 0 true) y
        (fun r z' => (sc0 q m (Fin.tail th) z').bind
          fun o => ret ((Fin.cons r o.1 : Fin (m+1) → K), o.2)) (fun o => ext U o.1 = o.2)
        (fun r z' => TightAt.map _ (by
          simp only [ext_cons]; exact sc0_tight hε hq m (Fin.tail th) z' (fold1 r U)))
      unfold sc0
      convert this using 2
      rw [tsum_succ]
      simp [tsum', foldT, ln, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, mul_comm]

/-- V_del for C = [C_del, .., C_1] (all layers padded to one width V) -/
def layer (C : List (V → V)) (V0 : (Fin m → Bool) → V) : (Fin m → Bool) → V :=
  fun t => C.foldr (fun q v => q v) (V0 t)
/-- answer of the point query (C,b,th) -/
def ansPt (C : List (V → V)) (b : ℕ) (th : Ten K m) (V0 : (Fin m → Bool) → V) : V :=
  match C with
  | [] => tsum' th V0
  | q :: C' => S q m b (layer C' V0) th
theorem ansPt_zero (C : List (V → V)) (th : Ten K m) (V0 : (Fin m → Bool) → V) :
    ansPt C 0 th V0 = tsum' th (layer C V0) := by
  cases C
  · rfl
  · simp only [ansPt, S]; rfl
/-- the SC chain, run while del > 0 -/
noncomputable def chain : List (V → V) → ℕ → Ten K m → V → Frag (Ten K m × V)
  | [], _, th, y => ret (th, y)
  | q :: C, b, th, y => (sc q m b th y).bind fun o => chain C 0 o.1 o.2
theorem chain_tight (hε : (2:ℝ) / Fintype.card K ≤ ε) (V0 : (Fin m → Bool) → V) :
    ∀ (C : List (V → V)) (_ : ∀ q ∈ C, Quad K q) (b : ℕ) (th : Ten K m) (y : V),
      TightAt ε (chain C b th y) (ansPt C b th V0 = y) (fun o => tsum' o.1 V0 = o.2)
  | [], _, _, _, _ => ⟨id, id⟩
  | q :: C, hC, b, th, y => (sc_tight hε (hC q (by simp)) m b th y (layer C V0)).bind fun o => by
      rw [← ansPt_zero]; exact chain_tight hε V0 C (fun q hq => hC q (by simp [hq])) 0 _ _

/-- non-vacuity: the NAND form x0 v + x0^2 + a b is Quad -/
example : Quad K (fun v : Fin 4 → K => v 0 * v 1 + v 0 * v 0 + v 2 * v 3) := by
  have := quad_of_affine (K := K) (V := Fin 4 → K) (V' := K) Finset.univ
    (fun i : Fin 3 => LinearMap.proj (![0,0,2] i)) (fun i => LinearMap.proj (![1,0,3] i)) 0 0 1
  simpa [Fin.sum_univ_three] using this

#print axioms S_closed
#print axioms split_lo
#print axioms split_hi
#print axioms run_merge
#print axioms sc_tight
#print axioms chain_tight
end IncrementalProofs
