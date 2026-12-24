import Model.Reject.Words3
import Model.Smooth.Theta
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

structure GSeq where
  h : Nat → ℝ
  K : Nat → Nat
  pos : ∀ N, 0 < h N
  fine : ∀ ε : ℝ, 0 < ε → Ev (fun N => h N ≤ ε)
  wide : ∀ R : ℝ, Ev (fun N => R ≤ h N * (K N : ℝ))

noncomputable def Zg (h : ℝ) (K : Nat) : ℝ := symSum K (fun a => rho 1 (h * (a : ℝ)))
noncomputable def E1 (h : ℝ) (K : Nat) (f : Int → ℝ) : ℝ := symSum K (fun a => rho 1 (h * (a : ℝ)) * f a) / Zg h K
noncomputable def pt (h : ℝ) (k : Nat → Int) : Nat → ℝ := fun i => h * (k i : ℝ)
noncomputable def EA (h : ℝ) (K n : Nat) (F : (Nat → Int) → ℝ) : ℝ := vecE (E1 h K) 0 n F
noncomputable def GSeq.E (g : GSeq) (n N : Nat) (F : (Nat → ℝ) → ℝ) : ℝ := EA (g.h N) (g.K N) n (fun k => F (pt (g.h N) k))
noncomputable def GSeq.S (g : GSeq) (v c : ℝ) (f : ℝ → ℝ) (N : Nat) : ℝ :=
  g.h N * symSum (g.K N) (fun a => rho v (g.h N * (a : ℝ) - c) * f (g.h N * (a : ℝ))) / G v

namespace GridAux

theorem sym_le {K : Nat} {f g : Int → ℝ} (h : ∀ a : Int, a.natAbs ≤ K → f a ≤ g a) : symSum K f ≤ symSum K g :=
  sumTo_le (fun i hi => h _ (by omega))
theorem sym_congr {K : Nat} {f g : Int → ℝ} (h : ∀ a : Int, a.natAbs ≤ K → f a = g a) : symSum K f = symSum K g :=
  sumTo_congr (fun i hi => h _ (by omega))
theorem sym_add (K : Nat) (f g : Int → ℝ) : symSum K (fun a => f a + g a) = symSum K f + symSum K g :=
  sumTo_add _ _ _
theorem sym_mul (K : Nat) (c : ℝ) (f : Int → ℝ) : symSum K (fun a => c * f a) = c * symSum K f :=
  sumTo_mul_left _ _ _
theorem sym_hasSum (K : Nat) {f : Int → ℝ} (h0 : ∀ a : Int, a.natAbs ≤ K → 0 ≤ f a) :
    HasSum (fun a : Int => a.natAbs ≤ K) f (symSum K f) := by
  have m : ∀ a : Int, a.natAbs ≤ K ↔ a ∈ symList K := fun a =>
    ⟨mem_symList, fun ha => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hi
      omega⟩
  rw [← lsum_symList]
  exact hasSum_list (symList_nodup K) m (fun a ha => h0 a ((m a).2 ha))

theorem E1_eq (h : ℝ) (K : Nat) (f : Int → ℝ) :
    E1 h K f = sumTo (2 * K + 1) (fun i => rho 1 (h * (((i : Int) - K : Int) : ℝ)) / Zg h K * f ((i : Int) - K)) := by
  rw [E1, symSum, Field.div_eq_mul_inv, ← sumTo_mul_right]
  exact sumTo_congr (fun i _ => by rw [Field.div_eq_mul_inv]; grind)
theorem E1_sym (h : ℝ) (K : Nat) (f : Int → ℝ) :
    E1 h K f = symSum K (fun a => rho 1 (h * (a : ℝ)) / Zg h K * f a) := E1_eq h K f

end GridAux
open GridAux

theorem Zg_pos (h : ℝ) (K : Nat) : 0 < Zg h K := by
  have a := (sym_hasSum K (f := fun a => rho 1 (h * (a : ℝ))) (fun a _ => rho_nonneg _ _)).term_le (a := 0) (by omega)
  exact Std.lt_of_lt_of_le (rho_pos _ _) a

theorem GridAux.wt_nonneg (h : ℝ) (K : Nat) (y : ℝ) : 0 ≤ rho 1 y / Zg h K :=
  Std.le_of_lt (div_pos' (rho_pos _ _) (Zg_pos h K))

theorem E1_mono_supp (h : ℝ) (K : Nat) (F G : Int → ℝ) (hh : ∀ a : Int, a.natAbs ≤ K → F a ≤ G a) : E1 h K F ≤ E1 h K G := by
  rw [E1_sym, E1_sym]
  exact sym_le (fun a ha => mul_le_left (wt_nonneg h K _) (hh a ha))

theorem mean_E1 (h : ℝ) (K : Nat) : Mean (E1 h K) where
  add F G := by
    rw [E1_sym, E1_sym, E1_sym, ← sym_add]
    exact sym_congr (fun a _ => by grind)
  smul c F := by
    rw [E1_sym, E1_sym, ← sym_mul]
    exact sym_congr (fun a _ => by grind)
  mono F G hh := E1_mono_supp h K F G (fun a _ => hh a)
  const c := by
    have z := Zg_pos h K
    have e : symSum K (fun a => rho 1 (h * (a : ℝ)) * c) = c * Zg h K := by
      rw [Zg, ← sym_mul]; exact sym_congr (fun a _ => by grind)
    rw [E1, e, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel (by grind), Semiring.mul_one]
  lim F G hh := by
    simp only [E1_eq]
    exact lim_sumTo _ (fun i _ => IsLim.smul _ (hh _))

theorem comm_E1 (h : ℝ) (K : Nat) : Comm (E1 h K) := fun β E' hE F => by
  simp only [E1_eq]
  rw [lin_sumTo hE]
  exact sumTo_congr (fun i _ => (hE.smul _ _).symm)

theorem mean_EA (h : ℝ) (K n : Nat) : Mean (EA h K n) := mean_vecE (mean_E1 h K) 0 n
theorem comm_EA (h : ℝ) (K n : Nat) : Comm (EA h K n) := (comm_E1 h K).vec 0 n

theorem GSeq.mean_E (g : GSeq) (n N : Nat) : Mean (g.E n N) :=
  have m := mean_EA (g.h N) (g.K N) n
  { add := fun _ _ => m.add _ _
    smul := fun _ _ => m.smul _ _
    mono := fun _ _ hh => m.mono _ _ (fun _ => hh _)
    const := fun c => m.const c
    lim := fun F G hh => m.lim (fun M k => F M (pt (g.h N) k)) (fun k => G (pt (g.h N) k)) (fun _ => hh _) }

theorem GSeq.comm_E (g : GSeq) (n N : Nat) : Comm (g.E n N) := fun β E' hE F =>
  comm_EA (g.h N) (g.K N) n β E' hE (fun k b => F (pt (g.h N) k) b)

theorem GSeq.E_prod (g : GSeq) (n N : Nat) (f : Nat → ℝ → ℝ) :
    g.E n N (fun y => prodTo n (fun i => f i (y i)))
      = prodTo n (fun i => E1 (g.h N) (g.K N) (fun a => f i (g.h N * (a : ℝ)))) :=
  vecE_prod (mean_E1 (g.h N) (g.K N)).toLinExp 0 n (fun i a => f i (g.h N * (a : ℝ)))

theorem GSeq.E_merge (g : GSeq) (n N : Nat) (vis : Nat → Bool) (F : (Nat → ℝ) → ℝ) :
    g.E n N (fun y => g.E n N (fun y' => F (merge vis y y'))) = g.E n N F := by
  have e : ∀ k k' : Nat → Int, merge vis (pt (g.h N) k) (pt (g.h N) k') = pt (g.h N) (merge vis k k') := fun k k' => by
    funext i; simp only [merge, pt]; split <;> rfl
  have := vecE_merge (mean_E1 (g.h N) (g.K N)) (comm_E1 _ _) 0 n vis (fun k => F (pt (g.h N) k))
  simp only [GSeq.E, EA, e]
  exact this

theorem GridAux.bdd_upd {n K : Nat} {x : Nat → Int} {a : Int} (hx : Supp n x) :
    (∀ i, (upd x n a i).natAbs ≤ K) ↔ (∀ i, (x i).natAbs ≤ K) ∧ a.natAbs ≤ K := by
  constructor
  · intro hh
    refine ⟨fun i => ?_, by have := hh n; simpa [upd] using this⟩
    by_cases e : i = n
    · rw [e, hx n (Nat.le_refl n)]; simp
    · have := hh i; simpa [upd, e] using this
  · intro hh i
    unfold upd; split
    · exact hh.2
    · exact hh.1 i

theorem GridAux.bdd_snoc {n K : Nat} {x : Nat → Int} {a : Int} (hx : Bdd n K x) (ha : a.natAbs ≤ K) :
    Bdd (n + 1) K (upd x n a) :=
  ⟨fun i hi => by unfold upd; rw [if_neg (by omega)]; exact hx.1 i (by omega), (bdd_upd hx.1).2 ⟨hx.2, ha⟩⟩

theorem EA_hasSum (h : ℝ) (K n : Nat) {F : (Nat → Int) → ℝ} (hF : ∀ k, Bdd n K k → 0 ≤ F k) :
    HasSum (Bdd n K) (fun k => prodTo n (fun i => rho 1 (h * (k i : ℝ)) / Zg h K) * F k) (EA h K n F) := by
  induction n generalizing F with
  | zero =>
    have z : Bdd 0 K (fun _ => 0) := ⟨fun _ _ => rfl, fun _ => by simp⟩
    have a := hasSum_supp_zero (P := fun y : Nat → Int => ∀ i, (y i).natAbs ≤ K)
      (F := fun k => prodTo 0 (fun i => rho 1 (h * (k i : ℝ)) / Zg h K) * F k) z.2
      (by rw [prodTo_zero, Semiring.one_mul]; exact hF _ z)
    rw [prodTo_zero, Semiring.one_mul] at a
    exact a
  | succ n ih =>
    have nn : ∀ x, Bdd n K x → 0 ≤ E1 h K (fun a => F (upd x n a)) := fun x hx => by
      have := E1_mono_supp h K (fun _ => 0) (fun a => F (upd x n a)) (fun a ha => hF _ (bdd_snoc hx ha))
      rwa [(mean_E1 h K).const] at this
    have i1 := ih (F := fun x => E1 h K (fun a => F (upd x n a))) nn
    have e0 : EA h K (n + 1) F = EA h K n (fun x => E1 h K (fun a => F (upd x n a))) := vecE_snoc 0 n F
    rw [e0]
    refine (hasSum_snoc n (P := fun y : Nat → Int => ∀ i, (y i).natAbs ≤ K)).1 ?_
    have fib : ∀ x, Bdd n K x → HasSum (fun a : Int => a.natAbs ≤ K)
        (fun a => prodTo n (fun i => rho 1 (h * (x i : ℝ)) / Zg h K) * (rho 1 (h * (a : ℝ)) / Zg h K * F (upd x n a)))
        (prodTo n (fun i => rho 1 (h * (x i : ℝ)) / Zg h K) * E1 h K (fun a => F (upd x n a))) := fun x hx => by
      rw [E1_sym]
      exact (sym_hasSum K (fun a ha => mul_nonneg' (wt_nonneg h K _) (hF _ (bdd_snoc hx ha)))).mul_left
        (prodTo_nonneg (fun i _ => wt_nonneg h K _))
    refine ((hasSum_sigma (T := fun _ (a : Int) => a.natAbs ≤ K) fib).2 i1).congr (fun p => ?_) (fun p _ => ?_)
    · exact ⟨fun hp => ⟨hp.1.1, (bdd_upd hp.1.1).2 ⟨hp.1.2, hp.2⟩⟩,
        fun hp => ⟨⟨hp.1, ((bdd_upd hp.1).1 hp.2).1⟩, ((bdd_upd hp.1).1 hp.2).2⟩⟩
    · show _ = prodTo (n + 1) _ * _
      rw [prodTo_succ, prodTo_congr (n := n) (f := fun i => rho 1 (h * ((upd p.1 n p.2 i : Int) : ℝ)) / Zg h K)
        (g := fun i => rho 1 (h * ((p.1 i : Int) : ℝ)) / Zg h K) (fun i hi => by unfold upd; rw [if_neg (by omega)])]
      have : upd p.1 n p.2 n = p.2 := by unfold upd; rw [if_pos rfl]
      rw [this, Semiring.mul_assoc]

noncomputable def Mv (n : Nat) (s y : Nat → ℝ) : ℝ := exp (-(sumTo n (fun i => s i * y i)) - sumTo n (fun i => s i * s i) / 2)

theorem GridAux.Mv_prod (n : Nat) (s y : Nat → ℝ) : Mv n s y = prodTo n (fun i => exp (-(s i * y i) - s i * s i / 2)) := by
  rw [prodTo_exp, Mv, sumTo_sub, sumTo_neg]
  have : sumTo n (fun i => s i * s i / 2) = sumTo n (fun i => s i * s i) / 2 := by
    rw [Field.div_eq_mul_inv, ← sumTo_mul_right]
    exact sumTo_congr (fun i _ => Field.div_eq_mul_inv _ _)
  rw [this]

theorem GridAux.rho_shift (y s : ℝ) : rho 1 (y + s) = rho 1 y * exp (-(s * y) - s * s / 2) := by
  unfold rho; rw [← exp_add]; congr 1; grind

open Classical in
theorem EA_translate (h : ℝ) (K n : Nat) (s : Nat → Int) (hs : Supp n s) {Φ : (Nat → Int) → ℝ} (hΦ : ∀ k, 0 ≤ Φ k) :
    EA h K n (fun k => iv (∀ i, i < n → (k i - s i).natAbs ≤ K) * Φ (fun i => k i - s i))
      ≤ EA h K n (fun k => Mv n (pt h s) (pt h k) * Φ k) := by
  have R := EA_hasSum h K n (F := fun k => Mv n (pt h s) (pt h k) * Φ k)
    (fun k _ => mul_nonneg' (Std.le_of_lt (exp_pos _)) (hΦ k))
  have L := EA_hasSum h K n (F := fun k => iv (∀ i, i < n → (k i - s i).natAbs ≤ K) * Φ (fun i => k i - s i))
    (fun k _ => mul_nonneg' (Noise.iv_nonneg _) (hΦ _))
  have J := R.ub.inj (T := fun k => Bdd n K k ∧ ∀ i, i < n → (k i - s i).natAbs ≤ K) (fun k i => k i - s i)
    (fun k hk => ⟨fun i hi => by show k i - s i = 0; rw [hk.1.1 i hi, hs i hi]; rfl, fun i => by
      by_cases e : i < n
      · exact hk.2 i e
      · show (k i - s i).natAbs ≤ K
        rw [hk.1.1 i (by omega), hs i (by omega)]; simp⟩)
    (fun k k' _ _ e => funext (fun i => by have : k i - s i = k' i - s i := congrFun e i; omega))
  refine L.least _ (SumLe.of_supp (S' := fun k => Bdd n K k ∧ ∀ i, i < n → (k i - s i).natAbs ≤ K)
    (J.mono (fun _ hk => hk) (fun k hk => ?_)) (fun k hk => ?_))
  · show _ * (iv _ * _) ≤ _ * (_ * _)
    rw [iv_true hk.2, Semiring.one_mul, Mv_prod, ← Semiring.mul_assoc, ← prodTo_mul]
    apply Std.le_of_eq
    congr 1
    apply prodTo_congr; intro i _
    have e : h * (k i : ℝ) = h * ((k i - s i : Int) : ℝ) + h * (s i : ℝ) := by rw [Ring.intCast_sub]; grind
    show rho 1 (h * (k i : ℝ)) / Zg h K = rho 1 (h * ((k i - s i : Int) : ℝ)) / Zg h K
      * exp (-(h * (s i : ℝ) * (h * ((k i - s i : Int) : ℝ))) - h * (s i : ℝ) * (h * (s i : ℝ)) / 2)
    rw [e, rho_shift, Field.div_eq_mul_inv, Field.div_eq_mul_inv (rho 1 _)]
    grind
  · by_cases e : ∀ i, i < n → (k i - s i).natAbs ≤ K
    · exact Or.inl ⟨hk, e⟩
    · right
      show _ * (iv _ * _) ≤ 0
      rw [iv_false e, Semiring.zero_mul, Semiring.mul_zero]; exact Std.le_refl _

theorem GridAux.succ_pos (N : Nat) : (0 : ℝ) < (N : ℝ) + 1 := by
  have := Noise.cast_nonneg (K := ℝ) N; grind

noncomputable def GSeq.std : GSeq where
  h N := 1 / ((N : ℝ) + 1)
  K N := (N + 1) * (N + 1)
  pos N := div_pos' (by grind) (succ_pos N)
  fine ε hε := by
    obtain ⟨N0, _, hN⟩ := small_div 1 hε
    refine ⟨N0, fun N hn => ?_⟩
    have a := hN N hn
    have p := succ_pos N
    have m := Field.mul_inv_cancel (a := (N : ℝ) + 1) (by grind)
    have ip := Noise.inv_pos' p
    have b := mul_le_right (Std.le_of_lt ip) (show (1 : ℝ) ≤ ((N : ℝ) + 1) * ε by grind)
    show 1 / ((N : ℝ) + 1) ≤ ε
    rw [Field.div_eq_mul_inv]
    generalize ((N : ℝ) + 1)⁻¹ = j at *
    have : ((N : ℝ) + 1) * ε * j = (((N : ℝ) + 1) * j) * ε := by grind
    rw [this, m] at b
    grind
  wide R := by
    obtain ⟨N0, hN⟩ := Real.archimedean R
    refine ⟨N0, fun N hn => ?_⟩
    have a : (N0 : ℝ) ≤ (N : ℝ) := Noise.cast_le hn
    have p := succ_pos N
    have m := Field.mul_inv_cancel (a := (N : ℝ) + 1) (by grind)
    show R ≤ 1 / ((N : ℝ) + 1) * (((N + 1) * (N + 1) : Nat) : ℝ)
    rw [Noise.cast_mul, Noise.cast_add, Noise.cast_one, Field.div_eq_mul_inv]
    generalize ((N : ℝ) + 1)⁻¹ = j at *
    have : 1 * j * (((N : ℝ) + 1) * ((N : ℝ) + 1)) = (((N : ℝ) + 1) * j) * ((N : ℝ) + 1) := by grind
    rw [this, m]
    grind

end Rej
