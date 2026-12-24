import IncrementalProofs.ArithmeticCircuits
import IncrementalProofs.ChosenParameters
/-! Depth and size of the shears and of h. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] [CharP K 2] {lam t : ℕ} (g : ℕ → K)

/-- ceil(lglg t) -/
def cI (t : ℕ) := Nat.clog 2 (Nat.clog 2 t)
/-- products for one output of h^: M t floor(lg t) -/
noncomputable def shI (K : Type) [Field K] [Algebra (ZMod 2) K] (t : ℕ) :=
  Module.finrank (ZMod 2) K * (t * Nat.log 2 t)

theorem nx_hX {T A : Type} [AddCommGroup A] [Module K A] {inp : T → A} {a : ℕ} (P : Fin t → K) (i : ℕ)
    {w : T → Fin a → K} (hw : ∀ i, Nx K inp 0 0 fun p => w p i) :
    Nx K inp (cI t) (shI K t) fun p => hX g P i (w p) := by
  have hl : ∀ c, Nx K inp 0 0 fun p => lc (fun i : Fin a => g i) c (w p) := fun c =>
    (Nx.sum Finset.univ fun i _ => (hw i).smul (g i ^ 2 ^ c)).of_eq fun p => by simp [lc, mul_comm]
  have hp : ∀ c, ∀ n ∈ Finset.range t, Nx K inp (cI t) (Nat.log 2 t) fun p =>
      ∏ b ∈ n.bitIndices.toFinset,
        lc (fun i : Fin a => g i) ((c + b) % Module.finrank (ZMod 2) K) (w p) := fun c n hn => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    have h2 := Finset.mem_range.1 hn
    have h3 : n.bitIndices.toFinset.card ≤ Nat.log 2 t := card_bits_le (by omega)
    refine (PF.prod _ fun b _ => hl _).nx.mono ?_ (by omega)
    rw [zero_add]; exact Nat.clog_mono_right _ (h3.trans (Nat.log_le_clog _ _))
  have := Nx.sum (Finset.range (Module.finrank (ZMod 2) K)) fun c _ =>
    (Nx.sum (Finset.range t) fun n hn =>
      (hp c n hn).smul ((if h : n < t then P ⟨n, h⟩ else 0) ^ 2 ^ c)).smul (g i ^ 2 ^ c)
  simp only [Finset.card_range] at this
  exact this

section
variable {T A : Type} [AddCommGroup A] [Module K A] {inp : T → A} {d s : ℕ}
theorem nx_app {a b : ℕ} {x : T → Fin a → K} {y : T → Fin b → K}
    (hx : ∀ i, Nx K inp d s fun p => x p i) (hy : ∀ i, Nx K inp d s fun p => y p i) (i) :
    Nx K inp d s fun p => Fin.append (x p) (y p) i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using hx i
  · simpa only [Fin.append_right] using hy i
theorem nx_spx {n : ℕ} {x : T → Fin (hl lam n) → K} {y : T → Fin (hr lam n) → K}
    (hx : ∀ i, Nx K inp d s fun p => x p i) (hy : ∀ i, Nx K inp d s fun p => y p i) :
    Nx K inp d (bits lam n * s) fun p => toB n ((spx K lam n).symm (x p, y p)) := by
  have := Nx.pi (f := fun p => toB n ((spx K lam n).symm (x p, y p))) (d := d) (s := s) (inp := inp)
    (K := K) fun i => by
      show Nx K inp d s fun p => toB n (ofB n (merge _ (x p) (y p))) i
      simp only [to_of, merge]
      split_ifs
      · exact hx _
      · exact hy _
  rwa [Fintype.card_fin] at this
end
theorem nx_L {n : ℕ} (i) : Nx K (toB (n+1)) 0 0 fun p : Pt K lam (n+1) => (spx K lam n p.2).1 i :=
  nx_snd.app _
theorem nx_R {n : ℕ} (i) : Nx K (toB (n+1)) 0 0 fun p : Pt K lam (n+1) => (spx K lam n p.2).2 i :=
  nx_snd.app _

theorem hsRx_X (n : ℕ) (P : Fin t → K) : (hsRx (lam := lam) g n P).X (cI t) (bits lam n * shI K t) := by
  have := nx_cons (nx_fst.mono (Nat.zero_le (cI t)) le_rfl) (nx_spx (lam := lam) (n := n)
    (fun i => (nx_L i).mono (Nat.zero_le _) (Nat.zero_le (0 + shI K t)))
    fun i => ((nx_R i).mono (Nat.zero_le _) le_rfl).add (nx_hX g P i (nx_app nx_fst.app nx_L)))
  rw [zero_add, zero_add] at this; exact this
theorem hsLx_X (n : ℕ) (P : Fin t → K) : (hsLx (lam := lam) g n P).X (cI t) (bits lam n * shI K t) := by
  have := nx_cons (nx_fst.mono (Nat.zero_le (cI t)) le_rfl) (nx_spx (lam := lam) (n := n)
    (fun i => ((nx_L i).mono (Nat.zero_le _) le_rfl).add (nx_hX g P i (nx_app nx_fst.app nx_R)))
    fun i => (nx_R i).mono (Nat.zero_le _) (Nat.zero_le (0 + shI K t)))
  rw [zero_add, zero_add] at this; exact this

/-- 2 (l+1) lam M 4k floor(lg 4k) -/
noncomputable def skI (K : Type) [Field K] [Algebra (ZMod 2) K] (k lam l : ℕ) :=
  2 * ((l+1) * lam * shI K (4*k))
variable {n0 s0 : ℕ} (k l : ℕ) (C : Circ n0 s0)
theorem sk_le {n : ℕ} (hn : n < l) :
    bits lam n * shI K (4*k) + bits lam n * shI K (4*k) ≤ skI K k lam l := by
  rw [← two_mul, bits_eq, skI]; gcongr; omega
theorem sysI_kapX {n : ℕ} (hn : n < l) (κ) :
    ((sysI k lam l g C).kapx n κ).X (2 * cI (4*k)) (skI K k lam l) :=
  Nx.mono (Nx.comp (hsRx_X (lam := lam) g n κ.1) (Nx.pull (hsRx g n κ.1).fx (hsLx_X g n κ.2))) (by omega) (sk_le k l hn)
theorem sysI_kinvX {n : ℕ} (hn : n < l) (κ) :
    ((sysI k lam l g C).kinvx n κ).X (2 * cI (4*k)) (skI K k lam l) :=
  Nx.mono (Nx.comp (hsLx_X (lam := lam) g n κ.2) (Nx.pull (hsLx g n κ.2).fx (hsRx_X g n κ.1))) (by omega) (sk_le k l hn)
theorem sysI_hX (h) : ((sysI k lam l g C).hx h).X (2 * cI (4*k)) (skI K k lam l) := by
  refine Nx.mono (Nx.pi (f := (hxI (lam := lam) (t := 4*k) g _ h).hx) fun i =>
    nx_hX g h i Nx.refl.app) (by omega) ?_
  rw [Fintype.card_fin, skI, add_mul, add_mul, one_mul]; omega

#print axioms sysI_kapX
#print axioms sysI_kinvX
#print axioms sysI_hX
end IncrementalProofs
