-- Counterpart under static corruption: `MoulinMajority.Proof.AlgSpread`.
import MoulinMajority.Adaptive.Static.Model.Online
import MoulinMajority.Proof.AlgFit
import MoulinMajority.Proof.AlgVals
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {ι V W : Type} [AddCommGroup V] [Module Twin V] [AddCommGroup W] [Module Twin W] {x : ι → ℕ} {s : Finset ι}

theorem map_curve (L : V →ₗ[Twin] W) (F : ℕ) (c : ℕ → V) (e : ℕ) : L (curve F c e) = curve F (fun k => L (c k)) e := by
  simp [curve, map_sum]

def groups (f : ℕ) (y : Vals) (k : ℕ) : Vals := fun g => y ((f + 1) * g + k)
theorem symbols_eq (f : ℕ) (y : Vals) (e : ℕ) : codeword f y e = curve f (groups f y) e := rfl
def ungroup (f : ℕ) (c : ℕ → Vals) : Vals := fun k => c (k % (f + 1)) (k / (f + 1))
def symbolsL (f e : ℕ) : Vals →ₗ[Twin] Vals where
  toFun y := codeword f y e
  map_add' y y' := by
    simp only [codeword, curve]; rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← smul_add]; rfl
  map_smul' a y := by
    simp only [codeword, curve, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun k _ => by rw [smul_comm]; rfl
theorem symbolsL_apply (f e : ℕ) (y : Vals) : symbolsL f e y = codeword f y e := rfl
theorem symbols_curve (f F : ℕ) (A : ℕ → Vals) (n : ℕ × ℕ) (e e' : ℕ) :
    codeword f (cut n (curve F A e')) e = curve F (fun m => codeword f (cut n (A m)) e) e' :=
  map_curve (symbolsL f e ∘ₗ cutL n) F A e'

def catL (g : ℕ × ℕ) : Vals × Vals →ₗ[Twin] Vals where
  toFun p := cat g p.1 p.2
  map_add' _ _ := cat_add g _ _ _ _
  map_smul' a _ := cat_smul g a _ _
theorem cat_curve (g : ℕ × ℕ) (f : ℕ) (a b : ℕ → Vals) (e : ℕ) :
    cat g (curve f a e) (curve f b e) = curve f (fun k => cat g (a k) (b k)) e := by
  have h : (curve f a e, curve f b e) = curve f (fun k => (a k, b k)) e := by
    simp only [curve]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  exact (congr_arg (catL g) h).trans (map_curve (catL g) f _ e)

theorem spread_own (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f f' : ℕ} {l : ι → Vals} {c : ℕ → Vals}
    (hfit : fit x s f l = some c) {K : Finset ι} (hK : K ⊆ s) (hKf : f + 1 ≤ #K) (n : ℕ × ℕ) (A : ℕ → Vals) (e : ℕ)
    (hl : ∀ j ∈ K, l j = codeword f' (cut n (curve f A (x j))) e) : c 0 = codeword f' (cut n (A 0)) e :=
  fit_agree hx h128 hfit hK hKf (fun j hj => by rw [hl j hj, symbols_curve]) 0 (Nat.zero_le _)
theorem spread_list (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} {l : ι → Vals} {c : ℕ → Vals}
    (hfit : fit x s f l = some c) {K : Finset ι} (hK : K ⊆ s) (hKf : f + 1 ≤ #K) (n : ℕ × ℕ) (y : Vals) (M : ℕ → Vals)
    (hl : ∀ j ∈ K, l j = cat (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1)) (codeword f y (x j)) (curve f M (x j))) :
    cut n (ungroup f c) = cut n y ∧ skip (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1)) (c 0) = M 0 := by
  have hc := fit_agree hx h128 hfit hK hKf (c' := fun k => cat (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1)) (groups f y k) (M k))
    fun j hj => by rw [hl j hj, symbols_eq, cat_curve]
  refine ⟨?_, by rw [hc 0 (Nat.zero_le _), skip_cat]⟩
  have hlt (k m : ℕ) (h : k < m) : k / (f + 1) < ceilDiv m (f + 1) := by
    have h1 : (k + (f + 1)) / (f + 1) ≤ (m + (f + 1) - 1) / (f + 1) := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (Nat.succ_pos f)] at h1; exact h1
  funext k
  simp only [cut, ungroup, hc (k % (f + 1)) (Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos f))), cat, groups, Nat.div_add_mod]
  have a1 := hlt k n.1; have a2 := hlt k n.2
  ext <;> dsimp only <;> split_ifs <;> first | rfl | (exfalso; tauto)
end MoulinMajority.Adaptive
