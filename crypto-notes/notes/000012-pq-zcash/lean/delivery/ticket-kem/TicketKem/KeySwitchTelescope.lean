import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Tower

/-! Key-switch telescoping identity.
R is the ring of the tree, T any R-module (in the scheme, real polynomials mod 1, so all reductions are
built in: node j, D j, W j, G j, z j are stored divided by their modulus). -/
open Finset BigOperators

namespace TicketKem

/-- Abstract telescoping in an abelian group. -/
theorem telescope {T : Type*} [AddCommGroup T] (a w c : ℕ → T) (L : ℕ)
    (h : ∀ j < L, w j = a (j + 1) + a j + c j) :
    ∑ j ∈ range L, (-1 : ℤ) ^ j • w j
      = a 0 - (-1 : ℤ) ^ L • a L + ∑ j ∈ range L, (-1 : ℤ) ^ j • c j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ, ih fun j hj => h j (Nat.lt_succ_of_lt hj),
      h L (Nat.lt_succ_self L), pow_succ]
    module

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Inner product of a ring vector with a module vector. -/
def ip {ι : Type*} [Fintype ι] (s : ι → R) (v : ι → T) : T := ∑ a, s a • v a

theorem ip_add {ι : Type*} [Fintype ι] (s : ι → R) (v w : ι → T) :
    ip s (fun a => v a + w a) = ip s v + ip s w := by
  simp [ip, smul_add, sum_add_distrib]

theorem ip_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → R) (x : κ → R) (D : ι → κ → T) :
    ip x (fun b => ip s fun a => D a b) = ip s fun a => ip x (D a) := by
  simp only [ip, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => smul_comm _ _ _

/-- One key switch. W = D^T s' + e + G^T s, node' = D x, G x = node + z + eps. G is the gadget
placed in the block of the path's child (zero on the sibling's digits). -/
theorem keyswitch_step {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    (s : ι → R) (s' : ι' → R) (x : κ → R) (D : ι' → κ → T) (G : ι → κ → T) (e W : κ → T)
    (node z eps : ι → T) (node' : ι' → T)
    (hW : ∀ b, W b = ip s' (fun a => D a b) + e b + ip s fun a => G a b)
    (hN : ∀ a, node' a = ip x (D a))
    (hG : ∀ a, ip x (G a) = node a + z a + eps a) :
    ip x W = ip s' node' + ip s node + (ip s z + (ip x e + ip s eps)) := by
  rw [funext hW, funext hN, ip_add, ip_add, ip_swap s' x D, ip_swap s x G, funext hG, ip_add, ip_add]
  abel

/-- **Key-switch chain (tree part).** pad = <s_0,node_0> - sum (-1)^j <x_j,W_j> + tree noise. -/
theorem keyswitch_chain (L : ℕ) (n m : ℕ → ℕ)
    (s : ∀ j, Fin (n j) → R) (x : ∀ j, Fin (m j) → R)
    (D : ∀ j, Fin (n (j + 1)) → Fin (m j) → T) (G : ∀ j, Fin (n j) → Fin (m j) → T)
    (e W : ∀ j, Fin (m j) → T) (node z eps : ∀ j, Fin (n j) → T) (U : Fin (n L) → T)
    (hW : ∀ j < L, ∀ b, W j b = ip (s (j + 1)) (fun a => D j a b) + e j b
      + ip (s j) fun a => G j a b)
    (hN : ∀ j < L, ∀ a, node (j + 1) a = ip (x j) (D j a))
    (hG : ∀ j < L, ∀ a, ip (x j) (G j a) = node j a + z j a + eps j a)
    (hU : ∀ a, U a = node L a + z L a + eps L a) :
    (-1 : ℤ) ^ L • ip (s L) (fun a => U a - z L a) - ∑ j ∈ range L, (-1 : ℤ) ^ j • ip (s j) (z j)
      = ip (s 0) (node 0) - ∑ j ∈ range L, (-1 : ℤ) ^ j • ip (x j) (W j)
        + (∑ j ∈ range L, (-1 : ℤ) ^ j • (ip (x j) (e j) + ip (s j) (eps j))
          + (-1 : ℤ) ^ L • ip (s L) (eps L)) := by
  have h := telescope (fun j => ip (s j) (node j)) (fun j => ip (x j) (W j))
    (fun j => ip (s j) (z j) + (ip (x j) (e j) + ip (s j) (eps j))) L
    fun j hj => keyswitch_step _ _ _ _ _ _ _ _ _ _ _ (hW j hj) (hN j hj) (hG j hj)
  have hU' : (fun a => U a - z L a) = fun a => node L a + eps L a :=
    funext fun a => by rw [hU]; abel
  simp only [smul_add (_ : ℤ) (ip (s _) (z _)), sum_add_distrib] at h
  rw [h, hU', ip_add, smul_add]
  abel

/-- Leaf: b = A^T s0 + e0, u = A r + e1. -/
theorem leaf_identity {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → R) (r : κ → R)
    (A : ι → κ → T) (e0 b : κ → T) (e1 u : ι → T) (e2 : T)
    (hb : ∀ c, b c = ip s (fun a => A a c) + e0 c) (hu : ∀ a, u a = ip r (A a) + e1 a) :
    ip s u = (ip r b + e2) + (ip s e1 - ip r e0 - e2) := by
  rw [funext hb, funext hu, ip_add, ip_add, ip_swap]
  abel

/-- **Full identity pad = y + lam + nu, with interleaved tickets.** y is the sender's value, lam the
ticket's noise and nu the tree's. R₀ is the ring of the tickets, embedded in the ring R of the tree,
T₀ its torus, emb k = multiplication by X^k, pr = [.]_k for the slot k₀ (R₀-linear, pr∘emb k₀ = id, pr∘emb k = 0 for k ≠ k₀). -/
theorem tk_identity {R₀ T₀ K κ : Type*} [CommRing R₀] [Algebra R₀ R] [Module R₀ T]
    [IsScalarTower R₀ R T] [AddCommGroup T₀] [Module R₀ T₀] [Fintype K] [Fintype κ]
    (emb : K → T₀ → T) (pr : T →ₗ[R₀] T₀) (k₀ : K)
    (h1 : ∀ t, pr (emb k₀ t) = t) (h0 : ∀ k, k ≠ k₀ → ∀ t, pr (emb k t) = 0)
    (L : ℕ) (n m : ℕ → ℕ)
    (s : ∀ j, Fin (n j) → R) (x : ∀ j, Fin (m j) → R)
    (D : ∀ j, Fin (n (j + 1)) → Fin (m j) → T) (G : ∀ j, Fin (n j) → Fin (m j) → T)
    (e W : ∀ j, Fin (m j) → T) (node z eps : ∀ j, Fin (n j) → T) (U : Fin (n L) → T)
    (hW : ∀ j < L, ∀ b, W j b = ip (s (j + 1)) (fun a => D j a b) + e j b
      + ip (s j) fun a => G j a b)
    (hN : ∀ j < L, ∀ a, node (j + 1) a = ip (x j) (D j a))
    (hG : ∀ j < L, ∀ a, ip (x j) (G j a) = node j a + z j a + eps j a)
    (hU : ∀ a, U a = node L a + z L a + eps L a)
    (s₀ : Fin (n 0) → R₀) (hs : ∀ a, s 0 a = algebraMap R₀ R (s₀ a))
    (u : K → Fin (n 0) → T₀) (hnode : ∀ a, node 0 a = ∑ k, emb k (u k a))
    (r : κ → R₀) (A : Fin (n 0) → κ → T₀) (e0 b : κ → T₀) (e1 : Fin (n 0) → T₀) (e2 δ : T₀)
    (hb : ∀ c, b c = ip s₀ (fun a => A a c) + e0 c) (hu : ∀ a, u k₀ a = ip r (A a) + e1 a) :
    let pad := pr ((-1 : ℤ) ^ L • ip (s L) (fun a => U a - z L a)
      - ∑ j ∈ range L, (-1 : ℤ) ^ j • ip (s j) (z j)) + δ
    let y := (ip r b + e2) - pr (∑ j ∈ range L, (-1 : ℤ) ^ j • ip (x j) (W j)) + δ
    let lam := ip s₀ e1 - ip r e0 - e2
    let nu := pr (∑ j ∈ range L, (-1 : ℤ) ^ j • (ip (x j) (e j) + ip (s j) (eps j))
          + (-1 : ℤ) ^ L • ip (s L) (eps L))
    pad = y + lam + nu := by
  intro pad y lam nu
  have hp : pr (ip (s 0) (node 0)) = ip s₀ (u k₀) := by
    simp only [ip, map_sum, hs, algebraMap_smul, map_smul, hnode]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single k₀ (fun k _ hk => h0 k hk _) (by simp), h1]
  simp only [pad, y, lam, nu]
  rw [keyswitch_chain L n m s x D G e W node z eps U hW hN hG hU, map_add, map_sub, hp,
    leaf_identity s₀ r A e0 b e1 (u k₀) e2 hb hu]
  abel

#print axioms telescope
#print axioms keyswitch_step
#print axioms keyswitch_chain
#print axioms tk_identity
end TicketKem
