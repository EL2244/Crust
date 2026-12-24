import LowerBounds.Rounds.Statement.OneOracle
import LowerBounds.Rounds.Proof.Verifier
import Fips204.Proof.Correct
import Fips204.Proof.RoundTrips
import Fips204.Proof.Transform
/-! # A stock key signs at the commitment zero

For a stock key the response $\mathbf{z} = c\,\mathbf{s}_1$ with no hint lands at $\mathbf{w}_1 = 0$ under each challenge
`c`, since $\mathbf{A}\mathbf{z} - c\,\mathbf{t}_1 2^d = c(\mathbf{t}_0 - \mathbf{s}_2)$ has coefficients of size at most
$49 \cdot 4100 \lt \gamma_2$. Such a response gives the key away. It is enough to show that the premises of `OneOracle65`
can be met on the standard's verifier. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Finset Fips204
attribute [local irreducible] challenges

/-- A key as Algorithm 6 makes it from a seed and two short vectors, with the matrix `A` that the seed expands to. -/
structure Key where
  rho : Bytes
  A : Vector (Vector Rq 5) 6
  s1 : Vector R 5
  s2 : Vector R 6
  rho_length : rho.length = 32
  s1_short : norm s1 ≤ 4
  s2_short : norm s2 ≤ 4

def zeroR (k : ℕ) : Vector R k := .replicate k (.replicate 256 0)
def zeroQ (k : ℕ) : Vector Rq k := .replicate k (.replicate 256 0)
def noHint : Vector R2 6 := .replicate 6 (.replicate 256 false)
/-- The commitment zero. -/
def wZero : W1 := ⟨w1Encode ml65 (zeroR 6), w1Encode_length ml65 _⟩
/-- The product of a challenge and a vector. -/
def times {k : ℕ} (c : Chal) (v : Vector Rq k) : Vector Rq k :=
  (scalarVectorNTT (ntt (toRq (Vector.ofFn c.1))) (v.map ntt)).map intt
/-- The bytes of a response with no hint. -/
def restOf (z : Vector Rq 5) : Bytes := (sigEncode ml65 (List.replicate 48 0) (centre z) noHint).drop 48

variable (k : Key)
def Key.t : Vector Rq 6 := add ((matrixVectorNTT k.A ((modq k.s1).map ntt)).map intt) (modq k.s2)
def Key.t1 : Vector R 6 := k.t.map (·.map fun r => (power2Round r).1)
def Key.t0 : Vector R 6 := k.t.map (·.map fun r => (power2Round r).2)

theorem Key.trip : (pkEncode ml65 k.rho k.t1).length = ml65.pkLen ∧
    pkDecode ml65 (pkEncode ml65 k.rho k.t1) = (k.rho, k.t1) :=
  pk_trip (p := ml65) _ _ k.rho_length fun i j => by
    rw [show k.t1[i][j] = (power2Round k.t[i][j]).1 by simp [Key.t1]]
    exact ⟨(power2Round_spec _).2.1, (power2Round_spec _).2.2.1⟩
/-- Its public key. -/
def Key.pk : Pk := ⟨pkEncode ml65 k.rho k.t1, k.trip.1⟩
theorem Key.pk_val : k.pk.1 = pkEncode ml65 k.rho k.t1 := rfl

theorem times_add {n : ℕ} (c : Chal) (v w : Vector Rq n) : add (times c v) (times c w) = times c (add v w) := by
  refine Vector.ext fun i hi => get_ext ?_
  simp only [times, add_get, scalar_get, Vector.getElem_map, intt_get, ntt_get, nadd]
  refine (Ntt.intt_eq ?_).symm
  simp only [nadd, Ntt.ntt_intt, mul_add]

theorem weight_of {τ : ℕ} {v : Fin 256 → ℤ} (h : v ∈ challenges τ) : ∑ e, (v e).natAbs = τ := by
  simp only [challenges, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton] at h
  obtain ⟨h, e⟩ := h
  refine Eq.trans ?_ e
  rw [card_filter]
  refine sum_congr rfl fun k _ => ?_
  rcases h k with a | a | a <;> simp [a]

theorem chal_weight (c : Chal) : ∑ e : Fin 256, (Vector.ofFn c.1 : R)[e].natAbs = 49 :=
  (sum_congr rfl fun e _ => by simp).trans (weight_of c.2)

theorem times_short {n : ℕ} (c : Chal) (s : Vector R n) (B : ℕ) (hs : norm s ≤ B) (i : ℕ) (hi : i < n) (j : ℕ)
    (hj : j < 256) : ∃ x : ℤ, x.natAbs ≤ 49 * B ∧ (times c (modq s))[i][j] = x := by
  have := short (Vector.ofFn c.1) s B hs i hi ⟨j, hj⟩
  rwa [chal_weight] at this

theorem centre_small {x : ℤ} (h : x.natAbs ≤ 196) : (modpm ((x : Fq).val) q).natAbs ≤ 196 := by
  have := add_val 0 x
  rw [zero_add, ZMod.val_zero] at this
  unfold modpm
  rw [this]
  simp only [q]
  split_ifs <;> omega

theorem norm_response (c : Chal) : norm (centre (times c (modq k.s1))) ≤ 196 :=
  (norm_le _ _).2 fun i j => by
    obtain ⟨x, hx, e⟩ := times_short c k.s1 4 k.s1_short i i.2 j j.2
    simp only [centre, Fin.getElem_fin, Vector.getElem_map, e]
    exact centre_small hx

theorem ntt_zero : ntt (.replicate 256 0) = .replicate 256 0 :=
  Vector.ext fun i hi => by rw [show (ntt (.replicate 256 0))[i] = _ from ntt_eval _ ⟨i, hi⟩]; simp

theorem image_zero (A : Vector (Vector Rq 5) 6) : (matrixVectorNTT A ((zeroQ 5).map ntt)).map intt = zeroQ 6 := by
  refine Vector.ext fun i hi => ?_
  have : (matrixVectorNTT A ((zeroQ 5).map ntt))[i] = ntt (.replicate 256 0) := get_ext (by
    rw [matrix_get, ntt_zero]
    funext e
    simp [zeroQ, ntt_zero, Vector.get_eq_getElem])
  rw [Vector.getElem_map, this, intt_ntt]
  simp [zeroQ]

theorem high_zero (c : Chal) : Vector.zipWith (Vector.zipWith (useHint ml65)) noHint
    ((sub (matrixVectorNTT k.A ((times c (modq k.s1)).map ntt))
      (scalarVectorNTT (ntt (toRq (Vector.ofFn c.1))) ((modq (k.t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt) =
    zeroR 6 := by
  have z0 : times c (modq k.s1) = add (zeroQ 5) (times c (modq k.s1)) :=
    Vector.ext fun i hi => Vector.ext fun j hj => by simp [add, zeroQ]
  have n0 : norm k.t0 ≤ 4096 := (norm_le _ _).2 fun i j => by
    rw [show k.t0[i][j] = (power2Round k.t[i][j]).2 by simp [Key.t0]]
    have : -4096 < (power2Round k.t[i][j]).2 ∧ (power2Round k.t[i][j]).2 ≤ 4096 := (power2Round_spec k.t[i][j]).2.2.2
    omega
  rw [z0, times, approx k.A (zeroQ 5) (modq k.s1) (modq k.s2) (modq k.t0) (modq (k.t1.map fun x : R => x.map fun y => y * 2 ^ d)) _
    (split_t k.t),
    image_zero]
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  obtain ⟨x, hx, e⟩ := times_short c k.s2 4 k.s2_short i hi j hj
  obtain ⟨y, hy, e'⟩ := times_short c k.t0 4096 n0 i hi j hj
  have h := high_add (p := ml65) (Or.inr (Or.inl rfl)) 0 (y - x) (by
    rw [show lowBits ml65 0 = 0 by decide +kernel, show ml65.gamma2 = 261888 by decide +kernel]; omega)
  rw [show highBits ml65 0 = 0 by decide +kernel] at h
  unfold times at e e'
  simp only [add, sub, zeroQ, zeroR, noHint, Vector.getElem_zipWith, Vector.getElem_replicate, e, e']
  rw [show (0 : Fq) - x + y = 0 + ((y - x : ℤ) : Fq) by push_cast; ring, ← h]
  simp [useHint, highBits]

theorem stock_zero {X : Xof} {b : Bound} (hA : expandA ml65 X b k.rho = some k.A) (c : Chal) :
    (stock ml65 X b k.pk.1).commit (some (Vector.ofFn c.1)) (restOf (times c (modq k.s1))) = some wZero.1 := by
  have n1 := norm_response k c
  have e0 : List.replicate 48 0 ++ restOf (times c (modq k.s1)) =
      sigEncode ml65 (List.replicate 48 0) (centre (times c (modq k.s1))) noHint := by
    (unfold restOf; rewrite [sigEncode_fun]; beta_reduce)
    rw [List.append_assoc, List.drop_left' (by simp)]
  obtain ⟨g1, g2⟩ := sig_trip (p := ml65) (Or.inr (Or.inl rfl)) (List.replicate 48 0) (centre (times c (modq k.s1))) noHint
    (by simp) (n1.trans_lt (by decide)) (by decide +kernel)
  rw [← e0] at g1 g2
  have e48 : ml65.lambda / 4 = 48 := rfl
  have h1 : k.pk.1.length = ml65.pkLen := by rw [k.pk_val]; exact k.trip.1
  have h2 : ml65.lambda / 4 + (restOf (times c (modq k.s1))).length = ml65.sigLen := by
    rw [e48, ← g1, List.length_append, List.length_replicate]
  have h3 : pkDecode ml65 k.pk.1 = (k.rho, k.t1) := by rw [k.pk_val]; exact k.trip.2
  have h5 : norm (centre (times c (modq k.s1))) < ml65.gamma1 - ml65.beta := n1.trans_lt (by decide)
  rw [← e48] at g2
  unfold stock
  simp only [h1, h2, h3, g2, h5, hA, ne_eq, not_true_eq_false, or_self, if_false, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, modq_centre, high_zero, wZero]

/-- **The response $c\,\mathbf{s}_1$ lands at zero**, under each challenge. -/
theorem commit_zero {X : Xof} {b : Bound} (hA : expandA ml65 X b k.rho = some k.A) (c₀ c : Chal) :
    (ballFmt X b c₀ k.pk.1).commit c (restOf (times c (modq k.s1))) = some wZero := by
  have e : ∀ w : W1, ((some w.1).bind fun x => if h : x.length = w1Len ml65 then some (⟨x, h⟩ : W1) else none) =
      some w := fun w => by rw [Option.bind_some, dif_pos w.2]; rfl
  simp only [ballFmt, stock_zero k hA]
  exact e wZero

/-- With zeros in place of SHAKE128, ExpandA ends within any bound of at least 256 turns. -/
theorem expand_zero (H : Bytes → ℕ → Fin 256) (b : Bound) (hb : 256 ≤ b.ntt) (rho : Bytes) :
    ∃ A, expandA ml65 ⟨H, fun _ _ => 0⟩ b rho = some A := by
  have one : ∀ r, (rejNTTPoly ⟨H, fun _ _ => 0⟩ b r).isSome := fun r => by
    have c : coeffFromThreeBytes 0 0 0 = some 0 := by decide +kernel
    simp [rejNTTPoly, first256, c, hb]
  have ev : ∀ {α : Type} [Inhabited α] {k : ℕ} (f : Fin k → Option α), (∀ i, (f i).isSome) → (every f).isSome :=
    fun f hf => by simp [every, hf]
  exact Option.isSome_iff_exists.1 (ev _ fun r => ev _ fun s => one _)

end LowerBounds.Rounds.Witness
