import Common.Hops.Statement.ShortStream
import Common.OracleGames.Proof.Chains
/-! # The steps from streams to whole matrices

`Hides`: streams may be drawn among those that do not run out, at the price of one use of hiding. `Swaps`: it is the same to
compute matrices from such streams and to compute streams from uniform matrices. `Exact`: so the game on such streams is
the first game under the reduction. -/
noncomputable section
namespace Common.ExpandA
open Classical Function Hop
variable {I Q α Z O β : Type} {R : Q → Type} {V : Z → Type} {VO : O → Type}
/-- The oracles `V`, with streams that do not run out beside them. -/
abbrev Kept (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Full) V
/-- The game on streams, where no stream runs out. -/
def widenFull (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  let g : (z : Spot ⊕ Γ.Z) → Prog (Spot ⊕ Γ.Z) (Kept Γ.V) (With Γ.V z) :=
    fun | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret
  let W := widen Γ ok τ
  .on (laws (fun _ => unif Full) Γ.ν) ((raise (W.first ())).via g) (fun x s => (raise (W.host x s)).via g) fun a s => (raise (W.last a s)).via g
/-- `P` holds for each game of the shape `Slots` and each adversary. -/
def Slotted (P : ∀ {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (_ : Q → Bool) (ok : Q → Prop)
    (_ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) (ask : Rho → Q) (_ : (rho : Rho) → R (ask rho) → Mat) (_ : ℕ)
    (_ : I → Prog (Ask ok) (Ask.Reply R) α), Prop) : Prop :=
  ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o ok τ ask read σ w A, Slots Γ o ok τ ask read σ w → P Γ o ok τ ask read w A
def Hides : Prop := Slotted fun Γ o ok τ _ _ w A => ∀ (v : Gains) N, v.Bounds (Ask.isOra o) A → Sends (Ask.isOra o) A N →
  let n := 30 * (w * (N + 2))
  Near ((widen Γ ok τ).chance A) ((widenFull Γ ok τ).chance A) (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))
/-- Three tables: streams that do not run out, matrices, and the rest. -/
abbrev Three (VO : O → Type) : Spot ⊕ Rho ⊕ O → Type := Two (fun _ => Full) (Apart VO)
/-- What a program sees of them. -/
abbrev Seen (VO : O → Type) : Spot ⊕ Rho ⊕ O → Type := With (Apart VO)
/-- Matrices are computed from streams, but at seeds that `P` exempts. -/
def byStreams (P : Rho → Prop) : (z : Spot ⊕ Rho ⊕ O) → Prog (Spot ⊕ Rho ⊕ O) (Three VO) (Seen VO z)
  | .inl p => .ask (.inl p) fun u => .ret u.1
  | .inr (.inl rho) => if P rho then .ask (.inr (.inl rho)) .ret else expandA (fun p => .ask (.inl p) fun u => .ret u.1) rho
  | .inr (.inr z) => .ask (.inr (.inr z)) .ret
/-- Streams are computed from matrices, but at seeds that `P` exempts. -/
def byMatrix (P : Rho → Prop) : (z : Spot ⊕ Rho ⊕ O) → Prog (Spot ⊕ Rho ⊕ O) (Three VO) (Seen VO z)
  | .inl p => if P p.1 then .ask (.inl p) fun u => .ret u.1
      else .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (fill (ntt (A p.2.1 p.2.2)) u.1)
  | .inr z => .ask (.inr z) .ret
def Swaps : Prop := ∀ (O β : Type) (VO : O → Type) (ν : (z : O) → PMF (VO z)) P (p : Prog (Spot ⊕ Rho ⊕ O) (Seen VO) β),
  let μ := laws (fun _ : Spot => unif Full) (laws (fun _ : Rho => unif Mat) ν)
  lazy μ (p.via (byStreams P)) (fun _ => none) = lazy μ (p.via (byMatrix P)) fun _ => none
def Exact : Prop := Slotted fun {I _ α R} Γ _ ok τ ask read _ A => (widenFull Γ ok τ).chance A = Γ.chance ((narrow I R α ok ask read).run A)
theorem plusShort_of {v : Gains} {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a)
    (h : Near a b (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))) (l : b ≤ x) : a ≤ plusShort v n x :=
  chains.2.2.2 _ _ _ _ ha (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h)
theorem price_counted (k n : ℕ) (x : ℝ) (h : 0 ≤ x) : plusShort (Gains.counted k) n x = x + (k + n) / 2 ^ 1400 := by
  simp only [plusShort, Gains.counted, add_zero, Nat.cast_one, one_mul]
  rw [Real.sq_sqrt (by positivity), mul_one_div]
set_option exponentiation.threshold 1400 in
theorem price_quantum (q d h n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (hq : q ≤ 2 ^ 256) (hd : d ≤ 2 ^ 256) (hn : n + h ≤ 2 ^ 262) :
    plusShort (Gains.quantum q d h) n x ≤ x + 1 / 2 ^ 440 := by
  simp only [plusShort, Gains.quantum, Nat.cast_one, one_mul]
  have hq' : (q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hd
  have hn' : (n : ℝ) + h ≤ 2 ^ 262 := by exact_mod_cast hn
  have e0 : (0 : ℝ) ≤ ((n : ℝ) + h) * (1 / 2 ^ 1400) := by positivity
  have e1 : ((n : ℝ) + h) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1138 := by
    calc ((n : ℝ) + h) * (1 / 2 ^ 1400) ≤ 2 ^ 262 * (1 / 2 ^ 1400) := by gcongr
      _ = 1 / 2 ^ 1138 := by norm_num
  have b : √((d : ℝ) * q * (1 / 2 ^ 1400)) ≤ 1 / 2 ^ 444 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (d : ℝ) * q * (1 / 2 ^ 1400) ≤ 2 ^ 256 * 2 ^ 256 * (1 / 2 ^ 1400) := by gcongr
      _ = (1 / 2 ^ 444) ^ 2 := by norm_num
  set E := ((n : ℝ) + h) * (1 / 2 ^ 1400)
  set s := √((d : ℝ) * q * (1 / 2 ^ 1400))
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have a2 : √(x + E) ^ 2 = x + E := Real.sq_sqrt (by linarith)
  have a0 : 0 ≤ √(x + E) := Real.sqrt_nonneg _
  have a1 : √(x + E) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (1 : ℝ) / 2 ^ 1138 ≤ 1 := by norm_num
    linarith
  have t1 : √(x + E) * s ≤ 2 * (1 / 2 ^ 444) := by gcongr
  have t2 : s * s ≤ 1 / 2 ^ 444 * (1 / 2 ^ 444) := by gcongr
  have k : (1 : ℝ) / 2 ^ 1138 + 4 * (2 * (1 / 2 ^ 444)) + 4 * (1 / 2 ^ 444 * (1 / 2 ^ 444)) ≤ 1 / 2 ^ 440 := by norm_num
  nlinarith
end Common.ExpandA
