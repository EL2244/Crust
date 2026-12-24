import Switch
/-! The hypotheses of the key equation, the switch, the release and the clean tree hold together, with q = 2^512, Q = 2^2048, secrets
of length 4, tags of 256 bits, 12 levels and λ = 128. Secrets and public matrices are arbitrary, and every sample has the largest
noise that is allowed. The dimension and the programs are toys; the noise bounds follow the page. -/
set_option exponentiation.threshold 2048
namespace SyncInstances
open Matrix TagTreeLabels BalancedTreeRelease KeyEquation

@[irreducible] def q : ℕ := 2 ^ 512
@[irreducible] def Q : ℕ := 2 ^ 2048
instance : NeZero q := ⟨by unfold q; positivity⟩
instance : NeZero Q := ⟨by unfold Q; positivity⟩
theorem q_eq : q = 2 ^ 512 := by unfold q; rfl
theorem Q_le : Q ≤ 2 ^ 2048 := by unfold Q; rfl
abbrev K := Fin 4
abbrev m := K × Fin 512
abbrev n := K × Fin 2048
abbrev v := Fin 8192 × n

/-- the sample sᵀM + b -/
def noisy {R ν c : Type} [CommRing R] [Fintype ν] (s : ν → R) (M : Matrix ν c R) (b : ℤ) : c → R := s ᵥ* M + fun _ => (b : R)
theorem noisy_enc {R ν c : Type} [CommRing R] [Fintype ν] (s : ν → R) (M : Matrix ν c R) {b : ℤ} (h : 0 ≤ b) :
    Enc s M (noisy s M b) b := ⟨fun _ => b, fun _ => (abs_of_nonneg h).le, rfl⟩

/-- a public key with any W and any R with entries in {-1, 0, 1} -/
def key (W : Bool × v → Matrix K (Fin 8192) (ZMod Q)) (R : Bool × v → Fin 8192 → n → SignType) : PK (ZMod Q) K n (Fin 8192) :=
  gadgetPK Q 2048 (by decide +kernel) Q_le (by omega) 0 W (fun j => .of fun μ p => R j μ p) 1 (by omega)
    fun j μ p => by rw [of_apply]; cases R j μ p <;> simp
theorem gadget_κ {Q L hQ hQL hL} {K m : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype m] [DecidableEq m] {μ0 : m} {W R ρ hρ hR} :
    (gadgetPK Q L hQ hQL hL (K := K) μ0 W R ρ hρ hR).κ = 2 * (Fintype.card m * (Fintype.card K * L)) * ρ := by simp [gadgetPK]
theorem key_κ (W R) : (key W R).κ = 2 ^ 27 := by rw [key, gadget_κ, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- two formulas in three inputs, and the blocks in which their outputs are placed -/
def fm : Fin 2 → Fm := ![.nand (.nand (.inp 0) (.inp 1)) (.inp 2), .nand (.inp 0) (.inp 2)]
def out (i : Fin 2) : Matrix n v ℤ := gEt (i.castLE (by omega))
/-- The hypotheses of `ke_joined` at d = 3 and δ = 2. The norm bound is 2^945. -/
theorem key_equation (W R) : (∀ i, Col (out i) 1) ∧ (∀ i, (fm i).dep ≤ 2) ∧
    2 * ((Finset.univ : Finset (Fin 2)).card : ℤ) ≤ (key W R).κ ^ 2 ∧ (key W R).κ ^ ((3 + 2) * (2 + 5)) = 2 ^ 945 :=
  ⟨fun _ => gEt_col _, by decide, by rw [key_κ]; simp, by rw [key_κ, ← pow_mul]⟩

/-- the tree's public data, for any leaves and pads -/
def pub (P0 : ℕ → Matrix K m (ZMod q)) (Xl : ℕ → ℕ → ℕ → Matrix K m (ZMod q)) : Pub (ZMod q) K m :=
  Switch.gadgetPub q 512 (by decide +kernel) q_eq.le (by omega) P0 Xl
theorem pub_γ (P0 Xl) : (pub P0 Xl).γ = 2048 := by simp [pub, Switch.gadgetPub]

/-- the noise of Eval, for samples of noise 32 -/
def nu : ℤ := (32 + 1) * (2 ^ 26 * 2048 * 512) + 2
/-- the first columns of v -/
def col (c : m) : v := (0, c.1, c.2.castLE (by omega))
theorem col_inj : Function.Injective col := fun a b h => by
  simp only [col, Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 (Fin.castLE_injective _ h.2)
/-- the formula whose value is x if input 0 is false, and y if it is true -/
def sel : Bool → Bool → Fm
  | false, true => .inp 0
  | true, false => .nand (.inp 0) (.inp 0)
  | true, true => .nand (.inp 0) (.nand (.inp 0) (.inp 0))
  | false, false => .nand (.nand (.inp 0) (.nand (.inp 0) (.inp 0))) (.nand (.inp 0) (.nand (.inp 0) (.inp 0)))
theorem sel_ev (x : Bool → Bool) (a) : (sel (x false) (x true)).ev a = x (a.getD 0 false) := by
  cases h0 : x false <;> cases h1 : x true <;> cases h : a.getD 0 false <;> simp only [sel, Fm.ev, h, h0, h1] <;> rfl
theorem sel_dep (x y) : (sel x y).dep ≤ 3 := by cases x <;> cases y <;> decide
/-- the digits of g b, as formulas in b, and their places -/
def digit (g : Bool → Matrix K m (ZMod Q)) (i : n × m) : Fm :=
  sel (gdec Q 2048 (g false) i.1 i.2 = 1) (gdec Q 2048 (g true) i.1 i.2 = 1)
def place (i : n × m) : Matrix n v ℤ := Matrix.single i.1 (col i.2) 1
theorem place_col (i) : Col (place i) 1 := fun j => by
  simp only [place, Matrix.single, of_apply, apply_ite abs, abs_one, abs_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split <;> omega
theorem col_sub {a : Type} [Fintype a] {X : Matrix a v ℤ} {b} (h : Col X b) : Col (X.submatrix id col) b := fun c => h (col c)
theorem rel_sub {R K a v m : Type} [CommRing R] [Fintype a] [Fintype v] (ι : m → v) {M S : Matrix K v R} {P : Matrix v v ℤ}
    {Z : Matrix K a R} {H : Matrix a v ℤ} {g : Matrix K m R} (h : M * up (R := R) P - S = Z * up (R := R) H) (e : ∀ x c, S x (ι c) = g x c) :
    M * up (R := R) (P.submatrix id ι) - g = Z * up (R := R) (H.submatrix id ι) := by
  ext x c; rw [Matrix.sub_apply, ← e]; exact congrFun (congrFun h x) (ι c)
theorem digit_sum (g) (a : List Bool) (x c) :
    (∑ i, if (digit g i).ev a then gG Q 2048 K * up (R := ZMod Q) (place i) else 0) x (col c) = g (a.getD 0 false) x c := by
  rw [← gG_mul (L := 2048) (by decide +kernel) Q_le (g (a.getD 0 false)), mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : ∀ c', (gG Q 2048 K * up (R := ZMod Q) (place (p, c'))) x (col c) = if c' = c then gG Q 2048 K x p else 0 := fun c' => by
    simp [mul_apply, up, place, Matrix.single, col_inj.eq_iff, ite_and]
  rw [Finset.sum_eq_single c (fun c' _ h => by split <;> simp [e, h]) (by simp), digit,
    sel_ev fun b => decide (gdec Q 2048 (g b) p c = 1)]
  simp only [decide_eq_true_eq]
  split
  · next h => rw [e, if_pos rfl]; simp only [up, map_apply, h]; simp
  · next h => have : gdec Q 2048 (g (a.getD 0 false)) p c = 0 := by simp only [gdec] at h ⊢; omega
              simp only [up, map_apply, this]; simp
/-- The hypotheses of `switch_for_release`, with the commitment and the opening of `ke_joined` at d = 3 and δ = 3, for a program that
depends on the first bit of a. The norm bound is 2^1080, and the noise bound is nu. -/
theorem switch (W R P0 Xl) (O : Bool → Matrix K m (ZMod q)) (Zt : Bool → Matrix m m ℤ) (B : Matrix K m (ZMod Q)) (r : K → ZMod Q)
    (s : K → ZMod q) (C : Matrix K ((v × Fin 2048) × Fin 512) (ZMod q)) (a : List Bool) (ha : a.length = 3) :
    let k := pub P0 Xl; let Y := fun b => k.gi (O b * up (R := ZMod q) (Zt b)); let f := digit fun b => B * up (R := ZMod Q) (Y b)
    let pk := key W R; let M := pk.commit .univ f place 3; let P := (pk.P a).submatrix id col
    let H := (pk.opening .univ f place a).submatrix id col
    Q ≤ 2 ^ 2048 ∧ q = 2 ^ 512 ∧ M * up (R := ZMod Q) P - B * up (R := ZMod Q) (Y (a.getD 0 false)) = pk.Z * up (R := ZMod Q) H ∧
      Col H (2 ^ 1080) ∧ Enc r pk.Z (noisy r pk.Z 32) 32 ∧ Enc r B (noisy r B 32) 32 ∧ Enc s C (noisy s C 32) 32 ∧
      (q : ℤ) * (32 * 2 ^ 1080 + (32 + 1) * k.γ) ≤ Q ∧ (32 + 1) * ((Fintype.card v : ℤ) * 2048 * 512) + 2 = nu := by
  intro k Y f pk M P H
  obtain ⟨h1, h2⟩ := pk.ke_joined .univ f place place_col 3 (fun _ => sel_dep _ _) 3 (by omega)
    (by rw [key_κ]; simp) a ha
  rw [key_κ, ← pow_mul, show 27 * ((3 + 2) * (3 + 5)) = 1080 from rfl] at h1
  refine ⟨Q_le, q_eq, ?_, col_sub h1, noisy_enc _ _ (by omega), noisy_enc _ _ (by omega), noisy_enc _ _ (by omega), ?_, by simp [nu]⟩
  · exact rel_sub col h2 (digit_sum _ a)
  · rw [pub_γ]; decide +kernel

/-- the tree of depth l whose only tag is τ -/
def single (τ : ℕ → Bool) : ℕ → ℕ → Tr
  | _, 0 => .leaf true
  | d, l+1 => if τ d then .node (.leaf false) (single τ (d+1) l) else .node (single τ (d+1) l) (.leaf false)
theorem single_mem (τ) : ∀ l d, mem τ d (single τ d l) = true
  | 0, _ => rfl
  | l+1, d => by cases h : τ d <;> simp [single, mem, h, single_mem τ l]
theorem single_depth (τ) : ∀ l d, depth (single τ d l) = l
  | 0, _ => rfl
  | l+1, d => by cases h : τ d <;> simp [single, depth, h, single_depth τ l]
/-- the page's α, φ = 2^λ α and ζ, with ℓ = 256, γ = 2048 and β = 32 -/
def α (j : ℕ) : ℤ := 256 * (32 * 2048) * (2 * 2048) ^ j
def φ (j : ℕ) : ℤ := 2 ^ 128 * α j
def ζ : ℕ → ℤ
  | 0 => α 0
  | j+1 => φ j * 2048 + nu + (j + 2) * (ζ j * 2048)
theorem φ_pos (j) : 0 ≤ φ j := by unfold φ α; positivity
theorem nu_pos : 0 ≤ nu := by unfold nu; positivity
theorem ζ_pos : ∀ j, 0 ≤ ζ j
  | 0 => by unfold ζ α; positivity
  | j+1 => add_nonneg (add_nonneg (mul_nonneg (φ_pos j) (by omega)) nu_pos) (mul_nonneg (by omega) (mul_nonneg (ζ_pos j) (by omega)))

/-- The hypotheses of `release` and `Pub.inv` at level 12, with p = 2 and labels of 256 digits, for any place e and tag τ. The tag tree at e
holds τ, and those at other places are arbitrary. The page's stronger condition on Δ = 2^511 holds too. -/
theorem release (s t : K → ZMod q) (e : ℕ) (τ : ℕ → Bool) (T : ℕ → Tr) (A Bo : ℕ → Matrix K m (ZMod q)) (Xl)
    (V : Matrix K (Fin 256) (ZMod q)) :
    let Tr := single τ 0 256; let G := gG q 512 K
    let k := pub (fun x => root G (gdec q 512) A 0 (if x = e then Tr else T x)) Xl
    let c := fun d => noisy s (A d - if τ d then k.G else 0) 32
    let yb := fun j => noisy s (k.D j (2*(e/2^(j+1))) 0 - k.G) (φ j) + t ᵥ* Bo j
    let ev := fun j c => noisy s (k.Xl j c e) nu - t ᵥ* (Bo j * up (R := ZMod q) (k.Zt j (e/2^(j+1)) c))
    (q : ℤ) = 2 * 2 ^ 511 ∧ k.P0 e = root k.G k.gi A 0 Tr ∧ mem τ 0 Tr = true ∧
      (∀ d, Enc s (A d - if τ d then k.G else 0) (c d) 32) ∧ (∀ j, 0 ≤ φ j) ∧ 0 ≤ nu ∧ (∀ j, 0 ≤ ζ j) ∧
      depth Tr * (32 * k.γ) ≤ ζ 0 ∧ (∀ j, Enc s (k.D j (2*(e/2^(j+1))) 0 - k.G) (yb j - t ᵥ* Bo j) (φ j)) ∧
      (∀ j c, Enc s (k.Xl j c e) (ev j c + t ᵥ* (Bo j * up (R := ZMod q) (k.Zt j (e/2^(j+1)) c))) nu) ∧
      (∀ j, φ j * k.γ + nu + (j+2) * (ζ j * k.γ) ≤ ζ (j+1)) ∧ Col (gdec q 512 V) k.γ ∧ 2 ^ 129 * 256 * (ζ 12 * k.γ) ≤ 2 ^ 511 ∧
      2 * (ζ 12 * k.γ) ≤ 2 ^ 511 := by
  intro Tr G k c yb ev
  have g : k.γ = 2048 := pub_γ _ _
  refine ⟨by decide +kernel, congrArg (root G _ A 0) (if_pos rfl), single_mem _ _ _, fun _ => noisy_enc _ _ (by omega), φ_pos, nu_pos,
    ζ_pos, ?_, fun j => ?_, fun j c => ?_, fun j => ?_, gdec_col V, ?_, ?_⟩
  · rw [g, single_depth]; decide
  · rw [add_sub_cancel_right]; exact noisy_enc _ _ (φ_pos j)
  · rw [sub_add_cancel]; exact noisy_enc _ _ nu_pos
  · rw [g]; exact le_rfl
  · rw [g]; decide +kernel
  · rw [g]; decide +kernel

/-- A clean tree of height 12, from samples of noise α 0 at the leaves. The bound that `clean` and `ys_enc` give is α 12 = 2^168. -/
theorem clean_tree (P0 Xl) (s : K → ZMod q) (i : ℕ) : let k := pub P0 Xl; let y := fun x => noisy s (k.P0 x - k.G) (α 0)
    (∀ x, Enc s (k.P0 x - k.G) (y x) (α 0)) ∧ Clean k.G s k.γ (α 0) 12 (k.D 12 i 0) (ys k y 12 i) ∧ (2 * k.γ) ^ 12 * α 0 = 2 ^ 168 := by
  intro k y
  have h : ∀ x, Enc s (k.P0 x - k.G) (y x) (α 0) := fun _ => noisy_enc _ _ (by decide)
  exact ⟨h, ys_clean k s y 12 i fun x _ => h x, by rw [pub_γ]; decide +kernel⟩

end SyncInstances
#print axioms SyncInstances.key_equation
#print axioms SyncInstances.switch
#print axioms SyncInstances.release
#print axioms SyncInstances.clean_tree
