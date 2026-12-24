import IncrementalProofs.BlockCube
/-! Batch as a fragment.  Rows of B^(n lam) are lists of n blocks of lam bits. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

section
variable {Y : Type} [Fintype Y] {V : Type} [AddCommGroup V] [Module K V]
/-- a linear claim (W,z): sum W u = z.  An eq-claim has W = eq(r,.); 'none' is (0,0). -/
def Holds (c : (Y → K) × V) (u : Y → V) : Prop := ip c.1 u = c.2
/-- Syn_mu on the cube -/
def synW (α : Y → K) (Del : ℕ) (μ : K) : Y → K := fun y => ∑ b : Fin Del, μ ^ (b : ℕ) * α y ^ (b : ℕ)
/-- g has (chi', Psi) -/
def Meets (α : Y → K) {Del : ℕ} (χ : Fin Del → V) (c0 c1 : (Y → K) × V) (g : Y → V) : Prop :=
  syn α Del V g = χ ∧ Holds c0 g ∧ Holds c1 g
def Far (α : Y → K) {Del : ℕ} (χ : Fin Del → V) (c0 c1 : (Y → K) × V) (e : ℕ) (f : Y → V) : Prop :=
  ¬ ∃ g, Meets α χ c0 c1 g ∧ hd g f ≤ e
end

/-- Data of the protocol.  a* = (A+1) lam, Del = 2^lgD, e0 = kL, δ = 4k², dx+1 = lg² 4k (degree of
the extensions of kap, kap^-1, h), D = degree bound of LIN, g = the basis behind <y>. -/
structure Sys (K Cf Cq : Type) [Field K] [Fintype K] [AddCommGroup Cf] [Module K Cf] where
  (lam L A lgD e e0 δ l dx D : ℕ)
  ε : ℝ
  num : Blk lam ≃ Fin L
  g : ℕ → K
  F : Cf → Cf
  qt : K × Cf × Cf → Cq
  KC : ℕ → Type
  kfin : ∀ n, Fintype (KC n)
  kne : ∀ n, Nonempty (KC n)
  kap : ∀ n, KC n → Equiv.Perm (Row lam (n+1))
  kapx : ∀ n κ, PM K dx (kap n κ)
  kinvx : ∀ n κ, PM K dx (kap n κ).symm
  HC : Type
  hfin : Fintype HC
  hne : Nonempty HC
  hh : HC → Row lam A → Blk lam
  hx : ∀ h, PH K dx (hh h)
attribute [instance] Sys.kfin Sys.kne Sys.hfin Sys.hne

/-- io as a list of injective maps (with their extensions) from n blocks up to t blocks -/
inductive Ch (K : Type) [Field K] (dx lam t : ℕ) : ℕ → Type
  | nil : Ch K dx lam t t
  | snoc {n n' : ℕ} (c : Ch K dx lam t n) (h : n' ≤ n) (ph : Row lam n' ↪ Row lam n)
      (φ : PM K dx ph) : Ch K dx lam t n'

def Ch.plus {dx lam t : ℕ} : ∀ {n}, Ch K dx lam t n → Ch K dx lam (t+1) (n+1)
  | _, .nil => .nil
  | _, .snoc c h ph φ =>
    .snoc c.plus (Nat.succ_le_succ h) ((Function.Embedding.refl _).prodMap ph) φ.up

/-- weights th on the steps of the runs of L^j steps from the rows -/
def Th (K : Type) (lam : ℕ) : ℕ → ℕ → Type
  | 0, n => Row lam n → K
  | j+1, n => Th K lam j (n+1)

variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable (S : Sys K Cf Cq)

abbrev Del := 2 ^ S.lgD
/-- <y> -/
def α (n : ℕ) (y : Row S.lam n) : K := ang (fun i => S.g i) (toB n y)
/-- Syn_mu in product form -/
def synx (n : ℕ) (μ : K) (p : Pt K S.lam n) : K := SynW (fun i => S.g i) S.lgD μ (toB n p)

/-- the hypotheses on the parameters and on q~ -/
structure Hyp : Prop where
  hL : 2 ≤ S.L
  hDel : 2 * S.L * S.e ≤ S.Del
  he : S.e0 + S.δ * S.l ≤ S.e
  hlg : S.lgD ≤ (S.A + 1) * S.lam
  hD : S.l * S.lam * (S.dx + 1) ≤ S.D
  hε' : ((S.D + S.Del + 2 : ℕ) : ℝ) / Fintype.card K ≤ S.ε
  hα : ∀ n ≤ S.l, Function.Injective (S.α n)
  q0 : S.qt 0 = 0
  q1 : ∀ u v, S.qt (1, u, v) = 0 ↔ v = S.F u
  q2 : Quad K S.qt
  shear1 : ∀ n, S.A < n → n < S.l → ∀ E : Finset (Row S.lam (n+1)), E.card ≤ S.e + 1 →
    dens (fun κ => (E.image fun p => (S.kap n κ p).2).card + S.δ < E.card) ≤ S.ε
  shear2 : S.A < S.l → ∀ E : Finset (Row S.lam (S.A+1)), S.e0 ≤ E.card →
    dens (fun h => ∀ y, ((S.hh h y, y) : Row S.lam (S.A+1)) ∉ E) ≤ S.ε

abbrev R (n : ℕ) := Row S.lam n
abbrev P (n : ℕ) := Pt K S.lam n
abbrev Mv := Fin (S.L + 1) → Cf
abbrev Cl (n : ℕ) (V : Type) := (S.R n → K) × V

/-- M_x at level j+1: the last block is the CLAIMED end -/
def Mrow (j : ℕ) (x : Cf × Cf) : S.Mv :=
  fun i => if i = Fin.last _ then x.2 else S.F^[(i : ℕ) * S.L ^ j] x.1
def dd (N : S.Mv) : Cf × Cf := (N 0, N (Fin.last _))
def blk (N : S.Mv) (d : Blk S.lam) : Cf × Cf := (N (S.num d).castSucc, N (S.num d).succ)
def plusT {n : ℕ} (N : S.R n → S.Mv) : S.R (n+1) → Cf × Cf := fun p => S.blk (N p.2) p.1
def Valid (j : ℕ) {Y : Type} (x : Y → Cf × Cf) : Prop := ∀ y, (x y).2 = S.F^[S.L ^ j] (x y).1
/-- sum_t th(t) row_t along the runs of L^j steps from the starts -/
noncomputable def gsum : ∀ (j n : ℕ), Th K S.lam j n → (S.R n → Cf) → Cf × Cf
  | 0, _, th, c => ip (K := K) th (fun y => (c y, S.F (c y)))
  | j+1, n, th, c => gsum j (n+1) th (fun p => S.F^[(S.num p.1 : ℕ) * S.L ^ j] (c p.2))
def GamOk (j n : ℕ) (Γ : Option (Th K S.lam j n × (Cf × Cf))) (x : S.R n → Cf × Cf) : Prop :=
  ∀ g, Γ = some g → S.gsum j n g.1 (fun y => (x y).1) = g.2
def Good : ∀ (j n : ℕ), S.Cl n S.Mv → Option (Th K S.lam j n × (Cf × Cf)) → (S.R n → Cf × Cf) → Prop
  | 0, n, _, Γ, x => S.Valid 0 x ∧ S.GamOk 0 n Γ x
  | j+1, n, Φ, Γ, x => S.Valid (j+1) x ∧ S.GamOk (j+1) n Γ x ∧ Holds Φ (fun y => S.Mrow j (x y))
def Tr {n : ℕ} {V : Type} [AddCommGroup V] [Module K V] (x : S.R n → V) (o : S.P n × V) : Prop :=
  ip (eqn n o.1) x = o.2

abbrev BatchT (j n : ℕ) := ∀ t, Ch K S.dx S.lam t n → S.Cl n S.Mv → Option (Th K S.lam j n × (Cf × Cf)) →
  Frag (S.P n × (Cf × Cf))

/-- Base, the SC and the LINs down the list -/
noncomputable def baseCh {t : ℕ} : ∀ {n}, Ch K S.dx S.lam t n → Frag (S.P n × (K × Cf × Cf))
  | _, .nil => coin (S.P t) fun ρ => scR S.qt t ρ
  | _, .snoc c _ _ φ => (baseCh c).bind fun o => linR S.D _ (fun p => mle (eqn _ o.1) (φ.fx p)) o.2
noncomputable def baseGam (n : ℕ) (o : S.P n × (K × Cf × Cf)) :
    Option ((S.R n → K) × (Cf × Cf)) → Frag (S.P n × (K × Cf × Cf))
  | none => ret o
  | some g => coin K fun μ => linR S.D n (fun p => mle (eqn n o.1) p + μ * mle g.1 p)
      (o.2 + μ • (∑ t, g.1 t, g.2))
noncomputable def base (n : ℕ) : S.BatchT 0 n := fun _ c _ Γ =>
  (S.baseCh c).bind fun o => (S.baseGam n o Γ).bind fun o' => check (o'.2.1 = 1) (ret (o'.1, o'.2.2))

noncomputable def small {j n : ℕ} (prev : S.BatchT j (n+1)) : S.BatchT (j+1) n := fun t c Φ Γ =>
  msg (S.R n → S.Mv) fun N => check (Holds Φ N) <|
    (prev (t+1) c.plus 0 Γ).bind fun o => check (S.Tr (S.plusT N) o) <|
      coin (S.P n) fun ρ => ret (ρ, ip (eqn n ρ) (fun y => S.dd (N y)))

section
variable {V : Type} [AddCommGroup V] [Module K V]
/-- the tuple (f_j) -/
def slices {n : ℕ} (κ : S.KC n) (f : S.R (n+1) → V) : S.R n → Blk S.lam → V :=
  fun y j => f ((S.kap n κ).symm (j, y))
def foldT {n : ℕ} (κ : S.KC n) (c : Fin S.lam → K) (f : S.R (n+1) → V) : S.R n → V :=
  fun y => ext (S.slices κ f y) c
/-- eq(r0,.) + mu eq(r1,.) + mu^2 Syn_mu -/
noncomputable def mixx {n : ℕ} (W0 W1 : S.R n → K) (μ : K) (p : S.P n) : K :=
  mle W0 p + μ * (mle W1 p + μ * S.synx n μ p)
abbrev StO (n : ℕ) (V : Type) := S.KC n × (Fin S.lam → K) × (Fin S.Del → V) × S.Cl n V
noncomputable def stageRest (n : ℕ) (χ' : Fin S.Del → V) (c0 c1 : S.Cl (n+1) V) (κ : S.KC n)
    (χ : Blk S.lam → Fin S.Del → V) : Frag (S.StO n V) :=
  coin K fun μ =>
    (linR S.D (n+1) (fun p => S.mixx c0.1 c1.1 μ ((S.kinvx n κ).fx p))
      (c0.2 + μ • (c1.2 + μ • ev χ' μ))).bind fun o =>
      ret (κ, o.1.1, ext χ o.1.1, (eqn n o.1.2, o.2))
/-- one fold stage -/
noncomputable def stage (n : ℕ) (χ' : Fin S.Del → V) (c0 c1 : S.Cl (n+1) V) : Frag (S.StO n V) :=
  coin (S.KC n) fun κ => msg (Blk S.lam → Fin S.Del → V) fun χ => S.stageRest n χ' c0 c1 κ χ
/-- the step after the last fold stage -/
noncomputable def lastStep (χ' : Fin S.Del → V) (c0 c1 : S.Cl (S.A+1) V) : Frag (S.HC × S.P S.A × V) :=
  msg (S.R (S.A+1) → V) fun f => check (Holds c0 f ∧ Holds c1 f) <|
    coin K fun μ => check (ip (fun y => S.synx _ μ (bvn _ y)) f = ev χ' μ) <|
      coin S.HC fun h => coin (S.P S.A) fun ρ =>
        ret (h, ρ, ip (eqn _ ρ) fun y => f (S.hh h y, y))
end

/-- move one block from the rest to the prefix -/
def shift {Pre Z : Type} {k : ℕ} (σ : Pre × S.R (k+1) ≃ Z) : (Pre × Blk S.lam) × S.R k ≃ Z :=
  (Equiv.prodAssoc Pre (Blk S.lam) (S.R k)).trans σ
/-- ph_i = id x kap^-1 -/
def phK {Pre Z : Type} {k : ℕ} (σ : Pre × S.R (k+1) ≃ Z) (κ : S.KC k) : Z ≃ Z :=
  σ.symm.trans ((Equiv.prodCongr (Equiv.refl Pre) (S.kap k κ).symm).trans σ)
/-- ph_(r+1)(J,y) = (J,h(y),y) -/
def phH {Pre Z Z' : Type} (σ : Pre × S.R (S.A+1) ≃ Z) (τ : Pre × S.R S.A ≃ Z') (h : S.HC) : Z' ↪ Z :=
  ⟨fun z => σ ((τ.symm z).1, (S.hh h (τ.symm z).2, (τ.symm z).2)), fun a b e => by
    have e := σ.injective e
    apply τ.symm.injective
    exact Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2⟩

/-- extensions of id x f from extensions of f -/
def Lift {Pre : Type} {k' k n' n : ℕ} (τ : Pre × S.R k' ≃ S.R n') (σ : Pre × S.R k ≃ S.R n) :=
  ∀ f : S.R k' → S.R k, PM K S.dx f → PM K S.dx fun z => σ ((τ.symm z).1, f (τ.symm z).2)
def Lift.shift {Pre : Type} {k' k n' n : ℕ} {τ : Pre × S.R (k'+1) ≃ S.R n'}
    {σ : Pre × S.R (k+1) ≃ S.R n} (Λ : S.Lift τ σ) : S.Lift (S.shift τ) (S.shift σ) :=
  fun _ φ => Λ _ φ.up
def Lift.unit (k' k : ℕ) : S.Lift (Pre := Unit) (k' := k') (k := k) (Equiv.punitProd _) (Equiv.punitProd _) :=
  fun _ φ => φ
/-- a claim sum_y W(f y) x(y) = z waiting for its LIN -/
structure PC (n : ℕ) where
  f : S.R n → S.R n
  φ : PM K S.dx f
  W : S.R n → K
  z : Cf × Cf
def PC.Holds {S : Sys K Cf Cq} {n : ℕ} (c : S.PC n) (x : S.R n → Cf × Cf) : Prop :=
  ip (fun y => c.W (c.f y)) x = c.z

/-- General with s stages left; σ, τ split B^a, B^(a-lam) into the folded prefix and the rest,
wt(J) = prod eq(c_i,J_i); the result is the claim on x_(i-1) that the caller's LIN takes -/
noncomputable def inner {j n t : ℕ} (sub : S.BatchT (j+1) n) : ∀ (s : ℕ) (Pre : Type)
    (σ : Pre × S.R (S.A+s+1) ≃ S.R (n+1)) (τ : Pre × S.R (S.A+s) ≃ S.R n)
    (_ : S.Lift σ σ) (_ : S.Lift τ σ) (_ : Pre → K)
    (_ : Ch K S.dx S.lam t (n+1)) (_ : Fin S.Del → S.Mv) (_ _ : S.Cl (S.A+s+1) S.Mv),
    Frag (S.PC (n+1))
  | 0, _, σ, τ, Λ, Λ', wt, c, χ', c0, c1 => (S.lastStep χ' c0 c1).bind fun o =>
      (sub t (c.snoc (Nat.le_succ n) (S.phH σ τ o.1) (Λ' _ (S.hx o.1).graph))
        (fun z => wt (τ.symm z).1 * eqn _ o.2.1 (τ.symm z).2, o.2.2) none).bind fun o' =>
      ret ⟨_, Λ _ (S.hx o.1).shear,
        fun z => eqw 0 (σ.symm z).2.1 * eqn n o'.1 (τ ((σ.symm z).1, (σ.symm z).2.2)), o'.2⟩
  | s+1, Pre, σ, τ, Λ, Λ', wt, c, χ', c0, c1 => (S.stage (S.A+s+1) χ' c0 c1).bind fun o =>
      (inner sub s (Pre × Blk S.lam) (S.shift σ) (S.shift τ) Λ.shift Λ'.shift
        (fun J => wt J.1 * eqw o.2.1 J.2)
        (c.snoc le_rfl (S.phK σ o.1).toEmbedding (Λ _ (S.kinvx _ o.1))) o.2.2.1 o.2.2.2 0).bind fun cl =>
      (linR S.D (n+1) (fun p => mle cl.W (cl.φ.fx p)) cl.z).bind fun o' =>
      ret ⟨_, Λ _ (S.kapx _ o.1), eqn (n+1) o'.1, o'.2⟩

/-- the step that runs the batch of level j -/
noncomputable def lowerStep {j n t : ℕ} (prev : S.BatchT j (n+1)) (c : Ch K S.dx S.lam t n)
    (Γ : Option (Th K S.lam j (n+1) × (Cf × Cf))) : Frag (S.Cl n S.Mv) :=
  (prev (t+1) c.plus 0 Γ).bind fun o => msg S.Mv fun Z =>
    check (ext (S.blk Z) o.1.1 = o.2) (ret (eqn n o.1.2, Z))
/-- the last LIN -/
noncomputable def last (n : ℕ) (χ : Fin S.Del → S.Mv) (cl : S.PC n) :
    Frag (S.P n × (Cf × Cf)) :=
  coin K fun μ => linR S.D n (fun p => mle cl.W (cl.φ.fx p) + μ * S.synx n μ p)
    (cl.z + μ • ev (fun b => S.dd (χ b)) μ)

noncomputable def general {j : ℕ} (r : ℕ) (prev : S.BatchT j (S.A+r+1+1)) (sub : S.BatchT (j+1) (S.A+r)) :
    S.BatchT (j+1) (S.A+r+1) := fun _ c Φ Γ =>
  msg (Fin S.Del → S.Mv) fun χ => (S.lowerStep prev c Γ).bind fun c0 =>
    (S.inner sub r Unit (Equiv.punitProd _) (Equiv.punitProd _) (Lift.unit S _ _) (Lift.unit S _ _)
      (fun _ => 1) c χ c0 Φ).bind (S.last _ χ)

/-- level j+1 above a*: r stages -/
noncomputable def upper {j : ℕ} (prev : ∀ n, S.BatchT j n) : ∀ r, S.BatchT (j+1) (S.A+r+1)
  | 0 => S.small (prev _)
  | r+1 => S.general (r+1) (prev _) (upper prev r)

noncomputable def batch : ∀ j n, S.BatchT j n
  | 0, n => S.base n
  | j+1, n => if h : n ≤ S.A then S.small (batch j _) else
      (show S.A + (n - S.A - 1) + 1 = n by omega) ▸ S.upper (batch j) (n - S.A - 1)
end Sys
end IncrementalProofs
