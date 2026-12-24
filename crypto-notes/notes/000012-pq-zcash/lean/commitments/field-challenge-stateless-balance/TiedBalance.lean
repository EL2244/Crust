import Mathlib
import BalanceTheorem
import Ties
import Digits
/-! Theorems 5 (ties) and 6 (digits), balance, for classical queries. Pads lie in a subfield k₀ of F, which is F
itself for Theorem 5 and the prime field for Theorem 6. -/
open Finset Function

namespace FieldChallenge.Tied
open OneWordPerRow SlopeRowCount
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F k0 : Type} [Field F] [Field k0]
  [Algebra k0 F]

/-- the scheme with list rows and T₀ + 1 ties. A roster of k has rows k list rows per party; name gives their
labels, and pad k i j and blinder k i j read p_ij and ν_ij from the words of party i. -/
structure TScheme (P : Neg d K) (F k0 : Type) [Field F] [Field k0] [Algebra k0 F] extends Scheme P F where
  lst : RowType
  T0 : ℕ
  rows : ℕ → ℕ
  name : ∀ k, ℕ → Fin (rows k) → Name
  pad : ∀ k, ℕ → ℕ → (Fin (rows k) → F) →ₗ[k0] k0
  blinder : ∀ k, ℕ → ℕ → (Fin (rows k) → F) →ₗ[k0] F
structure TScheme.Valid (sp : TScheme P F k0) : Prop extends base : sp.toScheme.Valid where
  lst : sp.lst.list = true ∧ sp.lst.β < 1 / 4

variable (sp : TScheme P F k0) (CW Dg Msg : Type)
/-- the input of χ -/
structure Lists where
  adv : Advert sp.toScheme CW Dg
  lab : Dg
  k : ℕ
  rank : ℕ
  u : Fin (sp.rows k) → P.R
/-- the input of χ' -/
structure Ties extends Lists sp CW Dg where
  tie : Fin sp.T0 → P.R
  off : Fin sp.T0 → F
/-- Φ, all first-flow rows and offsets of a party -/
structure First extends Ties sp CW Dg where
  last : P.R
  off' : F
/-- the string X, with the digests dg in place of the rows -/
structure EdgeT where
  i : ℕ
  j : ℕ
  adv : Advert sp.toScheme CW Dg
  adv' : Advert sp.toScheme CW Dg
  lab : Dg
  dg : Dg
  dg' : Dg
  P : k0
  Υ : F
/-- the input of the γ_br; the maps l_r read the word v (none) and the words of the list rows -/
structure GInput where
  Φ : First sp CW Dg
  st : Dg
  late : Fin 2 → P.R
  R : Type
  [fin : Fintype R]
  l : R → (Option (Fin (sp.rows Φ.k)) → F) →ₗ[F] F
  U : R → k0
  T : Fin 2 → k0
attribute [instance] GInput.fin

inductive QueryT where
  | base (ξ : Query sp.toScheme CW Dg Msg)
  | χ (L : Lists sp CW Dg)
  | χ' (T : Ties sp CW Dg)
  | dg (Φ : First sp CW Dg)
  | x (X : EdgeT sp CW Dg)
  | γ (G : GInput sp CW Dg)

variable {sp CW Dg Msg}
@[reducible] def QueryT.Out : QueryT sp CW Dg Msg → Type
  | .base ξ => ξ.Out
  | .χ L => (Fin (sp.rows L.k) → F) →ₗ[F] Fin sp.T0 → F
  | .χ' T => (Fin (sp.rows T.k) → F) →ₗ[F] F
  | .dg _ => Dg
  | .x _ => F
  | .γ G => Fin 2 → G.R → k0
variable (sp CW Dg Msg) in
abbrev OracleT := ∀ ξ : QueryT sp CW Dg Msg, ξ.Out
def OracleT.base (H : OracleT sp CW Dg Msg) : Oracle sp.toScheme CW Dg Msg := fun ξ => H (.base ξ)

variable (A : Fin sp.M → sp.Vec) (Commits : CW → ℤ → F → Prop) (H : OracleT sp CW Dg Msg)

def Lists.block (L : Lists sp CW Dg) : Rows sp.toParams (Fin sp.M2) :=
  FieldChallenge.block A L.adv.t1 sp.ty (H.base.vectors.row L.adv.t1 L.adv.cw) L.adv.t2
/-- type, digest, name and posted value of the list rows, of the first T₀ ties and of the last tie -/
def First.rows (Φ : First sp CW Dg) : Fin (sp.rows Φ.k) ⊕ Option (Fin sp.T0) → RowType × Dg × Name × P.R
  | .inl r => (sp.lst, Φ.lab, sp.name Φ.k Φ.rank r, Φ.u r)
  | .inr (some t) => (sp.edge, Φ.lab, .tie t, Φ.tie t)
  | .inr none => (sp.edge, Φ.lab, .tie sp.T0, Φ.last)
def Lists.row (L : Lists sp CW Dg) (r : Fin (sp.rows L.k)) : Row sp.toParams :=
  L.adv.extra H.base.vectors (sp.lst, L.lab, sp.name L.k L.rank r, L.u r)
def Ties.row (T : Ties sp CW Dg) (t : Fin sp.T0) : Row sp.toParams :=
  T.adv.extra H.base.vectors (sp.edge, T.lab, .tie t, T.tie t)
def First.ties (Φ : First sp CW Dg) : (Fin (sp.rows Φ.k) → F) →ₗ[F] Option (Fin sp.T0) → F :=
  allTies (H (.χ Φ.toLists)) (H (.χ' Φ.toTies))
/-- the word vectors that openings with the relations of all ties give to the list rows of Φ -/
def First.Words (Φ : First sp CW Dg) : Set (Fin (sp.rows Φ.k) → F) :=
  tiedList (Φ.block A H) (Φ.toLists.row H) (·.elim (Φ.adv.extra H.base.vectors (Φ.rows (.inr none))) (Φ.toTies.row H))
    (Φ.ties H) (·.elim Φ.off' Φ.off)
/-- Φ is the one string with digest y among the queries l -/
def Names (l : List (QueryT sp CW Dg Msg)) (y : Dg) (Φ : First sp CW Dg) : Prop :=
  .dg Φ ∈ l ∧ H (.dg Φ) = y ∧ ∀ Φ', .dg Φ' ∈ l → H (.dg Φ') = y → Φ' = Φ

/-- the bad outputs in the proofs of Theorems 5 and 6, after the queries l -/
def bad : ∀ ξ : QueryT sp CW Dg Msg, List (QueryT sp CW Dg Msg) → OracleT sp CW Dg Msg → Set ξ.Out
  | .base ξ, _, H => FieldChallenge.bad A Commits ξ H.base.vectors
  | .χ L, _, H => {χ | L.adv.Straight A H.base.vectors ∧ χ ∈ BadChi (L.block A H) (L.row H)}
  | .χ' T, _, H => {χ' | T.adv.Straight A H.base.vectors ∧ H (.χ T.toLists) ∉ BadChi (T.block A H) (T.toLists.row H) ∧
      χ' ∈ BadChi' (T.block A H) (T.toLists.row H) (T.row H) (H (.χ T.toLists)) T.off}
  | .dg Φ, l, H => {y | (∃ Φ' ≠ Φ, .dg Φ' ∈ l ∧ H (.dg Φ') = y) ∨ ∃ X, .x X ∈ l ∧ (y = X.dg ∨ y = X.dg')}
  | .x X, l, H => {x | ∃ Φ Φ' μ μ', Names H l X.dg Φ ∧ Names H l X.dg' Φ' ∧ Φ.Words A H = {μ} ∧
      Φ'.Words A H = {μ'} ∧ sp.pad _ X.i X.j μ + sp.pad _ X.j X.i μ' ≠ X.P ∧
      x = (X.Υ - sp.blinder _ X.i X.j μ - sp.blinder _ X.j X.i μ') /
        algebraMap k0 F (sp.pad _ X.i X.j μ + sp.pad _ X.j X.i μ' - X.P)}
  | .γ G, _, H => {γ | G.Φ.adv.Straight A H.base.vectors ∧ ∃ μ v m, G.Φ.Words A H = {μ} ∧
      G.Φ.adv.Bound A H.base.vectors (G.Φ.adv.row H.base.vectors sp.iv) v ∧
      (∀ b, G.Φ.adv.Bound A H.base.vectors (G.Φ.adv.extra H.base.vectors (sp.edge, G.st, .late b.1, G.late b)) (m b)) ∧
      (∃ r, Algebra.trace k0 F (G.l r (·.elim v μ)) ≠ G.U r) ∧ TraceChecks (fun r => G.l r (·.elim v μ)) G.U m G.T γ}

variable (sp CW Dg Msg) in
/-- what the closes with ties have in common; P, Υ and Y are read at i < j -/
structure Core where
  k : ℕ
  V : ℤ
  msg : Msg
  adv : Fin k → Advert sp.toScheme CW Dg
  tag : Fin k → F
  u : Fin k → Fin (sp.rows k) → P.R
  tie : Fin k → Fin sp.T0 → P.R
  off : Fin k → Fin sp.T0 → F
  last : Fin k → P.R
  off' : Fin k → F
  P : Fin k → Fin k → k0
  Υ : Fin k → Fin k → F
  Y : Fin k → Fin k → F
  Z : Fin k → k0

namespace Core
variable (cl : Core sp CW Dg Msg)
def lab : Dg := H (.base (.lab none (List.ofFn fun i => H (.base (.id (cl.adv i))))))
def Φ (i : Fin cl.k) : First sp CW Dg :=
  ⟨⟨⟨cl.adv i, cl.lab H, cl.k, i, cl.u i⟩, cl.tie i, cl.off i⟩, cl.last i, cl.off' i⟩
def X (i j : Fin cl.k) : EdgeT sp CW Dg :=
  ⟨i, j, cl.adv i, cl.adv j, cl.lab H, H (.dg (cl.Φ H i)), H (.dg (cl.Φ H j)), cl.P i j, cl.Υ i j⟩
def x (i j : Fin cl.k) : F := H (.x (cl.X H i j))
def Y' (i j : Fin cl.k) : F :=
  if i < j then cl.Y i j else cl.Υ j i + cl.x H j i * algebraMap k0 F (cl.P j i) - cl.Y j i
def x0 (i : Fin cl.k) : F := H (.base (.x0 (cl.adv i)))
abbrev Rows := Fin (sp.rows cl.k) ⊕ Option (Fin sp.T0)
/-- the relations for the tag and the ties, on the words of t₂, the list rows and the ties -/
def L (i : Fin cl.k) : (Fin sp.M2 ⊕ cl.Rows → F) →ₗ[F] F × (Option (Fin sp.T0) → F) where
  toFun μ := (μ (.inl sp.iw) + cl.x0 H i * μ (.inl sp.iv),
    fun t => μ (.inr (.inr t)) - (cl.Φ H i).ties H (fun r => μ (.inr (.inl r))) t)
  map_add' μ ν := Prod.ext (by simp; ring) (funext fun t => by
    have := congrFun (((cl.Φ H i).ties H).map_add (fun r => μ (.inr (.inl r))) fun r => ν (.inr (.inl r))) t
    exact (congrArg _ this).trans (add_sub_add_comm ..))
  map_smul' c μ := Prod.ext (by simp; ring) (funext fun t => by
    have := congrFun (((cl.Φ H i).ties H).map_smul c fun r => μ (.inr (.inl r))) t
    exact (congrArg _ this).trans (mul_sub ..).symm)
def U (i : Fin cl.k) : F × (Option (Fin sp.T0) → F) :=
  (cl.tag i - (cl.adv i).off sp.iw - cl.x0 H i * (cl.adv i).off sp.iv, fun t => -t.elim (cl.off' i) (cl.off i))
def Checks : Prop := cl.k ≤ sp.cls ∧ |cl.V| < 2 ^ 63 ∧ ∑ i, cl.Z i - ∑ i, ∑ j with i < j, cl.P i j = cl.V
def Reads (ξ : QueryT sp CW Dg Msg) : Prop := ∃ i, ξ = .base (.row (cl.adv i).t1 (cl.adv i).cw) ∨
  ξ = .base (.x0 (cl.adv i)) ∨ ξ = .χ (cl.Φ H i).toLists ∨ ξ = .χ' (cl.Φ H i).toTies ∨ ξ = .dg (cl.Φ H i) ∨
  ∃ j, i < j ∧ ξ = .x (cl.X H i j)
end Core

section deterministic
variable {A Commits H} [Finite F] [DecidableEq (QueryT sp CW Dg Msg)] {l : List (QueryT sp CW Dg Msg)}
  (good : ∀ ξ ∈ l, H ξ ∉ bad A Commits ξ (before l ξ) H)
include good

omit [Finite F] in
/-- Ver's Φ was hashed before X, and X names it -/
theorem names {Φ X} (a : .dg Φ ∈ l) (b : .x X ∈ l) (e : H (.dg Φ) = X.dg ∨ H (.dg Φ) = X.dg') :
    Names H (before l (.x X)) (H (.dg Φ)) Φ := by
  refine ⟨(before_or a b (by simp)).resolve_right fun h => good _ a (.inr ⟨X, h, e⟩), rfl, fun Φ' c e' => ?_⟩
  have c := List.mem_of_mem_take c
  by_contra ne
  rcases before_or a c (by simpa using Ne.symm ne) with h | h
  · exact good _ c (.inl ⟨Φ, Ne.symm ne, h, e'.symm⟩)
  · exact good _ a (.inl ⟨Φ', ne, h, e'⟩)

theorem Core.party (hv : sp.Valid) (cl : Core sp CW Dg Msg) (reads : ∀ ξ, cl.Reads H ξ → ξ ∈ l) (i : Fin cl.k)
    {ι : Type} {row : Fin sp.M2 ⊕ ι → Row sp.toParams} (o : Opening ⟨A, (cl.adv i).t1, row⟩) (e : cl.Rows → ι)
    (h1 : ∀ r, (cl.adv i).row H.base.vectors r = row (.inl r))
    (h2 : ∀ r, (cl.adv i).extra H.base.vectors ((cl.Φ H i).rows r) = row (.inr (e r)))
    (rel : cl.L H i (o.word ∘ Sum.map id e) = cl.U H i) :
    (cl.adv i).Straight A H.base.vectors ∧ (cl.Φ H i).Words A H = {fun r => o.word (.inr (e (.inl r)))} := by
  have st : (cl.adv i).Straight A H.base.vectors := not_not.1 (good _ (reads _ ⟨i, .inl rfl⟩))
  have g1 := good _ (reads _ ⟨i, .inr (.inr (.inl rfl))⟩)
  have g2 := good _ (reads _ ⟨i, .inr (.inr (.inr (.inl rfl)))⟩)
  refine ⟨st, Set.Subsingleton.eq_singleton_of_mem (((ties hv.base.toValid st _ fun _ => hv.lst).2 _ _ _).2 _
    (fun c => g2 ⟨st, fun c => g1 ⟨st, c⟩, c⟩) _ _ hv.edge.1 hv.edge.2) ⟨o.restrict (Sum.map id e) _ ?_, rfl, fun t => ?_⟩⟩
  · rintro (r | r | _ | r)
    exacts [h1 r, h2 (.inl r), h2 (.inr none), h2 (.inr (some r))]
  · have : o.word (.inr (e (.inr t))) - (cl.Φ H i).ties H (fun r => o.word (.inr (e (.inl r)))) t =
        -t.elim (cl.off' i) (cl.off i) := congrFun (congrArg Prod.snd rel) t
    change o.word (.inr (e (.inr t))) + t.elim (cl.off' i) (cl.off i) =
      (cl.Φ H i).ties H (fun r => o.word (.inr (e (.inl r)))) t
    linear_combination this

/-- the common end of the two proofs: bound words that satisfy the relations for the tag, Y and Z balance -/
theorem Core.balance (hv : sp.Valid) (cl : Core sp CW Dg Msg) (reads : ∀ ξ, cl.Reads H ξ → ξ ∈ l) (f : F →ₗ[k0] k0)
    (hf : f 1 = 1) (v : Fin cl.k → ℤ) (chk : cl.Checks) (early : ∀ i, Early Commits H.base (cl.adv i) (cl.tag i) (v i))
    (μ : Fin cl.k → Fin (sp.rows cl.k) → F) (vs ws : Fin cl.k → F) (st : ∀ i, (cl.adv i).Straight A H.base.vectors)
    (hμ : ∀ i, (cl.Φ H i).Words A H = {μ i}) (h1 : ∀ i, (cl.adv i).Word A H.base.vectors sp.iv (vs i))
    (h2 : ∀ i, (cl.adv i).Word A H.base.vectors sp.iw (ws i)) (hTag : ∀ i, cl.tag i = ws i + cl.x0 H i * vs i)
    (hY : ∀ i j, i ≠ j → cl.Y' H i j =
      sp.blinder _ i j (μ i) + cl.x H (min i j) (max i j) * algebraMap k0 F (sp.pad _ i j (μ i)))
    (hZ : ∀ i, cl.Z i = f (vs i) + ∑ j with j ≠ i, sp.pad _ i j (μ i)) : ∑ i, v i = cl.V := by
  choose rng w com tg using early
  have : CharP k0 (ringChar F) := (algebraMap k0 F).charP_iff_charP _ |>.2 inferInstance
  rcases digits_balance (ringChar F) hv.char.le (chk.1.trans hv.cls) f hf v rng cl.V chk.2.1 w vs ws cl.tag (cl.x0 H)
    cl.Z (fun i j => sp.pad _ i j (μ i)) cl.P (fun i j => sp.blinder _ i j (μ i)) (cl.Y' H) (cl.x H) cl.Υ tg hTag hY hZ
    (fun i j c => by simp [Core.Y', c, c.not_gt]) chk.2.2 with e | ⟨i, ne, e⟩ | ⟨i, j, c, ne, e⟩
  · exact e
  · exact (good _ (reads _ ⟨i, .inr (.inl rfl)⟩) ⟨st i, _, _, _, _, com i, h1 i, h2 i, ne,
      (BalanceAlgebra.tag_one _ _ _ _ ne _).2 e⟩).elim
  · have dg : ∀ i, QueryT.dg (cl.Φ H i) ∈ l := fun i => reads _ ⟨i, .inr (.inr (.inr (.inr (.inl rfl))))⟩
    have hx : QueryT.x (cl.X H i j) ∈ l := reads _ ⟨i, .inr (.inr (.inr (.inr (.inr ⟨j, c, rfl⟩))))⟩
    exact (good _ hx ⟨cl.Φ H i, cl.Φ H j, μ i, μ j, names good (dg i) hx (.inl rfl), names good (dg j) hx (.inr rfl), hμ i, hμ j,
      ne, e⟩).elim
end deterministic

/-- the largest density of a bad set, apart from the digests -/
noncomputable def TScheme.ε (sp : TScheme P F k0) : ℝ :=
  max sp.toScheme.ε (sp.nL ^ 3 / (6 * Nat.card F ^ (2 * sp.T0)))

section counts
variable {A Commits}
theorem bad_density [Finite F] [Finite Dg] (hv : sp.Valid) (hk : Nat.card F ≤ Nat.card k0 ^ 2) (hA : Sparse A)
    (hC : Binding Commits) (ξ : QueryT sp CW Dg Msg) (l) (H) :
    dens (bad A Commits ξ l H) ≤ sp.ε + 2 * l.length / Nat.card Dg := by
  classical
  have N0 : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  have ε0 : 0 ≤ sp.ε := le_max_of_le_left hv.base.ε_nonneg
  have inv : 1 / (Nat.card F : ℝ) ≤ sp.ε := le_max_of_le_left (le_max_of_le_right (by
    have : (17 : ℝ) ≤ sp.nstar := by rcases hv.triple with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> norm_num
    gcongr; linarith))
  have up : ∀ {x : ℝ}, x ≤ sp.ε → x ≤ sp.ε + 2 * l.length / Nat.card Dg := fun h =>
    le_add_of_le_of_nonneg h (by positivity)
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 F).injective
  rcases (bad A Commits ξ l H).eq_empty_or_nonempty with e | ne
  · rw [e]; simpa [dens] using up ε0
  cases ξ with
  | base ξ => exact up (le_max_of_le_left (FieldChallenge.bad_density hv.base hA hC ξ _))
  | χ L =>
    have : Finite ((Fin (sp.rows L.k) → F) →ₗ[F] Fin sp.T0 → F) := Finite.of_injective _ DFunLike.coe_injective
    obtain ⟨_, st, -⟩ := ne
    refine up (le_max_of_le_right ((dens_mono fun _ h => h.2).trans ?_))
    exact (ties (τ := Fin sp.T0) (u := L.adv.t2) hv.base.toValid st (L.row H) fun _ => hv.lst).1.trans (by simp)
  | χ' T =>
    have : Finite ((Fin (sp.rows T.k) → F) →ₗ[F] F) := Finite.of_injective _ DFunLike.coe_injective
    obtain ⟨_, st, g, -⟩ := ne
    exact up ((dens_mono fun _ h => h.2.2).trans ((((ties hv.base.toValid st _ fun _ => hv.lst).2 (T.row H) _ _).1 g
      fun _ => hv.edge).trans inv))
  | dg Φ =>
    let g : QueryT sp CW Dg Msg → Finset Dg := fun
      | .dg Φ' => {H (.dg Φ')}
      | .x X => {X.dg, X.dg'}
      | _ => ∅
    have hg : ∀ ξ, #(g ξ) ≤ 2 := fun ξ => by cases ξ <;> simp [g, card_le_two]
    refine le_add_of_nonneg_of_le ε0 ((dens_mono (t := l.toFinset.biUnion g) ?_).trans ?_)
    · rintro y (⟨Φ', -, a, rfl⟩ | ⟨X, a, b⟩)
      · exact mem_coe.2 (mem_biUnion.2 ⟨_, List.mem_toFinset.2 a, by simp [g]⟩)
      · exact mem_coe.2 (mem_biUnion.2 ⟨_, List.mem_toFinset.2 a, by simpa [g] using b⟩)
    · rw [dens, Set.ncard_coe_finset]
      gcongr
      exact_mod_cast (card_biUnion_le_card_mul _ _ 2 fun ξ _ => hg ξ).trans
        ((Nat.mul_le_mul_right _ (List.toFinset_card_le l)).trans (mul_comm _ _).le)
  | x X =>
    refine up (le_trans ?_ inv)
    rw [dens]
    gcongr
    refine Nat.cast_le_one.2 ((Set.ncard_le_one (Set.toFinite _)).2 ?_)
    rintro _ ⟨Φ, Ψ, μ, ν, a, b, c, d, -, rfl⟩ _ ⟨Φ', Ψ', μ', ν', a', b', c', d', -, rfl⟩
    obtain rfl := a.2.2 _ a'.1 a'.2.1
    obtain rfl := b.2.2 _ b'.1 b'.2.1
    obtain rfl := Set.singleton_injective (c.symm.trans c')
    obtain rfl := Set.singleton_injective (d.symm.trans d')
    rfl
  | γ G =>
    obtain ⟨_, st, μ, v, m, a, b, c, ⟨r, ne⟩, -⟩ := ne
    refine up ((dens_mono (t := {γ | TraceChecks (fun r => G.l r (·.elim v μ)) G.U m G.T γ}) ?_).trans
      ((trace_checks_sound _ _ _ _ r ne).le.trans (le_trans ?_ inv)))
    · rintro γ ⟨-, μ', v', m', a', b', c', -, e⟩
      obtain rfl := Set.singleton_injective (a.symm.trans a')
      obtain rfl := bound_unique st hv.v b b'
      obtain rfl : m = m' := funext fun i => bound_unique st hv.edge (c i) (c' i)
      exact e
    · gcongr; exact_mod_cast hk

open Classical in
theorem bad_update (ξ : QueryT sp CW Dg Msg) (l) (H : OracleT sp CW Dg Msg) (y : ξ.Out) :
    bad A Commits ξ l (update H ξ y) = bad A Commits ξ l H := by
  have b : (∀ η, ξ ≠ .base η) → OracleT.base (update H ξ y) = H.base := fun h =>
    funext fun η => update_of_ne (h η).symm _ _
  cases ξ with
  | base ξ =>
    have : OracleT.base (update H (.base ξ) y) = update H.base ξ y := funext fun η => by
      by_cases h : η = ξ
      · subst h; simp [OracleT.base]
      · simp [OracleT.base, h]
    simp only [bad, this]
    convert FieldChallenge.bad_update ξ H.base y
  | dg Φ =>
    ext z
    exact or_congr_left (exists_congr fun Φ' => and_congr_right fun h => by rw [update_of_ne (by simpa using h)])
  | _ =>
    have b := b (by simp)
    simp (disch := simp) only [bad, Names, First.Words, First.ties, Lists.block, Ties.row, Lists.row, b, update_of_ne,
      funext (Ties.row.eq_1 _ _), funext (Lists.row.eq_1 _ _)]
end counts

/-- the bound for any form of close whose deterministic part holds -/
theorem bound [Finite F] [Finite Dg] {nw : ℕ} (hv : sp.Valid) (hk : Nat.card F ≤ Nat.card k0 ^ 2)
    (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw) (H0 : OracleT sp (Bits 568) Dg Msg)
    (Dom : Finset (QueryT sp (Bits 568) Dg Msg)) (Q : ℕ) {α : Type} (T : Setup sp.toScheme 52 nw → Alg _ _ α)
    (Reads : _ → _ → α → _ → Prop) (Wins : _ → (Bits 568 → ℤ → F → Prop) → OracleT sp (Bits 568) Dg Msg → α → Prop)
    (hT : ∀ s, (T s).Within Dom Q (Reads s.1))
    (det : ∀ [DecidableEq (QueryT sp (Bits 568) Dg Msg)] A C H a l, (∀ ξ, Reads A H a ξ → ξ ∈ l) →
      (∀ ξ ∈ l, H ξ ∉ bad A C ξ (before l ξ) H) → ¬ Wins A C H a) :
    dens {p : Setup sp.toScheme 52 nw × Oracles H0 Dom | Wins p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} ≤
      1 / 2 ^ 133 + sp.δA + (Q * sp.ε + Q ^ 2 / Nat.card Dg) := by
  classical
  have := hv.finite
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 F).injective
  have : ∀ ξ : QueryT sp (Bits 568) Dg Msg, Finite ξ.Out := fun ξ => by
    rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      first | infer_instance | exact Finite.of_injective _ DFunLike.coe_injective
  have ε0 : 0 ≤ sp.ε := le_max_of_le_left hv.base.ε_nonneg
  refine over_setup hv.base G _ _ (by positivity) fun A M hA hC => ?_
  simp only [Set.mem_setOf_eq]
  refine (wins_le_before H0 (hT (A, M)) (Wins A (G.Commits M)) (fun t => sp.ε + 2 * t / Nat.card Dg)
    (bad A (G.Commits M)) (fun ξ l H y => by convert bad_update ξ l H y) (bad_density hv hk hA hC)
    (fun t => by positivity) (det A _)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  gcongr
  have := (Nat.cast_inj (R := ℝ)).2 (sum_range_id_mul_two Q)
  have h2 : ((Q - 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast Nat.sub_le Q 1
  push_cast at this
  rw [← mul_sum, mul_comm, this, sq]; gcongr

#print axioms Core.balance
#print axioms bad_density
#print axioms bad_update
#print axioms bound
end FieldChallenge.Tied
