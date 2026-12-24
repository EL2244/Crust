import Mathlib
import BalanceTheorem
import HiddenAsset
/-! Theorem 4 (hidden assets), balance, for classical queries. -/
open Finset Function

namespace FieldChallenge.Assets
open OneWordPerRow SlopeRowCount
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]

/-- the scheme with a row of t₂ for the asset index α, and a limit n_A on listed assets -/
structure AScheme (P : Neg d K) (F : Type) [Field F] extends Scheme P F where
  ia : Fin M2
  nA : ℕ
structure AScheme.Valid (sp : AScheme P F) : Prop extends base : sp.toScheme.Valid where
  a : (sp.ty sp.ia).Precise sp.τ'

/-- a value and an asset index in range -/
def range : Set (ℤ × ℕ) := {v | v.1 ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ v.2 < 2 ^ 32}

/-- the public balance: the listed indices and their amounts -/
structure Public where
  listed : Finset ℕ
  amount : listed → ℤ
def Public.at (V : Public) (s : ℕ) : ℤ := if h : s ∈ V.listed then V.amount ⟨s, h⟩ else 0
def Public.Ok (V : Public) (nA : ℕ) : Prop := #V.listed ≤ nA ∧ ∀ s ∈ V.listed, s < 2 ^ 32 ∧ |V.at s| < 2 ^ 63
/-- V̄ -/
def Public.bar (V : Public) (γ : F) : F := ∑ s ∈ V.listed, (V.at s : F) / (γ - s)
/-- every asset balances -/
def Balanced {k : ℕ} (v : Fin k → ℤ × ℕ) (V : Public) : Prop := ∀ s, ∑ i with (v i).2 = s, (v i).1 = V.at s
/-- the balance that a list of indices and amounts states -/
def Public.ofList (l : List (ℕ × ℤ)) : Public := ⟨(l.map Prod.fst).toFinset, fun s => (l.lookup s.1).getD 0⟩

theorem mem_iff_lookup {l : List (ℕ × ℤ)} (h : l.Pairwise (·.1 < ·.1)) (s : ℕ) (a : ℤ) :
    (s, a) ∈ l ↔ l.lookup s = some a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨s', a'⟩ := x
    by_cases e : s = s'
    · subst e
      have : (s, a) ∉ t := fun m => lt_irrefl s (h1 _ m)
      simp [this, eq_comm]
    · simp [List.lookup_cons, e, ih h2, beq_false_of_ne e]

/-- a list with increasing indices states its own entries, and no others -/
theorem Public.mem_ofList {l : List (ℕ × ℤ)} (h : l.Pairwise (·.1 < ·.1)) (s : ℕ) (a : ℤ) :
    s ∈ (Public.ofList l).listed ∧ (Public.ofList l).at s = a ↔ (s, a) ∈ l := by
  have key : ∀ b, (s, b) ∈ l → s ∈ (Public.ofList l).listed ∧ (Public.ofList l).at s = b := fun b m => by
    have m' : s ∈ (Public.ofList l).listed := List.mem_toFinset.2 (List.mem_map.2 ⟨_, m, rfl⟩)
    refine ⟨m', ?_⟩
    rw [Public.at, dif_pos m']
    show (l.lookup s).getD 0 = b
    rw [(mem_iff_lookup h s b).1 m]; rfl
  refine ⟨fun ⟨m, e⟩ => ?_, key a⟩
  obtain ⟨⟨s', b⟩, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
  exact (e.symm.trans (key b m').2) ▸ m'

/-- different lists with increasing indices state different balances, so they are different inputs of the oracle -/
theorem Public.ofList_injOn : Set.InjOn Public.ofList {l | l.Pairwise (·.1 < ·.1)} := fun l h l' h' e => by
  have : Std.Asymm fun x y : ℕ × ℤ => x.1 < y.1 := ⟨fun _ _ => lt_asymm⟩
  refine List.Pairwise.eq_of_mem_iff h h' fun ⟨s, a⟩ => ?_
  rw [← Public.mem_ofList h, ← Public.mem_ofList h', e]

/-- without the order, two lists state one balance -/
theorem Public.order_needed : Public.ofList [(1, 5), (2, -5)] = Public.ofList [(2, -5), (1, 5)] := by
  have e : ([(1, 5), (2, -5)].map Prod.fst : List ℕ).toFinset = (([(2, -5), (1, 5)] : List (ℕ × ℤ)).map Prod.fst).toFinset := by
    decide
  unfold Public.ofList
  congr 1
  refine Function.hfunext (by rw [e]) fun s t st => heq_of_eq ?_
  have : s.1 = t.1 := (Subtype.heq_iff_coe_eq (by rw [e]; simp)).1 st
  rw [← this]
  obtain ⟨s, hs⟩ := s
  simp at hs
  rcases hs with rfl | rfl <;> rfl

variable (sp : AScheme P F) (CW Dg Msg : Type)
/-- the input of c with the product check: v̄ is T - ℓ(words), the late row holds g₁ by the offset o, and ω is
the value of the quadratic -/
structure CInputA extends CInput sp.toScheme CW Dg where
  γ : F
  T : F
  ℓ : (ι → F) →ₗ[F] F
  late : ι
  o : F
  ω : F

inductive QueryA where
  | base (ξ : Query sp.toScheme CW Dg Msg)
  | lab (V : Public) (ids : List Dg)
  | ctx (lab : Dg) (V : Public) (msg : Msg)
  | γ (k : ℕ) (adv : Fin k → Advert sp.toScheme CW Dg) (V : Public)
  | x (X : Edge sp.toScheme CW Dg) (V : Public) (γ : F)
  | c (ξ : CInputA sp CW Dg)

variable {sp CW Dg Msg}
@[reducible] def QueryA.Out : QueryA sp CW Dg Msg → Type
  | .base ξ => ξ.Out
  | .lab .. | .ctx .. => Dg
  | .γ .. | .x .. | .c _ => F
variable (sp CW Dg Msg) in
abbrev OracleA := ∀ ξ : QueryA sp CW Dg Msg, ξ.Out
def OracleA.vectors (H : OracleA sp CW Dg Msg) : Vectors sp.toScheme CW Dg := Oracle.vectors fun ξ => H (.base ξ)

variable (A : Fin sp.M → sp.Vec) (Commits : CW → ℤ × ℕ → F → Prop)

/-- ω as Ver computes it, from the challenge c and the values ζ -/
def CInputA.omega (ξ : CInputA sp CW Dg) (c : F) (ζ : Fin sp.M2 ⊕ ξ.ι → F) : F :=
  Asset.om ξ.γ c (c * ξ.T - ξ.ℓ fun r => ζ (.inr r)) (ζ (.inl sp.ia) + c * ξ.adv.off sp.ia)
    (ζ (.inl sp.iv) + c * ξ.adv.off sp.iv) (ζ (.inr ξ.late) + c * ξ.o)
def CInputA.Answers (ξ : CInputA sp CW Dg) (h : Vectors sp.toScheme CW Dg) (π : Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι))
    (c : F) : Prop :=
  π.Answers (ξ.stmt A h) ξ.W ξ.Θ c ∧ ξ.omega c (π.ζ (ξ.stmt A h).toRows) = ξ.ω
/-- the words satisfy L μ = U and v̄(γ - α) = v -/
def CInputA.Holds (ξ : CInputA sp CW Dg) (μ : Fin sp.M2 ⊕ ξ.ι → F) : Prop := ξ.L μ = ξ.U ∧
  (ξ.T - ξ.ℓ fun r => μ (.inr r)) * (ξ.γ - (μ (.inl sp.ia) + ξ.adv.off sp.ia)) = μ (.inl sp.iv) + ξ.adv.off sp.iv

/-- the bad outputs in the proof of Theorem 4 -/
def bad : ∀ ξ : QueryA sp CW Dg Msg, Vectors sp.toScheme CW Dg → Set ξ.Out
  | .base (.x0 adv), h => {x | adv.Straight A h ∧ ∃ v w v' w' a', Commits adv.cw v w ∧ adv.Word A h sp.iv v' ∧
      adv.Word A h sp.iw w' ∧ adv.Word A h sp.ia a' ∧ ¬ (a' = v.2 ∧ v' = v.1) ∧
      w + x * v.1 + x ^ 2 * v.2 = w' + x * v' + x ^ 2 * a'}
  | .base ξ, h => FieldChallenge.bad A (fun _ _ _ => False) ξ h
  | .γ k adv V, _ => {γ | k ≤ sp.cls ∧ V.Ok sp.nA ∧ ∃ v : Fin k → ℤ × ℕ,
      (∀ i, v i ∈ range ∧ ∃ w, Commits (adv i).cw (v i) w) ∧ ¬ Balanced v V ∧ (∀ t : ℕ, t < 2 ^ 32 → γ ≠ t) ∧
      ∑ i, ((v i).1 : F) / (γ - (v i).2) = V.bar γ}
  | .x X _ γ, h => {x | X.a.adv.Straight A h ∧ X.b.adv.Straight A h ∧ ∃ v a v' a' ν ν',
      X.a.adv.Word A h sp.iv v ∧ X.a.adv.Word A h sp.ia a ∧ X.b.adv.Word A h sp.iv v' ∧ X.b.adv.Word A h sp.ia a' ∧
      X.a.Blinder A h X.lab X.b.rank ν ∧ X.b.Blinder A h X.lab X.a.rank ν' ∧ v / (γ - a) + v' / (γ - a') ≠ X.P ∧
      (ν + x * (v / (γ - a))) + (ν' + x * (v' / (γ - a'))) = X.Υ + x * X.P}
  | .c ξ, h => {c | ξ.adv.Straight A h ∧ (∀ r, (ξ.rows r).1.Precise sp.τ') ∧
      (¬ ∃ o : Opening (ξ.stmt A h).toRows, ξ.Holds o.word) ∧ ∃ π, ξ.Answers A h π c}
  | _, _ => ∅

/-- the input of c for the proof π -/
noncomputable def CInputA.fill (ξ : CInputA sp CW Dg) (h : Vectors sp.toScheme CW Dg)
    (π : Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) : CInputA sp CW Dg :=
  { ξ with toCInput := ξ.toCInput.fill A h π, ω := ξ.omega (sp.φ π.z0) (π.ζ (ξ.stmt A h).toRows) }

/-- the relation of the tag, w + x₀ v + x₀² α -/
def tagMap (sp : AScheme P F) (ι : Type) (x0 : F) : (Fin sp.M2 ⊕ ι → F) →ₗ[F] F :=
  .proj (.inl sp.iw) + x0 • .proj (.inl sp.iv) + x0 ^ 2 • .proj (.inl sp.ia)
def tagValue (adv : Advert sp.toScheme CW Dg) (tag x0 : F) : F :=
  tag - adv.off sp.iw - x0 * adv.off sp.iv - x0 ^ 2 * adv.off sp.ia

variable (sp CW Dg Msg) in
/-- a close in the general form; each party adds st, a late row and its offset -/
structure CloseA where
  k : ℕ
  V : Public
  msg : Msg
  adv : Fin k → Advert sp.toScheme CW Dg
  tag : Fin k → F
  pad : Fin k → Fin k → P.R
  blinder : Fin k → Fin k → P.R
  st : Fin k → Dg
  late : Fin k → P.R
  P : Fin k → Fin k → F
  Υ : Fin k → Fin k → F
  Y : Fin k → Fin k → F
  Z : Fin k → F
  o : Fin k → F
  π : ∀ i : Fin k, Proof sp.toParams (Fin sp.M2 ⊕ Option (Partner i × Bool))

namespace CloseA
variable (cl : CloseA sp CW Dg Msg) (H : OracleA sp CW Dg Msg)
def lab : Dg := H (.lab cl.V (List.ofFn fun i => H (.base (.id (cl.adv i)))))
def γ : F := H (.γ cl.k cl.adv cl.V)
def X (i j : Fin cl.k) : Edge sp.toScheme CW Dg :=
  ⟨⟨i, cl.adv i, cl.pad i j, cl.blinder i j⟩, ⟨j, cl.adv j, cl.pad j i, cl.blinder j i⟩, cl.lab H, cl.P i j, cl.Υ i j⟩
def x (i j : Fin cl.k) : F := H (.base (.x (cl.X H i j)))
def Y' (i j : Fin cl.k) : F := if i < j then cl.Y i j else cl.Υ j i + cl.x H j i * cl.P j i - cl.Y j i
/-- the relations of party i: the tag and each Y_ij are linear, and Z_i defines v̄ -/
noncomputable def input (i : Fin cl.k) : CInputA sp CW Dg := CInputA.fill A
  { ctx := H (.ctx (cl.lab H) cl.V cl.msg), adv := cl.adv i, lab := cl.lab H, k := cl.k, rank := i
    ι := Option (Partner i × Bool)
    rows := fun
      | some (j, true) => (sp.edge, cl.lab H, .blinder j.1, cl.blinder i j)
      | some (j, false) => (sp.edge, cl.lab H, .pad j.1, cl.pad i j)
      | none => (sp.edge, cl.st i, .late 0, cl.late i)
    Y := F × (Partner i → F)
    L := (tagMap sp _ (H (.base (.x0 (cl.adv i))))).prod (.pi fun j =>
      .proj (.inr (some (j, true))) + cl.x H (min i j) (max i j) • .proj (.inr (some (j, false))))
    U := (tagValue (cl.adv i) (cl.tag i) (H (.base (.x0 (cl.adv i)))), fun j => cl.Y' H i j)
    W := 0, Θ := 0, γ := cl.γ H, T := cl.Z i, ℓ := ∑ j, .proj (some (j, false)), late := none, o := cl.o i, ω := 0 }
  H.vectors (cl.π i)
def Accepts : Prop := 3 ≤ cl.k ∧ cl.k ≤ sp.cls ∧ cl.V.Ok sp.nA ∧ (∀ t : ℕ, t < 2 ^ 32 → cl.γ H ≠ t) ∧
  (∀ i, (cl.input A H i).Answers A H.vectors (cl.π i) (H (.c (cl.input A H i)))) ∧
  ∑ i, cl.Z i - ∑ i, ∑ j with i < j, cl.P i j = cl.V.bar (cl.γ H)
def Reads (ξ : QueryA sp CW Dg Msg) : Prop := ξ = .γ cl.k cl.adv cl.V ∨ ∃ i,
  ξ = .base (.row (cl.adv i).t1 (cl.adv i).cw) ∨ ξ = .base (.x0 (cl.adv i)) ∨ ξ = .c (cl.input A H i) ∨
  ∃ j, i < j ∧ ξ = .base (.x (cl.X H i j))
end CloseA

variable (sp CW Dg Msg) in
/-- a close in the two-party form -/
structure CloseA2 where
  V : Public
  msg : Msg
  adv : Fin 2 → Advert sp.toScheme CW Dg
  tag : Fin 2 → F
  blinder : Fin 2 → P.R
  Υ : F
  Y : F
  st : Fin 2 → Dg
  late : Fin 2 → P.R
  o : Fin 2 → F
  π : Fin 2 → Proof sp.toParams (Fin sp.M2 ⊕ Option Unit)

namespace CloseA2
variable (cl : CloseA2 sp CW Dg Msg) (H : OracleA sp CW Dg Msg)
def lab : Dg := H (.lab cl.V (List.ofFn fun i => H (.base (.id (cl.adv i)))))
def γ : F := H (.γ 2 cl.adv cl.V)
def X : Edge sp.toScheme CW Dg :=
  ⟨⟨0, cl.adv 0, none, cl.blinder 0⟩, ⟨1, cl.adv 1, none, cl.blinder 1⟩, cl.lab H, cl.V.bar (cl.γ H), cl.Υ⟩
def x : F := H (.x (cl.X H) cl.V (cl.γ H))
def Y' : Fin 2 → F := ![cl.Y, cl.Υ + cl.x H * cl.V.bar (cl.γ H) - cl.Y]
/-- the relations of party i: the tag is linear, and Y_i defines v̄ = (Y_i - ν)/x -/
noncomputable def input (i : Fin 2) : CInputA sp CW Dg := CInputA.fill A
  { ctx := H (.ctx (cl.lab H) cl.V cl.msg), adv := cl.adv i, lab := cl.lab H, k := 2, rank := i
    ι := Option Unit
    rows := fun
      | some _ => (sp.edge, cl.lab H, .blinder i.rev, cl.blinder i)
      | none => (sp.edge, cl.st i, .late 0, cl.late i)
    Y := F
    L := tagMap sp _ (H (.base (.x0 (cl.adv i))))
    U := tagValue (cl.adv i) (cl.tag i) (H (.base (.x0 (cl.adv i))))
    W := 0, Θ := 0, γ := cl.γ H, T := (cl.x H)⁻¹ * cl.Y' H i, ℓ := (cl.x H)⁻¹ • .proj (some ()), late := none
    o := cl.o i, ω := 0 } H.vectors (cl.π i)
def Accepts : Prop := 2 ≤ sp.cls ∧ cl.V.Ok sp.nA ∧ (∀ t : ℕ, t < 2 ^ 32 → cl.γ H ≠ t) ∧ cl.x H ≠ 0 ∧
  ∀ i, (cl.input A H i).Answers A H.vectors (cl.π i) (H (.c (cl.input A H i)))
def Reads (ξ : QueryA sp CW Dg Msg) : Prop := ξ = .γ 2 cl.adv cl.V ∨ ξ = .x (cl.X H) cl.V (cl.γ H) ∨ ∃ i,
  ξ = .base (.row (cl.adv i).t1 (cl.adv i).cw) ∨ ξ = .base (.x0 (cl.adv i)) ∨ ξ = .c (cl.input A H i)
end CloseA2

/-- what the early proof shows: cw commits to (v, α, w), both are in range, and tag = w + x₀ v + x₀² α -/
def Early (H : OracleA sp CW Dg Msg) (adv : Advert sp.toScheme CW Dg) (tag : F) (v : ℤ × ℕ) : Prop :=
  v ∈ range ∧ ∃ w, Commits adv.cw v w ∧
    tag = w + H (.base (.x0 adv)) * v.1 + H (.base (.x0 adv)) ^ 2 * v.2

section deterministic
variable {A Commits}
/-- an accepted proof and a true tag give bound words with L μ = U and v̄ (γ - α) = v for the extracted v, α -/
theorem party {H : OracleA sp CW Dg Msg} {ξ : CInputA sp CW Dg} {π tag v} (hπ : ξ.Answers A H.vectors π (H (.c ξ)))
    (pr : ∀ r, (ξ.rows r).1.Precise sp.τ') (early : Early Commits H ξ.adv tag v)
    (tg : ∀ μ, ξ.L μ = ξ.U → tagMap sp _ (H (.base (.x0 ξ.adv))) μ = tagValue ξ.adv tag (H (.base (.x0 ξ.adv))))
    (g1 : H (.base (.row ξ.adv.t1 ξ.adv.cw)) ∉ bad A Commits (.base (.row ξ.adv.t1 ξ.adv.cw) : QueryA sp CW Dg Msg) H.vectors)
    (g2 : H (.base (.x0 ξ.adv)) ∉ bad A Commits (.base (.x0 ξ.adv) : QueryA sp CW Dg Msg) H.vectors)
    (g3 : H (.c ξ) ∉ bad A Commits (.c ξ : QueryA sp CW Dg Msg) H.vectors) :
    ξ.adv.Straight A H.vectors ∧ ξ.adv.Word A H.vectors sp.iv v.1 ∧ ξ.adv.Word A H.vectors sp.ia v.2 ∧
    ∃ μ, ξ.L μ = ξ.U ∧ (ξ.T - ξ.ℓ fun r => μ (.inr r)) * (ξ.γ - v.2) = v.1 ∧
      ∀ r, ξ.adv.Bound A H.vectors ((ξ.stmt A H.vectors).row r) (μ r) := by
  have st : ξ.adv.Straight A H.vectors := not_not.1 g1
  obtain ⟨o, h1, h2⟩ : ∃ o : Opening (ξ.stmt A H.vectors).toRows, ξ.Holds o.word := by
    by_contra hc; exact g3 ⟨st, pr, hc, π, hπ⟩
  obtain ⟨-, w, com, e⟩ := early
  have b : ∀ r, ξ.adv.Word A H.vectors r (o.word (.inl r) + ξ.adv.off r) := fun r => by
    rw [Advert.Word, add_sub_cancel_right]; exact opening_bound o (.inl r)
  have := tg _ h1
  obtain ⟨e1, e2⟩ : o.word (.inl sp.ia) + ξ.adv.off sp.ia = v.2 ∧ o.word (.inl sp.iv) + ξ.adv.off sp.iv = v.1 := by
    by_contra hc
    refine g2 ⟨st, v, w, _, _, _, com, b _, b _, b _, hc, ?_⟩
    simp only [tagMap, tagValue, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
    linear_combination -e - this
  exact ⟨st, e2 ▸ b _, e1 ▸ b _, _, h1, by rw [← e1, ← e2]; exact h2, opening_bound o⟩

/-- Theorem 4, deterministic part, general form -/
theorem CloseA.balance (hv : sp.Valid) (H : OracleA sp CW Dg Msg) (cl : CloseA sp CW Dg Msg) (v : Fin cl.k → ℤ × ℕ)
    (acc : cl.Accepts A H) (early : ∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i))
    (good : ∀ ξ, cl.Reads A H ξ → H ξ ∉ bad A Commits ξ H.vectors) : Balanced v cl.V := by
  obtain ⟨-, hk, hV, hγ, ver, total⟩ := acc
  have ex : ∀ i, (cl.adv i).Straight A H.vectors ∧ _ ∧ _ ∧ ∃ μ : Fin sp.M2 ⊕ Option (Partner i × Bool) → F,
      (cl.input A H i).L μ = _ ∧ _ ∧ ∀ r, (cl.adv i).Bound A _ _ (μ r) := fun i =>
    party (ver i) (by rintro (_ | ⟨_, _ | _⟩) <;> exact hv.edge) (early i) (fun μ e => congrArg Prod.fst e)
      (good _ (.inr ⟨i, .inl rfl⟩)) (good _ (.inr ⟨i, .inr (.inl rfl)⟩)) (good _ (.inr ⟨i, .inr (.inr (.inl rfl))⟩))
  choose st _ _ o ho pr hb using ex
  let μ := fun (b : Bool) (i j : Fin cl.k) => if h : j ≠ i then o i (.inr (some (⟨j, h⟩, b))) else 0
  have hY : ∀ i j, j ≠ i → cl.Y' H i j = μ true i j + cl.x H (min i j) (max i j) * μ false i j := fun i j h => by
    simp only [μ, dif_pos h]; exact (congrFun (congrArg Prod.snd (ho i)) ⟨j, h⟩).symm
  by_contra hc
  refine good _ (.inl rfl) ⟨hk, hV, v, fun i => ⟨(early i).1, (early i).2.imp fun _ h => h.1⟩, hc, hγ,
    CommitWordBinding.asset_sum _ _ cl.Z (μ false) cl.P _ _ (fun i => hγ _ (early i).1.2) (fun i => ?_)
      (fun i j c => ?_) total⟩
  · rw [sum_subtype (p := (· ≠ i)) _ (by simp), sum_congr rfl fun j _ => dif_pos j.2]
    have : (cl.Z i - (∑ j : Partner i, LinearMap.proj (some (j, false)) : (Option (Partner i × Bool) → F) →ₗ[F] F)
      fun r => o i (.inr r)) * (cl.γ H - (v i).2) = (v i).1 := pr i
    rwa [LinearMap.sum_apply] at this
  · by_contra ne
    refine good _ (.inr ⟨i, .inr (.inr (.inr ⟨j, c, rfl⟩))⟩)
      ⟨st i, st j, _, _, μ true i j, μ true j i, ?_, ?_, ?_, ?_, ne, ?_⟩
    iterate 4 simp only [μ, dif_pos c.ne, dif_pos c.ne']; rotate_left
    · have a := hY i j c.ne'; have b := hY j i c.ne
      rw [min_comm, max_comm] at b
      rw [min_eq_left c.le, max_eq_right c.le, CloseA.Y'] at a b
      rw [if_pos c] at a; rw [if_neg c.not_gt] at b
      change _ + cl.x H i j * _ + (_ + cl.x H i j * _) = cl.Υ i j + cl.x H i j * cl.P i j
      linear_combination -a - b
    exacts [hb i (.inr (some (⟨j, c.ne'⟩, false))), hb j (.inr (some (⟨i, c.ne⟩, false))),
      hb i (.inr (some (⟨j, c.ne'⟩, true))), hb j (.inr (some (⟨i, c.ne⟩, true)))]

/-- Theorem 4, deterministic part, two-party form -/
theorem CloseA2.balance (hv : sp.Valid) (H : OracleA sp CW Dg Msg) (cl : CloseA2 sp CW Dg Msg) (v : Fin 2 → ℤ × ℕ)
    (acc : cl.Accepts A H) (early : ∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i))
    (good : ∀ ξ, cl.Reads A H ξ → H ξ ∉ bad A Commits ξ H.vectors) : Balanced v cl.V := by
  obtain ⟨hk, hV, hγ, hx, ver⟩ := acc
  have ex : ∀ i, (cl.adv i).Straight A H.vectors ∧ (cl.adv i).Word A _ _ _ ∧ (cl.adv i).Word A _ _ _ ∧
      ∃ μ : Fin sp.M2 ⊕ Option Unit → F, (cl.input A H i).L μ = _ ∧
      ((cl.x H)⁻¹ * cl.Y' H i - (cl.x H)⁻¹ * μ (.inr (some ()))) * (cl.γ H - _) = _ ∧
      ∀ r, (cl.adv i).Bound A _ _ (μ r) := fun i =>
    party (ver i) (by rintro (_ | _) <;> exact hv.edge) (early i) (fun μ e => e)
      (good _ (.inr (.inr ⟨i, .inl rfl⟩))) (good _ (.inr (.inr ⟨i, .inr (.inl rfl)⟩)))
      (good _ (.inr (.inr ⟨i, .inr (.inr rfl)⟩)))
  choose st bv ba o _ pr hb using ex
  by_contra hc
  refine good _ (.inl rfl) ⟨hk, hV, v, fun i => ⟨(early i).1, (early i).2.imp fun _ h => h.1⟩, hc, hγ, ?_⟩
  rw [Fin.sum_univ_two]
  by_contra ne
  refine good _ (.inr (.inl rfl)) ⟨st 0, st 1, _, _, _, _, _, _, bv 0, ba 0, bv 1, ba 1, hb 0 (.inr (some ())),
    hb 1 (.inr (some ())), ne, ?_⟩
  have e : ∀ i, cl.Y' H i = o i (.inr (some ())) + cl.x H * ((v i).1 / (cl.γ H - (v i).2)) := fun i => by
    rw [← pr i, mul_div_cancel_right₀ _ (sub_ne_zero.2 (hγ _ (early i).1.2))]; field_simp; ring
  have a := e 0; have b := e 1
  simp only [CloseA2.Y', Matrix.cons_val_zero, Matrix.cons_val_one] at a b
  change _ + cl.x H * _ + (_ + cl.x H * _) = cl.Υ + cl.x H * cl.V.bar (cl.γ H)
  linear_combination -a - b
end deterministic

/-- the largest density of a bad set -/
noncomputable def AScheme.ε (sp : AScheme P F) : ℝ :=
  max (sp.δ2 sp.ty) (max (2 * sp.nstar - 2 : ℝ) (sp.cls + sp.nA - 1) / Nat.card F)

section counts
variable {A Commits}
theorem bad_density [Finite F] (hv : sp.Valid) (hA : Sparse A) (hC : Binding Commits) (ξ : QueryA sp CW Dg Msg)
    (h : Vectors sp.toScheme CW Dg) : dens (bad A Commits ξ h) ≤ sp.ε := by
  classical
  have n17 : 17 ≤ sp.nstar := by rcases hv.triple with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have n17' : (17 : ℝ) ≤ sp.nstar := by exact_mod_cast n17
  have cnt : ∀ s : Set F, s.ncard + 2 ≤ 2 * sp.nstar ∨ s.ncard < sp.cls + sp.nA → dens s ≤ sp.ε := fun s hs =>
    le_max_of_le_right (div_le_div_of_nonneg_right (le_max_iff.2 (hs.imp
      (fun h => le_sub_iff_add_le.2 (by exact_mod_cast h)) fun h => le_sub_iff_add_le.2 (by exact_mod_cast Nat.succ_le_of_lt h)))
      (by positivity))
  have base : ∀ ξ : Query sp.toScheme CW Dg Msg, dens (FieldChallenge.bad A (fun _ _ _ => False) ξ h) ≤ sp.ε :=
    fun ξ => (FieldChallenge.bad_density hv.base hA (fun _ _ _ _ _ => False.elim) ξ h).trans (max_le_max le_rfl
      (div_le_div_of_nonneg_right (le_max_of_le_left (by linarith)) (by positivity)))
  have zero : ∀ {β : Type}, dens (∅ : Set β) ≤ sp.ε := by
    intro β; simpa [dens] using cnt ∅ (.inl (by simp; omega))
  have uW : ∀ {adv : Advert sp.toScheme CW Dg} {r v v'}, adv.Straight A h → (sp.ty r).Precise sp.τ' →
      adv.Word A h r v → adv.Word A h r v' → v = v' := fun st pr a b => sub_left_injective (bound_unique st pr a b)
  cases ξ with
  | base ξ =>
    cases ξ with
    | x0 adv =>
      refine cnt _ (.inl ?_)
      rcases (bad A Commits (.base (.x0 adv) : QueryA sp CW Dg Msg) h).eq_empty_or_nonempty with
        e | ⟨_, st, v, w, v1, w1, a1, c, b1, b2, b3, ne, -⟩
      · rw [e, Set.ncard_empty]; omega
      have := Asset.tag2 w v.1 v.2 w1 v1 a1 ne (Set.toFinite
        (bad A Commits (.base (.x0 adv) : QueryA sp CW Dg Msg) h)).toFinset fun x hx => by
          obtain ⟨-, v', w', v2, w2, a2, c', d1, d2, d3, -, e⟩ := (Set.Finite.mem_toFinset _).1 hx
          obtain ⟨rfl, rfl⟩ := hC _ _ _ _ _ c c'
          rwa [uW st hv.v b1 d1, uW st hv.w b2 d2, uW st hv.a b3 d3]
      rw [← Set.ncard_eq_toFinset_card] at this; omega
    | _ => exact base _
  | γ k adv V =>
    rcases (bad A Commits (.γ k adv V : QueryA sp CW Dg Msg) h).eq_empty_or_nonempty with
      e | ⟨_, hk, hV, v, hv1, ne, -⟩
    · rw [e]; exact zero
    refine cnt _ (.inr ?_)
    obtain ⟨s, hs⟩ := not_forall.1 ne
    have := Asset.asset_bal (F := F) (ringChar F) hv.char.le (hk.trans hv.cls) (fun i => (v i).2)
      (fun i => (hv1 i).1.2) (fun i => (v i).1) (fun i => (hv1 i).1.1) V.listed (fun s h => (hV.2 s h).1) V.at
      (fun s h => (hV.2 s h).2) s (by
        rwa [show (if s ∈ V.listed then V.at s else 0) = V.at s by unfold Public.at; split_ifs <;> rfl])
      (Set.toFinite (bad A Commits (.γ k adv V : QueryA sp CW Dg Msg) h)).toFinset fun γ hγ => by
        obtain ⟨-, -, v', hv2, -, a, b⟩ := (Set.Finite.mem_toFinset _).1 hγ
        obtain rfl : v = v' := funext fun i => by
          obtain ⟨w, c⟩ := (hv1 i).2; obtain ⟨w', c'⟩ := (hv2 i).2
          exact (hC _ _ _ _ _ c c').1
        exact ⟨a, b⟩
    rw [← Set.ncard_eq_toFinset_card] at this
    have := hV.1; omega
  | x X V γ =>
    refine cnt _ (.inl (le_trans (Nat.add_le_add_right ((Set.ncard_le_one (Set.toFinite _)).2 ?_) 2) (by omega)))
    rintro x ⟨s1, s2, v, a, v', a', m, n, b1, b2, b3, b4, b5, b6, ne, e⟩
      x' ⟨-, -, _, _, _, _, _, _, c1, c2, c3, c4, c5, c6, -, e'⟩
    obtain rfl := uW s1 hv.v b1 c1
    obtain rfl := uW s1 hv.a b2 c2
    obtain rfl := uW s2 hv.v b3 c3
    obtain rfl := uW s2 hv.a b4 c4
    obtain rfl := bound_unique s1 hv.edge b5 c5
    obtain rfl := bound_unique s2 hv.edge b6 c6
    rw [(BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).1 e, (BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).1 e']
  | c ξ =>
    refine cnt _ (.inl (Nat.le_of_not_lt fun hn => ?_))
    have fin := Set.toFinite (bad A Commits (.c ξ : QueryA sp CW Dg Msg) h)
    rw [Set.ncard_eq_toFinset_card _ fin] at hn
    have : Nonempty (Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) := ⟨⟨0, 0, 0⟩⟩
    choose! π hπ using fun c (hc : c ∈ fin.toFinset) => (fin.mem_toFinset.1 hc).2.2.2
    obtain ⟨c0, hc0, -, -, -, o, -, -, -, e⟩ := extraction hv.base.toValid (ξ.stmt A h) ξ.W ξ.Θ _ π
      (fun c hc => (hπ c hc).1) (by omega)
    obtain ⟨st, pr, no, -⟩ := fin.mem_toFinset.1 hc0
    let four : (Fin sp.M2 ⊕ ξ.ι → F) → F → Fin 4 → F := fun ζ c => ![ξ.ℓ fun r => ζ (.inr r),
      ζ (.inl sp.ia) + c * ξ.adv.off sp.ia, ζ (.inl sp.iv) + c * ξ.adv.off sp.iv, ζ (.inr ξ.late) + c * ξ.o]
    have := Asset.product {0} 1 2 3 (four o.word 1) (fun c => four ((π c).ζ (ξ.stmt A h).toRows) c) ξ.γ ξ.T ξ.ω
      fin.toFinset sp.nstar (by omega) (fun t ht hc => by
        obtain ⟨c, h1, c', h2, ne, o', -, -, w, -⟩ := extraction hv.base.toValid (ξ.stmt A h) ξ.W ξ.Θ t π
          (fun c hc => (hπ c (ht hc)).1) hc.ge
        have k : ∀ r, ((ξ.stmt A h).row r).ty.Precise sp.τ' →
            (π c).ζ (ξ.stmt A h).toRows r = (π c').ζ (ξ.stmt A h).toRows r + (c - c') * o.word r := fun r p => by
          rw [bound_unique st p (opening_bound o r) (opening_bound o' r), w, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
          ring
        refine ⟨c, h1, c', h2, ne, fun i => ?_⟩
        fin_cases i
        · simp only [four, k (.inr _) (pr _)]
          change ξ.ℓ (_ + (c - c') • fun r => o.word (.inr r)) - _ = _
          simp
        · simp [four, k (.inl sp.ia) hv.a]; ring
        · simp [four, k (.inl sp.iv) hv.v]; ring
        · simp [four, k (.inr _) (pr _)]; ring)
      fun c hc => by simpa [four, CInputA.omega] using (hπ c hc).2
    exact no ⟨o, e, by simpa [four] using this⟩
  | _ => exact zero

open Classical in
theorem bad_update (ξ : QueryA sp CW Dg Msg) (H : OracleA sp CW Dg Msg) (y : ξ.Out) :
    bad A Commits ξ (OracleA.vectors (update H ξ y)) = bad A Commits ξ H.vectors := by
  rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first
    | rfl
    | (congr 1; unfold OracleA.vectors Oracle.vectors; congr 1; all_goals (funext; beta_reduce; repeat rw [update_of_ne (by simp)]))
end counts

variable (sp CW Dg Msg) in
abbrev Output := (Σ cl : CloseA sp CW Dg Msg, Fin cl.k → ℤ × ℕ) ⊕ CloseA2 sp CW Dg Msg × (Fin 2 → ℤ × ℕ)
def Output.Reads (H : OracleA sp CW Dg Msg) : Output sp CW Dg Msg → QueryA sp CW Dg Msg → Prop
  | .inl ⟨cl, _⟩ => cl.Reads A H
  | .inr (cl, _) => cl.Reads A H
/-- Ver accepts, extraction succeeds, and some asset does not balance -/
def Output.Wins (H : OracleA sp CW Dg Msg) : Output sp CW Dg Msg → Prop
  | .inl ⟨cl, v⟩ => cl.Accepts A H ∧ (∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i)) ∧ ¬ Balanced v cl.V
  | .inr (cl, v) => cl.Accepts A H ∧ (∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i)) ∧ ¬ Balanced v cl.V

/-- Theorem 4, balance, classical queries: the bound is δ_cw + δ_A + Q max(δ₂, (2n* - 2)/N, (K + n_A - 1)/N). -/
theorem balance [Finite F] [Finite Dg] {nw : ℕ} (hv : sp.Valid) (G : Generator F range 84 nw)
    (H0 : OracleA sp (Bits 600) Dg Msg) (Dom : Finset (QueryA sp (Bits 600) Dg Msg)) (Q : ℕ)
    (T : Setup sp.toScheme 84 nw → Alg _ _ (Output sp (Bits 600) Dg Msg))
    (hT : ∀ s, (T s).Within Dom Q (Output.Reads s.1)) :
    dens {p : Setup sp.toScheme 84 nw × Oracles H0 Dom |
      ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} ≤ 1 / 2 ^ 133 + sp.δA + Q * sp.ε := by
  classical
  have := hv.finite
  have : ∀ ξ : QueryA sp (Bits 600) Dg Msg, Finite ξ.Out := fun ξ => by
    rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> infer_instance
  have ε0 : 0 ≤ sp.ε := by
    have : (17 : ℝ) ≤ sp.nstar := by rcases hv.triple with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> norm_num
    exact le_max_of_le_right (div_nonneg (le_max_of_le_left (show (0 : ℝ) ≤ 2 * sp.nstar - 2 by linarith)) (by positivity))
  refine over_setup hv.base G _ _ (by positivity) fun A M hA hC => ?_
  simp only [Set.mem_setOf_eq]
  refine wins_le H0 (hT (A, M)) (Output.Wins A (G.Commits M)) sp.ε
    (fun ξ H => bad A (G.Commits M) ξ (OracleA.vectors H)) (fun ξ H y => by convert bad_update ξ H y)
    (fun ξ H => bad_density hv hA hC ξ _) ε0 ?_
  rintro H (⟨cl, v⟩ | ⟨cl, v⟩) good ⟨a, b, c⟩ <;> exact c (cl.balance hv _ v a b good)

#print axioms Public.mem_ofList
#print axioms Public.ofList_injOn
#print axioms Public.order_needed
#print axioms CloseA.balance
#print axioms CloseA2.balance
#print axioms bad_density
#print axioms bad_update
#print axioms balance
end FieldChallenge.Assets
