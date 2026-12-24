import Mathlib
import Slopes
import BadOutputs
import BalanceAlgebra
/-! Theorem 1 for classical queries: the verifier of Section C.2, the four bad sets, and the bound. -/
open Finset Function

namespace FieldChallenge
open OneWordPerRow SlopeRowCount
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]

/-- the parameters of the scheme: the types of the rows of t₂, among them the rows for v and w, the type of pads
and blinders, and the class -/
structure Scheme (P : Neg d K) (F : Type) [Field F] extends Params P F where
  M2 : ℕ
  ty : Fin M2 → RowType
  iv : Fin M2
  iw : Fin M2
  edge : RowType
  cls : ℕ

def RowType.Precise (t : RowType) (τ' : ℝ) : Prop := t.list = false ∧ 4 * τ' * t.β < 1

structure Scheme.Valid (sp : Scheme P F) : Prop extends sp.toParams.Valid where
  t2 : ∀ r, (sp.ty r).list = false ∧ 0 < (sp.ty r).β
  v : (sp.ty sp.iv).Precise sp.τ'
  w : (sp.ty sp.iw).Precise sp.τ'
  edge : sp.edge.Precise sp.τ'
  cls : sp.cls ≤ 2 ^ 11
  char : 2 ^ 64 < ringChar F

variable (sp : Scheme P F) (CW Dg Msg : Type)

/-- an advert; off holds the offsets of the rows of t₂ -/
structure Advert where
  t1 : Fin sp.M → P.R
  t2 : Fin sp.M2 → P.R
  off : Fin sp.M2 → F
  cw : CW
  pk : Dg

/-- one end of an edge; in the two-party form it has no pad -/
structure End where
  rank : ℕ
  adv : Advert sp CW Dg
  pad : Option P.R
  blinder : P.R

/-- the string X; in the two-party form V stands in the place of P -/
structure Edge where
  a : End sp CW Dg
  b : End sp CW Dg
  lab : Dg
  P : F
  Υ : F

/-- the last part of the input of H_row for a row outside the advert -/
inductive Name where
  | pad (j : ℕ)
  | blinder (j : ℕ)
  | list (j : ℕ)
  | tie (j : ℕ)
  | late (j : ℕ)

/-- the input of the challenge c: label, statement, W and Θ. The statement has the rows of the advert and further
rows ι, each with its type, the digest and name from which its vector is hashed, and its posted value. -/
structure CInput where
  ctx : Dg
  adv : Advert sp CW Dg
  lab : Dg
  k : ℕ
  rank : ℕ
  ι : Type
  rows : ι → RowType × Dg × Name × P.R
  Y : Type
  [grp : AddCommGroup Y]
  [mod : Module F Y]
  L : (Fin sp.M2 ⊕ ι → F) →ₗ[F] Y
  U : Y
  W : Fin sp.M ⊕ (Fin sp.M2 ⊕ ι) → P.R
  Θ : Y
attribute [instance] CInput.grp CInput.mod

/-- the domains of the oracle -/
inductive Query where
  | row (t1 : Fin sp.M → P.R) (cw : CW)
  | id (adv : Advert sp CW Dg)
  | lab (V : Option ℤ) (ids : List Dg)
  | vec (id lab : Dg) (name : Name)
  | x0 (adv : Advert sp CW Dg)
  | x (X : Edge sp CW Dg)
  | ctx (lab : Dg) (V : ℤ) (msg : Msg)
  | c (ξ : CInput sp CW Dg)

variable {sp CW Dg Msg}
@[reducible] def Query.Out : Query sp CW Dg Msg → Type
  | .row .. => Fin sp.M2 → sp.Vec
  | .vec .. => sp.Vec
  | .id _ | .lab .. | .ctx .. => Dg
  | .x0 _ | .x _ | .c _ => F

variable (sp CW Dg Msg) in
abbrev Oracle := ∀ ξ : Query sp CW Dg Msg, ξ.Out

/-- the part of the oracle that gives rows their vectors -/
structure Vectors (sp : Scheme P F) (CW Dg : Type) where
  row : (Fin sp.M → P.R) → CW → Fin sp.M2 → sp.Vec
  vec : Advert sp CW Dg → Dg → Name → sp.Vec
def Oracle.vectors (H : Oracle sp CW Dg Msg) : Vectors sp CW Dg :=
  ⟨fun t1 cw => H (.row t1 cw), fun adv lab nm => H (.vec (H (.id adv)) lab nm)⟩

variable (A : Fin sp.M → sp.Vec) (Commits : CW → ℤ → F → Prop)

section rows
variable (h : Vectors sp CW Dg)
def Advert.row (adv : Advert sp CW Dg) (r : Fin sp.M2) : Row sp.toParams :=
  ⟨sp.ty r, h.row adv.t1 adv.cw r, adv.t2 r⟩
def Advert.extra (adv : Advert sp CW Dg) (r : RowType × Dg × Name × P.R) : Row sp.toParams :=
  ⟨r.1, h.vec adv r.2.1 r.2.2.1, r.2.2.2⟩
def Advert.Straight (adv : Advert sp CW Dg) : Prop :=
  FieldChallenge.Straight A adv.t1 sp.ty (h.row adv.t1 adv.cw)
/-- μ is a bound word of the row r: the word of an opening of t₁, t₂ and r -/
def Advert.Bound (adv : Advert sp CW Dg) (r : Row sp.toParams) (μ : F) : Prop :=
  ∃ o : Opening ⟨A, adv.t1, fun x : Option (Fin sp.M2) => x.elim r (adv.row h)⟩, o.word none = μ
/-- v* or w*: a bound word of a row of t₂ with its offset added -/
def Advert.Word (adv : Advert sp CW Dg) (r : Fin sp.M2) (v : F) : Prop := adv.Bound A h (adv.row h r) (v - adv.off r)
/-- p* and ν* at the end e of an edge with partner rank j; in the two-party form p* is v* -/
def End.Pad (e : End sp CW Dg) (lab : Dg) (j : ℕ) (p : F) : Prop :=
  e.pad.elim (e.adv.Word A h sp.iv p) fun u => e.adv.Bound A h (e.adv.extra h (sp.edge, lab, .pad j, u)) p
def End.Blinder (e : End sp CW Dg) (lab : Dg) (j : ℕ) (ν : F) : Prop :=
  e.adv.Bound A h (e.adv.extra h (sp.edge, lab, .blinder j, e.blinder)) ν
def CInput.stmt (ξ : CInput sp CW Dg) : Stmt sp.toParams (Fin sp.M2 ⊕ ξ.ι) ξ.Y where
  A := A
  t1 := ξ.adv.t1
  row := Sum.elim (ξ.adv.row h) fun r => ξ.adv.extra h (ξ.rows r)
  L := ξ.L
  U := ξ.U

/-- the bad outputs in the proof of Theorem 1 -/
def bad : ∀ ξ : Query sp CW Dg Msg, Vectors sp CW Dg → Set ξ.Out
  | .row t1 _, _ => {a | ¬ Straight A t1 sp.ty a}
  | .x0 adv, h => {x | adv.Straight A h ∧ ∃ v w v' w', Commits adv.cw v w ∧ adv.Word A h sp.iv v' ∧
      adv.Word A h sp.iw w' ∧ v' ≠ v ∧ w + x * v = w' + x * v'}
  | .x X, h => {x | X.a.adv.Straight A h ∧ X.b.adv.Straight A h ∧ ∃ p p' ν ν',
      X.a.Pad A h X.lab X.b.rank p ∧ X.b.Pad A h X.lab X.a.rank p' ∧
      X.a.Blinder A h X.lab X.b.rank ν ∧ X.b.Blinder A h X.lab X.a.rank ν' ∧
      p + p' ≠ X.P ∧ (ν + x * p) + (ν' + x * p') = X.Υ + x * X.P}
  | .c ξ, h => {c | (¬ ∃ o : Opening (ξ.stmt A h).toRows, ξ.L o.word = ξ.U) ∧
      ∃ π : Proof _ _, π.Answers (ξ.stmt A h) ξ.W ξ.Θ c}
  | _, _ => ∅
end rows

/-- Verify: ξ holds the statement, and the W and Θ that the verifier computes from π -/
def Verify (H : Oracle sp CW Dg Msg) (ξ : CInput sp CW Dg) (π : Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) : Prop :=
  π.Answers (ξ.stmt A H.vectors) ξ.W ξ.Θ (H (.c ξ))

/-- the input of c for the proof π of the statement in ξ -/
noncomputable def CInput.fill (ξ : CInput sp CW Dg) (h : Vectors sp CW Dg)
    (π : Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) : CInput sp CW Dg :=
  { ξ with W := π.W (ξ.stmt A h).toRows, Θ := π.Θ (ξ.stmt A h) }

abbrev Partner {k : ℕ} (i : Fin k) := {j : Fin k // j ≠ i}

variable (sp CW Dg Msg) in
/-- a close in the general form; P, Υ and Y are read at i < j -/
structure Close where
  k : ℕ
  V : ℤ
  msg : Msg
  adv : Fin k → Advert sp CW Dg
  tag : Fin k → F
  pad : Fin k → Fin k → P.R
  blinder : Fin k → Fin k → P.R
  P : Fin k → Fin k → F
  Υ : Fin k → Fin k → F
  Y : Fin k → Fin k → F
  Z : Fin k → F
  π : ∀ i : Fin k, Proof sp.toParams (Fin sp.M2 ⊕ Partner i × Bool)

namespace Close
variable (cl : Close sp CW Dg Msg) (H : Oracle sp CW Dg Msg)
def lab : Dg := H (.lab none (List.ofFn fun i => H (.id (cl.adv i))))
def X (i j : Fin cl.k) : Edge sp CW Dg :=
  ⟨⟨i, cl.adv i, cl.pad i j, cl.blinder i j⟩, ⟨j, cl.adv j, cl.pad j i, cl.blinder j i⟩, cl.lab H, cl.P i j, cl.Υ i j⟩
def x (i j : Fin cl.k) : F := H (.x (cl.X H i j))
def Y' (i j : Fin cl.k) : F := if i < j then cl.Y i j else cl.Υ j i + cl.x H j i * cl.P j i - cl.Y j i
/-- the relations of party i: the tag, each Y_ij, and Z_i -/
noncomputable def input (i : Fin cl.k) : CInput sp CW Dg := CInput.fill A
  { ctx := H (.ctx (cl.lab H) cl.V cl.msg), adv := cl.adv i, lab := cl.lab H, k := cl.k, rank := i
    ι := Partner i × Bool
    rows := fun
      | (j, true) => (sp.edge, cl.lab H, .blinder j.1, cl.blinder i j)
      | (j, false) => (sp.edge, cl.lab H, .pad j.1, cl.pad i j)
    Y := F × (Partner i → F) × F
    L := { toFun := fun μ => (μ (.inl sp.iw) + H (.x0 (cl.adv i)) * μ (.inl sp.iv),
             fun j => μ (.inr (j, true)) + cl.x H (min i j) (max i j) * μ (.inr (j, false)),
             μ (.inl sp.iv) + ∑ j, μ (.inr (j, false)))
           map_add' := fun _ _ => by ext <;> simp [sum_add_distrib] <;> ring
           map_smul' := fun _ _ => by ext <;> simp [← mul_sum] <;> ring }
    U := (cl.tag i - (cl.adv i).off sp.iw - H (.x0 (cl.adv i)) * (cl.adv i).off sp.iv, fun j => cl.Y' H i j,
      cl.Z i - (cl.adv i).off sp.iv)
    W := 0, Θ := 0 } H.vectors (cl.π i)
def Accepts : Prop := 3 ≤ cl.k ∧ cl.k ≤ sp.cls ∧ |cl.V| < 2 ^ 63 ∧ (∀ i, Verify A H (cl.input A H i) (cl.π i)) ∧
  ∑ i, cl.Z i - ∑ i, ∑ j with i < j, cl.P i j = cl.V
/-- the queries of Ver in the four domains that have bad outputs -/
def Reads (ξ : Query sp CW Dg Msg) : Prop := ∃ i, ξ = .row (cl.adv i).t1 (cl.adv i).cw ∨ ξ = .x0 (cl.adv i) ∨
  ξ = .c (cl.input A H i) ∨ ∃ j, i < j ∧ ξ = .x (cl.X H i j)
end Close

variable (sp CW Dg Msg) in
/-- a close in the two-party form -/
structure Close2 where
  V : ℤ
  msg : Msg
  adv : Fin 2 → Advert sp CW Dg
  tag : Fin 2 → F
  blinder : Fin 2 → P.R
  Υ : F
  Y : F
  π : Fin 2 → Proof sp.toParams (Fin sp.M2 ⊕ Unit)

namespace Close2
variable (cl : Close2 sp CW Dg Msg) (H : Oracle sp CW Dg Msg)
def lab : Dg := H (.lab cl.V (List.ofFn fun i => H (.id (cl.adv i))))
def X : Edge sp CW Dg :=
  ⟨⟨0, cl.adv 0, none, cl.blinder 0⟩, ⟨1, cl.adv 1, none, cl.blinder 1⟩, cl.lab H, cl.V, cl.Υ⟩
def x : F := H (.x (cl.X H))
def Y' : Fin 2 → F := ![cl.Y, cl.Υ + cl.x H * cl.V - cl.Y]
/-- the relations of party i: the tag and Y_i -/
noncomputable def input (i : Fin 2) : CInput sp CW Dg := CInput.fill A
  { ctx := H (.ctx (cl.lab H) cl.V cl.msg), adv := cl.adv i, lab := cl.lab H, k := 2, rank := i
    ι := Unit, rows := fun _ => (sp.edge, cl.lab H, .blinder i.rev, cl.blinder i)
    Y := F × F
    L := { toFun := fun μ => (μ (.inl sp.iw) + H (.x0 (cl.adv i)) * μ (.inl sp.iv),
             μ (.inr ()) + cl.x H * μ (.inl sp.iv))
           map_add' := fun _ _ => by ext <;> simp <;> ring
           map_smul' := fun _ _ => by ext <;> simp <;> ring }
    U := (cl.tag i - (cl.adv i).off sp.iw - H (.x0 (cl.adv i)) * (cl.adv i).off sp.iv, cl.Y' H i - cl.x H * (cl.adv i).off sp.iv)
    W := 0, Θ := 0 } H.vectors (cl.π i)
def Accepts : Prop := |cl.V| < 2 ^ 63 ∧ ∀ i, Verify A H (cl.input A H i) (cl.π i)
def Reads (ξ : Query sp CW Dg Msg) : Prop := ξ = .x (cl.X H) ∨ ∃ i, ξ = .row (cl.adv i).t1 (cl.adv i).cw ∨
  ξ = .x0 (cl.adv i) ∨ ξ = .c (cl.input A H i)
end Close2

/-- what the early proof of a party shows: cw commits to (v, w), v is in range, and tag = w + x₀ v -/
def Early (H : Oracle sp CW Dg Msg) (adv : Advert sp CW Dg) (tag : F) (v : ℤ) : Prop :=
  v ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ ∃ w, Commits adv.cw v w ∧ tag = w + H (.x0 adv) * v

section deterministic
variable {A Commits}
theorem opening_bound {h : Vectors sp CW Dg} {ξ : CInput sp CW Dg} (o : Opening (ξ.stmt A h).toRows) (r) :
    ξ.adv.Bound A h ((ξ.stmt A h).row r) (o.word r) :=
  ⟨o.restrict (fun x => x.elim r .inl) _ (by rintro (_ | x) <;> rfl), rfl⟩

theorem accepted_words {H : Oracle sp CW Dg Msg} {ξ : CInput sp CW Dg} {π} (hπ : Verify A H ξ π)
    (good : H (.c ξ) ∉ bad A Commits (.c ξ : Query sp CW Dg Msg) H.vectors) :
    ∃ μ, ξ.L μ = ξ.U ∧ ∀ r, ξ.adv.Bound A H.vectors ((ξ.stmt A H.vectors).row r) (μ r) := by
  by_contra hc; exact good ⟨fun ⟨o, e⟩ => hc ⟨_, e, opening_bound o⟩, π, hπ⟩

/-- Theorem 1, deterministic part, general form: if Ver accepts, the early proofs hold, and none of Ver's queries
has a bad output, then the values add up to V over the integers. -/
theorem Close.balance (hv : sp.Valid) (H : Oracle sp CW Dg Msg) (cl : Close sp CW Dg Msg) (v : Fin cl.k → ℤ)
    (acc : cl.Accepts A H) (early : ∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i))
    (good : ∀ ξ, cl.Reads A H ξ → H ξ ∉ bad A Commits ξ H.vectors) : ∑ i, v i = cl.V := by
  obtain ⟨-, hk, hV, ver, total⟩ := acc
  choose rng w com tg using early
  have ex : ∀ i, ∃ μ : Fin sp.M2 ⊕ Partner i × Bool → F, (cl.input A H i).L μ = _ ∧ ∀ r, (cl.adv i).Bound A _ _ (μ r) :=
    fun i => accepted_words (ver i) (good _ ⟨i, .inr (.inr (.inl rfl))⟩)
  choose o ho hb using ex
  have st : ∀ i, (cl.adv i).Straight A H.vectors := fun i => not_not.1 (good _ ⟨i, .inl rfl⟩)
  let μ := fun (b : Bool) (i j : Fin cl.k) => if h : j ≠ i then o i (.inr (⟨j, h⟩, b)) else 0
  have h1 := fun i => congrArg Prod.fst (ho i)
  have h2 := fun i => congrArg (·.2.1) (ho i)
  have h3 := fun i => congrArg (·.2.2) (ho i)
  rcases BalanceAlgebra.balance_form (F := F) (ringChar F) hv.char.le (hk.trans hv.cls) v rng cl.V hV w
    (fun i => o i (.inl sp.iv) + (cl.adv i).off sp.iv) (fun i => o i (.inl sp.iw) + (cl.adv i).off sp.iw)
    cl.tag (fun i => H (.x0 (cl.adv i))) cl.Z (μ false) (μ true) (cl.Y' H) (cl.x H) cl.P cl.Υ tg
    (fun i => by have : _ + _ * _ = _ - _ - _ := h1 i; linear_combination -this)
    (fun i j hij => by
      simp only [μ, dif_pos hij.symm]; exact (congrFun (h2 i) ⟨j, hij.symm⟩).symm)
    (fun i => by
      have : _ + ∑ j : Partner i, o i (.inr (j, false)) = _ - _ := h3 i
      rw [sum_subtype (p := (· ≠ i)) _ (by simp), sum_congr rfl fun j _ => dif_pos j.2]
      linear_combination -this)
    (fun i j c => by simp [Close.Y', c, c.not_gt]) total with e | ⟨i, ne, e⟩ | ⟨i, j, c, ne, e⟩
  · exact e
  · exact (good _ ⟨i, .inr (.inl rfl)⟩ ⟨st i, _, _, _, _, com i,
      by rw [Advert.Word, add_sub_cancel_right]; exact hb i (.inl sp.iv),
      by rw [Advert.Word, add_sub_cancel_right]; exact hb i (.inl sp.iw), ne,
      (BalanceAlgebra.tag_one _ _ _ _ ne _).2 e⟩).elim
  · refine (good _ ⟨i, .inr (.inr (.inr ⟨j, c, rfl⟩))⟩ ⟨st i, st j, _, _, μ true i j, μ true j i, ?_, ?_, ?_, ?_, ne,
      (BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).2 e⟩).elim <;> simp only [μ, dif_pos c.ne, dif_pos c.ne']
    exacts [hb i (.inr (⟨j, c.ne'⟩, false)), hb j (.inr (⟨i, c.ne⟩, false)),
      hb i (.inr (⟨j, c.ne'⟩, true)), hb j (.inr (⟨i, c.ne⟩, true))]

/-- Theorem 1, deterministic part, two-party form. -/
theorem Close2.balance (hv : sp.Valid) (H : Oracle sp CW Dg Msg) (cl : Close2 sp CW Dg Msg) (v : Fin 2 → ℤ)
    (acc : cl.Accepts A H) (early : ∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i))
    (good : ∀ ξ, cl.Reads A H ξ → H ξ ∉ bad A Commits ξ H.vectors) : ∑ i, v i = cl.V := by
  obtain ⟨hV, ver⟩ := acc
  choose rng w com tg using early
  have ex : ∀ i, ∃ μ : Fin sp.M2 ⊕ Unit → F, (cl.input A H i).L μ = _ ∧ ∀ r, (cl.adv i).Bound A _ _ (μ r) :=
    fun i => accepted_words (ver i) (good _ (.inr ⟨i, .inr (.inr rfl)⟩))
  choose o ho hb using ex
  have st : ∀ i, (cl.adv i).Straight A H.vectors := fun i => not_not.1 (good _ (.inr ⟨i, .inl rfl⟩))
  have h1 := fun i => congrArg Prod.fst (ho i)
  have h2 := fun i => congrArg Prod.snd (ho i)
  have bv : ∀ i, (cl.adv i).Word A H.vectors sp.iv (o i (.inl sp.iv) + (cl.adv i).off sp.iv) := fun i => by
    rw [Advert.Word, add_sub_cancel_right]; exact hb i (.inl sp.iv)
  rcases BalanceAlgebra.balance_check_k2 (F := F) (ringChar F) hv.char.le v rng cl.V hV w
    (fun i => o i (.inl sp.iv) + (cl.adv i).off sp.iv) (fun i => o i (.inl sp.iw) + (cl.adv i).off sp.iw)
    cl.tag (fun i => H (.x0 (cl.adv i))) (fun i => o i (.inr ())) (cl.Y' H) (cl.x H) cl.Υ tg
    (fun i => by have : _ + _ * _ = _ - _ - _ := h1 i; linear_combination -this)
    (fun i => by have : _ + _ * _ = _ - _ := h2 i; linear_combination -this)
    (by simp [Close2.Y']) with e | ⟨i, ne, e⟩ | ⟨ne, e⟩
  · rw [Fin.sum_univ_two, e]
  · exact (good _ (.inr ⟨i, .inr (.inl rfl)⟩) ⟨st i, _, _, _, _, com i, bv i,
      by rw [Advert.Word, add_sub_cancel_right]; exact hb i (.inl sp.iw), ne,
      (BalanceAlgebra.tag_one _ _ _ _ ne _).2 e⟩).elim
  · exact (good _ (.inl rfl) ⟨st 0, st 1, _, _, _, _, bv 0, bv 1, hb 0 (.inr ()),
      hb 1 (.inr ()), ne, (BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).2 e⟩).elim
end deterministic

section counts
variable {A Commits}
theorem bound_unique {h : Vectors sp CW Dg} {adv : Advert sp CW Dg} (st : adv.Straight A h) {r μ μ'}
    (hr : r.ty.Precise sp.τ') : adv.Bound A h r μ → adv.Bound A h r μ' → μ = μ' := by
  rintro ⟨o, rfl⟩ ⟨o', rfl⟩
  exact one_word o o' (st adv.t2 (o.restrict some _ fun _ => rfl) (o'.restrict some _ fun _ => rfl))
    none none rfl hr.1 hr.2

/-- each cw fixes at most one pair (v, w) -/
def Binding {Val : Type} (Commits : CW → Val → F → Prop) : Prop :=
  ∀ cw v w v' w', Commits cw v w → Commits cw v' w' → v = v' ∧ w = w'

/-- the largest density of a bad set -/
noncomputable def Scheme.ε (sp : Scheme P F) : ℝ := max (sp.δ2 sp.ty) ((sp.nstar - 1) / Nat.card F)

omit [NeZero d] in
theorem Scheme.Valid.ε_nonneg (hv : sp.Valid) : 0 ≤ sp.ε := by
  have : (17 : ℝ) ≤ sp.nstar := by rcases hv.triple with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> norm_num
  exact le_max_of_le_right (div_nonneg (by linarith) (by positivity))

theorem bad_density [Finite F] (hv : sp.Valid) (hA : Sparse A) (hC : Binding Commits) (ξ : Query sp CW Dg Msg)
    (h : Vectors sp CW Dg) : dens (bad A Commits ξ h) ≤ sp.ε := by
  have n17 : 17 ≤ sp.nstar := by rcases hv.triple with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have cnt : ∀ s : Set F, s.ncard < sp.nstar → dens s ≤ sp.ε := fun s hs =>
    le_max_of_le_right (div_le_div_of_nonneg_right (by
      rw [le_sub_iff_add_le]; exact_mod_cast hs) (by positivity))
  have one : ∀ s : Set F, s.Subsingleton → dens s ≤ sp.ε := fun s hs =>
    cnt s (((Set.ncard_le_one (Set.toFinite s)).2 fun _ a _ b => hs a b).trans_lt (by omega))
  have zero : ∀ {β : Type}, dens (∅ : Set β) ≤ sp.ε := by
    intro β; simpa [dens] using one ∅ Set.subsingleton_empty
  have uV : ∀ {adv : Advert sp CW Dg} {v v'}, adv.Straight A h → adv.Word A h sp.iv v →
      adv.Word A h sp.iv v' → v = v' :=
    fun st a b => sub_left_injective (bound_unique st hv.v a b)
  cases ξ with
  | row t1 cw => exact le_max_of_le_left (not_straight hv.toValid hA t1 sp.ty hv.t2)
  | x0 adv =>
    refine one _ ?_
    rintro x ⟨st, v, w, v1, w1, c, a, b, ne, e⟩ x' ⟨-, v', w', v2, w2, c', a', b', -, e'⟩
    obtain ⟨rfl, rfl⟩ := hC _ _ _ _ _ c c'
    obtain rfl := uV st a a'
    obtain rfl : w1 = w2 := sub_left_injective (bound_unique st hv.w b b')
    rw [(BalanceAlgebra.tag_one _ _ _ _ ne _).1 e, (BalanceAlgebra.tag_one _ _ _ _ ne _).1 e']
  | x X =>
    have uP : ∀ {e : End sp CW Dg} {j p p'}, e.adv.Straight A h → e.Pad A h X.lab j p → e.Pad A h X.lab j p' →
        p = p' := fun {e j p p'} st a b => by
      unfold End.Pad at a b
      cases hp : e.pad <;> rw [hp] at a b
      exacts [uV st a b, bound_unique st hv.edge a b]
    refine one _ ?_
    rintro x ⟨s1, s2, p, q, m, n, a, b, c, d, ne, e⟩ x' ⟨-, -, p', q', m', n', a', b', c', d', -, e'⟩
    obtain rfl := uP s1 a a'
    obtain rfl := uP s2 b b'
    obtain rfl := bound_unique s1 hv.edge c c'
    obtain rfl := bound_unique s2 hv.edge d d'
    rw [(BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).1 e, (BalanceAlgebra.edge_one _ _ _ _ _ _ ne _).1 e']
  | c ξ =>
    refine cnt _ (not_le.1 fun hn => ?_)
    have fin := Set.toFinite (bad A Commits (.c ξ : Query sp CW Dg Msg) h)
    rw [Set.ncard_eq_toFinset_card _ fin] at hn
    have : Nonempty (Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) := ⟨⟨0, 0, 0⟩⟩
    choose! π hπ using fun c (hc : c ∈ fin.toFinset) => (fin.mem_toFinset.1 hc).2
    obtain ⟨c, hc, -, -, -, o, -, -, -, e⟩ := extraction hv.toValid (ξ.stmt A h) ξ.W ξ.Θ _ π hπ hn
    exact (fin.mem_toFinset.1 hc).1 ⟨o, e⟩
  | _ => exact zero

open Classical in
/-- the bad set of ξ does not depend on the value of the oracle at ξ -/
theorem bad_update (ξ : Query sp CW Dg Msg) (H : Oracle sp CW Dg Msg) (y : ξ.Out) :
    bad A Commits ξ (Oracle.vectors (update H ξ y)) = bad A Commits ξ H.vectors := by
  cases ξ <;> first
    | rfl
    | (congr 1; unfold Oracle.vectors; congr 1; all_goals (funext; repeat rw [update_of_ne (by simp)]))
end counts

variable (sp CW Dg Msg) in
/-- the output of an attacker: a close in either form, with the values extracted from its early proofs -/
abbrev Output := (Σ cl : Close sp CW Dg Msg, Fin cl.k → ℤ) ⊕ Close2 sp CW Dg Msg × (Fin 2 → ℤ)

def Output.Reads (H : Oracle sp CW Dg Msg) : Output sp CW Dg Msg → Query sp CW Dg Msg → Prop
  | .inl ⟨cl, _⟩ => cl.Reads A H
  | .inr (cl, _) => cl.Reads A H

/-- the attacker wins: Ver accepts, extraction succeeds, and the values do not add up to V -/
def Output.Wins (H : Oracle sp CW Dg Msg) : Output sp CW Dg Msg → Prop
  | .inl ⟨cl, v⟩ => cl.Accepts A H ∧ (∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i)) ∧ ∑ i, v i ≠ cl.V
  | .inr (cl, v) => cl.Accepts A H ∧ (∀ i, Early Commits H (cl.adv i) (cl.tag i) (v i)) ∧ ∑ i, v i ≠ cl.V

/-- Theorem 1 after a good setup: if A is sparse and cw binds, a classical attacker wins with probability at most
Q max(δ₂, (n* - 1)/N) over the oracle. -/
theorem balance_good_setup [Finite F] [Finite Dg] (hv : sp.Valid) (hA : Sparse A) (hC : Binding Commits)
    (H0 : Oracle sp CW Dg Msg) {Dom Q} {T : Alg _ _ (Output sp CW Dg Msg)} (hT : T.Within Dom Q (Output.Reads A)) :
    dens {H : Oracles H0 Dom | (T.run H.1).Wins A Commits H.1} ≤ Q * sp.ε := by
  classical
  have := hv.finite
  have : ∀ ξ : Query sp CW Dg Msg, Finite ξ.Out := fun ξ => by cases ξ <;> infer_instance
  refine wins_le H0 hT (Output.Wins A Commits) sp.ε (fun ξ H => bad A Commits ξ (Oracle.vectors H))
    (fun ξ H y => by convert bad_update ξ H y) (fun ξ H => bad_density hv hA hC ξ _) hv.ε_nonneg ?_
  rintro H (⟨cl, v⟩ | ⟨cl, v⟩) good ⟨a, b, c⟩ <;> exact c (cl.balance hv _ v a b good)

#print axioms Close.balance
#print axioms Close2.balance
#print axioms bad_density
#print axioms bad_update
#print axioms balance_good_setup
end FieldChallenge
