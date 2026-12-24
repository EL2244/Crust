import Sylvanite.Spec.Math.Uc.QForeignDefs
import Sylvanite.Proof.Math.Uc.QConjDefs
import Sylvanite.Proof.Math.Quantum.Closure
/-!
The foreign hop. The oracle has three parts: `K` binds references to keys, `T` holds the last
hashes, `Z` is the rest. In world 1 an output is read from `T` under the key of a loaded public
key. In world 2 it is read at its name, and queries to `T` are renamed under extracted keys.
-/
open ENNReal Filter
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {K T Z : Type}

/-- The result of a program without coins. -/
noncomputable def evalD {RZ : Z → Type} {α : Type} (H : ∀ z, RZ z) (d : α) : Comp Z RZ α → α
  | .pure a => a
  | .query q k => evalD H d (k (H q))
  | .sample .. => d

namespace Foreign
variable {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK)

structure Laws [DecidableEq K] [DecidableEq Z] (d : ℕ) : Prop where
  det : (∀ l, (F.load l).Det) ∧ (∀ k t, (F.name k t).Det) ∧ (∀ k n, (F.point k n).Det) ∧
    ∀ p r, (F.find p r).Det
  depth : (∀ k t, (F.name k t).QBound d) ∧ ∀ p r, (F.find p r).QBound d
  inv : ∀ H k t n, evalD H none (F.name k t) = some n ↔ evalD H none (F.point k n) = some t
  col : ∀ H k t n, evalD H none (F.name k t) = some n → F.colN n = F.col t
  /-- The extractor of a load agrees with the search, on views that hold the load's calls. -/
  agree : ∀ l (L : Log (K ⊕ Z) (SumR RK RZ)) ck e, L.evalLog (F.load l) = some (some (ck, e)) →
    ∀ H p k, (∀ z r, L.get (.inr z) = some r → H z = r) → (∀ c r, L.get (.inl c) = some r → p c = some r) →
    e p = some k → evalD H none (F.find p (F.ref ck)) = some k

/-- The involution of a key on inputs and names. -/
noncomputable def swap (H : ∀ z, RZ z) (k : Key) : T ⊕ N → T ⊕ N
  | .inl t => (evalD H none (F.name k t)).elim (.inl t) .inr
  | .inr n => (evalD H none (F.point k n)).elim (.inr n) .inl

variable {F} in
/-- The renaming when the rest of the oracle is `H`. -/
noncomputable def Laws.ren [DecidableEq K] [DecidableEq Z] {d} (h : F.Laws d) (H : ∀ z, RZ z) : Ren RK (T ⊕ N) Ref Key where
  col := Sum.elim F.col F.colN
  p := F.swap H
  invol k := by
    rintro (t | n)
    · cases e : evalD H none (F.name k t) with
      | none => simp [swap, e]
      | some n => simp [swap, e, (h.inv H k t n).1 e]
    · cases e : evalD H none (F.point k n) with
      | none => simp [swap, e]
      | some t => simp [swap, e, (h.inv H k t n).2 e]
  col_p k := by
    rintro (t | n)
    · cases e : evalD H none (F.name k t) with
      | none => simp [swap, e]
      | some n => simp [swap, e, h.col H k t n e]
    · cases e : evalD H none (F.point k n) with
      | none => simp [swap, e]
      | some t => simp [swap, e, h.col H k t n ((h.inv H k t n).2 e)]
  ka p r := evalD H none (F.find p r)

/-- All classical calls; the last summand asks for an output. -/
abbrev CQ (K T Z Ref Ld N : Type) := (Q3 K T Z ⊕ FQ Ref Ld) ⊕ N
abbrev CR (RK : K → Type) (A : Type) (RZ : Z → Type) (CK : Type) : CQ K T Z Ref Ld N → Type :=
  SumR (SumR (R3 RK A RZ) (FR CK)) fun _ => Option A

variable (A) in
abbrev Ctx (_ : Foreign RK T RZ N Ref Key Ld CK) (M : Reg (Q3 K T Z)) :=
  Prog (R3 RK A RZ) M (CQ K T Z Ref Ld N) (CR RK A RZ CK)

variable {M : Reg (Q3 K T Z)} {α ρ : Type}

def wPin : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N → ℕ | .inr (.inl (.inr (.pin _))) => 1 | _ => 0
def wLoad : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N → ℕ | .inr (.inl (.inr (.load _))) => 1 | _ => 0
def wOut : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N → ℕ | .inr (.inr _) => 1 | _ => 0
/-- Hash queries, classical or not. -/
def wHash : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N → ℕ
  | .inl (.query _) => 1
  | .inr (.inl (.inl _)) => 1
  | _ => 0

def askC (x : CQ K T Z Ref Ld N) : F.Ctx A M (CR RK A RZ CK x) :=
  ask (Q := Op (R3 RK A RZ) M ⊕ _) (R := SumR OpR (CR RK A RZ CK)) (.inr x)

/-- A classical prefix that names the honest references, then the rest. -/
def ctx (pre : Comp (K ⊕ Z) (SumR RK RZ) ρ) (hon : ρ → List Ref) (G : ρ → F.Ctx A M α) :
    F.Ctx A M α := do
  let r ← pre.subst fun
    | .inl c => F.askC (.inl (.inl (.inl c)))
    | .inr z => F.askC (.inl (.inl (.inr (.inr z))))
  F.askC (.inl (.inr (.pin (hon r))))
  G r

variable [DecidableEq Ref]

def onKZ {β} (c : Comp (K ⊕ Z) (SumR RK RZ) β) : Comp (Q3 K T Z) (R3 RK A RZ) β :=
  c.subst fun
    | .inl c => ask (R := R3 RK A RZ) (.inl c)
    | .inr z => ask (R := R3 RK A RZ) (.inr (.inr z))

/-- World 1. The state holds the key of the first load under each reference. -/
def one : ∀ x : CQ K T Z Ref Ld N, Ren.Fixed Ref Key →
    Comp (Q3 K T Z) (R3 RK A RZ) (CR RK A RZ CK x × Ren.Fixed Ref Key)
  | .inl (.inl q), s => (·, s) <$> ask q
  | .inl (.inr (.pin l)), s => pure ((), l.map (·, none) ++ s)
  | .inl (.inr (.load l)), s => (fun o => (o.map Prod.fst,
      s ++ o.toList.map fun c => (F.ref c.1, some (F.keyOf c.1)))) <$> onKZ (F.load l)
  | .inr n, s => match (s.lookup (F.colN n)).join with
    | none => pure (none, s)
    | some k => do
      let some t ← onKZ (liftR (F.point k n)) | pure (none, s)
      (fun a => (some a, s)) <$> ask (R := R3 RK A RZ) (.inr (.inl t))

variable [DecidableEq K] [DecidableEq T] [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)]
  [∀ c, Nonempty (RK c)] [Fintype A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)]

noncomputable def w1 (c : F.Ctx A M α) : PMF α :=
  (Final.qrom (R3 RK A RZ) M).run (Prod.fst <$> c.sim (onCalls F.one) [])

variable {F} (Φ : Renamer (RK := RK) (T := T) (RZ := RZ) (N := N) (Ref := Ref) (Key := Key) (Ld := Ld)
  (CK := CK) A M)

variable (F) in
/-- World 2. An output is read at its name. It is withheld if no key is fixed for the name's reference, or if the
name has no input under that key. -/
noncomputable def two : ∀ x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N, Φ.σ →
    Prog (R2 A RZ) Φ.reg (Q2 T N Z) (R2 A RZ) (SumR OpR (CR RK A RZ CK) x × Φ.σ)
  | .inl o, s => Φ.step (.inl o) s
  | .inr (.inl x), s => Φ.step (.inr x) s
  | .inr (.inr n), s => liftR <| match Φ.key s (F.colN n) with
    | none => pure (none, s)
    | some k => do
      let some _ ← liftR (F.point k n) | pure (none, s)
      (fun a => (some a, s)) <$> ask (R := (R2 A RZ : Q2 T N Z → Type)) (.inl (.inr n))

variable (F) in
noncomputable def w2 (c : F.Ctx A M α) : PMF α :=
  (Final.qrom (R2 A RZ) Φ.reg).run (Prod.fst <$> c.sim (F.two Φ) Φ.init)

/-! ### Bounds in the limit of windows -/

variable [Fintype T] [Fintype N]

/-- `f` is at most `v` on average, in the limit. -/
def Below {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (f : (∀ q, R q) → ℝ≥0∞) (v : ℝ≥0∞) : Prop :=
  limsup (fun D => Ex (window R D) f) atTop ≤ v

/-! ### Online extraction of keys -/

section
variable {M : Reg (Q3 K T Z)}

/-- The game on the compressed `K` when `T` and `Z` are the function `H`: world 1, in which the
first load under a reference measures its extractor and stops unless it gives the key. -/
noncomputable def checked (H : ∀ y : T ⊕ Z, SumR (fun _ => A) RZ y) :
    ∀ x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N, Ren.Fixed Ref Key →
    GameX RK M.left (Option Key) (Option (SumR OpR (CR RK A RZ CK) x × Ren.Fixed Ref Key))
  | .inl (.act I), s => (fun j => some (j, s)) <$>
      ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inl (.inl (.act (M := M.left) I)))
  | .inl (.query q), s => (fun j => some (j, s)) <$>
      ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inl (.inl (.query (q.left H))))
  | .inr (.inl (.inr (.load l))), s => do
    let o ← (F.load l).subst fun
      | .inl c => ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inl (.inr (.ask c)))
      | .inr z => pure (H (.inr z))
    let some (ck, e) := o | pure (some (none, s))
    if (s.lookup (F.ref ck)).isSome then pure (some (some ck, s)) else
    let k ← ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inr e)
    pure (open Classical in if k = some (F.keyOf ck) then some (some ck, s ++ [(F.ref ck, k)]) else none)
  | .inr x, s => some <$> (F.one x s).subst fun
      | .inl c => ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inl (.inr (.ask c)))
      | .inr y => pure (H y)

noncomputable def valK (c : F.Ctx A M α) (g : α → ℝ≥0∞) (H : ∀ y : T ⊕ Z, SumR (fun _ => A) RZ y) :
    ℝ≥0∞ :=
  wp ((c.simE (checked (F := F) H) []).sim coX []) (out fun o => o.1.elim 0 fun a => g a.1) (start RK M.left)

variable (F A) in
/-- World 1 against the game `checked`, for `q` hash queries, `n` loads and `nO` outputs. -/
def Online (dl cm : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg (Q3 K T Z)) (α : Type) (c : F.Ctx A M α) q n nO, c.Cost wHash q → c.Cost wLoad n → c.Cost wOut nO →
    ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) → ∀ v, Below (valK c g) v →
    rt (Ex (F.w1 c) g) ≤ rt (v + dl q n nO ^ 2) + cm q n nO
end

variable (F) in
/-- The game `checked` against world 2 under `Φ`, for `q` hash queries, `n` loads and `nO` outputs after the
prefix. -/
def Renames (d : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (α ρ : Type) (pre : Comp (K ⊕ Z) (SumR RK RZ) ρ) hon (G : ρ → F.Ctx A M α) q n nO,
    (∀ r, (G r).Cost wPin 0) → (∀ r, (G r).Cost wHash q) → (∀ r, (G r).Cost wLoad n) →
    (∀ r, (G r).Cost wOut nO) → ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) →
    Below (valK (F.ctx pre hon G) g) ((rt (Ex (F.w2 Φ (F.ctx pre hon G)) g) + d q n nO) ^ 2)

/-- **The foreign hop.** -/
theorem hop {dl cm d} (h₁ : F.Online A dl cm) (h₂ : F.Renames Φ d) {pre : Comp (K ⊕ Z) (SumR RK RZ) ρ}
    {hon} {G : ρ → F.Ctx A M α} {q₀ q n nO} (h₀ : (F.ctx pre hon G).Cost wHash q₀)
    (hn : (F.ctx pre hon G).Cost wLoad n) (hO : (F.ctx pre hon G).Cost wOut nO) (hp : ∀ r, (G r).Cost wPin 0) (hq : ∀ r, (G r).Cost wHash q)
    (hl : ∀ r, (G r).Cost wLoad n) (ho : ∀ r, (G r).Cost wOut nO) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    rt (Ex (F.w1 (F.ctx pre hon G)) g) ≤
      rt ((rt (Ex (F.w2 Φ (F.ctx pre hon G)) g) + d q n nO) ^ 2 + dl q₀ n nO ^ 2) + cm q₀ n nO :=
  h₁ M α _ q₀ n nO h₀ hn hO g hg _ (h₂ α ρ pre hon G q n nO hp hq hl ho g hg)

end Foreign
end Sylvanite.Quantum
