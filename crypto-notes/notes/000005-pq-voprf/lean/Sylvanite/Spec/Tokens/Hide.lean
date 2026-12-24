import Sylvanite.Spec.Tokens.Unlink
/-!
Issuance hides the challenge (RFC 9576, section 3.3: neither attester nor issuer learns the origin), played by the
clients of Spec/Tokens/Unlink.lean. Each client has one of two configurations, and no token is shown.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final Final.Model machine Impl Impl.Tok

inductive HQ
  /-- A configuration for each side. -/
  | new (c₀ c₁ : accept.Config) (wallet : ℕ)
  | start (n : ℕ) (op : U8) (field origin : Str) (now : U64)
  | step (n : ℕ) (ev : Event) (fault : Option Bool)

abbrev HQ.Ans (Leak : Type) : HQ → Type
  | .new .. => Bool
  | .start .. => Option Action
  | .step .. => List Leak × Option Action

/-- The digests of the challenges that the cells serve. -/
def digests (c : accept.Config) : List Bytes :=
  c.cells.val.map fun x => sha256 (Challenge.enc ⟨c.kind.value.val, bytesV c.issuer.val, [], bytesV x.info.val⟩)

/-- Both configurations are valid and differ only in the origin_info of their cells, with equal lengths. Cells that
serve one challenge on one side do so on the other, also across clients; `s` has the digests so far. -/
def Admitted (s : List (Bytes × Bytes)) (c₀ c₁ : accept.Config) : Prop :=
  val (accept.config_ok c₀) = some true ∧ val (accept.config_ok c₁) = some true ∧ c₁ = { c₀ with cells := c₁.cells } ∧
    List.Forall₂ (fun x y => x.extensions = y.extensions ∧ x.info.length = y.info.length) c₀.cells.val c₁.cells.val ∧
    let t := (digests c₀).zip (digests c₁) ++ s
    ∀ x ∈ t, ∀ y ∈ t, x.1 = y.1 ↔ x.2 = y.2

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

open Classical in
/-- Runs side `b`. Any operation but SHOW (0) may start. -/
noncomputable def side (b : Bool) :
    ∀ q : HQ, List (Bytes × Bytes) → M.Adv UQ (UQ.Ans Leak) (q.Ans Leak × List (Bytes × Bytes))
  | .new c₀ c₁ wallet, s => if Admitted s c₀ c₁ then (fun ok => (ok, if ok then (digests c₀).zip (digests c₁) ++ s else s)) <$>
      call (RG := UQ.Ans Leak) (.new (if b then c₁ else c₀) wallet) else pure (false, s)
  | .start n op field origin now, s => if op ≠ 0#u8 then
      (·, s) <$> call (RG := UQ.Ans Leak) (.start n op field origin now) else pure (none, s)
  | .step n ev fault, s => (·, s) <$> call (RG := UQ.Ans Leak) (.step n ev fault)

/-- Under `H`, an accepted response has `n` outputs of the length of a digest. -/
def Counted (n : ℕ) (H : ∀ q, R q) : Prop := ∀ st resp l ys st',
  ((l, some ys), st') ∈ ((S.finalize st resp).eval H).support → ys.length = n ∧ ∀ y ∈ ys, y.length = num(digestBytes)

/-- No limit on failed sessions is needed. -/
noncomputable def hideGame (k : Kind) (b : Bool) (A : M.Adv HQ (HQ.Ans Leak) Bool) : PMF Bool :=
  S.withClients ⊤ (Prod.fst <$> wrap (tokenClients k ⊤ false) (Prod.fst <$> wrap (side b) A []) {})

noncomputable def hideAdv (k : Kind) (A : M.Adv HQ (HQ.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (hideGame S k false A) (hideGame S k true A)

end Sylvanite.Tok
