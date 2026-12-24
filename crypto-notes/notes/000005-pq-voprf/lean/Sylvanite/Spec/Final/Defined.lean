import Sylvanite.Spec.Final.Data
import Sylvanite.Spec.Final.Correct
/-!
Liveness in the server games: `key`, `value`, `session` and `start` return values on admissible
arguments. `ok tag inputs` says that a tag and a list of inputs are admissible.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- Which keys exist, the labels used, and whether a call has failed. -/
structure Alive where
  live : List Bool := []
  labels : List (ℕ × Bytes) := []
  failed : Bool := false

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}
  (ok : Bytes → List Bytes → Prop)

/-- The call should have returned a value and did not. -/
def Fails (s : Alive) : ∀ q : Srv, q.Ans Leak → Prop
  | .key src, r => (∀ l ∈ src, l ∉ s.labels) ∧ r.2 = none
  | .value i t x, r => s.live.getD i false ∧ ok t (List.replicate S.nOut x) ∧ r.2 = none
  | .session i t xs shown, r =>
    s.live.getD i false ∧ ok t xs ∧ (r.2.2.1 = none ∨ shown ∧ r.2.2.2 = none)
  | .start i t xs, r => s.live.getD i false ∧ ok t xs ∧ r.2 = none
  | _, _ => False

def Alive.grow (s : Alive) : ∀ q : Srv, q.Ans Leak → Alive
  | .key src, r => { s with live := s.live ++ [r.2.isSome], labels := src.toList ++ s.labels }
  | _, _ => s

open Classical in
noncomputable def watch (q : Srv) (s : Alive) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Alive) :=
  (fun r => (r, { Alive.grow s q r with failed := s.failed || decide (S.Fails ok s q r) })) <$> call q

/-- Runs `A` and tells whether a call failed. -/
noncomputable def failing (A : M.Adv Srv (Srv.Ans Leak) α) : M.Adv Srv (Srv.Ans Leak) Bool :=
  (·.2.failed) <$> wrap (S.watch ok) A {}

/-- The answers of POPRIV1 as in TCR+22 Fig. 4: each output is shown on its own. -/
abbrev Pop1.Each (Leak : Type) : Pop1 → Type
  | .srv q => q.Ans Leak
  | .trans .. => Option (Seen Leak × Seen Leak × Option (List Bytes) × Option (List Bytes))

def transEach (b : Bool) : ∀ q : Pop1, Unit → M.Adv Srv (Srv.Ans Leak) (Pop1.Each Leak q × Unit)
  | .srv q, u => (·, u) <$> call q
  | .trans i t x₀ x₁, u => if ¬ SameLengths x₀ x₁ then pure (none, u) else do
    let r ← call (RG := Srv.Ans Leak) (.session i t (if b then x₁ else x₀) true)
    let r' ← call (RG := Srv.Ans Leak) (.session i t (if b then x₀ else x₁) true)
    pure (some ((r.1, r.2.1, r.2.2.1), (r'.1, r'.2.1, r'.2.2.1),
      if b then (r'.2.2.2, r.2.2.2) else (r.2.2.2, r'.2.2.2)), u)

end Scheme

open Scheme

/-- Blind gives up with probability `2^-f` and a tag has no hash with probability `2^-t`. -/
noncomputable def failBound (f t : ℕ) (n : Count) (T : ℕ) : ℝ≥0∞ :=
  n.session / 2 ^ f + T / 2 ^ t + T ^ 2 / 2 ^ num(digestBits - 6) + (n.key + n.session) / 2 ^ 230

variable {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)] (Γ : Play Rom Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (Y : Simulator Rom Rom Leak) (C : Z.Setup)
  (red : Reductions Z Leak) (k : Numbers) (ok : Bytes → List Bytes → Prop) (f t : ℕ)

structure Defined : Prop where
  real : ∀ (A : Rom.Adv Srv _ Unit) n T, AtServers A n → n.work ≤ T →
    Γ.servers (S.failing ok A) ≤ failBound f t n T
  /-- So the POPRF simulator seldom refuses an admissible call. -/
  ideal : ∀ (A : Rom.Adv Srv _ Unit) n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
    S.ideal Y (S.failing ok A) true ≤ failBound f t n T +
      (k.server (against C (red.prf n.key (S.failing ok A))) n.key T + k.client n.session T) ∧
      Uses C (red.prf n.key (S.failing ok A)) T n.eval n.hash
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (transEach false) A ()))
      (Γ.servers (Prod.fst <$> wrap (transEach true) A ())) ≤
      2 * k.client n.session T + 2 * failBound f t n T

/-- The claims for a suite, with the lengths that SPEC 9.3 and 9.4 allow. -/
def Data.Defined {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)
    [Nonempty (Fin (C.suite N).P.m)] {Leak : Type} (φ : ℕ → Leak) (Γ : Play Rom Leak) (k : Numbers)
    (f t : ℕ) : Prop :=
  Final.Defined (Z := C.suite N) Γ (D.spec.mapLeak φ)
    ((D.spec.simulator D.last D.sim (M := Rom)).mapLeak φ) (D.setup fun _ _ => pure (Data.emptyTag, []))
    (D.red.own.seeing φ) k (Allowed P.nMain (P.e != 0)) f t

end Sylvanite.Final
