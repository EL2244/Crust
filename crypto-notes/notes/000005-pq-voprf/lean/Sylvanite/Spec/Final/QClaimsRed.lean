import Sylvanite.Spec.QuantumRun
import Sylvanite.Spec.QuantumSeek
import Sylvanite.Spec.Final.QClaimsAim
import Sylvanite.Spec.Math.Quantum.PrfPwClaims
/-!
Forgery with all calls and the search for a password, with the form of the reductions and their resources in the
claim. The reductions start as those of `Thin` and then run a program on two sorted lists.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum Seeding Bridge Sylvanite.Cost QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

/-- A program on strings for each published key. -/
abbrev Thin.Body (M : Reg Bytes) := (C.suite N).Pub → SProg U.E Block M Bool

/-- The advantages against the assumptions of `c`, run on lists of at most `2 T + 1` entries. -/
noncomputable def Thin.assumed (T : ℕ) (c : U.Body M) : ℝ≥0∞ :=
  hardSum P (U.playWith fun k L => Algo.den ((carve U.β U.E).algo (Carve.dom_dom _ M) κ₁ κ₂
    (2 * T + 1) (2 * T + 1) (c k) L))

/-- Resources as in `Thin.Uses` and `Thin.Plain`. -/
structure Thin.Frugal {G RG α} (c : U.Body M) (A : (Qrom M).Adv G RG α) (T ops e syms : ℕ) : Prop where
  start : U.Starts (2 ^ 42)
  counts : ∀ k, Counts (c k) T ops e syms
  plain : ∀ (p : Op (RB Bytes Block) M → ℕ) (v : Bytes → ℕ) m,
    A.Cost (fun | .inl (.inl o) => p o | .inl (.inr b) => if Used b then 0 else v b | _ => 0) m →
    ∀ k, (c k).Cost (fun
      | .inl (.inl (.inl o)) => p o
      | .inl (.inl (.inr (.inr b))) => if Used b then 0 else v b
      | _ => 0) m

variable {Leak : Type} (Γ : Play (Qrom M) Leak) (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)

def Thin.UnforgeableAllG (c : Count → ℕ)
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Body M) : Prop :=
  ∀ A n u T, AtServers A n → n.key = u + 1 → n.work + 2 ^ 11 * n.session ≤ T →
    Γ.servers (S.omu A) ≤
      k.qfind (U.assumed κ₁ κ₂ n.hash (red u A)) ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few (c n) T +
      n.key * (k.qseen n T + derived n.key T) + derived n.key T ∧
    U.Frugal (red u A) A T n.ops n.eval (n.symbols (C.suite N) + (n.eval * P.nMain + 1))

def Thin.GuessingOneG (c : Count → ℕ)
    (red : ℕ → ℕ → (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → U.Body M) : Prop :=
  ∀ g p A n u T, Within A Pw.srvCalls Pw.cliCalls n → n.key = u + 1 →
    (u = 0 ∨ ∃ i, Calls A (Pw.wOther i) 0) → Calls A (Pw.wLoose g p) 0 →
    n.work + 2 ^ 11 * n.session ≤ T →
    Γ.pw g p A ≤ k.qfind (U.assumed κ₁ κ₂ n.hash (red g u A)) p n.key n.few (c n) T +
      (rt (guessed p n.few) + extracting (c n) T) ^ 2 +
      (n.key + 1) * (k.qseen n T + derived n.key T) + derived n.key T + k.qvictim n T ∧
    U.Frugal (red g u A) A T n.ops n.eval (n.symbols (C.suite N))

/-- The field `ops` of `Thin.Uses` by kinds of calls, under the conditions of `Thin.Unforgeable`, with `2 ^ 49`
more for each key and reload. `more n` counts the calls of the adversary that `red` wraps. -/
def Thin.Brisk (more : Count → Count) (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Forger M) : Prop :=
  ∀ A n u, AtServers A n → n.value = 0 → n.session = 0 → n.close = 0 → ∀ k,
    (U.body (red u A) k).Cost (fun | .inl (.inl (.inl (.act _))) => 0 | .inl _ => 1 | _ => 0)
      ((more n).ops + 2 ^ 49 * (n.key + n.upkeep + 1))

/-- The claims with `Count.heard` as the count in the cost of extraction. -/
def Thin.UnforgeableAll := U.UnforgeableAllG κ₁ κ₂ Γ S k Count.heard
def Thin.GuessingOne := U.GuessingOneG κ₁ κ₂ Γ k Count.heard

variable (T : Setting C N) (π : (C.suite N).pk.Proof) (f : ℕ → Leak)

/-- The search for a forgery under a key of which all others are corrupt. -/
noncomputable def Thin.seekOmu (u : ℕ) (A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery) : U.Body M :=
  seekS T (standIn π) U.E U.read (fun i : Fin (u + 1) => T.restS (T.sch.omu (focusS (u + 1) i
    (upA T.β.lower askStr (seeing (Srv.relabel f) A))))) (· = true)

/-- The same for a password. -/
noncomputable def Thin.seekPw (g u : ℕ) (A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes) : U.Body M :=
  seekS T (standIn π) U.E U.read (fun i : Fin (u + 1) => T.restS (pwPlain T.sim g (focus (u + 1) i
    (upA T.β.lower askStr (seeing (Pw.relabel f) A))))) (· = true)

end Sylvanite.Final
