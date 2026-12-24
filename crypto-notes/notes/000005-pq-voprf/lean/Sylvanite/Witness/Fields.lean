import Sylvanite.Witness.Track
import Sylvanite.Spec.Final.Data
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
/-!
The server-side bounds of `Final.Secure`, one by one, so that each can be refuted for a weakened
scheme with the reductions and numbers of the claim; and two properties of an attacker's program
under which the assumption terms of those reductions are zero.
-/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme

section fields
variable {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)]
  (Γ : Play Rom Leak) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (L : S.Last)
  (Y : Simulator Rom Rom Leak) (C : Z.Setup) (red : Reductions Z Leak) (k : Numbers)

def OmuBound : Prop := ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 →
  n.close = 0 → n.work ≤ T → Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key A)) n.key T

def OmuAllBound : Prop := ∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
  Γ.servers (S.omu A) ≤
    k.server (against C (red.prf n.key (S.omu A))) n.key T + k.client n.session T

def PoprfBound : Prop := ∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
  gap (Γ.servers A) (S.ideal Y A true) ≤
    k.server (against C (red.prf n.key A)) n.key T + k.client n.session T

def PasswordBound : Prop := ∀ g p A n T, Within A Pw.srvCalls Pw.cliCalls n → 0 < n.key →
  n.work + 6 * n.hash ≤ T → Γ.pw g p A ≤
    p + k.server (against C (red.pw n.key g p A)) n.key T + k.client n.session T + k.client n.start T

def Popriv1Bound : Prop := ∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work ≤ T →
  gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
    (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T

variable {Γ S L Y C red k} in
/-- `Final.Secure` gives these five bounds. -/
theorem bounds_of_secure {X} (h : Final.Secure Γ S X L Y C red k) :
    OmuBound Γ S C red k ∧ OmuAllBound Γ S C red k ∧ PoprfBound Γ S Y C red k ∧
      PasswordBound Γ C red k ∧ Popriv1Bound Γ k :=
  ⟨fun A n T a b c d e f => (h.omu A n T a b c d e f).1, fun A n T a b c => (h.omuAll A n T a b c).1,
    fun A n T a b c => (h.poprf A n T a b c).1,
    fun g p A n T a b c => (h.password g p A n T a b c).1, h.popriv1⟩
end fields

variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R}

/-! ### Forgers whose list never has the winning length -/

/-- The ghost state is a number for each tag. An answered request under key 0 is well formed (`ok`), may raise any of
the numbers and leaves that of its tag positive; nothing else changes them. The number of answers for each tag moves in
this way. -/
def countStep (ok : Bytes → Prop) : ∀ q : (M.E ⊕ Q) ⊕ Srv, SumR (SumR M.RE R) (Srv.Ans Leak) q →
    (Bytes → ℕ) → (Bytes → ℕ) → Prop
  | .inr (.eval i t req), r, g, g' =>
    if r.2.isSome ∧ i = 0 then ok req ∧ g ≤ g' ∧ 0 < g' t else g' = g
  | _, _, g, g' => g' = g

/-- Whatever is answered and however the ghost state moves, the list is not one longer than `n` times the number of its
tag. -/
def Misses (ok : Bytes → Prop) (n : ℕ) (A : M.Adv Srv (Srv.Ans Leak) Forgery) : Prop :=
  Tr (fun _ _ => True) (countStep ok) (fun f g => f.2.2.length ≠ g f.2.1 * n + 1) A 0

/-! ### Attackers that pay for their last queries -/

variable (S : Scheme Q R Leak) (parse : Q → Option (Bytes × Bytes × Bytes))

/-- The book, and the number of last queries made under each tag. -/
abbrev Spent := Book × (Bytes → ℕ)

/-- A last query needs an unspent credit from a request answered under key 0. -/
def paidPre : (M.E ⊕ Q) ⊕ Srv → Spent → Prop
  | .inl (.inr q), g => ∀ p ∈ parse q, g.2 p.2.1 < g.1.cnt 0 p.2.1 * S.nOut
  | _, _ => True

def paidStep : ∀ q : (M.E ⊕ Q) ⊕ Srv, SumR (SumR M.RE R) (Srv.Ans Leak) q → Spent → Spent → Prop
  | .inl (.inl _), _, g, g' => g' = g
  | .inl (.inr q), _, g, g' =>
    g' = (g.1, fun t => g.2 t + if (parse q).map (·.2.1) = some t then 1 else 0)
  | .inr q, r, g, g' => g' = (S.note g.1 q r, g.2)

def Paid (A : M.Adv Srv (Srv.Ans Leak) α) : Prop :=
  Tr (paidPre S parse) (paidStep S parse) (fun _ _ => True) A ({}, 0)

/-! ### The terms of the claim -/

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)

/-- The setup and the reductions of `Data.Secure id`. -/
noncomputable abbrev setup₀ : (C.suite N).Setup := D.setup fun _ _ => pure (Data.emptyTag, [])
noncomputable abbrev red₀ : Reductions (C.suite N) ℕ := D.red.own.seeing id

/-- Requests that the server can parse. -/
def Parses (req : Bytes) : Prop := (Function.partialInv D.W.req (Final.cut req)).isSome

end Sylvanite.Witness
