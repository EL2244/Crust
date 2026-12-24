import Sylvanite.Proof.Impl.Tokens.VisitsRefineSite
import Sylvanite.Proof.Defs.Tokens.IndClaims
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.HashInst
/-! A bisimulation lemma for `wrap` with a budget that the queries use up. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visits
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind Ind
variable {Λ : Keys.Lists} {l : Limits} {slack D P : ℕ} {k : Kind} {ok : accept.Config → Prop} {code : U8}
  {Q : Type} {R : Q → Type} {M : Model Q R} {Leak Dev : Type} {one : Dev}
  {short : Bytes → Comp Q R (Option Bytes)} {mac : Bytes → Bytes → Comp Q R Bytes}

/-- `Bis.wrap` with a budget that the queries use up. -/
theorem wrap_counted {G G' σ τ α : Type} {RG : G → Type} {RG' : G' → Type} {f : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    {f' : ∀ q, τ → M.Adv G' RG' (RG q × τ)} {w : G → ℕ} {B : ℕ} (I : ℕ → σ → τ → Prop)
    (h : ∀ q N s t, N + w q ≤ B → I N s t → Bis (fun o o' => o.1 = o'.1 ∧ I (N + w q) o.2 o'.2) (f q s) (f' q t))
    {A : M.Adv G RG α} {m} (c : Calls A w m) {N s t} (b : N + m ≤ B) (hs : I N s t) :
    Bis (fun o o' => o.1 = o'.1) (wrap f A s) (wrap f' A t) := by
  rw [wrap_eq, wrap_eq]
  induction c generalizing N s t with
  | pure a => exact .pure rfl
  | query q g n _ ih =>
    rw [Comp.sim_query, Comp.sim_query]
    rcases q with q | q
    · exact .query _ fun r => ih r (by simpa using b) hs
    · exact (h q N s t (by simp at b; omega) hs).bind fun x y e => e.1 ▸ ih x.1 (by simp at b; omega) e.2
  | sample p g n _ ih => exact .sample p fun r => ih r b hs

end Sylvanite.Tok.Visits
