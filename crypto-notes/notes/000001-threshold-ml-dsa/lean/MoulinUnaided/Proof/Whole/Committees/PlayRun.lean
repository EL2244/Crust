import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitKeyed
import MoulinUnaided.Proof.Whole.Committees.Ends
import MoulinUnaided.Proof.Whole.Committees.PathGateRun
open Moulin.Engine MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Over
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
variable {G : Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

structure Site (B : Stack G It Pad Share Long σ₀ R) (α : Type) (n : ℕ) where
  (N : OnHosts.Hosts G) (A : Public N → Codes G It Pad Share Long) (nb : ℕ) (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α)
  (S : ∀ x, Reach B (Λ.σ x)) (keep : Bool) (l : Fin (n + 1)) (K : Kem) (F : Public N → Prf G (chained G It Pad Share Long))
  (d : OnHosts.Drawn N) (N₀ : Pairwise.Hosts G) (dr : Pairwise.Drawn N₀) (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (h : Party G → Option (Host N))
variable {B : Stack G It Pad Share Long σ₀ R} (π : Site B α n)
abbrev Site.T (_ : Site B α n) := chained G It Pad Share Long
abbrev Site.one := on B (π.S π.l)
abbrev Site.Γ := DigestLayer.game (π.A π.d.pk) π.nb (π.Λ.at π.l) π.one
abbrev Site.net₀ := DigestLayer.net (I := Unit) (π.A π.d.pk) π.one
abbrev Site.see₀ := DigestLayer.sight (I := Unit) (π.A π.d.pk) π.one
abbrev Site.Δ := Ends.game B π.A π.nb π.route π.Λ π.keep
abbrev Site.net := Ends.net B π.A π.Λ
abbrev Site.see := Ends.sight B π.A π.Λ π.S
abbrev Site.Old := Pairwise.Path.St π.net₀ π.Γ
def Site.rows (born : List ℕ) (z : Book G It × π.Λ.σ π.l) : π.Δ.σ := (π.d.pk, ⟨born, ∅, Function.update (start π.Λ) π.l z⟩)
def Site.store (v : Pairwise.Vault G π.T) : OnHosts.Vault π.N π.T := ⟨v.keys, v.sent, v.lost, π.h⟩
def Site.up (born : List ℕ) (s : π.Old) : OnHosts.Path.St π.T π.net π.Δ := (π.d.pk, π.rows born s.2.1, π.store s.2.2)
variable (born : List ℕ)
variable {π born}

variable (π) in
structure Match (s : Pairwise.Slot π.N₀) (U : Use π.N) : Prop where
  ends : U.sender = s.sender ∧ U.receiver = s.receiver
  table : π.d.table U.slot = π.dr.table s
  receiver : π.h s.receiver = some U.slot.1
  sender : ∃ b, π.h s.sender = some b ∧ π.d.sk b = π.dr.sk (π.N₀.host s.sender)

end MoulinUnaided.Whole.DigestLayer.Lines.Over
