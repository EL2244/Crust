import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Shared.LinkWitSim
import MoulinUnaided.Proof.Whole.Committees.PathGateStart
import MoulinUnaided.Proof.Whole.Committees.PathSeats
import MoulinUnaided.Proof.Whole.Committees.PlaySpec
import MoulinUnaided.Proof.Whole.Committees.PlayStart
open Common Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Over (Site Level)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)

structure Plan (G : Box.Setup) (α : Type) where
  (s : Split G) (l : Fin (s.n + 1)) (k : Kit G) (last : α → State G → Box.X Bool) (ρ : ℕ) (keys : List Bytes)
  (d : OnHosts.Drawn k.N) (N₀ : Pairwise.Hosts (E G)) (dr : Pairwise.Drawn N₀) (H : Box.Party G → Host k.N)
  (OK : (y : Box.Ora) → y.Ans) (OG : Point (E G) → Val (E G)) (b₀ : CrsLayer.Block) (str : Crs (E G)) (L : List (Started (E G)))
variable {G : Box.Setup} {α : Type} (π : Plan G α)
abbrev Plan.link : Parts.Kit G := ⟨π.k.nb, π.N₀, π.s.D π.l, π.k.K, π.k.A π.d.pk, π.k.f, π.k.pk⟩
abbrev Plan.site : Site (world π.s π.k π.last).B α π.s.n :=
  ⟨π.k.N, π.k.A, π.k.nb, π.s.route, lines π.s π.k π.last, (world π.s π.k π.last).S, false, π.l, π.k.K, through π.k, π.d, π.N₀, π.dr,
    Engine.Shared.Carry.mid (K := ProtocolLayer.bound true π.last) π.OK π.OG π.b₀, Wit.hosts π.d.pk π.ρ π.keys⟩
abbrev Plan.top := Wit.Gate.outer (W₀ := Nothing) (fun _ => ()) π.site.high
abbrev Plan.ans (z : (whole π.s π.k π.last).Z) : (whole π.s π.k π.last).V z := π.top (.inr z)
abbrev Plan.Old := (Late.linked (late π.link) Late.Wit.idle).σ
abbrev Plan.at (z : (W G).K.σ) (X : Board (late π.link)) : π.Old := Late.Wit.pack 0 π.dr π.str z X
abbrev Plan.Fits := Lines.Over.Fits π.site π.L π.H (G.on π.ρ) π.ρ
abbrev Plan.taken : (taking (β := α) π.k (world π.s π.k π.last)).σ := (π.d.pk, [(π.ρ, π.keys)])
variable (𝒯 : Moulin.Engine.Task (E G) → Prop) (g₀ : List (Option (ℕ × Piece × ℕ)))
def Three (x : π.Old) (y : Spot π.s π.k π.last) : Prop := ∃ x' t, Beside π.link π.last π.str g₀ x x' ∧
  Level π.site π.L π.H (G.on π.ρ) π.ρ x' t ∧ y.1 = (π.taken, t) ∧ Agrees y.2 π.ans
variable {π 𝒯 g₀}
theorem ans_mem (z) : π.ans z ∈ ((whole π.s π.k π.last).ν z).support := by
  rcases z with z | (z | z | z) | z
  exacts [z.elim, Wit.table_mem π.OK z, PMF.mem_support_uniformOfFintype (π.OG z), PMF.mem_support_uniformOfFintype π.b₀,
    PMF.mem_support_uniformOfFintype (α := z.Reply) _]
theorem walk_up {β : Type} {p} {a : β} (h : Walk π.top p a) : Walk π.ans (Hop.raise p) a :=
  Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := π.ans) z) h
end MoulinUnaided.Whole.Committees.Play
