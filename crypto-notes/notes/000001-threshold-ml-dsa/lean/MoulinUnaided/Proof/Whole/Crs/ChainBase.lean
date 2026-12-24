import Moulin.Proof.Majority.Roster.LoneChainBase
import MoulinUnaided.Proof.Whole.Crs.ChainRuns
import MoulinUnaided.Whole.Crs
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open MoulinUnaided.Whole.KeyStore.Chain (spotOf halfOf Below)
variable {G : Setup} {F : Face G} {ι X τ : Type} {D : Finset (Fin 256)}

def wideOf : Source → Party G → Name G | .fixed _, j => .inl (rank j) | .string _ n, j => .row n j
def Set (k : Supply D G) (T : Written) (s : Source) (P : Finset (Party G)) : Prop := ∃ b, T.1 (spotOf s) = some b ∧
  ∀ j ∈ P, b.keys (halfOf s) j = (k.1.ring s.slot).1 j ∧ b.2.1 (rank j) = k.wide (wideOf s j)
def forced (k : Supply D G) (s : Source) (e : Echo) (d : Digest G) : Piece :=
  ∑ i ∈ d.1.old ∩ G.C, piece (LatticeCommit.read ((k.1.ring s.slot).2 i) (entry e (d.2.getLast?.elim [] (·.aux i)))).list
def others (u : Book G ι) (d : Digest G) (j : Party G) : Piece :=
  ∑ i ∈ (d.1.old \ G.C).erase j, ((nonce d i).bind (u.drawn.lookup ·)).elim 0 fun x => (x 1).1
abbrev Keyed (N : ℕ) (k : Supply D G) : Prop := KeyStore.Chain.Keyed N k.1
def Plain (x : Tell F ι X) : Prop := ∀ m, x = .lead m → ¬ m.Keys
variable (ρ : Rules G) (N : ℕ) (k : Supply D G)
structure Hosts (h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)) (world : τ → World G) (wr : τ → Written) : Prop where
  move : ∀ y t, ∀ r ∈ (h (.move y) t).support, Did ρ y (world t) (r.1, world r.2)
  start : ∀ j a s t, ∀ r ∈ (h (.start j a s) t).support, Did (F := lower F ι X) ρ (.start j a) (world t) (r.1, world r.2)
  still : ∀ x t, (∀ y, x ≠ .move y) → (∀ j a s, x ≠ .start j a s) → ∀ r ∈ (h x t).support, Tame ρ (world t) →
    Tame ρ (world r.2) ∧ Level (world t) (world r.2)
  same : ∀ x t, Plain x → ∀ r ∈ (h x t).support, wr r.2 = wr t
  ring : ∀ s t P, Set k (wr t) s P → ∀ r ∈ (h (.ring s) t).support, ∀ j ∈ P, r.1.1 j = (k.1.ring s.slot).1 j
  grows : ∀ m t, ∀ r ∈ (h (.lead m) t).support, (wr r.2).1 none = (wr t).1 none ∧
    ((wr r.2).2 = false → (wr t).2 = false ∧ ∀ s b, (wr t).1 s = some b → (wr r.2).1 s = some b)
  writes : ∀ m t, m.Keys → m.n < N → ∀ r ∈ (h (.lead m) t).support, (wr r.2).2 = false →
    ∃ b, (wr r.2).1 (some (k.total { m with y := r.1 })) = some (k.block m b)
def Marked (u : Book G ι) (T : Written) (c : ℕ) (s : Piece) (P : Finset (Party G)) : Prop :=
  c ∈ u.moments ∧ (T.2 = false → u.moments.idxOf c < N → Set k T (.string s (u.moments.idxOf c)) P)
structure Inv (u : Book G ι) (w : World G) (T : Written) : Prop where
  tame : Tame ρ w
  first : T.1 none = k.first.1 none
  fresh : ∀ c, w.runs.length ≤ c → u.rings.lookup c = none ∧ u.drawn.lookup c = none ∧
    (∀ e, u.notes.kept.lookup (c, e) = none) ∧ u.totals.lookup c = none
  cap : u.leads ≤ G.R
  leaders : ∃ L : Finset ℕ, #L ≤ u.leads ∧ ∀ c, Leader w c → c ∈ L
  once : u.moments.Nodup ∧ ∀ c ∈ u.moments, Leader w c
  kept : ∀ c e y, u.notes.kept.lookup (c, e) = some y →
    (e = 1 → c ∉ u.moments) ∧ (∃ v, u.drawn.lookup c = some v ∧ (v e).1 = y.1) ∧ (u.rings.lookup c).isSome
  rings : ∀ c r, u.rings.lookup c = some r → (∀ s n, r.source = .string s n → n < u.moments.idxOf c) ∧
    ∀ j t, Head w c j t → T.2 = false → Below N r.source → ∀ i ∈ t.old, r.two i = (k.1.ring r.source.slot).1 i
  gates : ∀ home s n, some (home, s, n) ∈ u.gates → n < u.moments.length ∧ (T.2 = false → n < N → Set k T (.string s n) (G.on home))
  totals : ∀ c s j t, u.totals.lookup c = some s → Head w c j t → (honest t.old).head? = some j → t.to.isSome →
    Marked N k u T c s t.new
  sent : ∀ i d l, u.notes.sent.lookup (i, .two, d) = some l → Old w d ∧ ∃ c, nonce d i = some c ∧ Head w c i d.1 ∧
    if (honest d.1.old).head? = some i then d.1.to.isSome →
      ∃ r, u.rings.lookup c = some r ∧ Marked N k u T c (piece l + others u d i + forced k r.source .two d) d.1.new
    else ∃ v, u.drawn.lookup c = some v ∧ (v 1).1 = piece l
end MoulinUnaided.Whole.CrsLayer.Chain
