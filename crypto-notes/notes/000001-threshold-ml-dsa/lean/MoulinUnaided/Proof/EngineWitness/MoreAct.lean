import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.More
open Classical Finset MoulinUnaided.Engine.Witness.Enter MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two Tab aside keeps)
variable {G : Setup} {F : Face G} {α β : Type} {K : After F α} {ρ : Rules G}
  {s : Crs G} {w w' : World G} {z z' : K.σ}

variable {O : (z : K.Z) → K.V z}
theorem replies {c a e k} {b : Common G} {held off r g giv} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, w.Tagged n a.dg) (h4 : e = some .four → w.fours.lookup a.dg.near = some g)
    (hg : giv = if e = some .one then off + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given)
    (hk : Enter.Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r) (hne : r ≠ .inl none) :
    Walk.Moves K O ρ s (.reply c b held off) w z (sight (replied a b giv) r)
      { w with runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags } z := by
  have e2 : (if a.dg.2 = [] then (real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have hm := settles (K := K) (O := O) (ρ := ρ) (s := s) (z := z) (c := c) (w := w) (a := replied a b giv) hk hne
  unfold Walk.Moves
  simp only [answer, ha, hw]
  rw [if_pos ⟨hn, fun n he => World.Tagged.tests (hT n he) _⟩]
  by_cases h : e = some .four
  · rw [if_pos h, World.four, h4 h]
    rw [if_pos h] at hm
    simp only [pure_bind, ← hg, e2]
    exact hw ▸ hm
  · rw [if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, ← hg, e2]
    exact hw ▸ hm

end MoulinUnaided.Engine.Witness.More
