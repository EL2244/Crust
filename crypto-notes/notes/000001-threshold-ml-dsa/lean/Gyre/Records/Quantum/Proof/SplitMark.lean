import Gyre.Records.Quantum.Proof.SplitHost
import Gyre.Records.Quantum.Proof.KeptDeal
/-! # The mark gives shares that disagree, and these stay

A newcomer reads under the gift of an honest giver the share that was noted at its release. So vectors of honest givers that lie on no
polynomials are noted shares that lie on none. A giver stays a giver, and its noted shares are not written again. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Suite)
open Gyre.Keyed (Digest)
open Gyre.Records.Givers (OnDegree)
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m m' : Mem p π} {l l' : Log p π}

theorem Split.grow (G : Grow z m m') (s : l ⊆ l') (h : Split z m l) : Split z m' l' := by
  obtain ⟨sid, V, c, j, fit, hj, no⟩ := h
  refine ⟨sid, V, c, j, fit, hj, fun ⟨P, hP⟩ => no ⟨P, fun k => ⟨(hP k).1, fun x hx ⟨hb, job, told, u, e, d, hd, h₁, h₂⟩ hc mem ct hl => ?_⟩⟩⟩
  obtain ⟨y, hy, q, -⟩ := G.later (⟨hx, rfl, hb⟩ : Dealer m.state sid x.party x)
  have := (hP k).2 y hy.1 ⟨hy.2.2, q.duty ▸ job, q.told told, u, e, d, q.said hd, s h₁, s h₂⟩ (q.duty ▸ hc) (q.duty ▸ mem) ct (q.duty ▸ hl)
  rwa [q.num, q.party, q.duty, G.gifts (sid, x.num x.party) x ⟨⟨hx, rfl, hb⟩, rfl⟩ told] at this
variable [Inhabited π.kem.EK] (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hz : Apart z)
include S he hz
theorem Sound.split {A} (af : After T l l' A) (hc : ¬ Clash l') {j who c key links sid V gifts cs a} (sw : Seated z.public who) (sc : Seated z.public c)
    (hA : welcomeA T who key c sid V gifts cs ⊆ A)
    (h : welcomeV T z enc m.book m.state.seeds (m.state.disk.map (·.1)) j who key c links sid V gifts cs = some a)
    (no : ¬ OnDegree who.com (gotV T z ν inlaid m a j who.com c.com sid V)) : Split z m l := by
  obtain ⟨hj, mem, -, fit, -, -, -, hs, -⟩ := S.arrival he af hc sc hA h
  refine ⟨sid, V, who.com, j, fit, hj, fun ⟨P, hP⟩ => no ⟨P, fun k => ⟨(hP k).1, fun i hi v hv => ?_⟩⟩⟩
  obtain ⟨g, hg, -⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨x, D, -, rfl, rfl, -, -, -, -, gave, -, ⟨t, -, ct⟩, got⟩ := S.giver he af hc sw sc hA h hz hi hg
  rw [← Option.some.inj (got.symm.trans hv)]
  obtain ⟨hx, rfl, hb⟩ := D
  rw [(hP k).2 x hx ⟨hb, gave.1, gave.2.1, gave.2.2.1⟩ rfl mem g.2.1 ⟨t, a.slot, S.kem hs, ct.symm⟩]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, dif_pos, Option.getD_some]; rfl
/-- A move sets the mark only where the noted shares disagree, or at a clash. -/
theorem w_mark (mat Γ H E) (mv : Move p π) (k : Prop) :
    W T z ν inlaid (noted z Γ H E m mv) (driveM enc mat Γ H E z.public mv ⟨m.state, k⟩) m.book l
      fun y _ l' => Clash l' ∨ (y.2.mark → k ∨ Split z m l) := by
  refine W.map ?_
  cases mv
  case receive j who key c links sid V gifts n =>
    show W T z ν inlaid m _ _ _ _
    simp only [Givers.marked]
    refine .gives (gives_welcome enc _ _ j _ key _ links sid V gifts n) fun l₁ a₁ => W.or_clash fun hc => ?_
    split
    swap
    · exact .pure (.inr .inl)
    rename_i a ha
    rw [ha, if_pos (by rfl)] at a₁
    refine .gives (gives_got a j _ _ sid V) fun l₂ a₂ => ?_
    have key := S.split he hz a₁ hc (seated_sheet _ who) (seated_sheet _ c) (fun _ => id) ha
    split
    · exact W.map (leaves_all _ fun _ => .inr (Or.imp_right key))
    · exact .pure (.inr (Or.imp_right key))
  all_goals exact W.map (leaves_all _ fun _ => .inr .inl)
end Gyre.Records.Typed.Lifted
