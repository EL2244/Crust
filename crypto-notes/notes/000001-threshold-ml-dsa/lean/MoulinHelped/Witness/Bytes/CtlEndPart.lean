import Shared.Games.Gadget.SmGadget
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Bytes.CtlStopWMeet
import MoulinHelped.Witness.Bytes.CtlWalkRun
import MoulinHelped.Witness.Runs.ReadyAll
open Common.Hop MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf lvl Walks)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK gbName gbCommon gbPrivate)

def CeFin (σ : (whole kit 1).σ) : Prop :=
  σ.1.2.1.2.2.2.reports = [] ∧ σ.1.2.1.2.2.2.stored.length ≤ 5 ∧ ¬ SharesMisfiled σ.1.1 σ.1.2.1.2.2.2 ∧
  ¬ RunUnapproved σ.1.1 σ.1.2.1.2.2.2 ∧ ¬ ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1 ∧
  ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1))

theorem ce_walk_rule {g : (z : (whole kit 1).Z) → (whole kit 1).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}
    {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below} (at' : CwAt 1 g tab h pk S Lo ct d w m)
    (pz : PrZero kit tab) (core : ∀ m, Lo.core m = m.1.2) {l₀ l : Seen (flagOr kit 1).V} (t : Tabled g l₀ l) :
    ∃ (d' : Hosts KG) (w' : Wires KG) (m' : ByteMove.Run.Below) (l' : Seen (flagOr kit 1).V)
      (y y' : Account KG), Tabled g l₀ l' ∧ KlTail w m d w' m' d' ∧ BlameFails 1 y.1 ∧ ¬ BlameFails 1 y'.1 ∧
      y.2 = [] ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit false true (cwK S.key (yOf h pk) (gbName S h pk)) (coordinator 1) { parties := [caS0, caS1, caS2] })
        (far, some y, false) ((d', ((w', m'.1), m'.2)), l') ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit true true (cwK S.key (yOf h pk) (gbName S h pk)) (coordinator 1) { parties := [caS0, caS1, caS2] })
        (far, some y', false) ((d', ((w', m'.1), m'.2)), l') := by
  obtain ⟨df, zf, l'', a, tl, ⟨hfar, hodd, ⟨y, hy, hy2, hm⟩, ⟨y', hy', -, hm'⟩, hst⟩, hgo⟩ := cw_walk at' t
  obtain ⟨e1, e2, e3, w₁, w₂, w₃, m₁, m₂, m₃, y₀, y₁, y₂, rfl, a1, a2, a3, ec, er⟩ := hst
  have g1 : PrGrow kit m.2 m₁.2 := pr_grow_answers pz (by trivial) a1
  have g2 : PrGrow kit m₁.2 m₂.2 := pr_grow_answers pz (by trivial) a2
  have g3 : PrGrow kit m₂.2 m₃.2 := pr_grow_answers pz (by trivial) a3
  have gr : PrGrow kit m.2 m₃.2 := pr_grow_trans (h := pr_grow_trans (h := g1) (h' := g2)) (h' := g3)
  have ec' : m₃.1.2.2 = m.1.2.2 := by have := ec; rw [core, core] at this; exact this
  have ha : a false = (far, some y, false) := Prod.ext (hfar false) (Prod.ext hy (hodd false))
  have ha' : a true = (far, some y', false) := Prod.ext (hfar true) (Prod.ext hy' (hodd true))
  refine ⟨df, w₃, m₃, l'', y, y', tl, ⟨ec', er, gr, e1, e2, e3⟩, hm, hm', hy2, ?_, ?_⟩
  · rw [← ha]; exact hgo false
  · rw [← ha']; exact hgo true

theorem ce_walk_stop {g : (z : (whole kit 1).Z) → (whole kit 1).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}
    {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below} (at' : CwAt 1 g tab h pk S Lo ct d w m)
    (pz : PrZero kit tab) (Wk : Walks) (st : Steps S Lo) (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid)
    (en : ByteMove.Run.OnBytes.EndsE Lo) (core : ∀ m, Lo.core m = m.1.2) {l₀ l : Seen (flagOr kit 1).V}
    (t : Tabled g l₀ l) :
    ∃ (d₁ d₂ : Hosts KG) (w₁ w₂ : Wires KG) (m₁ m₂ : ByteMove.Run.Below) (l₁ l₂ : Seen (flagOr kit 1).V)
      (y y' : Account KG), Tabled g l₀ l₁ ∧ Tabled g l₀ l₂ ∧ KlTail w m d w₁ m₁ d₁ ∧
      KlTail w m d w₂ m₂ d₂ ∧ BlameFails 1 y.1 ∧ ¬ BlameFails 1 y'.1 ∧ y.2 = [] ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit true false (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1)
          { parties := [caS0, caS1, caS2] }) (far, some y, false) ((d₁, ((w₁, m₁.1), m₁.2)), l₁) ∧
      Goes (whole kit 1) g ((d, ((w, m.1), m.2)), l)
        (meetC kit true true (swTail (cwAct S.key (yOf h pk) (gbName S h pk)) (gbCommon S) (gbPrivate S)) (coordinator 1)
          { parties := [caS0, caS1, caS2] }) (far, some y', false) ((d₂, ((w₂, m₂.1), m₂.2)), l₂) := by
  exact sw_walk_stop at' pz Wk st hr en core t
end MoulinHelped.OnBytes.Witness
