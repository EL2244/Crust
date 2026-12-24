import Refine.MoulinMajorityFull.Proof.CircuitSteps
import Refine.MoulinMajorityFull.Proof.Path
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {β γ : Type} (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G)

theorem shows_send {R : β → γ → Prop} {a : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept) {ys : Ys} {m m' : Prog} {q q' : Program Fp γ}
    {e : PreCommit G (β × List OpenedRelation × ℕ)} {seen' : Array ShownP} {n : ℕ}
    (h : ShowsAgree t i o R a plain kept q e (m.taken false, m.taken true) seen' n)
    (hs : Prog.Steps pts ys m m' [q] [q']) (hq : q.Flies) (hl : m'.landed = m.count) (hc : (m.board ys).length = m.count) :
    ∃ s κ, e = .send s κ ∧ (s.body o).sum = (paddedC t i o n (m'.boarding ys).length (rd' (m'.boarding ys).toArray)).vals ∧
      ∀ r l, (∀ j < (m'.boarding ys).length, (r.sum j).1 = ys (m.count + j)) →
        ShowsAgree t i o R a plain kept q' (κ r l) (m'.taken false, m'.taken true)
          (seen' ++ (lowC q.first (masksAt pts q.first m.taken).1.toArray).zip
            (tab' (m'.boarding ys).length fun j => (r.sum j).1)) (n + 1) := by
  obtain ⟨-, hb, hq'⟩ := Prog.steps_one.1 hs
  obtain ⟨c, k, rfl⟩ : ∃ c k, q = .step c k := by cases q <;> first | exact ⟨_, _, rfl⟩ | cases hq
  have hm := masksAt_eq pts plain kept hp hk c m.taken #[]
  simp only [Array.empty_append] at hm
  have hv := Prog.boarding_of_boards m pts ys hb hl hc
  simp only [Program.first] at hv hb hq' ⊢
  rw [ShowsAgree, hm] at h
  obtain ⟨s, κ, he, hsum, hk'⟩ := h
  have hlen : (m'.boarding ys).length = (lowC c (masksAt pts c m.taken).1.toArray).size := by
    rw [hv]; simp [valuesC]
  refine ⟨s, κ, he, by rw [hsum, hlen, hv], fun r l hr => ?_⟩
  have hlc : (lowC c (masksAt pts c m.taken).1.toArray).size = c.length := by
    simp [lowC, masksAt_cursor]
  have hy : ∀ j (hj : j < (tab' (m'.boarding ys).length fun j => (r.sum j).1).size),
      (tab' (m'.boarding ys).length fun j => (r.sum j).1)[j] = ys (m.count + j) := by
    intro j hj
    simp only [tab', Array.size_ofFn] at hj
    simpa [tab'] using hr j hj
  have hre := Prog.reply_eq m pts ys c _ (by simp [tab', hlen, hlc]) hy
  rw [hq', hre, hb.2]
  have := hk' r l
  rw [hlen]
  exact this
end Refine.MoulinMajorityFull
