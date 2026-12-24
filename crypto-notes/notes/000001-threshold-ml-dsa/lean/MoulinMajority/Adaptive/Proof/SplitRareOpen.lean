import MoulinMajority.Adaptive.Proof.SplitRareLate
/-! # At the opening the coin is uniform -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
set_option exponentiation.threshold 700
variable {G : Setup} {g : Oracles} {F D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ : ℕ} {e : Coin}
  {z : Stand G} {w : World G} {s : State G} {l : Ledger G}

attribute [local irreducible] fintypeP fintypeq
theorem outs_bump (H : Setting D I S key ρ) (sh : Shut g D I S z) (j : Party G) : outs (bump D I e z) I j = outs z I j +
    if ∃ b ∈ z.w.runs, b.party = j ∧ b.transcript.sid = some I then lump D I e j else 0 := by
  obtain ⟨l, Fr, -⟩ := sh.good
  show (I.1.plan.handKept I.1).out j ((z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some I).elim ⟨0, 0, 0⟩
    (@World.own (Bad.of z.fallen) G (bumpW D I e z.w))) = (I.1.plan.handKept I.1).out j
      ((z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some I).elim ⟨0, 0, 0⟩ (@World.own (Bad.of z.fallen) G z.w)) + _
  rcases hb : z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some I with _ | b
  · rw [hb, if_neg, add_zero]; · rfl
    rintro ⟨b, hb', x⟩
    exact List.find?_eq_none.1 hb b hb' (decide_eq_true x)
  · have m := List.mem_of_find?_eq_some hb
    have y := List.find?_some hb
    obtain ⟨rfl, sid⟩ : b.party = j ∧ b.transcript.sid = some I := of_decide_eq_true y
    rw [hb, if_pos ⟨b, m, rfl, sid⟩]
    have ht : b.transcript.task = .reshare S key ρ := by
      obtain ⟨_, -, x⟩ := Option.map_eq_some_iff.1 sid
      exact (congrArg (·.1) x).trans H.task
    exact own_out H sh.inside sh.drawn sid (clean_of Fr.tidy m ht)
theorem outs_ne (H : Setting D I S key ρ) (sh : Shut g D I S z) (j : Party G) {x : Output} (hx : x ≠ .checkCoin) :
    outs (bump D I e z) I j x = outs z I j x := by
  rw [outs_bump H sh, Pi.add_apply, lump]
  split_ifs <;> simp [hx]
theorem root_rare (H : Setting D I S key ρ) (hD' : G.Bears D') (sh : Shut g D I S z) {c r p} (h : Opening z.fallen D I S z.s c r p)
    (v : Party G → Vals) (x : Vals) :
    avg (unif Coin) (fun e => if Root I.1 ρ (S \ D) (G.members ρ \ D') (outs (bump D I e z) I) v x then 1 else 0) ≤ 1 / 2 ^ 690 := by
  obtain ⟨l, Fr, B⟩ := sh.good
  obtain ⟨a, ha, sid, -⟩ := h
  have hI : I ∈ l.cm := by
    have ht : a.transcript.task = .reshare S key ρ := by
      obtain ⟨_, -, y⟩ := Option.map_eq_some_iff.1 sid
      exact (congrArg (·.1) y).trans H.task
    obtain ⟨J, hJ, y⟩ := (B.told.hands a (List.mem_of_getElem? ha) S key ρ ht).1
    rwa [Option.some.inj (sid.symm.trans y)]
  have coin (e : Coin) : ResharingField.wide (through G.point (low (S \ D) I.1.f) (outs (bump D I e z) I · .checkCoin) 0) =
      ResharingField.wide (through G.point (low (S \ D) I.1.f) (outs z I · .checkCoin) 0) + e := by
    letI := Bad.of D
    have lo : low (S \ D) I.1.f = Hand.lowest G I.1.parties I.1.f := by rw [Hand.lowest, corrupt_of, H.parties]; rfl
    have := Hand.total_add_Z H.okD H.ok (v := outs z I) (v' := outs (bump D I e z) I) (y := .checkCoin) (e := ResharingField.narrow e) fun j hj => by
      rw [corrupt_of, H.parties] at hj
      have out : j ∉ z.fallen := fun y => (mem_sdiff.1 hj).2 (sh.inside (mem_inter.2 ⟨y, (mem_sdiff.1 hj).1⟩))
      rw [outs_bump H sh, if_pos (Fr.outs H.fit hI H.task (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, out⟩)).2, lump,
        if_pos (H.parties ▸ (mem_sdiff.1 hj).1), Pi.add_apply, Pi.single_eq_same]
      rfl
    rw [Hand.total_apply, Hand.total_apply, ← lo] at this
    rw [this, ResharingField.wide_add, ResharingField.wide_narrow]
  letI := Bad.of D'
  have ok := H.fit.ok hD'
  have ne : (G.members ρ).Nonempty := by have := H.ok; rw [H.task] at this; exact this.2.2.2.2.2
  have card := Hand.honest_on ok ne
  rw [corrupt_of] at card
  refine le_trans (Hand.av_mono _ fun e _ => ?_) (Hand.rows_rare (x := G.point) (s := G.members ρ \ D')
    ((point_injOn ok ρ).mono fun _ y => (mem_sdiff.1 y).1) (fun j _ => (point_le ok j).2) card (outs z I · .keyMask)
    (through G.point (low (S \ D) I.1.f) v 0) (through G.point (low (S \ D) I.1.f) (outs z I · .blind) 0) x
    (ResharingField.wide (through G.point (low (S \ D) I.1.f) (outs z I · .checkCoin) 0)))
  split_ifs with h1 h2
  · rfl
  · simp only [Root, coin, outs_ne H sh _ (x := .keyMask) nofun, outs_ne H sh _ (x := .blind) nofun] at h1
    exact absurd h1 h2
  all_goals exact zero_le
end MoulinMajority.Adaptive.Apart
