-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.StopChainAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.StopChainAlg
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainBase
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainMates
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Halt
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {t : Task G}
namespace Chn

section
variable {γ γ' : ℕ → Broadcast G} (h : ∀ n ≤ 17, γ' n = γ n)
include h
theorem checked_same : checked t γ' = checked t γ ∧ spent t γ' = spent t γ ∧ ends t γ' = ends t γ := by
  have g : got t γ' = got t γ := by funext s j; simp only [got, h 3 (by omega), h 11 (by omega)]
  refine ⟨?_, by simp only [spent, h 3 (by omega), h 7 (by omega)], by funext s; simp only [ends, g]⟩
  have e : checkedAt t γ' = checkedAt t γ := by funext n; simp only [checkedAt, g, h 3 (by omega)]
  rw [checked, checked, e]
theorem goes_same (hg : Goes t γ 17) : Goes t γ' 17 := by
  have c : course t γ' = course t γ := by
    simp only [course, listed, (checked_same h).1, (checked_same h).2.1, h 12 (by omega), h 13 (by omega), h 14 (by omega),
      h 15 (by omega), h 16 (by omega)]
  intro e he
  have := hg e he
  unfold Test at this ⊢
  rwa [c, (checked_same h).2.2, h 3 (by omega), h 17 le_rfl, h e he]
end
theorem reply_upto {d : Transcript G} {m n : ℕ} (hn : n ≤ m) (h0 : 0 < m) : (d.upto m).reply n = d.reply n := by
  simp only [Transcript.reply, Transcript.upto]
  rw [← List.take_reverse, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]

def Mated (w : World G) (d : Transcript G) (j : Party G) (b : PrepRun G) : Prop :=
  w.peerRun d j = some b ∧ 17 ≤ b.transcript.past.length ∧ b.transcript.upto 17 = d ∧ (j ∈ d.task.signers → b.transcript = d) ∧ 18 ≤ b.log.length
variable (st : Stages) (hG : G.Ok) (hw : w.Sane ρ)
include st hG hw
omit hG in
theorem flight_of {d : Transcript G} (ho : Ok d.task) (h17 : d.past.length = 17) (hg : Goes d.task d.reply 17) {j : Party G} {b : PrepRun G}
    (hb : Mated w d j b) {m : ℕ} (hm : m < 18) : ∃ y, b.log.reverse[m]? = some y ∧ y.1 = sentAt d.task d.reply j (m + 1) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hb
  obtain ⟨hr, hs, -, -⟩ := mate_spec h1
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hr
  have lt : m < b.log.reverse.length := by rw [List.length_reverse]; omega
  refine ⟨_, List.getElem?_eq_getElem lt, ?_⟩
  have e := ((st G d.task ho (ρ d.task) j d rfl).1 (by omega) (h17 ▸ hg)).2
  have e' : ((steps ρ b).sent b.transcript.gots).take 18 = ((ρ d.task).party d.task j).sent d.gots := by
    rw [← PartySteps.sent_take, ← (Stop.gots_upto b.transcript h2).1, h3, steps, mate_task h1, hs]
  have e₁ : (((steps ρ b).sent b.transcript.gots).take 18)[m]? = some b.log.reverse[m].1 := by
    rw [List.getElem?_take, if_pos hm, ← (hw.runs c b hc).sent, List.getElem?_map, List.getElem?_eq_getElem lt]; rfl
  rw [e', e, h17, List.getElem?_map, List.getElem?_range' hm] at e₁
  rw [← Option.some.inj e₁, one_mul, add_comm]
variable {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (hk : a.transcript.task.slots ≠ 0)
include hc hk
theorem mates {apart r p κ k} (hwt : a.wait = some k) (ht : a.take w.tags apart r p = some (.inr (.done κ)))
    (hpass : ∀ I ∈ a.transcript.sid, w.committed.lookup I = none) : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ b, Mated w a.transcript j b := by
  obtain ⟨h17, hkeep⟩ := take_done st hG hw.toTidy hc hk ht
  obtain ⟨-, hg, hs, b₀, hhead⟩ := wait_stage st hG hw.toTidy hc hk hwt
  have ho := run_ok hG hw.toTidy hc hk
  have ha : a ∈ w.runs := List.mem_of_getElem? hc
  have hrs : a.transcript.sid.isSome := Transcript.rid_isSome.2 fun e => by simp [e] at h17
  rw [h17] at hg hhead
  intro j hj
  by_cases hja : j = a.party
  · subst hja
    refine ⟨a, mate_eq hw.toTidy ha rfl hrs rfl, h17.ge, by simp [Transcript.upto, h17], fun _ => rfl, ?_⟩
    have e := congrArg List.length (hw.runs c a hc).sent
    rw [List.length_map, List.length_reverse, PartySteps.length_sent_of_fly hs] at e
    simp only [Transcript.gots, List.length_map, List.length_reverse] at e
    omega
  obtain ⟨-, τ, hτ, e1, e2, -⟩ := Stop.take_tags ht hhead (sentAt_spread _ _ _) j
    (mem_erase.2 ⟨hja, (mem_sdiff.1 hj).1 |> (show echo a.transcript.task a.party = _ from if_pos hkeep).ge⟩) (mem_sdiff.1 hj).2
  obtain ⟨b, hb, n, y, hy, -, rfl⟩ := (hw.tags τ).1 hτ
  simp only at e1 e2
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hb
  have fb := hw.runs cb b hcb
  have lt : n < b.log.length := by simpa using (List.getElem?_eq_some_iff.1 hy).1
  have hn : n ≤ b.transcript.past.length := by
    have e := congrArg List.length fb.sent
    have := PartySteps.length_sent_le (steps ρ b) b.transcript.gots
    simp only [Transcript.gots, List.length_map, List.length_reverse] at e this
    omega
  obtain rfl : n = 17 := by rw [← (Stop.gots_upto b.transcript hn).2, e2, h17]
  have hbt : b.transcript.task = a.transcript.task := by rw [← e2]; rfl
  have hrid : b.transcript.sid = a.transcript.sid := by rw [← e2, Stop.rid_upto b.transcript (by omega) hn]
  refine ⟨b, mate_eq hw.toTidy hb e1 (hrid ▸ hrs) hrid, hn, e2, fun hjk => ?_, lt⟩
  rcases hn.eq_or_lt with h | h
  · rw [← e2]; simp [Transcript.upto, ← h]
  exfalso
  have hg' : Goes a.transcript.task b.transcript.reply 17 := goes_same (fun m hm => by rw [← e2, reply_upto hm (by omega)]) hg
  have hd := ((st G a.transcript.task ho (ρ a.transcript.task) j b.transcript hbt).2.1 h hg').1
  rw [if_pos hjk] at hd
  have hkept := (fb.kept _).2 (by rw [steps, hbt, e1]; exact hd)
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hrs
  have := Stop.lookup_isSome_of_mem I w.committed ((hw.passed.2 I).2 ⟨b, hb, hrid.trans hI, by rw [hkept]; rfl⟩)
  rw [hpass I hI] at this
  cases this
omit hG hc hk in
theorem listed_of {d : Transcript G} (ho : Ok d.task) (h17 : d.past.length = 17) (hg : Goes d.task d.reply 17)
    (hm : ∀ j ∈ d.task.parties \ G.corrupt, ∃ b, Mated w d j b) : Listed d.task d.reply (w.holds d) := by
  intro j hj n hn hl
  obtain ⟨n1, n2⟩ := mem_Icc.1 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb⟩ := hm j hj
  obtain ⟨y, hy, e⟩ := flight_of st hw ho h17 hg hb (m := m) (by omega)
  obtain ⟨h1, h2, h3, -, -⟩ := hb
  obtain ⟨hr, hs, -, -⟩ := mate_spec h1
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hr
  have hrep : b.transcript.past.reverse[m]? = some (d.reply (m + 1)) := by
    rw [← h3, reply_upto n2 (by omega), Transcript.reply, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)]
    rfl
  have t2 := ((hw.runs cb b hcb).tested m _ y hrep hy).1 (e ▸ hl)
  rw [hs, hw.seen b hr y (List.mem_reverse.1 (List.mem_of_getElem? hy)), e] at t2
  rw [t2, World.holds, h1]; rfl
end Chn
open MoulinMajority.Adaptive.Packed.Halt.Chn
theorem chain (F : StopFacts) : Chain := by
  intro G ρ w hG hρ hw c a k r l κ p hk hc hwt hκ ht hpass hS
  rw [hκ] at ht
  obtain ⟨h17, hkeep⟩ := take_done F.stages hG hw.toTidy hc hk ht
  have hg : Goes a.transcript.task a.transcript.reply 17 := h17 ▸ (wait_stage F.stages hG hw.toTidy hc hk hwt).2.1
  have ho := run_ok hG hw.toTidy hc hk
  have hm := mates F.stages hG hw hc hk hwt ht hpass
  have hne : a.transcript.past ≠ [] := fun e => by simp [e] at h17
  have hns : ¬ Sound a.transcript (w.pointsK a.transcript) := fun hs => hS ⟨fun e => absurd e hk, fun _ => by
    have rep : ∀ n ≤ 17, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).reply n = a.transcript.reply n := fun n hn => by
      simp only [Transcript.reply, List.reverse_cons]
      exact List.getD_append _ _ _ _ (by rw [List.length_reverse]; omega)
    have pts : w.pointsK ⟨a.transcript.task, r :: a.transcript.past⟩ = w.pointsK a.transcript := by
      funext b j
      simp only [World.pointsK, World.holds, World.peerRun, Stop.rid_cons a.transcript r hne]
    rw [pts]
    exact ⟨hs.1, by rw [(checked_same rep).1, (checked_same rep).2.1]; exact hs.2⟩⟩
  obtain ⟨v, hv, hbad⟩ := badOfChecked F G a.transcript.task ho a.transcript (w.holds a.transcript) rfl hg (listed_of F.stages hw ho h17 hg hm) hns
  obtain ⟨I, hI, kk, hkk, hridAt⟩ := Stop.table_of_run hw hc hne
  have hIt : I.1 = a.transcript.task := by
    simp only [Transcript.sid, Option.map_eq_some_iff] at hI
    obtain ⟨_, _, rfl⟩ := hI
    rfl
  have hnew := Task.new_packed hk
  have mate {b : PrepRun G} (hb : b ∈ w.runs) (hr : b.transcript.sid = some I) : Mated w a.transcript b.party b := by
    obtain ⟨hso, hsc, e⟩ := Stop.run_mate hw hb hr a.transcript hI
    rw [hnew, union_empty] at hso
    obtain ⟨b', hb'⟩ := hm b.party (mem_sdiff.2 ⟨hso, hsc⟩)
    rwa [Option.some.inj (hb'.1.symm.trans e)] at hb'
  refine ⟨kk, hkk, I, hridAt, v, hv, ⟨a, hIt ▸ hnew, List.mem_of_getElem? hc, hI, by rw [hIt]; exact (Task.mem_listers hk).2 hkeep,
    (mem_sdiff.1 (hw.runs c a hc).task.2).2, (Stop.came_packed ρ hk).2 (by simp only [Stop.place]; split_ifs <;> omega)⟩, ?_⟩
  rintro (⟨b, hb, hr, ⟨-, hnl⟩ | ⟨-, i, hi, -, hn⟩⟩ | ⟨L, ⟨-, hb, hr, hL, -⟩, hnb⟩)
  · obtain ⟨y, hy, e⟩ := flight_of F.stages hw ho h17 hg (mate hb hr) (m := 17) (by omega)
    exact hnl ⟨y, List.mem_reverse.1 (List.mem_of_getElem? hy), by rw [e]; rfl⟩
  · obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hb
    have hbt : b.transcript.task = a.transcript.task := mate_task (mate hb hr).1
    have h := (hw.runs cb b hcb).early.2.2.2 i (mem_sdiff.1 hi).2 hn
    obtain ⟨S, key, K, k', w', e⟩ := Task.packed hk
    rw [hbt, hnew, e] at h
    simp at h
  · rw [hIt, Task.mem_listers hk] at hL
    have e := (mate hb hr).2.2.2.1 hL
    exact hnb ((w.badAt_packed ρ (e ▸ hk)).2 (by rw [e]; exact ⟨by omega, hbad⟩))
end MoulinMajority.Adaptive.Packed.Halt
