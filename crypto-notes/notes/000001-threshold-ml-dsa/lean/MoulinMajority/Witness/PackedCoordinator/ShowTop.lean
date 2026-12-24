import MoulinMajority.Proof.Packed.StopChainAlg
import MoulinMajority.Witness.PackedCoordinator.RunWord
import MoulinMajority.Witness.PackedCoordinator.ShowRun
import MoulinMajority.Witness.PackedCoordinator.ShowTieThree
open Moulin
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {i : Party G} {Δ : Vals}

theorem saidM_worded (γ : ℕ → Broadcast G) (W : Vals) (o : Party G → PartyState G) (n : ℕ) :
    saidM t (Run.worded γ W) o i 11 Δ n = saidM t γ o i 11 Δ n := funext fun j => by
  simp only [saidM, Run.said_worded]
theorem pastM_worded (γ : ℕ → Broadcast G) (W : Vals) (o : Party G → PartyState G) :
    pastM t (Run.worded γ W) o i 11 Δ = pastM t γ o i 11 Δ := by
  rw [pastM_eq, pastM_eq, Run.past_worded]

variable (r : ℕ → Broadcast G) (T : Table G) (δ : Party G → ℕ → Pair) (W : Vals)

theorem buildM_worded : ∀ n, (buildM t (Run.worded r W) T δ i Δ n).2 = (buildM t r T δ i Δ n).2 ∧
    (buildM t (Run.worded r W) T δ i Δ n).1 = Run.worded (buildM t r T δ i Δ n).1 W
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h2, h1⟩ := buildM_worded n
    have hrep : replyM t (Run.worded r W) i Δ (buildM t (Run.worded r W) T δ i Δ n).1 (buildM t (Run.worded r W) T δ i Δ n).2 (n + 1) =
        if n + 1 = 7 then { replyM t r i Δ (buildM t r T δ i Δ n).1 (buildM t r T δ i Δ n).2 (n + 1) with word := W }
        else replyM t r i Δ (buildM t r T δ i Δ n).1 (buildM t r T δ i Δ n).2 (n + 1) := by
      rw [h1, h2]
      simp only [replyM, saidM_worded, pastM_worded]
      by_cases h7 : n + 1 = 7
      · rw [if_pos h7]; simp only [Run.worded, h7, update_self]; rfl
      · rw [if_neg h7]; simp only [Run.worded, update_of_ne h7]
    have hγ : update (buildM t (Run.worded r W) T δ i Δ n).1 (n + 1)
        (replyM t (Run.worded r W) i Δ (buildM t (Run.worded r W) T δ i Δ n).1 (buildM t (Run.worded r W) T δ i Δ n).2 (n + 1)) =
        Run.worded (update (buildM t r T δ i Δ n).1 (n + 1)
          (replyM t r i Δ (buildM t r T δ i Δ n).1 (buildM t r T δ i Δ n).2 (n + 1))) W := by
      rw [hrep, h1]
      by_cases h7 : n + 1 = 7
      · rw [if_pos h7]; rw [h7]; exact Run.worded_update7 _ _ _
      · rw [if_neg h7]; exact Run.worded_update _ _ h7 _
    refine ⟨?_, ?_⟩
    · show Wit.fillOf t _ (buildM t (Run.worded r W) T δ i Δ n).2 (n + 1) = Wit.fillOf t _ (buildM t r T δ i Δ n).2 (n + 1)
      rw [hγ, h2]
      funext j
      simp only [Wit.fillOf, Run.due_worded]
    · show update _ _ _ = _
      exact hγ

theorem bad_worded (x : Bool → Party G → Vals) (γ : ℕ → Broadcast G) (v : ℕ) :
    Halt.Bad t x (Run.worded γ W) v ↔ Halt.Bad t x γ v := by
  have hc : checked t (Run.worded γ W) = checked t γ := checked_congr (by simp [Run.worded]) (by simp [Run.worded])
  have hs : spent t (Run.worded γ W) = spent t γ := by simp only [spent, Run.worded, update_apply]; rfl
  have hco := Run.course_worded (t := t) γ W
  rcases v with _ | _ | _ | v
  · simp only [Halt.Bad, Halt.bad0, Halt.upTo, hc, hs]
  · simp only [Halt.Bad, Halt.upTo, hco]
  · simp only [Halt.Bad, Halt.upTo, hco]
  · simp only [Halt.Bad]
theorem refuses (facts : Halt.StopFacts) (reads : Halt.BadReads) (run : TrueRun) (causal : Causal) (sizes : Sizes)
    (shapes : Shapes) (splits : Splits) {G : Setup} {t : Task G} (ht : Ok t) {r : ℕ → Broadcast G} (hF : FieldsOk t r)
    {T : Table G} {δ : Party G → ℕ → Pair} {i : Party G} (hio : i ∈ t.parties)
    (hun : ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))))
    (hcoin : ∀ v < 4, ¬ Halt.Bad t (fun b j => points t j (Wit.oOf t r T δ j) b)
      (γM t r T δ i (Pi.single (2 * attemptGroups t) ((1 : Fp), (0 : Fq)))) v) :
    Goes t (γM t r T δ i (Pi.single (2 * attemptGroups t) ((1 : Fp), (0 : Fq)))) 16 ∧
    ¬ Test t (γM t r T δ i (Pi.single (2 * attemptGroups t) ((1 : Fp), (0 : Fq)))) 17 := by
  have hk := ht.packed
  set Δ : Vals := Pi.single (2 * attemptGroups t) ((1 : Fp), (0 : Fq))
  set γ := γM t r T δ i Δ
  set o := oM t r T δ i Δ
  have htie : TieMove t Δ := fun j hj => Pi.single_eq_of_ne (by omega) _
  obtain ⟨-, -, hg16⟩ := passesM run causal sizes shapes splits G t ht r T δ i Δ hF htie hio hun
  have hup := movedUpTo ht causal (sizes G t ht) hF hg16
  have hfalse := falseM run causal sizes shapes splits G t ht r T δ i 1 hF hio one_ne_zero hun
  have h0 : γ 0 = γ 1 := by
    rw [show γ 0 = Wit.γOf t r T δ 0 from γM_low (by omega),
      show γ 1 = Wit.γOf t r T δ 1 from γM_low (by omega), Wit.γOf_zero t _ T δ hF.1]
  have hag : ∀ e ≤ 17, (dig17 t γ).reply e = γ e := fun e he => dig17_reply γ h0 he
  refine ⟨hg16, fun h17 => ?_⟩
  have hg17 : Goes t (dig17 t γ).reply 17 := (goes_congr hag).2 fun e he => by
    rcases Nat.lt_or_ge e 17 with h | h
    · exact hg16 e (by omega)
    · obtain rfl : e = 17 := by omega
      exact h17
  have hL : ∀ j ∈ t.parties \ G.corrupt, ∀ n ∈ Icc 12 17, (sentAt t (dig17 t γ).reply j n).lists →
      ((dig17 t γ).reply n).list j = ((sentAt t (dig17 t γ).reply j n).body (o j)).entry j := by
    intro j hj n hn _
    obtain ⟨h12, h17'⟩ := mem_Icc.1 hn
    rw [hag n h17', sentAt_congr j fun e he => hag e (by omega), (hup.sums n (by omega) h17').2 j (mem_sdiff.1 hj).1,
      saidM_off (by omega)]
    rfl
  have hns : ¬ Sound (dig17 t γ) (fun b j => points t j (o j) b) := fun hs => by
    apply hfalse
    have hm := hs.2
    rw [show (dig17 t γ).task = t from rfl, checked_congr (hag 3 (by omega)) (hag 11 (by omega)),
      spent_congr (hag 3 (by omega)) (hag 7 (by omega))] at hm
    rw [show o = Wit.oOf t r T δ from oM_eq hk] at hm
    exact hm
  obtain ⟨v, hv, hbad⟩ := Halt.badOfChecked facts G t ht (dig17 t γ) o rfl hg17 hL hns
  refine hcoin v hv ?_
  rw [show Wit.oOf t r T δ = o from (oM_eq hk).symm]
  exact (reads G t ht _ _ _ _ v (fun _ _ _ _ => rfl) fun n hn => hag n (by
    have : Stop.place v ≤ 4 := by unfold Stop.place; split_ifs <;> omega
    omega)).1 hbad
end MoulinMajority.Packed.CoordinatorWitness.Show
