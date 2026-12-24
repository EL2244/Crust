import MoulinMajority.Witness.PackedOnBytes.PassValHeld
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' listOf)
open MoulinMajority.Packed.Call (replyOf)

variable {key : KeyInfo} {T : Table Tri} {ν : Sit → Bytes} {f : Sit → ℕ} {rid : Dig}
attribute [local irreducible] stage

theorem sentAt_not_lock {t : Task Tri} {γ : ℕ → Broadcast Tri} {i : Sit} {n : ℕ} (h : n ≤ 17) :
    ¬ (sentAt t γ i n).step matches .commit := by
  interval_cases n <;> simp [sentAt, Packed.listSent, sumSent]
theorem stage_zero : stage key T ν f rid 0 = [] := by rw [stage]
theorem stage_succ (n : ℕ) : stage key T ν f rid (n + 1) = stage key T ν f rid n ++ [gotAt key T ν f rid n (stage key T ν f rid n)] := by
  rw [stage]
theorem goes_stage (L : Lane key T) (hun : ¬ Unlucky (tP key) (values (tP key) (pointsOf (tP key) (oF key T))))
    {n : ℕ} (hn : n ≤ 17) : Goes (tP key) (replyOf (stage key T ν f rid n)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | lo
  · exact Call.goes_short (by omega)
  exact (goes_congr fun e he => stage_agree lo (by omega) he).2 (goesS L hun n hn)

variable (g : Oracles)
theorem ok_of (L : Lane key T) (hun : ¬ Unlucky (tP key) (values (tP key) (pointsOf (tP key) (oF key T))))
    (hT : R5.Plain T) : (scriptOf key T ν f rid g).Ok := by
  have fly (n : ℕ) (hn : n ≤ 17) (j : Sit) : ∃ k, (scriptOf key T ν f rid g).p n j =
      .send (sentAt (tP key) (replyOf (stage key T ν f rid n)) j (n + 1)) k := by
    have hlen := stage_length (key := key) (T := T) (ν := ν) (f := f) (rid := rid) n
    obtain ⟨k, e⟩ := flyAt L.ok j (l := stage key T ν f rid n) (by omega) (by rw [hlen]; exact goes_stage L hun hn)
    rw [hlen] at e
    exact ⟨k, e⟩
  have next (n : ℕ) (j : Sit) {m k} (e : (scriptOf key T ν f rid g).p n j = .send m k) :
      k ((scriptOf key T ν f rid g).got n) ((scriptOf key T ν f rid g).got n).list = (scriptOf key T ν f rid g).p (n + 1) j := by
    show _ = ((tP key).plan.party (tP key) j).after (heardOf (stage key T ν f rid (n + 1)))
    have e' : ((tP key).plan.party (tP key) j).after (heardOf (stage key T ν f rid n)) = .send m k := e
    rw [stage_succ, heardOf, List.map_append, PartySteps.after_append, show (stage key T ν f rid n).map _ =
      heardOf (stage key T ν f rid n) from rfl, e']
    exact (PartySteps.after_nil _).symm
  refine ⟨hT, fun j => ?_, fun n hn j => ?_, fun j => ?_⟩
  · show PartySteps.after _ (heardOf (stage key T ν f rid 0)) = _
    rw [stage_zero]; exact PartySteps.after_nil _
  · obtain ⟨k, e⟩ := fly n (by omega) j
    refine ⟨_, k, e, Call.sentAt_spread (by omega), sentAt_not_lock (by omega),
      body_eq g L hT.1 (by omega) (goes_stage L hun (by omega)) j, fun hl => ?_, next n j e⟩
    rcases Nat.eq_zero_or_pos n with rfl | lo
    · simp [sentAt_one] at hl
    rw [got_eq]
    show listOf (tP key) (at' (tP key) n) (bodiesAt key T n (stage key T ν f rid n)) j = _
    exact listOf_fit (nonces_late key lo) (fits_at L.ok lo (by omega) (goes_stage L hun (by omega)) j)
  · obtain ⟨k, e⟩ := fly 17 le_rfl j
    refine ⟨_, k, e, Call.sentAt_spread (by omega), by rw [sentAt_lock le_rfl], by rw [sentAt_lock le_rfl]; rfl,
      fun _ => ?_⟩
    exact Call.lock_done stages L.ok e (stage_length 17) ‹_› _
end MoulinMajority.ByteMove.PkWit.Pass.Val
