-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.ReplyRun`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplySane
open Common
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w y2 : World G} {c : ℕ} {a b'' : PrepRun G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)} {j : Party G}

theorem fine_new (hw : w.Tidy ρ) (T : Takes ρ w c a r p q) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (htags : w.tags <:+ y2.tags) {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2)
    (hd : b''.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (hown : b''.own = (heard a r p v).own)
    (hlog : b''.log.reverse.map (·.1) = a.log.reverse.map (·.1) ++ q.sent [])
    (hget : ∀ n < a.log.length, b''.log.reverse[n]? = a.log.reverse[n]?) (hwait : b''.wait = q.cont)
    (hkept : ∀ κ, b''.result = some κ ↔ q = .done κ) (hlen : a.log.length ≤ b''.log.length)
    (hI : (y2.index b''.transcript).isSome) : y2.Fine ρ c b'' := by
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hll := log_length hw T.get h0
  have hseat := hS.seat
  have hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named := fun hp => by
    rw [hown]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  have hst : steps ρ b'' = steps ρ a := by simp only [steps, hd, hseat]
  have hgots : b''.transcript.gots = a.transcript.gots ++ [(r, r.list)] := by rw [hd, Transcript.gots_cons]
  have hafter : (steps ρ b'').after b''.transcript.gots = q := by rw [hst, hgots]; exact T.after
  refine ⟨?_, fun r' hr' => ?_, fun hp => ?_, ?_, fun k' hk' => ?_, fun κ => ?_, ?_, fun n r' y hr hy => ?_, ?_⟩
  · rw [hd, hseat]; exact f.task
  · rw [hd] at hr'; rw [hseat, hS.length]
    rcases e : a.transcript.past with _ | ⟨r0, l⟩
    · rw [e] at hr'; simp at hr'; subst hr'; exact T.nonce (by simp [e])
    · rw [e, List.getLast?_cons_cons] at hr'; exact f.nonce r' (by rw [e]; exact hr')
  · exact ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hS.get_self, rfl, Transcript.rid_isSome.2 hp, rfl⟩, hI⟩
  · rw [hst, hgots, PartySteps.sent_append h0 (r, r.list) [], ← f.sent, hlog, ← hq]
  · rw [hwait] at hk'; rw [hafter]
    cases q <;> simp [PartySteps.cont] at hk'; subst hk'; exact ⟨_, rfl⟩
  · rw [hafter]; exact hkept κ
  · rw [hd]; simp only [List.length_cons]; omega
  · rw [hd] at hr
    simp only [List.reverse_cons] at hr
    rw [hseat]
    rcases Nat.lt_or_ge n a.transcript.past.length with hn | hn
    · rw [List.getElem?_append_left (by simpa using hn)] at hr
      rw [hget n (by omega)] at hy
      obtain ⟨t1, t2⟩ := f.tested n r' y hr hy
      refine ⟨t1, fun j hj => ?_⟩
      obtain ⟨h2, τ, hτ, e1, e2, e3⟩ := t2 j hj
      have hp : a.transcript.past ≠ [] := by intro e; rw [e] at hn; simp at hn
      refine ⟨fun h q => h2 h ((apart_keep hw hS hN' hnamed hseat (by rw [hd, Transcript.rid_cons hp]) (hnamed hp)
        (tag_mate hw hτ e1 e2 (by omega) hn.le)).1 q), τ, htags.subset hτ, e1, ?_, e3⟩
      rw [e2, hd, Transcript.upto_cons hn.le]
    · have hn' : n = a.transcript.past.length := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
      subst hn'
      rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hr
      simp at hr; subst hr
      have hy' : a.log.reverse[a.transcript.past.length]? = some (s, bd) := by
        rw [List.getElem?_reverse (by omega), show a.log.length - 1 - a.transcript.past.length = 0 by omega,
          ← List.head?_eq_getElem?, hl]
      rw [hget _ (by omega), hy'] at hy; cases hy
      obtain ⟨c1, c2⟩ := hc
      refine ⟨fun hls => by by_contra e; exact c1 ⟨hls, e⟩, fun j hj => ?_⟩
      have hj' := Finset.mem_sdiff.1 hj
      obtain ⟨-, c3⟩ := c2 j hj'.1
      obtain ⟨c4, τ, hτ, e1, e2, e3⟩ := c3 hj'.2
      refine ⟨fun h2 q => c4 ⟨h2, ?_⟩, τ, htags.subset hτ, e1, ?_, e3⟩
      · have hp : a.transcript.past ≠ [] := by intro e; rw [e] at h2; simp at h2
        have hm := tag_mate hw hτ e1 (by rw [e2, Transcript.upto_length]) (by omega) le_rfl
        exact (apart_keep hw hS hN' hnamed hseat (by rw [hd, Transcript.rid_cons hp]) (hnamed hp) hm).1 q
      · rw [e2, hd, Transcript.upto_cons le_rfl, Transcript.upto_length]
  · rw [hd, hown, hseat]
    simp only [heard, List.length_cons]
    obtain ⟨e1, e2, e3, e4⟩ := f.early
    refine ⟨fun h => by omega, fun h => ?_, fun h => ?_, fun j hj hn => ?_⟩
    · rw [show a.transcript.past.length = 0 by omega, Task.hands_zero]; exact e2 (by omega)
    · rw [hv (fun hd' => h ⟨by omega, hd'.2⟩)]
      exact e3 (fun h' => h ⟨by omega, h'.2⟩)
    · by_cases h0 : a.transcript.past.length = 0
      · rw [if_pos h0] at hn
        split_ifs at hn with hc'
        · rcases hc' with h | h | h | h
          · exact absurd h hj
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr h)
        · exact absurd rfl hn
      · rw [if_neg h0] at hn; exact e4 j hj hn
end MoulinMajority.Adaptive
