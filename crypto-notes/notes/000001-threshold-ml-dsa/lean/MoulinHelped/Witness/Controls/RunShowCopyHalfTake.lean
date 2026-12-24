import MoulinHelped.Witness.Controls.RunShowCopyHalfDefs
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3)

structure CalmC (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ t.parties, ∃ m k, Witness.after t j (LC t T δ r n) = .send m k ∧ m.spread = false ∧ m.echo ⊆ t.parties
  echo : ∀ n < N, ∀ i ∈ t.parties, ∀ j ∈ t.parties, ∀ mi ki mj kj, Witness.after t i (LC t T δ r n) = .send mi ki →
    Witness.after t j (LC t T δ r n) = .send mj kj → mi.echo = mj.echo
  entry : ∀ n < N, ∀ i ∈ t.parties, ∀ m k, Witness.after t i (LC t T δ r n) = .send m k → ∀ j,
    (m.body (ownT T (runAtC t T δ r n i))).entry j = (m.body (ownC t T δ i)).entry i

theorem runAtC_wait {n : ℕ} {j : Party G3} {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)}
    (h : Witness.after t j (LC t T δ r n) = .send m k) (h0 : n = 0 → m = {}) :
    (runAtC t T δ r n j).wait = some k ∧
      (runAtC t T δ r n j).log.head? = some (m, m.body (ownT T (runAtC t T δ r n j))) := by
  cases n with
  | zero =>
    have hm := h0 rfl; subst hm
    simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil] at h
    simp [runAtC, h, fresh]
  | succ n =>
    simp [runAtC, h]; rfl

theorem first_flightC {j : Party G3} {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)}
    (h : Witness.after t j (LC t T δ r 0) = .send m k) : m = {} := by
  obtain ⟨k', hk'⟩ := member_first t j
  simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at h
  exact h.1.symm

theorem VC_list {n : ℕ} {i : Party G3} (hi : i ∈ t.parties) {m : Outgoing G3 (PartyState G3)}
    {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)} (h : Witness.after t i (LC t T δ r n) = .send m k) :
    (VC t T δ r n).broadcast.list i = (m.body (ownC t T δ i)).entry i := by
  simp [VC, honest, formReply, hi, nextBody, h]

theorem VC_bad (n : ℕ) (j : Party G3) : ((VC t T δ r n).priv j).spoiled = ∅ := by
  simp [VC, honest, formReply, show G3.corrupt = ∅ from rfl]

theorem take_halfC (c : Party G3 → ℕ) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N) {D' : Finset (Party G3)}
    {w : World G3} (hw : HalfC t T δ r c n D' w) {j : Party G3} (hj : j ∈ t.parties) (hjD : j ∉ D')
    {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)}
    (hm : Witness.after t j (LC t T δ r n) = .send m k) :
    (runAtC t T δ r n j).take w.tags (fun i => (runAtC t T δ r n j).transcript.past.length = 2 ∧ w.KeysDiffer (runAtC t T δ r n j) i)
      (VC t T δ r n).broadcast ((VC t T δ r n).priv j) = some (.inr (k (VC t T δ r n).broadcast (VC t T δ r n).broadcast.list)) := by
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runAtC_wait t T δ r hm fun h0 => first_flightC t T δ r (h0 ▸ hm)
  have ha : runAtC t T δ r n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  refine take_ok _ _ _ _ _ hwait hhead hs (fun _ => ?_) (VC_bad t T δ r n j) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runAtC_seat, VC_list t T δ r hj hm, hcalm.entry n hn j hj m k hm j]
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (by rw [hw.named _ ha])
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      exact hbn (by rw [hw.named _ hbw])
  · have hio : i ∈ t.parties := hsub (mem_of_mem_erase hi)
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := by rw [hcalm.echo n hn i hio j hj mi ki m k hmi hm]; exact mem_of_mem_erase hi
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runAtC_dg t T δ r n j).symm, ?_⟩
    dsimp only
    rw [runAtC_seat, hcalm.entry n hn i hio mi ki hmi j, VC_list t T δ r hio hmi]
end MoulinHelped.Ablation.Game
