import MoulinHelped.Witness.Runs.Lock
import MoulinHelped.Witness.Runs.Round
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

structure Calm (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ t.parties, ∃ m k, after t j (L t T δ r n) = .send m k ∧ m.spread = false ∧ m.echo ⊆ t.parties
  echo : ∀ n < N, ∀ i ∈ t.parties, ∀ j ∈ t.parties, ∀ mi ki mj kj, after t i (L t T δ r n) = .send mi ki →
    after t j (L t T δ r n) = .send mj kj → mi.echo = mj.echo
  entry : ∀ n < N, ∀ i ∈ t.parties, ∀ m k, after t i (L t T δ r n) = .send m k → ∀ j,
    (m.body (ownT T (runAt t T δ r n i))).entry j = (m.body (own' t T δ i)).entry i

theorem runAt_wait {n : ℕ} {j : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : after t j (L t T δ r n) = .send m k) (h0 : n = 0 → m = {}) :
    (runAt t T δ r n j).wait = some k ∧ (runAt t T δ r n j).log.head? = some (m, m.body (ownT T (runAt t T δ r n j))) := by
  cases n with
  | zero =>
    have hm := h0 rfl; subst hm
    simp only [after, L, replies, List.map_nil, PartySteps.after_nil] at h
    simp [runAt, h, fresh]
  | succ n =>
    simp [runAt, h]; rfl

theorem member_first (j : Party G) : ∃ k, t.plan.party t j = .send {} k := ⟨_, rfl⟩

theorem first_flight {j : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : after t j (L t T δ r 0) = .send m k) : m = {} := by
  obtain ⟨k', hk'⟩ := member_first t j
  simp only [after, L, replies, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at h
  exact h.1.symm

theorem V_list {n : ℕ} {i : Party G} (hi : i ∈ t.parties) {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : after t i (L t T δ r n) = .send m k) : (V t T δ r n).broadcast.list i = (m.body (own' t T δ i)).entry i := by
  simp [V, honest, formReply, hi, nextBody, h]

theorem V_bad (hC : G.corrupt = ∅) (n : ℕ) (j : Party G) : ((V t T δ r n).priv j).spoiled = ∅ := by
  simp [V, honest, formReply, hC]

theorem take_half (hC : G.corrupt = ∅) (c : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N) {D' : Finset (Party G)}
    {w : World G} (hw : Half t T δ r c n D' w) {j : Party G} (hj : j ∈ t.parties) (hjD : j ∉ D')
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hm : after t j (L t T δ r n) = .send m k) :
    (runAt t T δ r n j).take w.tags (fun i => (runAt t T δ r n j).transcript.past.length = 2 ∧ w.KeysDiffer (runAt t T δ r n j) i)
      (V t T δ r n).broadcast ((V t T δ r n).priv j) = some (.inr (k (V t T δ r n).broadcast (V t T δ r n).broadcast.list)) := by
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runAt_wait t T δ r hm fun h0 => first_flight t T δ r (h0 ▸ hm)
  have ha : runAt t T δ r n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  refine take_ok _ _ _ _ _ hwait hhead hs (fun _ => ?_) (V_bad t T δ r hC n j) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runAt_seat, V_list t T δ r hj hm, hcalm.entry n hn j hj m k hm j]
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (by rw [hw.named _ ha])
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      exact hbn (by rw [hw.named _ hbw])
  · have hio : i ∈ t.parties := hsub (mem_of_mem_erase hi)
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := by rw [hcalm.echo n hn i hio j hj mi ki m k hmi hm]; exact mem_of_mem_erase hi
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runAt_dg t T δ r n j).symm, ?_⟩
    dsimp only
    rw [runAt_seat, hcalm.entry n hn i hio mi ki hmi j, V_list t T δ r hio hmi]
end MoulinHelped.Witness
