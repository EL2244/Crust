import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Witness.Runs.Half
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def hon : Finset (Party G) := t.parties \ G.corrupt

structure HalfC (c : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (w : World G) : Prop where
  runs : ∀ j ∈ hon t, w.runs[c j]? = some (runAt t T δ r (if j ∈ D' then n + 1 else n) j)
  named : ∀ b ∈ w.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = none
  tags : ∀ i ∈ hon t, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, after t i (L t T δ r m) = .send s k → i ∈ s.echo →
    (i, D t T δ r m, (s.body (ownT T (runAt t T δ r m i))).entry) ∈ w.tags

structure CalmC (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ hon t, ∃ m k, after t j (L t T δ r n) = .send m k ∧ m.spread = false ∧ m.echo ⊆ t.parties
  echo : ∀ n < N, ∀ i ∈ hon t, ∀ j ∈ hon t, ∀ mi ki mj kj, after t i (L t T δ r n) = .send mi ki →
    after t j (L t T δ r n) = .send mj kj → mi.echo = mj.echo
  entry : ∀ n < N, ∀ i ∈ hon t, ∀ m k, after t i (L t T δ r n) = .send m k → ∀ j,
    (m.body (ownT T (runAt t T δ r n i))).entry j = (m.body (own' t T δ i)).entry i

theorem V_bad' (n : ℕ) (j : Party G) : ((V t T δ r n).priv j).spoiled = ∅ := by
  simp [V, honest, formReply]

theorem take_halfC (c : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N) {D' : Finset (Party G)}
    {w : World G} (hw : HalfC t T δ r c n D' w) {j : Party G} (hj : j ∈ hon t) (hjD : j ∉ D')
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hm : after t j (L t T δ r n) = .send m k) :
    (runAt t T δ r n j).take w.tags (fun i => (runAt t T δ r n j).transcript.past.length = 2 ∧ w.KeysDiffer (runAt t T δ r n j) i)
      (V t T δ r n).broadcast ((V t T δ r n).priv j) = some (.inr (k (V t T δ r n).broadcast (V t T δ r n).broadcast.list)) := by
  have hjo : j ∈ t.parties := (mem_sdiff.1 hj).1
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runAt_wait t T δ r hm fun h0 => first_flight t T δ r (h0 ▸ hm)
  have ha : runAt t T δ r n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  have hjC : j ∉ G.corrupt := (mem_sdiff.1 hj).2
  refine take_ok _ _ _ _ _ hwait hhead hs (fun _ => ?_) (V_bad' t T δ r n j) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runAt_seat, V_list t T δ r hjo hm, hcalm.entry n hn j hj m k hm j]
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (hw.named _ ha i hiC)
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      rw [runAt_seat] at hbn
      exact hbn (hw.named b hbw j hjC)
  · have hio : i ∈ hon t := mem_sdiff.2 ⟨hsub (mem_of_mem_erase hi), hiC⟩
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := by rw [hcalm.echo n hn i hio j hj mi ki m k hmi hm]; exact mem_of_mem_erase hi
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runAt_dg t T δ r n j).symm, ?_⟩
    dsimp only
    rw [runAt_seat, hcalm.entry n hn i hio mi ki hmi j, V_list t T δ r (mem_sdiff.1 hio).1 hmi]
end MoulinHelped.Witness
