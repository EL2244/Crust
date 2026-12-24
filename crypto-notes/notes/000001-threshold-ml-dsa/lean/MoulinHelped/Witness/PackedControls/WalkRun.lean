import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.PackedControls.WalkPlan
import MoulinHelped.Witness.Runs.Round
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} (C : Copy) (ρ : Task G → Plan) (t : Task G) (T : Table G) (γ : ℕ → Broadcast G)
  (p : ℕ → Party G → Private G) (v : Party G → ℕ → Pair)

def LW (n : ℕ) : List (Broadcast G) := (List.range' 1 n).map γ
def afterW (j : Party G) (l : List (Broadcast G)) : PreCommit G (PrepResult G) := (C.mem (ρ t) t j).after (l.map fun r => (r, r.list))
def num (j : Party G) : ℕ := (hon t).idxOf j

theorem LW_succ (n : ℕ) : LW γ (n + 1) = LW γ n ++ [γ (n + 1)] := by
  simp only [LW, List.range'_concat, List.map_append, List.map_cons, List.map_nil, one_mul, Nat.add_comm 1 n]
theorem LW_length (n : ℕ) : (LW γ n).length = n := by simp [LW]
theorem gotsTo_eq (n : ℕ) : gotsTo γ n = (LW γ n).map fun r => (r, r.list) := by
  simp only [gotsTo, LW, List.map_map]; rfl
theorem afterW_succ (j : Party G) (n : ℕ) :
    afterW C ρ t j (LW γ (n + 1)) = (afterW C ρ t j (LW γ n)).after [(γ (n + 1), (γ (n + 1)).list)] := by
  simp only [afterW, LW_succ, List.map_append, List.map_cons, List.map_nil, PartySteps.after_append]
theorem runC_seat (n : ℕ) (j : Party G) : (runC C ρ t T γ p v n j).party = j := by
  induction n with
  | zero => simp only [runC]; split <;> rfl
  | succ n ih => simp only [runC]; split <;> simp [Witness.heard, ih]
theorem runC_dg (n : ℕ) (j : Party G) : (runC C ρ t T γ p v n j).transcript = ⟨t, (LW γ n).reverse⟩ := by
  induction n with
  | zero => simp only [runC, LW]; split <;> rfl
  | succ n ih => simp only [runC]; split <;> simp [Witness.heard, ih, LW_succ]

theorem mem_hon {j : Party G} : j ∈ hon t ↔ j ∈ t.parties \ G.corrupt := by simp [hon]

theorem runC_wait {n : ℕ} {j : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : afterW C ρ t j (LW γ n) = .send m k) (h0 : n = 0 → m = {}) :
    (runC C ρ t T γ p v n j).wait = some k ∧
      (runC C ρ t T γ p v n j).log.head? = some (m, m.body (ownT T (runC C ρ t T γ p v n j))) := by
  cases n with
  | zero =>
    have hm := h0 rfl; subst hm
    simp only [afterW, LW, List.range'_zero, List.map_nil, PartySteps.after_nil] at h
    simp [runC, h, fresh]
  | succ n =>
    have h' : (C.mem (ρ t) t j).after (gotsTo γ (n + 1)) = .send m k := by rw [gotsTo_eq]; exact h
    simp [runC, h']; rfl

structure HonestP : Prop where
  bad : ∀ n j, (p n j).spoiled = ∅
  named : ∀ n j i, i ∉ G.corrupt → (p n j).named i = none

structure Half (n : ℕ) (D' : Finset (Party G)) (w : World G) : Prop where
  runs : ∀ j ∈ hon t, w.runs[num t j]? = some (runC C ρ t T γ p v (if j ∈ D' then n + 1 else n) j)
  len : w.runs.length = (hon t).length
  named : ∀ b ∈ w.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (ridC t γ) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables = []
  tags : ∀ i ∈ hon t, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, afterW C ρ t i (LW γ m) = .send s k → i ∈ s.echo →
    (i, (⟨t, (LW γ m).reverse⟩ : Transcript G), (s.body (ownT T (runC C ρ t T γ p v m i))).entry) ∈ w.tags
  tables1 : (1 ≤ n ∨ D'.Nonempty) → w.tables = [(ridC t γ, T)]

structure Calm (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ hon t, ∃ m k, afterW C ρ t j (LW γ n) = .send m k ∧ m.spread = false ∧ m.echo ⊆ t.parties
  first : ∀ j ∈ hon t, ∀ m k, afterW C ρ t j (LW γ 0) = .send m k → m = {}
  echo : ∀ n < N, ∀ i ∈ hon t, ∀ j ∈ hon t, ∀ mi ki mj kj, afterW C ρ t i (LW γ n) = .send mi ki →
    afterW C ρ t j (LW γ n) = .send mj kj → i ∈ mj.echo → i ∈ mi.echo
  entry : ∀ n < N, ∀ i ∈ hon t, ∀ m k, afterW C ρ t i (LW γ n) = .send m k → (m.lists ∨ m.echo.Nonempty) → ∀ j,
    (m.body (ownT T (runC C ρ t T γ p v n i))).entry j = (γ (n + 1)).list i

variable {C ρ t T γ p v}
theorem take_half (hv : HonestP p) {N n : ℕ} (hn : n < N) (hcalm : Calm C ρ t T γ p v N)
    {D' : Finset (Party G)} {w : World G} (hw : Half C ρ t T γ p v n D' w) {j : Party G} (hj : j ∈ hon t) (hjD : j ∉ D')
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hm : afterW C ρ t j (LW γ n) = .send m k) :
    (runC C ρ t T γ p v n j).take w.tags (fun i => (runC C ρ t T γ p v n j).transcript.past.length = 2 ∧ w.KeysDiffer (runC C ρ t T γ p v n j) i)
      (γ (n + 1)) (p (n + 1) j) = some (.inr (k (γ (n + 1)) (γ (n + 1)).list)) := by
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runC_wait C ρ t T γ p v hm fun h0 => hcalm.first j hj m k (h0 ▸ hm)
  have ha : runC C ρ t T γ p v n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  have hjC : j ∉ G.corrupt := (mem_sdiff.1 ((mem_hon t).1 hj)).2
  refine take_ok _ _ _ _ _ hwait hhead hs (fun hl => ?_) (hv.bad _ j) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runC_seat, hcalm.entry n hn j hj m k hm (.inl hl) j]
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (hw.named _ ha i hiC)
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      rw [runC_seat] at hbn
      exact hbn (hw.named b hbw j hjC)
  · have hio : i ∈ hon t := (mem_hon t).2 (mem_sdiff.2 ⟨hsub (mem_of_mem_erase hi), hiC⟩)
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := hcalm.echo n hn i hio j hj mi ki m k hmi hm (mem_of_mem_erase hi)
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runC_dg C ρ t T γ p v n j).symm, ?_⟩
    dsimp only
    rw [runC_seat, hcalm.entry n hn i hio mi ki hmi (.inr ⟨i, hie⟩) j]
end MoulinHelped.Packed.Ablation.Walk
