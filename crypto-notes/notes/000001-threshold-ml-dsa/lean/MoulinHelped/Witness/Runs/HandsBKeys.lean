import MoulinHelped.Witness.Runs.HandsBLate
import MoulinHelped.Witness.Runs.KeyValTop2
import MoulinHelped.Witness.Runs.WalkFirst
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem key_early_on (planned : Planned) (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok)
    (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (hnonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ))
    (haud : (r 2).audited = ∅) (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hgood : ProgramSure t (own' t T δ)) :
    ∃ N κ, KeyEarlyOn ρ T δ r N fun _ => κ := by
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨N, κ, h1, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r
    (by rw [haud, htr]; exact ⟨rfl, empty_subset _⟩) hb hgood
  subst htm
  exact ⟨N, κ, KeyEarlyOn.of hC hδ h1 (fun j hj => hd j hj) (fun n hn j hj κ' => hmin n hn j hj κ') hnonce⟩

theorem KeyLateOn.of {g : Oracles} {ρ : ℕ} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N : ℕ}
    {κ : Party G → PrepResult G} {wd : Party G → Vals} {key : KeyInfo} (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (hnf : ∀ n < 9, ∀ j ∈ G.members ρ, lq g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) n j ≠ .fail)
    (hstore : ∀ j ∈ G.members ρ, ∃ m ≤ 9, ∃ sh, Ask.store key sh ∈
      (lateAt g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) m j).1)
    (hrep : ∀ j ∈ G.members ρ, ∃ m ≤ 9, Ask.report key ∈
      (lateAt g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) m j).1)
    (hhome : key.committee = ρ) : KeyLateOn g ρ T δ r N κ wd 9 key :=
  ⟨hwd, lcalm_key (.keygen ρ) g _ _ 9 (fun n hn j hj => fly_of_nofail (.keygen ρ) g _ _ _ hn j (hnf n hn j hj))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_key (.keygen ρ) g _ _ _ n i j hi hj), hstore, hrep, hhome⟩

def HandNoFail (g : Oracles) (key : KeyInfo) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2))
    (κ : Party (trio 2) → PrepResult (trio 2)) (w : World (trio 2)) (s : State (trio 2)) : Prop :=
  ∀ n < 6, ∀ j ∈ (trio 2).members 1, lqS g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
    (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) n j ≠ .fail

theorem hands_nofail (hP : Pins)
    (hk : ∃ (g : Oracles) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (N : ℕ)
      (κ : Party (trio 2) → PrepResult (trio 2)) (wd : Party (trio 2) → Vals) (M : ℕ) (key : KeyInfo),
      KeyEarlyOn 0 T δ r N κ ∧ KeyLateOn g 0 T δ r N κ wd M key)
    (hh : ∀ g key xs w s, KeysAt2 g key xs w s → ∃ (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)),
      (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
      (∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) ∧
      ∀ κ : Party (trio 2) → PrepResult (trio 2), (∀ j, after (th key) j (L (th key) T δ r 3) = .done (κ j)) →
        HandNoFail g key T δ r κ w s) : Hands :=
  hands_values hP hk fun g key xs w s hks => by
    obtain ⟨T, δ, r, hδ, hr, hnf⟩ := hh g key xs w s hks
    exact ⟨T, δ, r, hδ, hr, fun κ hκ => hand_late_of (hnf κ hκ)⟩
end MoulinHelped.Witness
