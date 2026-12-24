import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem passedAfter_idem (P : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : passedAfter (passedAfter P I) I = passedAfter P I := by
  unfold passedAfter; split
  · simp [*]
  · simp [List.lookup_append, *]

def Enters (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) : List (Party G) → State G → State G → Prop
  | [], s, s' => s' = s
  | j :: l, s, s' => ∃ y ∈ (fixed g (State.enter realHooks (entryAt t T δ r P n j (κ j)) s)).support, Enters P n κ l y.2 s'

theorem entryAt_idem (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (j : Party G) (κ : PrepResult G) :
    entryAt t T δ r (passedAfter P (rid₀ t T δ r)) n j κ = entryAt t T δ r P n j κ := by
  simp only [entryAt, passedAfter_idem]

theorem enters_congr {P P' : List (SessionId G × (Party G → OutputShares))} {n : ℕ} {κ : Party G → PrepResult G}
    (h : ∀ j κ, entryAt t T δ r P n j κ = entryAt t T δ r P' n j κ) :
    ∀ (l : List (Party G)) (s s' : State G), Enters g t T δ r P n κ l s s' → Enters g t T δ r P' n κ l s s'
  | [], _, _, he => he
  | j :: l, s, s', ⟨y, hy, he⟩ => ⟨y, by rw [← h]; exact hy, enters_congr h l _ _ he⟩

theorem round_pass (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ t.parties ∧ j ∉ D') → Half t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', Path Task.plan g (w, (s, b)) xs (w', (s', b)) ∧ Half t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_pass g t T δ r (s, b) hC c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : Path Task.plan g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags'⟩ := round_pass hP hδ hC c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', Path.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
end MoulinMajority.Witness
