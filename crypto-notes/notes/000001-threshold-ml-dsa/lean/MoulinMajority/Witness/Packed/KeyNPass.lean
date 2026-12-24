import MoulinMajority.Witness.Packed.KeyNEarly
import MoulinMajority.Witness.Runs.CorruptPass
import MoulinMajority.Witness.Runs.CorruptStart
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open MoulinMajority.Witness (Pins hon CalmC HalfC V L runAt numberedC entryAt passedAfter rid₀ NoWave)
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem round_passCN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, Witness.after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', PathW g (w, (s, b)) xs (w', (s', b)) ∧ HalfC t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, PathW.nil g _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : PathW g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      PathW.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags'⟩ := round_passCN hP hδ c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', PathW.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]

theorem early_cutN (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, Witness.after t j (L t T δ r N) = .done (κ j)) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (GameState.init.2, false) = true) (hnb : #(hon t) ≤ G.maxRuns) (hcap : 0 < t.cap.2)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(hon t))
    (he : Enters g t T δ r [] (N - 1) κ ((hon t).sort (· ≤ ·)) GameState.init.2 s') :
    ∃ (z y : Play G) (x : Move G) (ys : List (Move G)) (w' : World G) (j : Party G), (∃ xs, PathW g Play.init xs z) ∧
      PathW g z [x] y ∧ PathW g y ys (w', (s', false)) ∧ z.1.committed = [] ∧ y.1.committed = [(rid₀ t T δ r, 0)] ∧ j ∈ hon t ∧
      HalfC t T δ r (numberedC t 0) (N - 1) {j} y.1 ∧ y.1.runs.length = #(hon t) ∧
      HalfC t T δ r (numberedC t 0) (N - 1) (hon t) w' ∧ w'.runs.length = #(hon t) ∧ w'.committed = [(rid₀ t T δ r, 0)] := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := startsCN g t T δ r pins hδ ht (GameState.init.2, false) hs ((hon t).sort (· ≤ ·))
    World.empty (sort_nodup _ _) hsort (by rw [length_sort]; simpa [World.empty] using hnb)
    (fun j _ _ => by simpa [World.empty] using hcap)
  have hlen₁ : w₁.runs.length = #(hon t) := by rw [hr₁]; simp [World.empty]
  have hw₁ : HalfC t T δ r (numberedC t 0) 0 ∅ w₁ :=
    first_halfC t T δ r World.empty w₁ hr₁ (by simp [World.empty]) (by rw [htb₁]; simp [World.empty])
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsCN g t T δ r pins hδ (numberedC t 0) (numberedC_inj t _) hne
    hcalm (GameState.init.2, false) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  have hN1 : N - 1 + 1 = N := by omega
  have hpa₂ : w₂.committed = [] := by rw [hq₂, hpa₁]; rfl
  have hnd := sort_nodup (hon t) (· ≤ ·)
  have hall := sort_toFinset (hon t) (· ≤ ·)
  generalize (hon t).sort (· ≤ ·) = l at he hsort hnd hall
  rcases l with _ | ⟨j, l⟩
  · exact absurd hall.symm (by simpa using hne.ne_empty)
  have hj := hsort j List.mem_cons_self
  obtain ⟨y, hy, he'⟩ := he
  obtain ⟨w₃, hst, hw₃, hl₃, hq₃, -⟩ := step_passC g t T δ r (GameState.init.2, false) (numberedC t 0) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm (by simpa using hw₂) hj (notMem_empty _) (fun h => absurd h (by omega))
    (by rw [hN1]; exact hdone j hj) y (by rw [hpa₂]; exact hy)
  have hq : w₃.committed = [(rid₀ t T δ r, 0)] := by rw [hq₃, hpa₂]; simp [passedAfter]
  obtain ⟨xs₄, w₄, hp₄, hw₄, hl₄, hq₄, hq₄', -⟩ := round_passCN g t T δ r pins hδ (numberedC t 0) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ false l (insert j ∅) w₃ y.2 s' (List.nodup_cons.1 hnd).2
    (fun i hi => ⟨hsort i (List.mem_cons_of_mem _ hi), by
      simp only [insert_empty_eq, mem_singleton]; rintro rfl; exact (List.nodup_cons.1 hnd).1 hi⟩) hw₃
    (fun h => absurd h (by omega)) (fun i hi => by rw [hN1]; exact hdone i (hsort i (List.mem_cons_of_mem _ hi)))
    (by rw [hq₃, hpa₂]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ _ j κ).symm) l _ _ he')
  refine ⟨(w₂, (GameState.init.2, false)), (w₃, (y.2, false)), _, xs₄, w₄, j, ⟨_, PathW.append g hp₁ hp₂⟩,
    PathW.single g (pins G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst), hp₄, hpa₂, hq, hj,
    by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_, by rw [hl₄, hl₃, hl₂, hlen₁], ?_⟩
  · have e : insert j ∅ ∪ l.toFinset = hon t := by rw [← hall]; ext i; simp
    rwa [e] at hw₄
  · by_cases hl : l = []
    · rw [hq₄' hl, hq]
    · rw [hq₄ hl, hq]; simp [passedAfter]
end MoulinMajority.Packed.Wit
