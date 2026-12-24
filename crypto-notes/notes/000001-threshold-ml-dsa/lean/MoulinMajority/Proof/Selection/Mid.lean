import MoulinMajority.Proof.Selection.MidNote
import MoulinMajority.Proof.Selection.MidPost
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

def CountMid : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ →
  #L ≤ G.f ρ → #K + G.threshold ρ ≤ #(G.members ρ) → 2 * #K ≤ #(G.members ρ) - G.threshold ρ → History ρ L K n p →
  n ≤ min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 + 1 + #K

theorem count_congr {p q : Selector G} (h1 : p.blamed = q.blamed) (h2 : p.queue = q.queue) (h3 : p.suspects = q.suspects)
    (h4 : p.disputes = q.disputes) : p.count = q.count := by
  unfold Selector.count Selector.marked; rw [h1, h2, h3, h4]

def turned (p : Selector G) : Selector G := { p with wide := true, suspects := [] }

theorem pick_turn {p : Selector G} (z : Search G) (h : p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count) :
    p.pick ρ z = (turned p).pick ρ z := by
  have hp : p.prep ρ = (turned p).prep ρ := by
    unfold Selector.prep turned
    rw [if_pos (by unfold Selector.count at h; exact h), if_neg (by simp)]
  rw [pick_split, pick_split, hp]

theorem turned_inv {L : Finset (Party G)} {p : Selector G} (hI : p.Inv ρ L) : (turned p).Inv ρ L :=
  ⟨hI.named, hI.nodup, hI.pairs, hI.pairsNodup, hI.matched, hI.apart⟩
theorem turned_held {K : Finset (Party G)} {p : Selector G} (hH : p.Held ρ K) : (turned p).Held ρ K :=
  ⟨hH.queue, fun _ => rfl, hH.stuck, hH.few⟩

def Mode (ρ : ℕ) (κ n : ℕ) (p : Selector G) : Prop :=
  (p.wide = false ∧ p.suspects = [] ∧ n ≤ p.count) ∨
  (p.wide = false ∧ p.suspects ≠ [] ∧ n ≤ p.count ∧ (n ≤ κ + 1 ∨ n ≤ (clean p).count + 1)) ∨
  (p.suspects = [] ∧ (p.wide = false → G.f ρ ≤ 2 * p.blamed.length) ∧ n ≤ κ + 1 + p.count)

theorem turn_iff {p : Selector G} (ht : G.threshold ρ ≤ #(G.members ρ)) :
    min (G.f ρ : ℤ) (places G ρ) / 2 < p.count ↔ min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 < p.count := by
  have hm : min (G.f ρ : ℤ) (places G ρ) = ((min (G.f ρ) (#(G.members ρ) - G.threshold ρ) : ℕ) : ℤ) := by
    unfold places; rw [Nat.cast_min, Nat.cast_sub ht]
  rw [hm]; omega

theorem pick_mid {L K : Finset (Party G)} (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ))
    (hk : 2 * #K ≤ #(G.members ρ) - G.threshold ρ) {n : ℕ} {p : Selector G} (z : Search G) (hI : p.Inv ρ L) (hH : p.Held ρ K)
    (hm : Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) n p) :
    Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) n (p.pick ρ z).1 := by
  set κ := min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 with hκ
  have hκe : 2 * κ ≤ #(G.members ρ) - G.threshold ρ := by have := Nat.mul_div_le (min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) 2; omega
  rcases hm with ⟨hw, hs, hn⟩ | ⟨hw, hs, hn, hd⟩ | ⟨hs, hnw, hn⟩
  · have hc := count_le_bound hLK hI hH.queue (by simp [hs])
    rw [pick_flat z hLK hK hI hH (fun h => h.1 hs) (by unfold Selector.count at hc; omega)]
    exact Or.inl ⟨by simp [narrowed, hw], hs, hn⟩
  · by_cases ht : min (G.f ρ : ℤ) (places G ρ) / 2 < p.count
    · rw [pick_turn z ⟨hs, ht⟩]
      have hc := count_le_bound hLK (turned_inv hI) (turned_held hH).queue (by simp [turned])
      rw [pick_flat z hLK hK (turned_inv hI) (turned_held hH) (fun h => h.1 rfl) (by unfold Selector.count at hc; omega)]
      have hcc : (clean p).count = (turned p).count := count_congr rfl rfl rfl rfl
      refine Or.inr (Or.inr ⟨rfl, fun hw' => ?_, ?_⟩)
      · simp [narrowed, turned] at hw'; exact hw'
      · have : n ≤ κ + 1 + (turned p).count := by rw [← hcc]; omega
        exact this
    · have hc : p.count ≤ κ := by rw [turn_iff (by omega)] at ht; omega
      rw [pick_flat z hLK hK hI hH (fun h => ht h.2) (by unfold Selector.count at hc; omega)]
      exact Or.inr (Or.inl ⟨by simp [narrowed, hw], hs, hn, hd⟩)
  · have hc := count_le_bound hLK hI hH.queue (by simp [hs])
    rw [pick_flat z hLK hK hI hH (fun h => h.1 hs) (by unfold Selector.count at hc; omega)]
    refine Or.inr (Or.inr ⟨hs, fun hw' => ?_, hn⟩)
    by_cases hpw : p.wide = true
    · simp [narrowed, hpw] at hw'; exact hw'
    · exact hnw (by simpa using hpw)

theorem clean_count {p : Selector G} (hs : p.suspects = []) : (clean p).count = p.count :=
  count_congr rfl rfl (by simp [clean, hs]) rfl

theorem note_mid {L K : Finset (Party G)} (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ)
    (hL : #L ≤ G.f ρ) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hk : 2 * #K ≤ #(G.members ρ) - G.threshold ρ) {n : ℕ} {p : Selector G}
    {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool) (hI : p.Inv ρ L) (hH : p.Held ρ K)
    (hm : Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) n p) (hD : FailOn ρ z p W S) (hy : y.TrueOn ρ L K W S) :
    Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) n (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y) ∧
    (y.Nonempty → Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) (n + 1) (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)) := by
  set κ := min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 with hκ
  have hκe : 2 * κ ≤ #(G.members ρ) - G.threshold ρ := by have := Nat.mul_div_le (min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) 2; omega
  rcases hm with ⟨hw, hs, hn⟩ | ⟨hw, hs, hn, hd⟩ | ⟨hs, hnw, hn⟩
  · have hc := count_le_bound hLK hI hH.queue (by simp [hs])
    rcases note_narrow b hG hne hLK hK hI hH hw (fun h => h.1 hs) (by unfold Selector.count at hc; omega) hD hy with
      ⟨hW, hc1, hc2, hc3⟩ | ⟨hW, hXs, hc⟩
    · have hcl := hc3 hs
      rw [clean_count hs] at hcl
      by_cases hs' : (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects = []
      · exact ⟨Or.inl ⟨hW, hs', by omega⟩, fun hsome => Or.inl ⟨hW, hs', by have := hc2 hsome; omega⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨hW, hs', by omega, Or.inr (by omega)⟩),
          fun hsome => Or.inr (Or.inl ⟨hW, hs', by have := hc2 hsome; omega, Or.inr (by omega)⟩)⟩
    · have := hc hs
      exact ⟨Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, by omega⟩),
        fun _ => Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, by omega⟩)⟩
  · by_cases ht : min (G.f ρ : ℤ) (places G ρ) / 2 < p.count
    · have hD' : FailOn ρ z (turned p) W S := by unfold FailOn at hD ⊢; rw [← pick_turn z ⟨hs, ht⟩]; exact hD
      rw [pick_turn z ⟨hs, ht⟩]
      have hc := count_le_bound hLK (turned_inv hI) (turned_held hH).queue (by simp [turned])
      obtain ⟨hs', hnw', hc1, hc2⟩ := note_post b hG hne hLK hKon hL hK (turned_inv hI) (turned_held hH) rfl
        (fun h => by simp [turned] at h) (by unfold Selector.count at hc; omega) hD' hy
      have hcc : (clean p).count = (turned p).count := count_congr rfl rfl rfl rfl
      exact ⟨Or.inr (Or.inr ⟨hs', hnw', by omega⟩), fun hsome => Or.inr (Or.inr ⟨hs', hnw', by have := hc2 hsome; omega⟩)⟩
    · have hc : p.count ≤ κ := by rw [turn_iff (by omega)] at ht; omega
      rcases note_narrow b hG hne hLK hK hI hH hw (fun h => ht h.2) (by unfold Selector.count at hc; omega) hD hy with
        ⟨hW, hc1, hc2, -⟩ | ⟨hW, hXs, -⟩
      · by_cases hs' : (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects = []
        · exact ⟨Or.inl ⟨hW, hs', by omega⟩, fun hsome => Or.inl ⟨hW, hs', by have := hc2 hsome; omega⟩⟩
        · exact ⟨Or.inr (Or.inl ⟨hW, hs', by omega, Or.inl (by omega)⟩),
            fun hsome => Or.inr (Or.inl ⟨hW, hs', by have := hc2 hsome; omega, Or.inl (by omega)⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, by omega⟩),
          fun _ => Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, by omega⟩)⟩
  · have hc := count_le_bound hLK hI hH.queue (by simp [hs])
    obtain ⟨hs', hnw', hc1, hc2⟩ := note_post b hG hne hLK hKon hL hK hI hH hs hnw
      (by unfold Selector.count at hc; omega) hD hy
    exact ⟨Or.inr (Or.inr ⟨hs', hnw', by omega⟩), fun hsome => Or.inr (Or.inr ⟨hs', hnw', by have := hc2 hsome; omega⟩)⟩

theorem life_mid {L K : Finset (Party G)} (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ)
    (hL : #L ≤ G.f ρ) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hk : 2 * #K ≤ #(G.members ρ) - G.threshold ρ) {n : ℕ} {p : Selector G}
    (h : History ρ L K n p) : Mode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) n p := by
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  induction h with
  | start => exact Or.inl ⟨rfl, rfl, Nat.zero_le _⟩
  | picks z hl ih =>
    exact pick_mid hLK hK hk z (life_inv hG hLon (life_univ hl)) (life_held wideNames hG hne hLK hKon hL hK hl) ih
  | signs _ ih => exact ih
  | @chance m q S z hl hS ih =>
    have hI := life_inv hG hLon (life_univ hl)
    exact (note_mid hG hne hLK hKon hL hK hk (q.pick ρ z).1.failed hI
      (life_held wideNames hG hne hLK hKon hL hK hl) ih (drawn_on hS (List.prefix_refl _) (pick_allowed hI hS).2) found_empty_true).1
  | @fails m q W S y z b hl hW hWS hSA hy ih =>
    exact (note_mid hG hne hLK hKon hL hK hk b (life_inv hG hLon (life_univ hl))
      (life_held wideNames hG hne hLK hKon hL hK hl) ih (drawn_on hW hWS hSA) hy.on.1).2 hy.on.2

theorem countMid : CountMid := by
  intro G ρ L K n p hG hne hLK hKon hL hK hk hlife
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  have hI := life_inv hG hLon (life_univ hlife)
  have hH := life_held wideNames hG hne hLK hKon hL hK hlife
  have hcl : (clean p).count ≤ #K :=
    count_le_bound hLK (p := clean p) ⟨hI.named, hI.nodup, hI.pairs, hI.pairsNodup, hI.matched, hI.apart⟩ hH.queue
      (by simp [clean])
  rcases life_mid hG hne hLK hKon hL hK hk hlife with ⟨-, hs, hn⟩ | ⟨-, -, hn, hd⟩ | ⟨hs, -, hn⟩
  · have := count_le_bound hLK hI hH.queue (by simp [hs]); omega
  · omega
  · have := count_le_bound hLK hI hH.queue (by simp [hs]); omega
end MoulinMajority.Bound
