import MoulinMajority.Proof.Selection.SkewPost
import MoulinMajority.Proof.Selection.SkewSteps
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem regAcc_mono {K : Finset (Party G)} {p : Selector G} {r r' : ℕ} (hr : r' ≤ r) (h : RegAcc ρ K r p) :
    RegAcc ρ K r' p := by
  rcases h with ⟨h1, h2⟩ | ⟨D, fam, hl, h2⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨D, fam, hl, by omega⟩

theorem hreg_of {L K : Finset (Party G)} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hnm : ({ (p.pick ρ z).1 with failed := b } : Selector G).blamed = p.blamed) (hWS : ∀ i ∈ W, i ∈ S)
    (hSn : ∀ i ∈ S, i ∉ p.blamed) (hy : y.TrueOn ρ L K W S) (hF : p.Few ρ) (hsome : y.Nonempty)
    (hno : ∀ v, (noteJ ρ { (p.pick ρ z).1 with failed := b } W y).2 = some v →
      p.blamed.length < (noteJ ρ { (p.pick ρ z).1 with failed := b } W y).1.length) :
    p.blamed.length < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).blamed.length ∨ y.blamed ≠ [] ∨
      y.disputes ≠ [] ∨ y.silent ≠ [] := by
  set p1 : Selector G := { (p.pick ρ z).1 with failed := b }
  have hN : (Selector.note ρ p1 W y).blamed = (noteJ ρ p1 W y).1 := (note_fields ρ p1 W y).1
  rcases hsome with hn | hp | hs | hm
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr hs))
  · left
    rw [hN]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
    cases hv : (noteJ ρ p1 W y).2 with
    | some v => exact hno v hv
    | none =>
      obtain ⟨l, hl, -, -, hl0⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) (pick_few z hF)
        fun e he => (hy.2.1 e he).2.1
      by_contra hng
      have hl' : l = [] := by
        rw [hl, hnm, List.length_append] at hng; exact List.eq_nil_of_length_eq_zero (by omega)
      have hnn := hl0 hl'
      have := noteJ_none p1 W y hx hv (by rw [hl, hl', hnn, List.append_nil])
      have hSf : W.filter (· ∉ noteNamed ρ p1 y) = W := List.filter_eq_self.2 fun i hi => by
        rw [hnn, hnm]; simpa using hSn i (hWS i hi)
      rw [hSf, (hy.2.2.2 x hx).2] at this; simp at this

theorem count_le_after {p p' : Selector G} {l sil ex : List (Party G)} {r : List (Finset (Party G))}
    (hN : p'.blamed = p.blamed ++ l) (hQ : p'.queue = p.queue ++ sil) (hX : p'.suspects = p.suspects ++ ex)
    (hP : p'.disputes = p.disputes ++ r) (h2 : ∀ e ∈ p.disputes, #e ≤ 2) : p.count ≤ p'.count := by
  have hm := marked_after hN hQ hX
  have := count_not_fall p.disputes r p.marked (l ++ sil ++ ex).toFinset h2
  unfold Selector.count; rw [hm, hP]; exact this

theorem post_step {L K : Finset (Party G)} {q : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hsk : #(G.members ρ) - G.threshold ρ < 2 * #K) (hR : RegStep) (hI : q.Inv ρ L)
    (hH : q.Held ρ K) (hs : q.suspects = []) (hw : (q.prep ρ).wide = true ∨ G.f ρ ≤ 2 * q.blamed.length) {r : ℕ}
    (hr : RegAcc ρ K r q) (hD : FailOn ρ z q W S) (hy : y.TrueOn ρ L K W S) :
    (Selector.note ρ { (q.pick ρ z).1 with failed := b } W y).suspects = [] ∧
    ((Selector.note ρ { (q.pick ρ z).1 with failed := b } W y).wide = false →
      G.f ρ ≤ 2 * (Selector.note ρ { (q.pick ρ z).1 with failed := b } W y).blamed.length) ∧
    RegAcc ρ K r (Selector.note ρ { (q.pick ρ z).1 with failed := b } W y) ∧
    (y.Nonempty → RegAcc ρ K (r + 1) (Selector.note ρ { (q.pick ρ z).1 with failed := b } W y)) := by
  have hPI := pickInv G ρ L q z hI
  have hPk : Picked ρ (q.pick ρ z).1 S := (hD.picked hI)
  have hnm : (q.pick ρ z).1.blamed = q.blamed := hPI.2.2.1
  have hSn : ∀ i ∈ S, i ∉ q.blamed := fun i hi => hnm ▸ (hPk.2.1 i hi).2
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  obtain ⟨f1, f2, f3, f4⟩ := pick_fields (ρ := ρ) q z
  have hprep : q.prep ρ = narrowed ρ q := prep_eq fun h => h.1 hs
  set p1 : Selector G := { (q.pick ρ z).1 with failed := b } with hp1
  have hname : ∀ v, (noteJ ρ p1 W y).2 = some v → p1.blamed.length < (noteJ ρ p1 W y).1.length := by
    intro v hv
    obtain ⟨x, k, hx, -, -⟩ := noteJ_value p1 W y hv
    have hJ : noteJ ρ p1 W y = blameByDecoding ρ p1 W x (W.length + 1) (noteNamed ρ p1 y) := by simp [noteJ, hx]
    rcases post_key b hG hne hLK hKon hL hK hI hH hD.1 hy hw hx (noteNamed ρ p1 y) ⟨_, by rw [← hnm]; rfl⟩ with h | h
    · rw [← hJ] at h; rw [h] at hv; simp at hv
    · rw [← hJ] at h; rw [show p1.blamed = q.blamed from hnm]; exact h
  obtain ⟨hQ, hXs, hW⟩ := note_when_names p1 W y hname
  obtain ⟨R0, R1, R2⟩ := hR G ρ L K q z W S y b r hG hne hLK hKon hL hK hsk hI hH hs hr hD hy
  have hs' : (Selector.note ρ p1 W y).suspects = [] := by
    rw [hXs]; show (q.pick ρ z).1.suspects = []; rw [f4, hprep]; exact hs
  have hcl : ∀ {r' : ℕ}, RegAcc ρ K r' (clean (Selector.note ρ p1 W y)) → RegAcc ρ K r' (Selector.note ρ p1 W y) :=
    fun h => regAcc_congr (p := clean _) rfl rfl (by simp [clean, hs']) rfl h
  refine ⟨hs', fun hw' => ?_, hcl R1, fun hsome => hcl (R2 (hreg_of b hnm hWS hSn hy hH.few hsome fun v hv => by
    have := hname v hv; rwa [show p1.blamed = q.blamed from hnm] at this))⟩
  rw [hW] at hw'
  have hw2 : (q.prep ρ).wide = false := by rw [← f3]; exact hw'
  have hf := hw.resolve_left (by simp [hw2])
  have e : (Selector.note ρ p1 W y).blamed = (noteJ ρ p1 W y).1 := (note_fields ρ p1 W y).1
  obtain ⟨l, hl, -, -, -⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) (pick_few z hH.few)
    fun e he => (hy.2.1 e he).2.1
  rw [e, hl, List.length_append, show p1.blamed = q.blamed from hnm]
  omega

theorem note_skew {L K : Finset (Party G)} (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ)
    (hL : #L ≤ G.f ρ) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hk : min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 < #K)
    (hsk : #(G.members ρ) - G.threshold ρ < 2 * #K) {n : ℕ} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G}
    (b : Bool) (hR : RegStep) (hI : p.Inv ρ L) (hH : p.Held ρ K) (hm : SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K n p)
    (hD : FailOn ρ z p W S) (hy : y.TrueOn ρ L K W S) :
    SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K n (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y) ∧
    (y.Nonempty → SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K (n + 1)
      (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)) := by
  set κ := min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 with hκ
  have hκe : 2 * κ ≤ #(G.members ρ) - G.threshold ρ := by have := Nat.mul_div_le (min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) 2; omega
  have hb := roster_bounds hG hne
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  have hPI := pickInv G ρ L p z hI
  have hPk : Picked ρ (p.pick ρ z).1 S := (hD.picked hI)
  have hnm : (p.pick ρ z).1.blamed = p.blamed := hPI.2.2.1
  have hpp : (p.pick ρ z).1.disputes = p.disputes := hPI.2.2.2
  have hSn : ∀ i ∈ S, i ∉ p.blamed := fun i hi => hnm ▸ (hPk.2.1 i hi).2
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  obtain ⟨-, -, hqS⟩ := pickSome G ρ L K p hG hne hLK hKon hL hK hI hH z
  obtain ⟨f1, f2, f3, f4⟩ := pick_fields (ρ := ρ) p z
  set p1 : Selector G := { (p.pick ρ z).1 with failed := b } with hp1
  set p' := Selector.note ρ p1 W y with hp'
  have hq1 : p1.queue = p.queue := by rw [hp1]; show (p.pick ρ z).1.queue = p.queue; rw [f1, prep_queue]
  obtain ⟨l, hl, hlS, -, hl0⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) (pick_few z hH.few)
    fun e he => (hy.2.1 e he).2.1
  have hN : p'.blamed = p.blamed ++ l := by
    have e : p'.blamed = (noteJ ρ p1 W y).1 := (note_fields ρ p1 W y).1
    rw [e, hl]; rw [show p1.blamed = p.blamed from hnm]
  obtain ⟨r, hr, hry⟩ := foldl_addNew_append y.disputes p1.disputes
  have hP : p'.disputes = p.disputes ++ r := by rw [hp', (note_fields ρ p1 W y).2.1, hr]; rw [show p1.disputes = p.disputes from hpp]
  have hfq : p.queue.filter (· ∉ y.silent) = p.queue := List.filter_eq_self.2 fun i hi => by
    have : i ∉ y.silent := fun hs' => hqS i hi (hD.2.2.subset (hy.2.2.1.2 i hs').1)
    simpa using this
  have h2 : ∀ e ∈ p.disputes, #e ≤ 2 := fun e he => (hI.pairs e he).1.le
  have hcl : ∀ {q : Selector G} {r' : ℕ}, q.suspects = [] → RegAcc ρ K r' (clean q) → RegAcc ρ K r' q :=
    fun hq h => regAcc_congr (p := clean _) rfl rfl (by simp [clean, hq]) rfl h
  have hcnt : ∀ {ex : List (Party G)}, p'.queue = p.queue ++ y.silent → p'.suspects = p.suspects ++ ex →
      p.count ≤ p'.count := fun hQ hX => count_le_after hN hQ hX hP h2
  rcases hm with ⟨hw, hs, hn, hr⟩ | ⟨hw, hs, hd⟩ | ⟨hs, hnw, n0, hn0, hn0n, hr⟩
  ·
    have hprep : p.prep ρ = narrowed ρ p := prep_eq fun h => h.1 hs
    have hw1 : p1.wide = false := by show (p.pick ρ z).1.wide = false; rw [f3, hprep]; simp [narrowed, hw]
    have hs1 : p1.suspects = [] := by show (p.pick ρ z).1.suspects = []; rw [f4, hprep]; exact hs
    obtain ⟨R0, R1, R2⟩ := hR G ρ L K p z W S y b n hG hne hLK hKon hL hK hsk hI hH hs hr hD hy
    obtain ⟨hQ, hcases⟩ := note_shape2 (ρ := ρ) p1 W y hw1
    have hQ' : p'.queue = p.queue ++ y.silent := by rw [hp', hQ, hq1, hfq]
    rcases hcases with ⟨ex, hXs, hW, hex1, hex2⟩ | ⟨hXs, hW⟩
    · have hXs' : p'.suspects = p.suspects ++ ex := by rw [hp', hXs, hs1, hs]
      have hc1 := hcnt hQ' hXs'
      have hstrict : p.count ≤ κ → y.Nonempty → p.count < p'.count := fun hc hsome => by
        have hc' := count_le_bound hLK hI hH.queue (by simp [hs])
        rcases note_narrow b hG hne hLK hK hI hH hw (fun h => h.1 hs) (by unfold Selector.count at hc; omega) hD hy with
          ⟨-, -, g2, -⟩ | ⟨g1, -, -⟩
        · exact g2 hsome
        · exfalso; rw [← hp1, ← hp'] at g1; rw [hW] at g1; simp at g1
      by_cases hex : ex = []
      · have hs' : p'.suspects = [] := by rw [hXs', hs, hex]; rfl
        have hcl : ∀ {r' : ℕ}, RegAcc ρ K r' (clean p') → RegAcc ρ K r' p' :=
          fun h => regAcc_congr (p := clean _) rfl rfl (by simp [clean, hs']) rfl h
        have hno : ∀ v, (noteJ ρ p1 W y).2 = some v → p.blamed.length < (noteJ ρ p1 W y).1.length := by
          intro v hv; by_contra hng
          obtain ⟨c, -, hexv⟩ := hex2 v hv (by rwa [show p1.blamed = p.blamed from hnm])
          have hl' : l = [] := by
            rw [hl, show p1.blamed = p.blamed from hnm, List.length_append] at hng
            exact List.eq_nil_of_length_eq_zero (by omega)
          obtain ⟨-, -, -, -, hfit⟩ := noteJ_value p1 W y hv
          have hSf : W.filter (· ∉ (noteJ ρ p1 W y).1) = W := List.filter_eq_self.2 fun i hi => by
            rw [hl, hl', List.append_nil, show p1.blamed = p.blamed from hnm]; simpa using hSn i (hWS i hi)
          rw [hSf] at hfit
          exact off_ne_nil hfit c (by rw [← hexv, hex])
        refine ⟨Or.inl ⟨hW, hs', by omega, hcl R1⟩, fun hsome => Or.inl ⟨hW, hs', ?_, hcl (R2 (hreg_of b hnm hWS hSn hy hH.few hsome hno))⟩⟩
        by_cases hc : p.count ≤ κ
        · have := hstrict hc hsome; omega
        · omega
      · have hs' : p'.suspects ≠ [] := by rw [hXs', hs]; simpa using hex
        refine ⟨Or.inr (Or.inl ⟨hW, hs', ?_⟩), fun hsome => Or.inr (Or.inl ⟨hW, hs', ?_⟩)⟩
        · by_cases hc : p.count ≤ κ
          · exact Or.inl ⟨by omega, by omega⟩
          · by_cases hn0 : n = 0
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega, regAcc_mono (by omega) R1⟩
        · by_cases hc : p.count ≤ κ
          · have := hstrict hc hsome; exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by simpa using R1⟩
    · have hXs2 : p'.suspects = [] := by rw [hp']; exact hXs
      have hW2 : p'.wide = true := by rw [hp']; exact hW
      have hcl : ∀ {r' : ℕ}, RegAcc ρ K r' (clean p') → RegAcc ρ K r' p' :=
        fun h => regAcc_congr (p := clean _) rfl rfl (show [] = p'.suspects from hXs2.symm) rfl h
      exact ⟨Or.inr (Or.inr ⟨hXs2, fun h => by rw [hW] at h; simp at h, 0, by omega, by omega, by simpa using hcl R1⟩),
        fun _ => Or.inr (Or.inr ⟨hXs2, fun h => by rw [hW2] at h; simp at h, 1, by omega, by omega, by simpa using hcl R1⟩)⟩
  ·
    by_cases ht : p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count
    · have hpq := pick_turn (ρ := ρ) z ht
      have hS2 : FailOn ρ z (turned p) W S := by unfold FailOn at hD ⊢; rw [← hpq]; exact hD
      have hp'' : p' = Selector.note ρ { ((turned p).pick ρ z).1 with failed := b } W y := by rw [hp', hp1, hpq]
      have hc := count_le_bound hLK (turned_inv hI) (turned_held hH).queue (by simp [turned])
      have hwq : ((turned p).prep ρ).wide = true ∨ G.f ρ ≤ 2 * (turned p).blamed.length := by
        by_cases h : G.f ρ ≤ 2 * p.blamed.length
        · exact Or.inr h
        · left; rw [prep_eq (fun h' => h'.1 rfl)]; simp [narrowed, turned]; omega
      rcases hd with ⟨hn, hk'⟩ | ⟨hk', h1, hr⟩
      · obtain ⟨s1, s2, s3, s4⟩ := post_step b hG hne hLK hKon hL hK hsk hR (turned_inv hI) (turned_held hH) rfl hwq
          (regAcc_zero (ρ := ρ) K (turned p)) hS2 hy
        rw [← hp''] at s1 s2 s3 s4
        exact ⟨Or.inr (Or.inr ⟨s1, s2, n, hk', le_rfl, by simpa using s3⟩),
          fun hsome => Or.inr (Or.inr ⟨s1, s2, n, hk', by omega, by simpa using s4 hsome⟩)⟩
      · have hrq : RegAcc ρ K (n - 1) (turned p) := regAcc_congr (p := clean p) rfl rfl rfl rfl hr
        obtain ⟨s1, s2, s3, s4⟩ := post_step b hG hne hLK hKon hL hK hsk hR (turned_inv hI) (turned_held hH) rfl hwq
          hrq hS2 hy
        rw [← hp''] at s1 s2 s3 s4
        exact ⟨Or.inr (Or.inr ⟨s1, s2, 1, by omega, h1, s3⟩),
          fun hsome => Or.inr (Or.inr ⟨s1, s2, 1, by omega, by omega, regAcc_mono (by omega) (s4 hsome)⟩)⟩
    · have hc : p.count ≤ κ := by rw [turn_iff (by omega)] at ht; exact not_lt.1 fun h => ht ⟨hs, h⟩
      have hn : n ≤ p.count := by
        rcases hd with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (by omega)
      have hprep : p.prep ρ = narrowed ρ p := prep_eq ht
      have hw1 : p1.wide = false := by show (p.pick ρ z).1.wide = false; rw [f3, hprep]; simp [narrowed, hw]
      have hs1 : p1.suspects = p.suspects := by show (p.pick ρ z).1.suspects = p.suspects; rw [f4, hprep]; rfl
      obtain ⟨hQ, hcases⟩ := note_shape2 (ρ := ρ) p1 W y hw1
      rcases note_narrow b hG hne hLK hK hI hH hw (fun h => ht h) (by unfold Selector.count at hc; omega) hD hy with
        ⟨hW, hc1, hc2, -⟩ | ⟨hW, hXs, -⟩
      · rw [← hp1, ← hp'] at hW hc1 hc2
        rcases hcases with ⟨ex, hXs, -, -, -⟩ | ⟨-, hW'⟩
        · have hs' : p'.suspects ≠ [] := by rw [hp', hXs, hs1]; simp [hs]
          exact ⟨Or.inr (Or.inl ⟨hW, hs', Or.inl ⟨by omega, by omega⟩⟩),
            fun hsome => Or.inr (Or.inl ⟨hW, hs', Or.inl ⟨by have := hc2 hsome; omega, by omega⟩⟩)⟩
        · exfalso
          have h' : p'.wide = true := by rw [hp']; exact hW'
          rw [hW] at h'; simp at h'
      · rw [← hp1, ← hp'] at hW hXs
        exact ⟨Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, n, by omega, le_rfl, by simpa using regAcc_zero (ρ := ρ) K _⟩),
          fun _ => Or.inr (Or.inr ⟨hXs, fun h => by rw [hW] at h; simp at h, n + 1, by omega, le_rfl,
            by simpa using regAcc_zero (ρ := ρ) K _⟩)⟩
  ·
    have hwq : (p.prep ρ).wide = true ∨ G.f ρ ≤ 2 * p.blamed.length := by
      by_cases h : (p.prep ρ).wide = true
      · exact Or.inl h
      · right; rw [prep_eq (fun h' => h'.1 hs)] at h
        by_cases hpw : p.wide = true
        · simp [narrowed, hpw] at h; omega
        · exact hnw (by simpa using hpw)
    obtain ⟨s1, s2, s3, s4⟩ := post_step b hG hne hLK hKon hL hK hsk hR hI hH hs hwq hr hD hy
    exact ⟨Or.inr (Or.inr ⟨s1, s2, n0, hn0, hn0n, s3⟩),
      fun hsome => Or.inr (Or.inr ⟨s1, s2, n0, hn0, by omega, regAcc_mono (by omega) (s4 hsome)⟩)⟩

theorem lifeSkew_of (hR : RegStep) : LifeSkew := by
  intro G ρ L K n p hG hne hLK hKon hL hK hk hsk h
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  induction h with
  | start => exact Or.inl ⟨rfl, rfl, Or.inl (Nat.zero_le _), regAcc_zero K _⟩
  | picks z hl ih =>
    exact pick_skew z (life_inv hG hLon (life_univ hl)) (life_held wideNames hG hne hLK hKon hL hK hl) ih
  | signs _ ih =>
    rcases ih with ⟨a, b, c, d⟩ | ⟨a, b, c⟩ | ⟨a, b, n0, h1, h2, d⟩
    · exact Or.inl ⟨a, b, c, regAcc_failed false d⟩
    · refine Or.inr (Or.inl ⟨a, b, ?_⟩)
      rcases c with ⟨x, y⟩ | ⟨x, y, w⟩
      · exact Or.inl ⟨x, y⟩
      · exact Or.inr ⟨x, y, regAcc_failed_clean false w⟩
    · exact Or.inr (Or.inr ⟨a, b, n0, h1, h2, regAcc_failed false d⟩)
  | @chance m q S z hl hS ih =>
    have hI := life_inv hG hLon (life_univ hl)
    exact (note_skew hG hne hLK hKon hL hK hk hsk (q.pick ρ z).1.failed hR hI
      (life_held wideNames hG hne hLK hKon hL hK hl) ih (drawn_on hS (List.prefix_refl _) (pick_allowed hI hS).2) found_empty_true).1
  | @fails m q W S y z b hl hW hWS hSA hy ih =>
    exact (note_skew hG hne hLK hKon hL hK hk hsk b hR (life_inv hG hLon (life_univ hl))
      (life_held wideNames hG hne hLK hKon hL hK hl) ih (drawn_on hW hWS hSA) hy.on.1).2 hy.on.2
end MoulinMajority.Bound
