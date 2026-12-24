-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgMoves`.
import MoulinHelped.Adaptive.Static.Proof.AlgPad
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgZs
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {H : Finset (Party G)} {S : SessionView G}

theorem count_small (hs : Sized t) (b : Bool) : (count t b).1 ≤ 2 ^ 21 ∧ (count t b).2 ≤ 2 ^ 21 := by
  obtain ⟨-, h2, h3, -, h5, -, -⟩ := hs.counts
  cases b
  · exact ⟨h5, by simp [count]⟩
  · exact ⟨h2, by omega⟩
theorem width_two (ht : Ok t) : 2 ≤ width t := by
  have h := seat_counts ht; unfold width; simp only [deg] at h; omega
theorem count_le_place (b : Bool) : (count t b).1 ≤ place t b 11 := by
  have h : gives t b 2 ≤ place t b 11 := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by norm_num))
  rwa [gives, if_pos rfl] at h
theorem cut_plus (m : ℕ × ℕ) (x y : Vals) : cut m (x + y) = cut m x + cut m y := (cutL m).map_add x y
theorem cut_pair (n : ℕ) (v : Vals) (g : ℕ) : cut (n, n) v g = if g < n then v g else 0 := by
  unfold cut; split_ifs <;> rfl
theorem cut_congr_lt {m : ℕ × ℕ} {F F' : Vals} (h : ∀ n, n < m.1 ∨ n < m.2 → F n = F' n) : cut m F = cut m F' := by
  funext n; unfold cut
  by_cases h1 : n < m.1 <;> by_cases h2 : n < m.2 <;> simp only [h1, h2, if_true, if_false] <;>
    first | rfl | rw [h n (by omega)]

theorem keys_move (hS : S.Keyed t.parties t.parties) (T X : Table G) {a c : Party G} (ha : a ∈ t.parties \ G.corrupt) (hc : c ∈ t.parties)
    (hac : a ≠ c) (hX : c ∈ G.corrupt → X a c = 0 ∧ X c a = 0) :
    (S.holds (T + X) a).streams c = (S.holds T a).streams c + (X a c, X c a) := by
  rw [holds_add]
  by_cases hcC : c ∈ G.corrupt
  · rw [if_neg fun h => h.2 hcC, (hX hcC).1, (hX hcC).2]; rfl
  · rw [if_pos ⟨(hS a ha c (mem_sdiff.2 ⟨hc, hcC⟩) hac).1, hcC⟩]
theorem nth_fst_move (hS : S.Keyed t.parties t.parties) (T X : Table G) {a c : Party G} (ha : a ∈ t.parties \ G.corrupt) (hc : c ∈ t.parties)
    (hac : a ≠ c) (hX : c ∈ G.corrupt → X a c = 0 ∧ X c a = 0) (u : Use) :
    nth (((S.holds (T + X) a).streams c).1 u) = nth (((S.holds T a).streams c).1 u) + nth (X a c u) := by
  rw [keys_move hS T X ha hc hac hX, Prod.fst_add, Pi.add_apply, nth_add_fun]
theorem nth_snd_move (hS : S.Keyed t.parties t.parties) (T X : Table G) {a c : Party G} (ha : a ∈ t.parties \ G.corrupt) (hc : c ∈ t.parties)
    (hac : a ≠ c) (hX : c ∈ G.corrupt → X a c = 0 ∧ X c a = 0) (u : Use) :
    nth (((S.holds (T + X) a).streams c).2 u) = nth (((S.holds T a).streams c).2 u) + nth (X c a u) := by
  rw [keys_move hS T X ha hc hac hX, Prod.snd_add, Pi.add_apply, nth_add_fun]

theorem shiftP_apply (δ : Bool → Vals) (a c : Party G) (u : Use) : shiftP t H δ a c u = shiftArcP t H δ a c u := rfl
theorem veilP_apply (D : ℕ → Vals) (a c : Party G) (u : Use) : veilP t H D a c u = veilArcP t H D a c u := rfl
theorem nth_shift_point (δ : Bool → Vals) (b : Bool) (a c : Party G) : nth (shiftP t H δ a c (.point b)) =
    if a ∈ H ∧ c ≠ a then cut (2 ^ 21, 2 ^ 21) (dealMove t H δ b a (G.point c)) else 0 := by
  rw [shiftP_apply]; unfold shiftArcP; split_ifs <;> simp [nth_toArc_fun, nth_zero_fun]
theorem nth_shift_deal (δ : Bool → Vals) (b : Bool) (a c : Party G) : nth (shiftP t H δ a c (.deal b)) = 0 := nth_zero_fun
theorem nth_veil_point (D : ℕ → Vals) (b : Bool) (a c : Party G) : nth (veilP t H D a c (.point b)) = 0 := nth_zero_fun
theorem nth_veil_deal (D : ℕ → Vals) (a c : Party G) : nth (veilP t H D a c (.deal false)) =
    if a ∈ H ∧ c ≠ a then cut (2 ^ 21, 2 ^ 21) (coverMove t H D a (G.point c)) else 0 := by
  rw [veilP_apply]; unfold veilArcP; split_ifs <;> simp [nth_toArc_fun, nth_zero_fun]
theorem dealMove_corrupt (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) (b : Bool) (i : Party G) {c : Party G}
    (hc : c ∈ t.parties ∩ G.corrupt) : dealMove t H δ b i (G.point c) = 0 := by
  funext g
  simp [dealMove, raw_corrupt hG δ b (mem_inter.2 ⟨ht.task.1 (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩)]
theorem moves_quiet (hG : G.Ok) (ht : Ok t) (hH : H ⊆ t.parties \ G.corrupt) (δ : Bool → Vals) {D : ℕ → Vals}
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0) (a : Party G) {c : Party G} (hc : c ∈ t.parties ∩ G.corrupt) :
    (shiftP t H δ + veilP t H D) a c = 0 ∧ (shiftP t H δ + veilP t H D) c a = 0 := by
  have hcH : c ∉ H := fun h => (mem_sdiff.1 (hH h)).2 (mem_inter.1 hc).2
  have hz : coverMove t H D a (G.point c) = 0 := by funext g; simp [coverMove, hD c hc]
  have h0 : toArc (0 : Vals) = 0 := rfl
  constructor <;> funext u <;> rcases u with _ | (_ | _) | _ | _ | _ <;>
    simp [shiftP_apply, veilP_apply, shiftArcP, veilArcP, dealMove_corrupt hG ht δ _ a hc, hz, hcH, h0]

theorem dealMove_deg (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) (b : Bool) (i : Party G) (g : ℕ) :
    Deg (degree t b) fun e => cut (2 ^ 21, 2 ^ 21) (dealMove t H δ b i e) g := by
  simp only [cut_pair]
  split_ifs
  · exact ((raw_deg hG ht δ b).map (leadL t H i g)).of_eq fun _ => rfl
  · exact Deg.zero _
theorem coverMove_deg {F : ℕ} {D : ℕ → Vals} (hD : Deg F D) (i : Party G) (g : ℕ) :
    Deg F fun e => cut (2 ^ 21, 2 ^ 21) (coverMove t H D i e) g := by
  simp only [cut_pair]
  split_ifs
  · exact (hD.map (leadL t H i g)).of_eq fun _ => rfl
  · exact Deg.zero _
theorem sum_leads (hG : G.Ok) (ht : Ok t) (hH : H ⊆ t.parties \ G.corrupt) (hw : #H = width t) (v : Vals) {n : ℕ}
    (hn : n / width t < 2 ^ 21) :
    ∑ i ∈ H, (G.point i : Twin) ^ (n % width t) * cut (2 ^ 21, 2 ^ 21) (fun g => leadL t H i g v) (n / width t) = v n := by
  have h2 := width_two ht
  have hs := sum_lead (x := G.point) ((point_injOn_old ht).mono fun a ha => (mem_sdiff.1 (hH ha)).1)
    (fun a _ => (point_le hG a).2) hw v (n / width t) (Nat.mod_lt n (by omega))
  rw [Nat.div_add_mod] at hs
  rw [← hs]
  exact sum_congr rfl fun i _ => by rw [cut_pair, if_pos hn, smul_eq_mul]; rfl

theorem poly_move (hG : G.Ok) (ht : Ok t) (hS : S.Keyed t.parties t.parties) (T X : Table G) {i : Party G} (hi : i ∈ t.parties \ G.corrupt)
    (b : Bool) (g : ℕ) {M : ℕ → Twin} (hM : Deg (degree t b) M)
    (hX : ∀ c ∈ t.parties, c ≠ i → (c ∈ G.corrupt → X i c = 0 ∧ X c i = 0) ∧ nth (X i c (.point b)) g = M (G.point c)) (e : ℕ) :
    poly t i (S.holds (T + X) i) b e g = poly t i (S.holds T i) b e g + M e := by
  obtain ⟨-, hcard⟩ := fixers ht b i g
  have hF : ∀ c ∈ (dealtTo t b).toFinset.erase i \ (toldParties t b i g).toFinset, c ∈ t.parties ∧ c ≠ i := fun c hc => by
    have := (mem_sdiff.1 hc).1; exact ⟨seats_sub b (mem_of_mem_erase this), ne_of_mem_erase this⟩
  have hinj : Set.InjOn G.point (((dealtTo t b).toFinset.erase i \ (toldParties t b i g).toFinset : Finset (Party G)) : Set (Party G)) :=
    (point_injOn_old ht).mono fun c hc => (hF c hc).1
  show through G.point _ _ e = through G.point _ _ e + M e
  rw [← through_deg hinj (fun a _ => (point_le hG a).2) (by rw [hcard]) hM e]
  simp only [through, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hco, hci⟩ := hF c hc
  rw [nth_fst_move hS T X hi hco (Ne.symm hci) (hX c hco hci).1, Pi.add_apply, (hX c hco hci).2]
end MoulinHelped.Adaptive.Packed
