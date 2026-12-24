import MoulinHelped.Proof.Packed.FindRunDeal
import MoulinHelped.Proof.Packed.SizePlaces
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Tru
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ}

theorem through_fst (s : Finset (Party G)) (u : Party G → Vals) (e n : ℕ) :
    (through G.point s u e n).1 = ∑ a ∈ s, (weight G.point s a e).1 * (u a n).1 := by
  simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
theorem unmix_congr {x x' : ℕ → Fp} {m p : ℕ} (hm : 256 ≤ m) (hp : p < m) (h : ∀ e < m, x' e = x e) : unmix x' p = unmix x p := by
  unfold unmix mix
  split_ifs
  · rw [sum_congr rfl fun v hv => by rw [h v ((mem_range.1 hv).trans_le hm)]]
  · exact h p hp
theorem unmix_sum {ι : Type} (s : Finset ι) (w : ι → Fp) (x : ι → ℕ → Fp) (p : ℕ) :
    ∑ i ∈ s, w i * unmix (x i) p = unmix (fun e => ∑ i ∈ s, w i * x i e) p := by
  unfold unmix mix
  split_ifs
  · simp only [smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
  · rfl
theorem unmix_add (x x' : ℕ → Fp) (p : ℕ) : unmix (fun e => x e + x' e) p = unmix x p + unmix x' p := by
  unfold unmix mix
  split_ifs
  · simp only [smul_eq_mul, mul_add, sum_add_distrib]
  · rfl

variable (t o) in
def coverAt (i : Party G) (e : ℕ) : Vals := through G.point t.parties (cover t i (o i)) e
theorem covers_eq (ht : Ok t) (T : TrueUpTo t γ o N) {j : Party G} (hj : j ∈ t.parties) (n : ℕ) :
    covers t j (o j) n = (outputs t (fun i => coverAt t o i (G.point j)) n).1 := by
  refine congrArg Prod.fst (sum_congr rfl fun i hi => ?_)
  dsimp only
  rw [coverAt, through_at (point_injOn_old ht) (fun a _ => (ht.setup.1 a).2) _ hj]
  by_cases e : i = j
  · subst e; simp only [if_true]
  · have key : ((o j).streams i).2 = ((o i).streams j).1 := by rw [T.keys j hj i hi (Ne.symm e)]; rfl
    simp only [if_neg e, key, cover, if_neg (Ne.symm e)]
theorem weight_ne (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) : (weight G.point t.parties i 0).1 ≠ 0 := by
  rw [weight, Prod.fst_prod]
  refine prod_ne_zero_iff.2 fun b hb => ?_
  have h1 := ht.setup.1 b
  have h2 := ht.setup.1 i
  simp only [mem_erase] at hb
  have ne : G.point i ≠ G.point b := fun e => hb.1 (point_injOn_old ht hi hb.2 e).symm
  simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_natCast, Prod.fst_inv]
  exact mul_ne_zero (sub_ne_zero.2 (natCast_ne_P255 (by omega) (by omega) (by omega)))
    (inv_ne_zero (sub_ne_zero.2 (natCast_ne_P255 ne (by omega) (by omega))))
theorem cover_slot (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) {g s : ℕ} (hg : g < coverDealings t) (hs : s < t.slots) :
    (coverAt t o i (slotAt s) g).1 = tie t i (o i) g s + if s = 0 then 0 else (toldCovers t i (o i) ((t.slots - 1) * g + s - 1)).1 := by
  split_ifs with h0
  · subst h0
    have w (j) (hj : j ∈ t.parties) : weightIn t.parties j = weight G.point t.parties j 0 := if_pos hj
    rw [coverAt, through_fst, ← add_sum_erase _ _ hi, show slotAt 0 = 0 from rfl, add_zero]
    have rest : ∑ a ∈ t.parties.erase i, (weight G.point t.parties a 0).1 * (cover t i (o i) a g).1 =
        ((∑ j ∈ t.parties.erase i, weightIn t.parties j • (nth (((o i).streams j).1 (.deal false)) : Vals)) g).1 := by
      simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
      exact sum_congr rfl fun a ha => by simp only [cover, if_neg (mem_erase.1 ha).1, w a (mem_erase.1 ha).2]
    rw [rest]
    simp only [cover, if_true, w i hi, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.fst_inv, Pi.sub_apply, Prod.fst_sub, ofP,
      mul_inv_cancel_left₀ (weight_ne ht hi), sub_add_cancel]
  · have e1 : ((t.slots - 1) * g + s - 1) / (t.slots - 1) = g := by
      rw [show (t.slots - 1) * g + s - 1 = (t.slots - 1) * g + (s - 1) by omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have e2 : ((t.slots - 1) * g + s - 1) % (t.slots - 1) + 1 = s := by
      rw [show (t.slots - 1) * g + s - 1 = (t.slots - 1) * g + (s - 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have lt : (t.slots - 1) * g + s - 1 < (t.slots - 1) * coverDealings t := by
      have := split_lt (W := t.slots - 1) (a := s - 1) (by omega) hg; omega
    simp only [toldCovers, cut, if_pos lt, ofP, e1, e2, coverAt, add_sub_cancel]
theorem tie_sum (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) (e : ℕ) {s : ℕ} (hs : s < t.slots) :
    ∑ i ∈ t.parties, (G.point i : Fp) ^ (e % width t) * tie t i (o i) (e / width t) s =
      tieMove t (fun b => ofP (values t (pointsOf t o) b)) s e := by
  have F := ht.facts
  have hw := width_pos ht
  have hc := F.c_pos
  have C := curves_values ht (pointsOf t o)
  have dealt (b x g) : ∑ i ∈ t.parties, (G.point i : Fp) ^ (e % width t) * (poly t i (o i) b x g).1 =
      (dealtAt t o b x (width t * g + e % width t)).1 := by
    simp only [dealtAt, outputs, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, Nat.mul_add_mod, Nat.mod_mod,
      Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt e hw), add_zero]
  unfold tie tieMove
  dsimp only
  split_ifs with h1 h2
  · rw [unmix_sum]
    have ck := F.c_k.1
    refine unmix_congr ck (split_lt (Nat.mod_lt _ (by omega)) hs) fun p hp => ?_
    have sl : p / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
    have g' : e / width t - e / width t % polysPerUnit t + p % polysPerUnit t < mixing t := by
      have a := Nat.div_add_mod (e / width t) (polysPerUnit t)
      have q : e / width t / polysPerUnit t < Check.ceilDiv (11 * t.attempts) (width t) :=
        (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact h1)
      have := split_lt (Nat.mod_lt p (show 0 < polysPerUnit t by omega)) q
      unfold mixing; omega
    have lt : width t * (e / width t - e / width t % polysPerUnit t + p % polysPerUnit t) + e % width t < (count t false).1 := by
      have := split_lt (Nat.mod_lt e hw) g'
      simp only [count, rest, Bool.false_eq_true, if_false]; omega
    rw [dealt, ← along_dealt ht T hN lt, C.2.2 _ sl]; rfl
  · have q : t.slots * (e / width t - mixing t) + s < t.slots * tied t := split_lt hs (by omega)
    have lt : width t * (t.slots * (e / width t - mixing t) + s) + e % width t < (count t true).1 := by
      have := split_lt (Nat.mod_lt e hw) q
      simp only [count, rest, if_true]; omega
    have a := Nat.div_add_mod e (width t)
    have b : e - width t * mixing t = width t * (e / width t - mixing t) + e % width t := by
      have : width t * mixing t ≤ width t * (e / width t) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_sub]; omega
    rw [dealt, ← along_dealt ht T hN lt, C.2.1, tieAt, b, Nat.mul_add_div hw, Nat.mul_add_mod, Nat.mod_mod,
      Nat.div_eq_of_lt (Nat.mod_lt e hw), add_zero]; rfl
  · simp

theorem claim_seat (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {n : ℕ} (hn : n ≤ N + 1) {i : Party G} (hi : i ∈ t.parties)
    {x : List (Affine × Affine) × Affine}
    (hx : (∀ p ∈ x.1, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2) ∧ Plain t (place t false n) x.2) :
    onPoints (eval t i (o i)) x = onPoints (read (along t (pointsOf t o) (G.point i))) x := by
  have one {h : Affine} (hh : Plain t (place t false n) h) : eval t i (o i) h = read (along t (pointsOf t o) (G.point i)) h :=
    hh _ _ fun e he _ => (along_seat ht T hN (mem_seats.2 hi) (he.trans_le (place_mono t false hn))).symm
  rw [onPoints, onPoints, one hx.2, List.map_congr_left fun p hp => by rw [one (hx.1 p hp).1, one (hx.1 p hp).2]]
theorem read_claim (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {n j s : ℕ} (hn : n ≤ N + 1) (hs : s < t.slots)
    {x : List (Affine × Affine) × Affine}
    (hx : (∀ p ∈ x.1, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2) ∧ Plain t (place t false n) x.2)
    (he : coverOf t (γ 3) n j < width t * coverDealings t)
    (hb : ∀ i ∈ t.parties, ((said t γ o n i).covered j).1 = onPoints (eval t i (o i)) x - covers t i (o i) (coverOf t (γ 3) n j)) :
    readAt t γ o n j s = onPoints (read (atSlot t (values t (pointsOf t o)) s)) x -
      tieMove t (fun b => ofP (values t (pointsOf t o) b)) s (coverOf t (γ 3) n j) := by
  set e := coverOf t (γ 3) n j with hcov
  have hw := width_pos ht
  have hg : e / width t < coverDealings t := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [mul_comm])
  have a := congrArg Prod.fst ((claim_along ht.setup ht (curves_values ht (pointsOf t o)) hx).2 s hs)
  have D : Deg (#t.parties - 1) fun z => outputs t (fun i => coverAt t o i z) e :=
    deg_at (outputs_deg fun i _ => deg_through _) e
  have b := congrArg Prod.fst (through_deg (point_injOn_old ht) (fun a _ => (ht.setup.1 a).2)
    (by have := seat_counts ht; omega) D (slotAt s))
  simp only [through, smul_eq_mul, Prod.fst_sum, Prod.fst_mul] at a b
  show (through G.point t.parties (fun i => (said t γ o n i).covered) (slotAt s) j).1 + (if s = 0 then 0 else
    (outputs t (fun i g => toldCovers t i (o i) ((t.slots - 1) * g + s - 1)) e).1) = _
  rw [through_fst, sum_congr rfl fun i hi => by rw [hb i hi, claim_seat ht T hN hn hi hx, covers_eq ht T hi, mul_sub],
    sum_sub_distrib, a, b, ← tie_sum ht T hN e hs]
  simp only [outputs, Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast]
  rw [sum_congr rfl fun i hi => by rw [cover_slot ht hi hg hs, mul_add], sum_add_distrib]
  split_ifs
  · simp
  · ring
theorem said_shown {n : ℕ} (hn : n ∈ Icc 3 11) (i : Party G) :
    (said t γ o n i).covered = covered t i (γ 3) n (showsAt t (γ 3) n) (o i) := by
  obtain ⟨lo, hi⟩ := mem_Icc.1 hn
  interval_cases n <;> rfl
theorem read_show (ht : Ok t) (T : TrueUpTo t γ o N) (hN : 2 ≤ N) {γ' : ℕ → Broadcast G} (S : Shaped t γ') {n j s : ℕ}
    (h3 : n ∈ Icc 3 11) (hγ : γ' 3 = γ 3 ∨ n = 3) (hn : n ≤ N + 1) (hs : s < t.slots) {x : SlotRelation} (hx : (showsAt t (γ 3) n)[j]? = some x) :
    readAt t γ o n j s = onPoints (read (atSlot t (values t (pointsOf t o)) s)) (x.pairs, x.l) -
      tieMove t (fun b => ofP (values t (pointsOf t o) b)) s (coverOf t (γ 3) n j) := by
  have e : showsAt t (γ' 3) n = showsAt t (γ 3) n ∧ coverOf t (γ' 3) n j = coverOf t (γ 3) n j := by
    rcases hγ with e | rfl
    · rw [e]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, by simp [coverOf, ahead]⟩
  have r := S.shows n h3 x (e.1 ▸ List.mem_of_getElem? hx)
  have lt : j < openedIn t n := by rw [← S.lengths.1 n h3, e.1]; exact (List.getElem?_eq_some_iff.1 hx).1
  refine read_claim ht T hN hn hs ⟨r.2, r.1⟩ (e.2 ▸ (S.once n h3 j lt).1) fun i _ => ?_
  rw [said_shown h3, covered, ofP, hx]; rfl
end MoulinHelped.Packed.Tru
