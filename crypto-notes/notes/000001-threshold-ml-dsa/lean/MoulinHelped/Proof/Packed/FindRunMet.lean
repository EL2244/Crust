import Moulin.Proof.Signer.Whole.Gadget
import MoulinHelped.Proof.Findings.Deal
import MoulinHelped.Proof.Packed.AlgKron
import MoulinHelped.Proof.Packed.FindRunRead
import MoulinHelped.Proof.Packed.ProgSplit
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Tru
open Classical Finset Shared.Games Moulin.Proof MoulinHelped.Packed.Prog
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ} {V : Dealt}

theorem tie_zero (ht : Ok t) (δ : Bool → Vals) (s : ℕ) {e : ℕ} (h : width t * (mixing t + tied t) ≤ e) : tieMove t δ s e = 0 := by
  have : mixing t + tied t ≤ e / width t := (Nat.le_div_iff_mul_le (width_pos ht)).2 (by rwa [mul_comm])
  unfold tieMove
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]
theorem unit_at {c p e : ℕ} (hc : 0 < c) : (p - p % c + e % c) / c = p / c ∧ (p - p % c + e % c) % c = e % c := by
  have a := Nat.div_add_mod p c
  rw [show p - p % c = c * (p / c) by omega, Nat.mul_add_div hc, Nat.mul_add_mod, Nat.mod_mod,
    Nat.div_eq_of_lt (Nat.mod_lt e hc), add_zero]
  exact ⟨rfl, rfl⟩
theorem tie_mix (ht : Ok t) (V : Dealt) (s : ℕ) {p : ℕ} (hp : p < polysPerVector t) : tieMove t (fun b => ofP (V b)) s (mixAt t p) =
    unmix (fun e => V false (t.slots * mixAt t (p - p % polysPerUnit t + e % polysPerUnit t) + e / polysPerUnit t)) (polysPerUnit t * s + p % polysPerUnit t) := by
  have hw := width_pos ht
  have hc : 0 < polysPerUnit t := by have := ht.facts.c_pos; omega
  have lt : mixAt t p / width t < mixing t := (Nat.div_lt_iff_lt_mul hw).2 (by
    have := ht.facts.mixAt_lt hp
    rwa [rest, if_neg (by simp), mul_comm] at this)
  have d1 : mixAt t p / width t = polysPerUnit t * (p / polysPerUnit t / width t) + p % polysPerUnit t := by
    rw [mixAt, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), add_zero]
  have d2 : mixAt t p % width t = p / polysPerUnit t % width t := by rw [mixAt, Nat.mul_add_mod, Nat.mod_mod]
  unfold tieMove
  dsimp only
  rw [if_pos lt, d1, d2, Nat.mul_add_mod, Nat.mod_mod, Nat.add_sub_cancel]
  congr 1
  funext e
  simp only [mixAt, (unit_at hc).1, (unit_at hc).2, ofP]
theorem tie_tied (ht : Ok t) (V : Dealt) (s : ℕ) {x : ℕ} (hx : x < 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) :
    tieMove t (fun b => ofP (V b)) s (width t * mixing t + x) = V true (tieAt t x s) := by
  have hw := width_pos ht
  have : x / width t < tied t := div_lt_per hw hx
  unfold tieMove
  dsimp only
  rw [Nat.mul_add_div hw, if_neg (not_lt.2 (Nat.le_add_right _ _)), if_pos (Nat.add_lt_add_left this _),
    Nat.add_sub_cancel_left]; rfl

theorem test_some (t : Task G) : Test t (fun _ => { audited := range t.audits }) 3 := by
  simp only [Test, if_true, card_range, true_and]
  exact range_mono (Nat.le_add_left _ _)
variable (ht : Ok t) (T : TrueUpTo t γ o N) (hV : V = values t (pointsOf t o))
include ht T hV
theorem read_square (hs : Shapes) (hN : 2 ≤ N) {g s : ℕ} (hg : g < roots t) (hk : s < t.slots) :
    readAt t γ o 3 g s = aAt t V g s * aAt t V g s := by
  rw [read_show ht T hN (hs G t ht _ (test_some t)) (by simp) (.inr rfl) (by omega) hk (x := ⟨[(plainValue t g, plainValue t g)], 0, 0⟩)
    (by simp [showsAt, hg]), tie_zero ht _ _ (by simp [coverOf, ahead]), ← hV]
  simp [onPoints, aAt, read]
theorem squared (hs : Shapes) (hN : 2 ≤ N) (hb : ¬ Unlucky t V) : (past t γ o).SquaresOk t (said t γ o 3) := fun g hg s hk => by
  have := read_square ht T hV hs hN hg hk
  rw [readAt] at this
  rw [this]
  exact ⟨mul_self_ne_zero.2 fun e => hb (.inl ⟨g, hg, s, hk, e⟩), _, rfl⟩
theorem rooted (hs : Shapes) (hN : 3 ≤ N) (hb : ¬ Unlucky t V) : Rooted t V := fun g hg s hk => by
  have r := read_square ht T hV hs (by omega) hg hk
  have ne : aAt t V g s ≠ 0 := fun e => hb (.inl ⟨g, hg, s, hk, e⟩)
  have sq := (Up.root_spec (aAt t V g s)).2
  have g2 : gives t false 3 = 2 * roots t := rfl
  have β : betaAt t V g s = sqrtLow (aAt t V g s * aAt t V g s) := by
    rw [betaAt, hV, given_plain ht T le_rfl hN (by omega) hk, ← hV, ← r]; exact if_pos hg
  have δ : deltaAt t V g s = (sqrtLow (aAt t V g s * aAt t V g s))⁻¹ := by
    rw [deltaAt, hV, given_plain ht T le_rfl hN (by omega) hk, ← hV, ← r]
    show (if roots t + g < roots t then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [β, δ]
  exact ⟨by linear_combination -sq, inv_mul_cancel₀ fun e => mul_self_ne_zero.2 ne (by rw [← sq, e, mul_zero])⟩

variable (S : Shaped t γ)
include S
omit ht T hV in
theorem claims_len {n : ℕ} (h : n ∈ Icc 4 10) : (claimsAt t n).length = zeroed t n := by
  have h' := mem_Icc.1 h
  have := S.lengths.1 n (mem_Icc.2 (by omega))
  rw [showsAt, if_neg (by omega), if_pos (by omega), less, List.length_append, length_leading, List.length_map,
    List.length_zipIdx, openedIn, if_neg (by omega)] at this
  omega
omit ht T hV in
theorem claims_last : (claimsAt t 11).length = 244 * attemptGroups t := by
  have := S.lengths.1 11 (by simp)
  rwa [show showsAt t (γ 3) 11 = (claimsAt t 11).map fun x => ⟨x.pairs, x.v, 0⟩ from rfl, List.length_map, shown_11] at this
theorem masked_true {n j s : ℕ} (h : n ∈ Icc 4 10) (hN : n ≤ N) (hj : j < zeroed t n) (hk : s < t.slots) :
    truthAt t V n j s = out t n j (atSlot t V s) := by
  have h' := mem_Icc.1 h
  have lt : j < (claimsAt t n).length := by rwa [claims_len S h]
  have r := read_show ht T (by omega) S (n := n) (j := ahead t n + j) (mem_Icc.2 (by omega)) (.inl rfl) (by omega) hk
    (x := ⟨(claimsAt t n)[j].pairs, (claimsAt t n)[j].v - plainValue t (start t n + j), 0⟩) (by
      rw [showsAt, if_neg (by omega), if_pos (by omega), less, List.getElem?_append_right (by rw [length_leading]; omega),
        length_leading, Nat.add_sub_cancel_left]
      simp [lt])
  have z : width t * (mixing t + tied t) ≤ coverOf t (γ 3) n (ahead t n + j) := by
    rw [coverOf, if_neg (by rintro ⟨rfl, e⟩; simp [ahead] at e), if_neg (by omega)]; omega
  rw [tie_zero ht _ _ z, ← hV, onPoints_sub, sub_zero] at r
  have g : (if n = 5 then polysPerVector t + j else j) < gives t false n := by
    rw [gives_false, if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_pos h']; split_ifs <;> omega
  have p : putAt t γ o false n (if n = 5 then polysPerVector t + j else j) s = readAt t γ o n (ahead t n + j) s := by
    obtain ⟨lo, hi⟩ := h'
    interval_cases n <;> simp [putAt, ahead]
  show _ = plainValue t (start t n + j) (atSlot t V s) + given t false n _ (atSlot t V s)
  rw [hV, given_plain ht T (by omega) hN g hk, ← hV, p, r, truthAt_eq lt]
  exact (add_sub_cancel _ _).symm
theorem lead_read {n p s : ℕ} (h : n = 5 ∨ n = 6) (hN : n ≤ N + 1) (hp : p < polysPerVector t) (hk : s < t.slots) :
    readAt t γ o n p s = leadAt t γ V n p s - tieMove t (fun b => ofP (V b)) s (coverOf t (γ 3) n p) := by
  have lt : p < (leading t (γ 3) n).length := by rw [length_leading, ahead, if_pos h]; exact hp
  rw [read_show ht T (by omega) S (mem_Icc.2 (by omega)) (.inl rfl) hN hk (x := (leading t (γ 3) n)[p]) (by
    rw [showsAt, if_neg (by omega), if_pos (by omega), less, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]),
    ← hV, leadAt_eq lt]
theorem mixed_true (hN : 5 ≤ N) {p s : ℕ} (hp : p < polysPerVector t) (hk : s < t.slots) : leadAt t γ V 5 p s =
    unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t) := by
  have F := ht.facts
  have hc : 0 < polysPerUnit t := by have := F.c_pos; omega
  have r := lead_read ht T hV S (.inl rfl) (by omega) hp hk
  rw [show coverOf t (γ 3) 5 p = mixAt t p from if_pos ⟨rfl, hp⟩, tie_mix ht V s hp] at r
  have unit (e : ℕ) : p - p % polysPerUnit t + e % polysPerUnit t < polysPerVector t := by
    have a := Nat.div_add_mod p (polysPerUnit t)
    have q : p / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul hc).2 (by unfold polysPerVector at hp; linarith)
    have := split_lt (Nat.mod_lt e hc) q
    rw [show polysPerVector t = polysPerUnit t * (11 * t.attempts) by unfold polysPerVector; ring]; omega
  let R (x : ℕ) := readAt t γ o 5 (p - p % polysPerUnit t + x % polysPerUnit t) (x / polysPerUnit t)
  rw [unmix_congr (x := fun e => V false (t.slots * mixAt t (p - p % polysPerUnit t + e % polysPerUnit t) + e / polysPerUnit t) + mix R e) F.c_k.1
    (split_lt (Nat.mod_lt _ hc) hk) fun e he => ?_, unmix_add, (unmix_mix R _).1]
  · have a := Nat.mod_le p (polysPerUnit t)
    simp only [R, Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div hc, Nat.div_eq_of_lt (Nat.mod_lt p hc), add_zero,
      Nat.sub_add_cancel a, r]
    ring
  · have sl : e / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hc).2 (by rwa [mul_comm])
    show _ + given t false 5 _ (atSlot t V (e / polysPerUnit t)) = _
    rw [hV, given_plain ht T (by omega) hN (by rw [gives_false]; have := unit e; simp; omega) sl, ← hV]
    congr 1
    show (if _ < polysPerVector t then _ else _) = _
    rw [if_pos (unit e), (unit_at hc).2, Nat.add_sub_cancel, Nat.div_add_mod]
theorem nx_true (hN : 6 ≤ N) {p s : ℕ} (hp : p < polysPerVector t) (hk : s < t.slots) : leadAt t γ V 6 p s = nonceSlot t (γ 3) p s (atSlot t V s) := by
  have r := lead_read ht T hV S (.inr rfl) (by omega) hp hk
  rw [show coverOf t (γ 3) 6 p = width t * mixing t + tiedOf t (γ 3) 6 p by simp [coverOf, ahead, hp],
    tie_tied ht V s ((ht.facts.tiedOf6 _ p).trans_le (Nat.le_add_right _ _))] at r
  have g := given_kept ht T (n := 6) (g := t.slots * p + s) (by omega) hN (split_lt hk hp)
  rw [← hV, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, r] at g
  show _ = V true _ + V true _
  rw [g]; ring
theorem last_true (hN : 11 ≤ N) {j s : ℕ} (hj : j < 244 * attemptGroups t) (hk : s < t.slots) :
    truthAt t V 11 j s = (got t γ s j).2 (atSlot t V s) := by
  have lt : j < (claimsAt t 11).length := by rwa [claims_last S]
  have r := read_show ht T (by omega) S (n := 11) (j := j) (by simp) (.inl rfl) (by omega) hk
    (x := ⟨(claimsAt t 11)[j].pairs, (claimsAt t 11)[j].v, 0⟩) (by simp [showsAt, lt])
  have w := T.clear hN (t.slots * j + s) (by rw [shown_11]; exact split_lt hk hj)
  simp only [RoundLog.clear, ofP, Nat.mul_add_div (show 0 < t.slots by omega), Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk] at w
  rw [← hV, readAt, ← w] at r
  rw [truthAt_eq lt]
  by_cases lo : j < 2 * attemptGroups t
  · rw [tie_zero ht _ _ (by rw [coverOf, if_neg (by omega), if_neg (by simp [ahead]; omega)]; simp [ahead]; omega), sub_zero] at r
    simp only [got, if_pos lo, zero_add]
    exact r.symm.trans (mul_one _).symm
  · rw [show coverOf t (γ 3) 11 j = width t * mixing t + tiedOf t (γ 3) 11 j by
      rw [coverOf, if_neg (by omega), if_pos (.inr ⟨rfl, by omega⟩)], tie_tied ht V s (by rw [tiedOf11]; omega)] at r
    simp only [got, if_neg lo]
    show _ = V true _ + _ * 1
    rw [r, mul_one]
    exact (add_sub_cancel _ _).symm
theorem us_true (hz : Sized t) (hN : 7 ≤ N) : MoulinHelped.Met V (spent t γ) := by
  intro y hy
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := List.mem_map.1 hy
  have hj := List.mem_zipIdx_iff_getElem?.1 hx
  have lt : j < 256 * t.attempts := by simpa [crossRelations] using (List.getElem?_eq_some_iff.1 hj).1
  have K := S.spent x (List.mem_of_getElem? hj)
  have C := curves_values ht (pointsOf t o)
  have hD : t.dealers.toFinset ⊆ t.parties := dealers_subset t
  have card : #t.dealers.toFinset = 2 * t.f + 1 := by
    have h := dealers_card ht.setup ht.task
    rw [h.1, h.2, if_pos (Task.new_packed ht.packed)]
  have seat {i : Party G} (hi : i ∈ t.dealers.toFinset) {h : Affine} (hh : KeptOnly t (place t true 7) h) :
      eval t i (o i) h = h (along t (pointsOf t o) (G.point i)) :=
    hh _ _ fun e he _ => (along_seat ht T (by omega) (mem_seats.2 (hz.sizes.2.2.2.2.2.2.2.1 hi))
      (he.trans_le (place_mono t true (by omega)))).symm
  let φ (h : Affine) (e : ℕ) : Twin := (h (along t (pointsOf t o) e), 0)
  have sum := congrArg Prod.fst (sum_claim (x := G.point) ((point_injOn_old ht).mono hD) (fun a _ => (ht.setup.1 a).2)
    card.ge (x.1.map fun p => (φ p.1, φ p.2)) (fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact ⟨(kept_along C (K.2 z hz).1).1, (kept_along C (K.2 z hz).2).1⟩) ((kept_along C K.1).1.mono (by omega)))
  have pad := congrArg (fun v : Vals => (v j).1) (Find.pads_cancel_of (o := o) (fun i hi i' hi' => T.keys i (hD hi) i' (hD hi'))
    (.opening (.ofNat 32 7)))
  have one (e : ℕ) : ((x.1.map fun p => (φ p.1, φ p.2)).map fun p => p.1 e * p.2 e).sum + φ x.2 e =
      (onPoints (read (along t (pointsOf t o) e)) x, 0) := by
    simp only [List.map_map, Function.comp_def, φ, ← pair_list_sum, onPoints, read, Prod.mk_add_mk, add_zero]
  simp only [φ] at one
  simp only [φ, one, Prod.fst_sum, Prod.fst_mul, Finset.sum_apply, Pi.zero_apply, Prod.fst_zero] at sum pad
  have zero : onPoints (read (along t (pointsOf t o) 0)) x = onPoints (read V) x := by
    simp only [onPoints, hV, read]
    rw [(kept_along C K.1).2, List.map_congr_left fun p hp => by rw [(kept_along C (K.2 p hp).1).2, (kept_along C (K.2 p hp).2).2]]
  have said7 (i) : ((said t γ o 7 i).sum j).1 = (weightIn t.dealers.toFinset i).1 * onPoints (eval t i (o i)) x +
      (padOver i t.dealers.toFinset (o i).streams (.opening (.ofNat 32 7)) j).1 := by
    show ((o i).padded t i 7 _ _ j).1 = _
    simp only [PartyState.padded, cut, if_pos lt, Pi.add_apply, Prod.fst_add, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, ofP, hj, Option.elim]
  show _ = _
  rw [(T.sums 7 (by omega) hN).1, Finset.sum_apply, Prod.fst_sum, ← sum_subset hD fun i _ hi => by
    rw [said7, weightIn, if_neg hi, padOver, if_neg hi]; simp]
  simp only [said7, sum_add_distrib, pad, add_zero]
  rw [sum_congr rfl fun i hi => by
    rw [weightIn, if_pos hi, onPoints, seat hi K.1, List.map_congr_left fun p hp => by rw [seat hi (K.2 p hp).1, seat hi (K.2 p hp).2]]]
  exact (sum.trans zero).symm
theorem masked_all (hz : Sized t) (hN : 11 ≤ N) : Masked t γ V ∧ Good t γ V :=
  ⟨⟨fun _ h _ hj _ hk => masked_true ht T hV S h (by have := mem_Icc.1 h; omega) hj hk,
    fun _ hp _ hk => mixed_true ht T hV S (by omega) hp hk, fun _ hp _ hk => nx_true ht T hV S (by omega) hp hk,
    fun _ hj _ hk => last_true ht T hV S hN (by omega) hk, us_true ht T hV S hz (by omega)⟩, fun j hj s hk => by
    rw [last_true ht T hV S hN (by omega) hk]
    simp only [got, if_pos hj, zero_add]
    exact mul_one _⟩
end MoulinHelped.Packed.Tru
