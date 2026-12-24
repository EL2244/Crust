import ExactSeeds.Shares.Witness.ControlsBlinds
/-! # Control: the own pads of a target of Verdict

A target adds a value of its own to the sum that it gets, and this value holds its pads with the other online parties. Without
these pads the values sent toward the target sum to a term in its hidden blind. Modulo `q` the coordinator knows the points of the
tested wire, since their degree is `f`. It solves for the blind, computes the value of the target, and passes on a false view. With
all pads and blinds in place, each function of all messages of the round passes with chance one over the size of the check field. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {u : G.Sight} {C : Finset G.H} {j v : G.H}
  {k : Check} {a : ℕ} {c : Rg}

/-- The factor of the hidden piece in the point of `j`. -/
abbrev factor (c : Rg) (j : G.H) : G.K c := (G.ptsK c).phi 0 G.plus.1 ((G.ptsK c).x j)
/-- The part of a point of a blind that the known streams give. -/
def knownPart (known : G.Streams) (x : G.Tag) (p : Fin 3) (v : G.H) (c : Rg) (i : Option Unit) (j : G.H) : G.K c :=
  ∑ U ∈ univ.erase G.plus, known.blind x U p v c i * (G.ptsK c).phi 0 U.1 ((G.ptsK c).x j)
theorem drawn_blind (hid known : G.Streams) (x p i) : drawn (G.ptsK c) (some j) (fun U => (hid.mix C known).blind x U p v c i) =
    knownPart known x p v c i j + hid.blind x G.plus p v c i * factor c j := by
  rw [drawn, Points.point_eq_sum, ← sum_erase_add _ _ (mem_univ G.plus)]
  congr 1
  · exact sum_congr rfl fun U h => by simp only [Streams.mix, if_neg (ne_of_mem_erase h)]
  · simp only [Streams.mix, if_true]

/-! ## The control -/

section Control
variable (A d u k a) (t known : G.Streams) (v)
/-- The value of Verdict modulo `q` from `j` toward `v`, if the target has no pads. The others keep their pads among themselves. -/
def unsealed (j : G.H) : G.K .long :=
  blinded A (d.at (some j)) t u k a v j .long + if j = v then 0 else sealing t u (univ.erase v) v j .long
/-- The points of the tested wire, from its value `e`, the named points and the known streams. -/
def knownPoints (e : G.K .long) : G.H → G.K .long := (G.ptsK .long).fill 0 G.plus.1 e fun l =>
  (u.seen a).tested A (hand (d.named l) known (u.seen a).tag (some l)) u.one k u.last .long none
/-- The factor of the hidden blind in the sum toward `v`, for the points `D` of the tested wire. -/
def slope (D : G.H → G.K .long) : G.K .long := ∑ j ∈ u.req.O.erase v, (G.ptsK .long).weight 0 u.req.O j * (factor .long j * D j)
/-- The move of the coordinator, from the sum `s` toward `v`, the points `D` and the known streams. -/
def solved (s : G.K .long) (D : G.H → G.K .long) : G.K .long :=
  let L := (G.ptsK .long).weight 0 u.req.O
  let κ := knownPart known (u.seen a).tag (position k) v .long none
  (-L v) * ((κ v + (s - ∑ j ∈ u.req.O.erase v, L j * (κ j * D j)) / slope u v D * factor .long v) * D v)
variable {A d u k a v}
theorem points_known (V : G.Valid) (hid : G.Streams) (j : G.H) : testedAt A d (hid.mix C known) u k a .long none (some j) =
    knownPoints A d u k a known (testedAt A d (hid.mix C known) u k a .long none none) j := by
  refine (((lies_tested V k a none).mono G.plus.2.ge).eq_fill (slotK V _) (Set.subset_univ _) (Set.mem_univ j)).trans ?_
  refine congrFun (Points.fill_congr _ _ _ fun l h => ?_) j
  have e : d.at (some l) = d.named l := funext₂ fun c w => Points.fill_mem (V.zero c) _ (d.named · c w) h
  rw [testedAt, Dealt.hand, e]
  exact congrArg (fun m => Seen.tested A _ ⟨_, m⟩ _ _ _ _ _) (funext fun y => y.pts.point_congr 0 fun U n => by
    simp only [Streams.mix, if_neg (show U ≠ G.plus from fun e => n (e ▸ h))])
theorem blinded_long (hid : G.Streams) (j : G.H) : blinded A (d.at (some j)) (hid.mix C known) u k a v j .long =
    (G.ptsK .long).weight 0 u.req.O j * ((knownPart known (u.seen a).tag (position k) v .long none j +
      hid.blind (u.seen a).tag G.plus (position k) v .long none * factor .long j) *
        testedAt A d (hid.mix C known) u k a .long none (some j)) := by
  have z (w) : (u.seen a).tested A w u.one k u.last .long (some ()) = 0 := by
    simp [Seen.tested, show ¬ Folds Γ k .long from fun h => h.2.2 rfl]
  simp only [blinded, Fintype.sum_option, Fintype.sum_unique, z, mul_zero, add_zero, drawn_blind]; rfl
/-- **Control.** Let `e` be the value of the tested wire, which the coordinator knows from its own lie. If the slope is not zero, its
move cancels the value that the target adds, for all hidden streams, and the test passes whatever `e` is. -/
theorem own_pads_dropped (V : G.Valid) (hid : G.Streams) {e} (he : testedAt A d (hid.mix C known) u k a .long none none = e)
    (ne : slope u v (knownPoints A d u k a known e) ≠ 0) :
    solved u v k a known (∑ j ∈ u.req.O.erase v, unsealed A d u v k a (hid.mix C known) j) (knownPoints A d u k a known e) +
      unsealed A d u v k a (hid.mix C known) v = 0 := by
  have pads : ∑ j ∈ u.req.O.erase v, (if j = v then 0 else sealing (hid.mix C known) u (univ.erase v) v j .long) = 0 := by
    refine Eq.trans (sum_congr rfl fun j h => ?_) (SeedEngine.Proof.Pad.sum_signed (u.req.O.erase v) fun p =>
      (hid.mix C known).verdict u.g v p .long)
    rw [if_neg (ne_of_mem_erase h), sealing, inter_erase, inter_univ, erase_right_comm]
  have sum : ∑ j ∈ u.req.O.erase v, unsealed A d u v k a (hid.mix C known) j = ∑ j ∈ u.req.O.erase v,
      (G.ptsK .long).weight 0 u.req.O j * (knownPart known (u.seen a).tag (position k) v .long none j * knownPoints A d u k a known e j) +
      hid.blind (u.seen a).tag G.plus (position k) v .long none * slope u v (knownPoints A d u k a known e) := by
    simp only [unsealed, sum_add_distrib, pads, add_zero, blinded_long, points_known known V, he, slope, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [solved, sum, add_sub_cancel_left, mul_div_cancel_right₀ _ ne, unsealed, if_pos rfl, add_zero, blinded_long, points_known known V, he]
  ring
/-- If one online party lies outside `C⁺` beside the target, as among three with one corrupt, the slope is zero only if the point of
this party is. -/
theorem slope_ne (V : G.Valid) (h : u.req.O.erase v \ G.plus.1 = {j}) {D : G.H → G.K .long} (ne : D j ≠ 0) : slope u v D ≠ 0 := by
  have hj := mem_sdiff.1 (h ▸ mem_singleton_self j)
  rw [slope, sum_eq_single_of_mem j hj.1 fun l hl n => by
    rw [factor, Points.phi_mem _ _ (by_contra fun k => n (mem_singleton.1 (h ▸ mem_sdiff.2 ⟨hl, k⟩))), zero_mul, mul_zero]]
  exact mul_ne_zero (Points.isUnit_weight (slotK V _) ..).ne_zero (mul_ne_zero (Points.isUnit_phi (slotK V _) hj.2).ne_zero ne)
end Control

/-! ## The contrast -/

/-- The change in the value from `j` toward `v` if `β` is added to the hidden blinds. -/
def change (A : Mat) (d : Dealt G) (t : G.Streams) (u : G.Sight) (k : Check) (a : ℕ) (β : G.H → G.Blinds) (v j : G.H) : G.Ver :=
  fun c => (G.ptsK c).weight 0 u.req.O j * ∑ i, β v c i * factor c j * testedAt A d t u k a c i (some j)
/-- A shift of the hidden blinds, with pads that take the change out of all values that are sent. -/
def hiddenShift (β : G.H → G.Blinds) (x : G.H → G.H → G.Ver) : G.Streams :=
  ⟨0, fun _ _ _ => β, 0, fun _ v p => ∑ j, if p = s(j, v) then signed j v (-x v j) else 0, 0⟩
theorem speech_same (h : C ⊆ G.plus.1) (q : u.check t₀ = some (k, a)) (μ hid known : G.Streams) {β : G.H → G.Blinds}
    (b : ∀ l ∈ C, β l = 0) :
    speech A t₀ d (Streams.mix C { shift (hiddenShift β (change A d (μ.mix C known) u k a β)) hid with mask := μ.mask } known) u j =
      speech A t₀ d (Streams.mix C { hid with mask := μ.mask } known) u j := by
  refine Prod.ext (by simp only [speech, message, padding, Streams.mix, shift, hiddenShift, Equiv.coe_fn_mk, add_zero]; rfl) ?_
  funext v c
  by_cases hv : v ∈ u.req.O.erase j
  swap
  · simp only [speech, message, if_neg hv]
  let x := change A d (μ.mix C known) u k a β
  have zero (n : ¬ ∀ i ∈ s(j, v), i ∉ C) : x v j = 0 := by
    funext c
    rcases (show j ∈ C ∨ v ∈ C from by_contra fun k => n (by simpa [not_or] using k)) with n | n
    · simp only [x, change, factor, Points.phi_mem _ _ (h n), mul_zero, zero_mul, sum_const_zero, Pi.zero_apply]
    · simp only [x, change, b v n, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero]
  have pads : sealing (Streams.mix C { shift (hiddenShift β x) hid with mask := μ.mask } known) u univ v j =
      sealing (Streams.mix C { hid with mask := μ.mask } known) u univ v j - x v j := by
    funext c
    simp only [sealing, inter_univ, Pi.sub_apply]
    rw [← sum_erase_add _ _ hv, ← sum_erase_add _ _ hv, add_sub_assoc]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      simp only [Streams.mix, shift, hiddenShift, Equiv.coe_fn_mk, Pi.add_apply]
      rw [sum_eq_zero fun i _ => if_neg fun e => ?_, add_zero]
      rcases Sym2.eq_iff.1 e with e | e
      exacts [ne_of_mem_erase hl e.2, ne_of_mem_erase hv e.1.symm]
    · simp only [Streams.mix, shift, hiddenShift, Equiv.coe_fn_mk, Pi.add_apply]
      split_ifs with n
      · rw [sum_eq_single j (fun i _ ne => if_neg fun e => ne (Sym2.congr_left.1 e).symm) (by simp), if_pos rfl, Pi.add_apply]
        unfold signed; split_ifs <;> simp [sub_eq_add_neg, add_comm]
      · rw [zero n, Pi.zero_apply, sub_zero]
  simp only [speech, message, if_pos hv, toward, q, Option.map_some, Option.getD_some]
  split_ifs
  · rw [pads]
    simp only [blinded, drawn_blind, shift, hiddenShift, Equiv.coe_fn_mk, Pi.add_apply, Pi.sub_apply, x, change, add_mul,
      sum_add_distrib, mul_add]
    exact (add_sub_assoc ..).symm.trans (sub_eq_iff_eq_add.2 (by rw [← add_assoc, add_right_comm]; rfl))
  · rfl
/-- **Contrast.** Fix the hidden masks, and let a tested value in the ring `c` differ from zero. Let the coordinator compute the sum
for an honest target by any function of all messages of the round. The test passes with chance at most one over the size of the
check field. The premise on degrees holds modulo `q` by `lies_tested`. -/
theorem verdict_sound (V : G.Valid) (h : C ⊆ G.plus.1) (hv : v ∈ u.req.O \ C) (μ known : G.Streams) {n i}
    (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c) (s : ∀ i, Lies (G.ptsK c) n (testedAt A d (μ.mix C known) u k a c i))
    (o : Γ.f + n < #u.req.O) (bad : testedAt A d (μ.mix C known) u k a c i none ≠ 0) (F : (G.H → G.Sent) → G.Ver) :
    mean (unif G.Streams) (fun hid => let t := Streams.mix C { hid with mask := μ.mask } known
      ind (Passes A t₀ d t u v (F fun j => speech A t₀ d t u j))) ≤ 1 / Fintype.card (G.K c) := by
  let t (hid : G.Streams) := Streams.mix C { hid with mask := μ.mask } known
  let β (y : G.K c) : G.H → G.Blinds := Pi.single v (Pi.single c (Pi.single i (y / testedAt A d (μ.mix C known) u k a c i none)))
  have un : (unif G.Streams).map (fun hid => F (fun j => speech A t₀ d (t hid) u j) c + toward A t₀ (d.at (some v)) (t hid) u v v c) =
      unif (G.K c) := unif_of_shift _ (fun y => shift (hiddenShift (β y) (change A d (μ.mix C known) u k a (β y)))) fun y hid => by
    set hid' := shift (hiddenShift (β y) (change A d (μ.mix C known) u k a (β y))) hid
    have same (j) : speech A t₀ d (t hid') u j = speech A t₀ d (t hid) u j := speech_same h q μ hid known
      fun l hl => Pi.single_eq_of_ne (fun e : l = v => (mem_sdiff.1 hv).2 (e ▸ hl)) _
    have own (x) : toward A t₀ (d.at (some v)) (t x) u v v c = verdictAt A t₀ d (t x) u v c - heardBy A t₀ d (t x) u v c :=
      eq_sub_of_add_eq' (congrFun (heardBy_add (mem_sdiff.1 hv).1) c)
    have e (n) : ∑ U, (t hid').blind (u.seen a).tag U (position k) v c n =
        ∑ U, (t hid).blind (u.seen a).tag U (position k) v c n + β y v c n := by
      rw [← sum_erase_add _ _ (mem_univ G.plus), ← sum_erase_add _ _ (mem_univ G.plus), add_assoc]
      congr 1
      · exact sum_congr rfl fun U hU => by simp only [t, Streams.mix, if_neg (ne_of_mem_erase hU)]
      · simp [t, hid', Streams.mix, shift, hiddenShift]
    have all : verdictAt A t₀ d (t hid') u v c = verdictAt A t₀ d (t hid) u v c + y := by
      rw [verdictAt_eq (t := t hid') V q w s o, verdictAt_eq (t := t hid) V q w s o]
      simp only [e, add_mul, sum_add_distrib, β, Pi.single_eq_same]
      refine congrArg₂ _ rfl ((sum_eq_single i (fun n _ ne => ?_) (by simp)).trans ?_)
      · rw [Pi.single_eq_of_ne ne, zero_mul]
      · rw [Pi.single_eq_same]; exact div_mul_cancel₀ _ bad
    simp only [own, all, heardBy, same, add_sub_right_comm, add_assoc]
  calc _ ≤ mean (unif G.Streams) fun hid =>
          ind (F (fun j => speech A t₀ d (t hid) u j) c + toward A t₀ (d.at (some v)) (t hid) u v v c = 0) :=
        mean_ind_mono _ fun hid _ p => p c w
    _ = _ := by rw [← mean_map (g := fun z => ind (z = 0)), un, mean_ind_eq, unif_apply, one_div]
end ExactSeeds.Shares.Witness
