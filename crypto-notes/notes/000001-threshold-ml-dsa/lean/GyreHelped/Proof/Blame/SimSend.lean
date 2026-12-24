import GyreHelped.Proof.Blame.SimStep
import GyreHelped.Proof.Blame.SimMidJoint
/-! # Public blame, simulation: a sent message against the reduction's

When an honest signer sends a row, the true run shows its message from dealt values that `kappa1` drew; the reduction shows a
uniform message, or the last one that its sums fix. Row by row, the two agree in law, and what `kappa1` draws afterwards
is the rest of the row, given the message. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Msg
variable (Γ : Setting N)

/-- Signer `j`'s message on a row from its dealt values `d`, under the challenge `c`. -/
def msgOf (B : Batch N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (d : Msg N r) : Msg N r :=
  (d.1 + toRow (8 • scale (rowChal row c) (weight B.S j • (B.pub.delta j + (B.sg j).rho))),
    fun i => if i ∈ B.S then d.2.1 i + 8 • combine (rowChal row c) (fun k => ((B.sg j).keyTags k).1 i) else 0,
    d.2.2 + 8 • combine (rowChal row c) fun k => ((B.sg j).keyTags k).2)

theorem message_eq_msgOf (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) :
    message B t j row c = msgOf B j row c ((t.sg j).dealt row) := rfl

/-- The reduction's message that is not the last of its row: uniform, with the coordinator's tag. -/
def hMsg (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (p : Vec 6 Fq × (Fin N → Tag r)) :
    Msg N r :=
  (p.1, fun v => if v ∈ B.S then p.2 v else 0, shareTag B t j row c p.1 fun v => if v ∈ B.S then p.2 v else 0)

/-- Honest dealt values of a row with the tag shares off the batch as the attempt's own coins. -/
def normD (B : Batch N r) (t : Attempt N r) (row : Row) (D : Fin N → Msg N r) : Fin N → Msg N r := fun j =>
  if j ∈ B.S \ Γ.C then ((D j).1, fun i => if i ∈ B.S then (D j).2.1 i else ((t.sg j).dealt row).2.1 i, (D j).2.2)
  else D j

/-- **A message passes the coordinator's test** when its coordinator's tag and the signer's key tags are as the true
public values fix them. -/
theorem shareTag_msgOf {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} {c : Fin 256 → ℤ} {d : Msg N r}
    (hK2 : ∀ k, ((B.sg j).keyTags k).2 = mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • (B.sg j).rho))) +
      macTags B.co.tagKey B.S ((B.sg j).keyTags k).1 + B.co.keyPads j k - B.pub.keyCorr0 j k)
    (hd : d.2.2 = mac B.co.key d.1 + macTags B.co.tagKey B.S d.2.1 + t.co j row - t.pub.corr0 j row) :
    shareTag B t j row c (msgOf B j row c d).1 (msgOf B j row c d).2.1 = (msgOf B j row c d).2.2 := by
  simp only [shareTag, msgOf]
  set c' := rowChal row c
  set w := weight B.S j
  set ρ := (B.sg j).rho
  set δ := B.pub.delta j
  set kt := (B.sg j).keyTags
  have h1 : mac B.co.key (d.1 + toRow (8 • scale c' (w • (δ + ρ))) - toRow (8 • scale c' (w • δ))) =
      mac B.co.key d.1 + 8 • combine c' (fun k => mac B.co.key (toRow (scale (Pi.single k 1) (w • ρ)))) := by
    rw [add_sub_assoc, toRow_split, mac_add, mac_nsmul, mac_toRow_scale]
  have h2 : macTags B.co.tagKey B.S (fun i => if i ∈ B.S then d.2.1 i + 8 • combine c' (fun k => (kt k).1 i) else 0) =
      macTags B.co.tagKey B.S d.2.1 + 8 • combine c' (fun k => macTags B.co.tagKey B.S (kt k).1) := by
    rw [macTags_congr B.co.tagKey (u := d.2.1 + 8 • fun i => combine c' fun k => (kt k).1 i)
      (fun i hi => by simp [hi]), macTags_add, macTags_nsmul, macTags_combine]
  have h3 : B.co.keyPads j - B.pub.keyCorr0 j = (fun k => (kt k).2) -
      (fun k => mac B.co.key (toRow (scale (Pi.single k 1) (w • ρ)))) - (fun k => macTags B.co.tagKey B.S (kt k).1) := by
    funext k; simp only [Pi.sub_apply, kt, hK2 k]; abel
  rw [h1, h2, h3, combine_sub, combine_sub, hd]
  abel
end Msg


section AfterSend
variable (Γ : Setting N)

theorem send_sent_self (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r) : (t.send j row m).sent j row = some m := by
  simp [Attempt.send]

theorem send_sent_other (t : Attempt N r) {j j' : Fin N} {row row' : Row} (m : Msg N r) (h : j' ≠ j ∨ row' ≠ row) :
    (t.send j row m).sent j' row' = t.sent j' row' := by
  rcases h with h | h
  · simp [Attempt.send, update_of_ne h]
  · by_cases e : j' = j
    · subst e; simp [Attempt.send, update_of_ne h]
    · simp [Attempt.send, update_of_ne e]

theorem chalOf_send (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r) (i : Fin N) :
    (t.send j row m).chalOf Γ i = t.chalOf Γ i := rfl

theorem unsent_send {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} (m : Msg N r) :
    unsent Γ B (t.send j row m) row = (unsent Γ B t row).erase j := by
  ext i
  simp only [unsent, mem_filter, mem_erase]
  by_cases e : i = j
  · subst e; simp [send_sent_self]
  · rw [send_sent_other t m (Or.inl e)]; simp [e]

theorem unsent_send_other {B : Batch N r} {t : Attempt N r} {j : Fin N} {row row' : Row} (m : Msg N r) (h : row' ≠ row) :
    unsent Γ B (t.send j row m) row' = unsent Γ B t row' := by
  ext i
  simp only [unsent, mem_filter]
  rw [send_sent_other t m (Or.inr h)]

theorem knownDealt_send_other {B : Batch N r} {t : Attempt N r} {j j' : Fin N} {row row' : Row} (m : Msg N r)
    (h : j' ≠ j ∨ row' ≠ row) : knownDealt Γ B (t.send j row m) j' row' = knownDealt Γ B t j' row' := by
  unfold knownDealt
  split
  · rfl
  · rw [send_sent_other t m h]; rfl

theorem knownDealt_send_self {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} (m : Msg N r) (hj : j ∉ Γ.C) :
    knownDealt Γ B (t.send j row m) j row = dealtOf Γ B t j row m := by
  unfold knownDealt
  rw [if_neg hj, send_sent_self]; rfl

/-- **Reading a message off its dealt values.** -/
theorem dealtOf_msgOf {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} {c : Fin 256 → ℤ}
    (hc : rowChal row (t.chalOf Γ j) = rowChal row c) (d : Msg N r) :
    (dealtOf Γ B t j row (msgOf B j row c d)).1 = d.1 ∧ (dealtOf Γ B t j row (msgOf B j row c d)).2.2 = d.2.2 ∧
      ∀ i ∈ B.S, (dealtOf Γ B t j row (msgOf B j row c d)).2.1 i = d.2.1 i := by
  simp only [dealtOf, msgOf, hc]
  refine ⟨by abel, by abel, fun i hi => ?_⟩
  rw [if_pos hi]; abel
end AfterSend

section Congr
/-- Values with a given sum read only where the sum is read: targets that agree on `S` give the same law on `S`. -/
theorem mean_affU_congrS {U : Finset (Fin N)} (hU : U.card < q) (S : Finset (Fin N)) {s s' : Fin N → Tag r}
    (hs : ∀ i ∈ S, s i = s' i) (G : (Fin N → Fin N → Tag r) → ℝ≥0∞)
    (hG : ∀ y y' : Fin N → Fin N → Tag r, (∀ j, ∀ i ∈ S, y j i = y' j i) → G y = G y') :
    mean (affU U s) G = mean (affU U s') G := by
  rcases U.eq_empty_or_nonempty with hE | hne
  · subst hE; rw [affU_empty, affU_empty]
  · set a : Fin N → Tag r := (U.card : Fq)⁻¹ • (s' - s)
    have ha : ∑ j ∈ U, (fun _ : Fin N => a) j = s' - s := by
      simp only [sum_const, a]
      exact card_smul_inv hU hne (s' - s)
    have e := affU_map_add U s (fun _ => a)
    rw [ha, add_sub_cancel] at e
    rw [← e, mean_map]
    refine mean_congr _ fun y hy => hG _ _ fun j i hi => ?_
    have hsup := (affU_support hU hy).1
    by_cases hj : j ∈ U
    · simp only [if_pos hj, Pi.add_apply, a, Pi.smul_apply, Pi.sub_apply, hs i hi, sub_self, smul_zero, add_zero]
    · simp only [if_neg hj, hsup j hj, Pi.zero_apply]
end Congr

section Mid
variable (Γ : Setting N)

theorem sum_sdiff_erase {β : Type} [AddCommMonoid β] {S U : Finset (Fin N)} {j : Fin N} (hjS : j ∈ S) (hjU : j ∈ U)
    (f : Fin N → β) : ∑ i ∈ S \ U.erase j, f i = ∑ i ∈ S \ U, f i + f j := by
  have e : S \ U.erase j = insert j (S \ U) := by
    ext i; simp only [mem_sdiff, mem_erase, mem_insert]
    by_cases h : i = j
    · subst h; simp [hjS]
    · simp [h]
  rw [e, sum_insert (by simp [hjU]), add_comm]

/-- The honest dealt values of a row, from the values `y` and tag shares `a` drawn for the signers of `U`. -/
def fillRow (B : Batch N r) (t : Attempt N r) (row : Row) (U : Finset (Fin N)) (y : Fin N → Vec 6 Fq)
    (a : Fin N → Fin N → Tag r) : Fin N → Msg N r := fun j =>
  if j ∈ U then (y j, a j, mac B.co.key (y j) + macTags B.co.tagKey B.S (a j) + t.co j row - t.pub.corr0 j row)
  else knownDealt Γ B t j row

/-- The sum that the row's shares of `U` must have. -/
def rowSumR (B : Batch N r) (t : Attempt N r) (X : Vec 6 Fq) (row : Row) (U : Finset (Fin N)) : Vec 6 Fq :=
  X - t.pub.handed row - ∑ j ∈ B.S \ U, (knownDealt Γ B t j row).1

/-- The sums that the row's tag shares of `U` must have. -/
def rowSumT (B : Batch N r) (t : Attempt N r) (X : Vec 6 Fq) (row : Row) (U : Finset (Fin N)) : Fin N → Tag r := fun i =>
  mac (B.sg i).key X + (t.sg i).pads row - t.pub.corr i row - ∑ j ∈ B.S \ U, (knownDealt Γ B t j row).2.1 i

theorem rowDraw_eq (B : Batch N r) (t : Attempt N r) (X : Vec 6 Fq) (row : Row) :
    rowDraw Γ B t X row = (affU (unsent Γ B t row) (rowSumR Γ B t X row (unsent Γ B t row))).bind fun y =>
      (affU (unsent Γ B t row) (rowSumT Γ B t X row (unsent Γ B t row))).map (fillRow Γ B t row (unsent Γ B t row) y) := rfl

theorem rowSumR_send {B : Batch N r} {t : Attempt N r} {X : Vec 6 Fq} {row : Row} {j : Fin N} {U : Finset (Fin N)}
    (hjS : j ∈ B.S \ Γ.C) (hjU : j ∈ U) (m : Msg N r) :
    rowSumR Γ B (t.send j row m) X row (U.erase j) = rowSumR Γ B t X row U - (dealtOf Γ B t j row m).1 := by
  unfold rowSumR
  rw [sum_sdiff_erase (mem_sdiff.1 hjS).1 hjU, knownDealt_send_self Γ m (mem_sdiff.1 hjS).2]
  have e : ∑ i ∈ B.S \ U, (knownDealt Γ B (t.send j row m) i row).1 = ∑ i ∈ B.S \ U, (knownDealt Γ B t i row).1 :=
    sum_congr rfl fun i hi => by
      rw [knownDealt_send_other Γ m (Or.inl fun h => (mem_sdiff.1 hi).2 (by rw [h]; exact hjU))]
  rw [e]; simp only [Attempt.send]; abel

theorem rowSumT_send {B : Batch N r} {t : Attempt N r} {X : Vec 6 Fq} {row : Row} {j : Fin N} {U : Finset (Fin N)}
    (hjS : j ∈ B.S \ Γ.C) (hjU : j ∈ U) (m : Msg N r) (i : Fin N) :
    rowSumT Γ B (t.send j row m) X row (U.erase j) i = rowSumT Γ B t X row U i - (dealtOf Γ B t j row m).2.1 i := by
  unfold rowSumT
  rw [sum_sdiff_erase (mem_sdiff.1 hjS).1 hjU, knownDealt_send_self Γ m (mem_sdiff.1 hjS).2]
  have e : ∑ i' ∈ B.S \ U, (knownDealt Γ B (t.send j row m) i' row).2.1 i =
      ∑ i' ∈ B.S \ U, (knownDealt Γ B t i' row).2.1 i :=
    sum_congr rfl fun i' hi => by
      rw [knownDealt_send_other Γ m (Or.inl fun h => (mem_sdiff.1 hi).2 (by rw [h]; exact hjU))]
  rw [e]; simp only [Attempt.send]; abel

/-- **A message that is not the last of its row**: the true one from `kappa1`'s draw is uniform, as the reduction's, and
the rest of the row is drawn after it. -/
theorem rowDraw_send_mid (hN : N < q) {B : Batch N r} {t : Attempt N r} {X : Vec 6 Fq} {row : Row} {j : Fin N}
    {c : Fin 256 → ℤ} (hj : j ∈ unsent Γ B t row) (hne : ((unsent Γ B t row).erase j).Nonempty)
    (hc : rowChal row (t.chalOf Γ j) = rowChal row c)
    (hK2 : ∀ k, ((B.sg j).keyTags k).2 = mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • (B.sg j).rho))) +
      macTags B.co.tagKey B.S ((B.sg j).keyTags k).1 + B.co.keyPads j k - B.pub.keyCorr0 j k)
    (F : Msg N r → (Fin N → Msg N r) → ℝ≥0∞) :
    mean (rowDraw Γ B t X row) (fun D => F (msgOf B j row c (D j)) (normD Γ B t row D)) =
      mean (unif (Vec 6 Fq × (Fin N → Tag r))) fun p => mean (rowDraw Γ B (t.send j row (hMsg B t j row c p)) X row)
        fun D => F (hMsg B t j row c p) (normD Γ B t row D) := by
  have hjS : j ∈ B.S \ Γ.C := (mem_filter.1 hj).1
  have hU : (unsent Γ B t row).card < q := (card_le_univ _).trans_lt (by simpa using hN)
  have hU' : ((unsent Γ B t row).erase j).card < q := (card_erase_le).trans_lt hU
  have hUsub : ∀ i ∈ unsent Γ B t row, i ∈ B.S \ Γ.C := fun i hi => (mem_filter.1 hi).1
  generalize hUd : unsent Γ B t row = U at hj hne hU hU' hUsub
  simp only [rowDraw_eq, unsent_send, hUd, mean_bind, mean_map]
  rw [mean_affU_erase hU hj hne]
  -- the tag shares of the sent message too
  have e1 : ∀ v, (mean (affU (U.erase j) (rowSumR Γ B t X row U - v)) fun y =>
      mean (affU U (rowSumT Γ B t X row U)) fun a =>
        F (msgOf B j row c (fillRow Γ B t row U (update y j v) a j)) (normD Γ B t row (fillRow Γ B t row U (update y j v) a))) =
      mean (unif (Fin N → Tag r)) fun w => mean (affU (U.erase j) (rowSumR Γ B t X row U - v)) fun y =>
        mean (affU (U.erase j) (rowSumT Γ B t X row U - w)) fun a =>
          F (msgOf B j row c (fillRow Γ B t row U (update y j v) (update a j w) j))
            (normD Γ B t row (fillRow Γ B t row U (update y j v) (update a j w))) := fun v => by
    rw [mean_congr _ fun y _ => mean_affU_erase hU hj hne _ _, mean_comm]
  simp only [e1]
  -- the reduction's message as a shift of the dealt values
  set sh₀ : Vec 6 Fq := toRow (8 • scale (rowChal row c) (weight B.S j • (B.pub.delta j + (B.sg j).rho)))
  set kc : Fin N → Tag r := fun i => 8 • combine (rowChal row c) fun k => ((B.sg j).keyTags k).1 i
  rw [← mean_unif_equiv (Equiv.addRight ((sh₀, kc) : Vec 6 Fq × (Fin N → Tag r))), mean_unif_prod]
  refine mean_congr _ fun v _ => mean_congr _ fun w _ => ?_
  simp only [Equiv.coe_addRight]
  set p : Vec 6 Fq × (Fin N → Tag r) := (v, w) + (sh₀, kc)
  have hfj : ∀ y a, fillRow Γ B t row U (update y j v) (update a j w) j =
      (v, w, mac B.co.key v + macTags B.co.tagKey B.S w + t.co j row - t.pub.corr0 j row) := fun y a => by
    simp [fillRow, hj]
  have hmsg : msgOf B j row c (v, w, mac B.co.key v + macTags B.co.tagKey B.S w + t.co j row - t.pub.corr0 j row) =
      hMsg B t j row c p := by
    have hsh := shareTag_msgOf (t := t) (row := row) (c := c) hK2
      (d := (v, w, mac B.co.key v + macTags B.co.tagKey B.S w + t.co j row - t.pub.corr0 j row)) rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp -implicitDefEqProofs only [msgOf, hMsg, p, Prod.fst_add, sh₀]
    · funext i; simp only [msgOf, hMsg, p, Prod.snd_add, Pi.add_apply, kc]
    · rw [← hsh]
      simp only [hMsg, msgOf, p, Prod.fst_add, Prod.snd_add, kc]
      congr 1
  have hd := dealtOf_msgOf Γ (B := B) (t := t) hc (v, w, mac B.co.key v + macTags B.co.tagKey B.S w + t.co j row -
    t.pub.corr0 j row)
  rw [hmsg] at hd
  simp only [hfj, hmsg, rowSumR_send Γ hjS hj, hd.1]
  refine mean_congr _ fun y hy => ?_
  rw [mean_affU_congrS hU' B.S (s' := rowSumT Γ B (t.send j row (hMsg B t j row c p)) X row (U.erase j))
    (fun i hi => by rw [rowSumT_send Γ hjS hj, hd.2.2 i hi]; rfl)]
  · refine mean_congr _ fun a ha => congrArg (F _) ?_
    have hy0 := (affU_support hU' hy).1 j (by simp)
    have ha0 := (affU_support hU' ha).1 j (by simp)
    funext j'
    unfold normD fillRow
    by_cases hj' : j' = j
    · subst hj'
      rw [if_pos hjS, if_pos hjS, if_pos hj, if_neg (show j' ∉ U.erase j' by simp),
        knownDealt_send_self Γ _ (mem_sdiff.1 hjS).2]
      simp only [update_self]
      refine Prod.ext hd.1.symm (Prod.ext ?_ hd.2.1.symm)
      funext i
      dsimp only
      split
      · rename_i hi; exact (hd.2.2 i hi).symm
      · rfl
    · by_cases hjU : j' ∈ U
      · have hjU' : j' ∈ U.erase j := mem_erase.2 ⟨hj', hjU⟩
        rw [if_pos hjU, if_pos hjU']
        simp only [update_of_ne hj', Attempt.send]
      · have hjU' : j' ∉ U.erase j := fun h => hjU (mem_erase.1 h).2
        rw [if_neg hjU, if_neg hjU', knownDealt_send_other Γ _ (Or.inl hj')]
  · intro a a' haa
    have hS : ∀ j', ∀ i ∈ B.S, update a j w j' i = update a' j w j' i := fun j' i hi => by
      by_cases e : j' = j
      · subst e; simp
      · simp only [update_of_ne e]; exact haa j' i hi
    congr 1
    funext j'
    unfold normD fillRow
    split
    · split
      · refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; dsimp only; split
          · rename_i hi; exact hS j' i hi
          · rfl
        · dsimp only; rw [macTags_congr B.co.tagKey (hS j')]
      · rfl
    · rename_i hn
      rw [if_neg fun h => hn (hUsub j' h), if_neg fun h => hn (hUsub j' h)]
end Mid

section Last
variable (Γ : Setting N)

/-- The other signers' messages as the reduction reads them: each is its dealt values with the share and key-tag parts. -/
theorem other_eq {B : Batch N r} {t : Attempt N r} {row : Row} {c : Fin 256 → ℤ} {i : Fin N} (hiS : i ∈ B.S)
    (hsent : i ∉ Γ.C → (t.sent i row).isSome) (hci : i ∉ Γ.C → rowChal row (t.chalOf Γ i) = rowChal row c) :
    let other := if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0
    other.1 = (knownDealt Γ B t i row).1 + toRow (8 • scale (rowChal row c) (weight B.S i • (B.pub.delta i + (B.sg i).rho))) ∧
      ∀ v ∈ B.S, other.2.1 v = (knownDealt Γ B t i row).2.1 v + 8 • combine (rowChal row c) fun k => ((B.sg i).keyTags k).1 v := by
  intro other
  by_cases hC : i ∈ Γ.C
  · exact ⟨by simp [other, hC, knownDealt, message], fun v hv => by simp [other, hC, knownDealt, message, hv]⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hsent hC)
    simp only [other, if_neg hC, knownDealt, hm, Option.getD_some, dealtOf, hci hC]
    refine ⟨by abel, fun v _ => by abel⟩

/-- **The last message of a row**: the true one that `kappa1`'s draw makes is the reduction's, once the opened sum is the
hidden row with the shares' part and the key tags have the sums that the key corrections fix. -/
theorem rowDraw_send_last (hN : N < q) {B : Batch N r} {t : Attempt N r} {X Xo : Vec 6 Fq} {row : Row} {j : Fin N}
    {c : Fin 256 → ℤ} (hj : j ∈ unsent Γ B t row) (hlast : (unsent Γ B t row).erase j = ∅)
    (hc : rowChal row (t.chalOf Γ j) = rowChal row c)
    (hcs : ∀ i ∈ B.S \ Γ.C, rowChal row (t.chalOf Γ i) = rowChal row c)
    (hK1 : ∀ v ∈ B.S, ∀ k, ∑ i ∈ B.S, ((B.sg i).keyTags k).1 v = mac (B.sg v).key (toRow (scale (Pi.single k 1)
      (∑ i ∈ B.S, weight B.S i • (B.sg i).rho))) + (B.sg v).keyPads k - B.pub.keyCorr v k)
    (hK2 : ∀ k, ((B.sg j).keyTags k).2 = mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • (B.sg j).rho))) +
      macTags B.co.tagKey B.S ((B.sg j).keyTags k).1 + B.co.keyPads j k - B.pub.keyCorr0 j k)
    (hXo : Xo = X + toRow (8 • scale (rowChal row c) (∑ i ∈ B.S, weight B.S i • (B.pub.delta i + (B.sg i).rho))))
    (F : Msg N r → (Fin N → Msg N r) → ℝ≥0∞) :
    mean (rowDraw Γ B t X row) (fun D => F (msgOf B j row c (D j)) (normD Γ B t row D)) =
      mean (rowDraw Γ B (t.send j row (finishMsg B t j row c (lastMsg Γ B t j row c Xo))) X row)
        fun D => F (finishMsg B t j row c (lastMsg Γ B t j row c Xo)) (normD Γ B t row D) := by
  have hjS : j ∈ B.S \ Γ.C := (mem_filter.1 hj).1
  have hU1 : unsent Γ B t row = {j} := by rw [← insert_erase hj, hlast]; rfl
  have hU0 : unsent Γ B (t.send j row (finishMsg B t j row c (lastMsg Γ B t j row c Xo))) row = ∅ := by
    rw [unsent_send, hlast]
  rw [rowDraw_eq, rowDraw_eq, hU1, hU0, affU_single, affU_single, affU_empty, affU_empty]
  simp only [PMF.pure_bind, PMF.pure_map, mean_pure]
  set c' := rowChal row c
  set shr : Fin N → Vec 6 Fq := fun i => toRow (8 • scale c' (weight B.S i • (B.pub.delta i + (B.sg i).rho)))
  set kc : Fin N → Fin N → Tag r := fun i v => 8 • combine c' fun k => ((B.sg i).keyTags k).1 v
  have hsent : ∀ i ∈ B.S.erase j, i ∉ Γ.C → (t.sent i row).isSome := fun i hi hC => by
    have hi' : i ∉ unsent Γ B t row := by rw [hU1]; simpa using (mem_erase.1 hi).1
    simp only [unsent, mem_filter, not_and] at hi'
    have := hi' (mem_sdiff.2 ⟨(mem_erase.1 hi).2, hC⟩)
    exact Option.isSome_iff_ne_none.2 this
  have hoth : ∀ i ∈ B.S.erase j, (if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0).1 =
      (knownDealt Γ B t i row).1 + shr i ∧ ∀ v ∈ B.S, (if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0).2.1 v =
      (knownDealt Γ B t i row).2.1 v + kc i v := fun i hi =>
    other_eq Γ (mem_erase.1 hi).2 (hsent i hi) fun hC => hcs i (mem_sdiff.2 ⟨(mem_erase.1 hi).2, hC⟩)
  have hsd : B.S \ {j} = B.S.erase j := sdiff_singleton_eq_erase j B.S
  have hXo' : Xo = X + ∑ i ∈ B.S, shr i := by rw [hXo, ← toRow_scale_sum]
  -- the share
  have H1 : rowSumR Γ B t X row {j} + shr j = (lastMsg Γ B t j row c Xo).1 := by
    simp only [lastMsg, rowSumR, hsd]
    rw [sum_congr rfl fun i hi => (hoth i hi).1, sum_add_distrib, hXo', ← add_sum_erase B.S shr (mem_sdiff.1 hjS).1]
    abel
  -- the tag shares
  have H2 : ∀ v ∈ B.S, rowSumT Γ B t X row {j} v + kc j v = (lastMsg Γ B t j row c Xo).2 v := fun v hv => by
    simp only [lastMsg, rowSumT, hsd]
    rw [sum_congr rfl fun i hi => (hoth i hi).2 v hv, sum_add_distrib]
    have hρ : Xo - toRow (8 • scale c' (∑ i ∈ B.S, weight B.S i • B.pub.delta i)) =
        X + 8 • toRow (scale c' (∑ i ∈ B.S, weight B.S i • (B.sg i).rho)) := by
      rw [hXo]
      simp only [smul_add, sum_add_distrib, scale_add, toRow_add, toRow_nsmul]
      abel
    have hkp : (B.sg v).keyPads - B.pub.keyCorr v = (fun k => ∑ i ∈ B.S, ((B.sg i).keyTags k).1 v) -
        fun k => mac (B.sg v).key (toRow (scale (Pi.single k 1) (∑ i ∈ B.S, weight B.S i • (B.sg i).rho))) := by
      funext k; simp only [Pi.sub_apply, hK1 v hv k]; abel
    simp only [sumTag]
    rw [hρ, mac_add, mac_nsmul, mac_toRow_scale, hkp, combine_sub, combine_sum, smul_sub, Finset.smul_sum,
      ← add_sum_erase B.S (fun i => 8 • combine (rowChal row c) fun k => ((B.sg i).keyTags k).1 v) (mem_sdiff.1 hjS).1]
    simp only [kc]
    abel
  set d : Msg N r := fillRow Γ B t row {j} (update 0 j (rowSumR Γ B t X row {j})) (update 0 j (rowSumT Γ B t X row {j})) j
  have hdj : d = (rowSumR Γ B t X row {j}, rowSumT Γ B t X row {j}, mac B.co.key (rowSumR Γ B t X row {j}) +
      macTags B.co.tagKey B.S (rowSumT Γ B t X row {j}) + t.co j row - t.pub.corr0 j row) := by
    simp [d, fillRow]
  have hm1 : (msgOf B j row c d).1 = (finishMsg B t j row c (lastMsg Γ B t j row c Xo)).1 := by
    rw [hdj]; exact H1
  have hm2 : (msgOf B j row c d).2.1 = (finishMsg B t j row c (lastMsg Γ B t j row c Xo)).2.1 := by
    rw [hdj]; funext v; simp only [msgOf, finishMsg]
    split
    · rename_i hv; exact H2 v hv
    · rfl
  have hmsg : msgOf B j row c d = finishMsg B t j row c (lastMsg Γ B t j row c Xo) := by
    refine Prod.ext hm1 (Prod.ext hm2 ?_)
    have hsh := shareTag_msgOf (t := t) (row := row) (c := c) hK2 (d := d) (by rw [hdj])
    rw [← hsh, hm1, hm2]; rfl
  have hdd := dealtOf_msgOf Γ (B := B) (t := t) hc d
  rw [hmsg] at hdd
  rw [hmsg]
  congr 1
  funext j'
  unfold normD fillRow
  by_cases e : j' = j
  · subst e
    rw [if_pos hjS, if_pos hjS, if_pos (mem_singleton_self _), if_neg (notMem_empty _),
      knownDealt_send_self Γ _ (mem_sdiff.1 hjS).2]
    simp only [update_self]
    rw [hdj] at hdd
    refine Prod.ext hdd.1.symm (Prod.ext ?_ hdd.2.1.symm)
    funext i; dsimp only
    split
    · rename_i hi; exact (hdd.2.2 i hi).symm
    · rfl
  · simp only [mem_singleton, e, if_false, notMem_empty, knownDealt_send_other Γ _ (Or.inl e)]
end Last
end GyreHelped.Blame
