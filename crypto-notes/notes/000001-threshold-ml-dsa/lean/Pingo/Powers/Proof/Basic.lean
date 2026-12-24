import Pingo.Powers.Statement.Lemmas
import Pingo.Seeds.Proof.Sharing
/-! Plain facts on messages, rounds, groups and points. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}

theorem keep_add (L : G.Lay) (r : ℕ) (m m' : G.Msg) : keep L r (m + m') = keep L r m + keep L r m' :=
  funext fun p => by simp only [keep, Pi.add_apply]; split_ifs <;> simp
theorem keep_zero (L : G.Lay) (r : ℕ) : keep L r (0 : G.Msg) = 0 := funext fun p => by simp [keep]
theorem keep_keep (L : G.Lay) (r : ℕ) (m : G.Msg) : keep L r (keep L r m) = keep L r m :=
  funext fun p => by simp only [keep]; split_ifs <;> rfl
/-- `keep` as a map of groups. -/
def keepHom (L : G.Lay) (r : ℕ) : G.Msg →+ G.Msg := ⟨⟨keep L r, keep_zero L r⟩, keep_add L r⟩
theorem keep_sum {ι : Type} (L : G.Lay) (r : ℕ) (s : Finset ι) (m : ι → G.Msg) :
    keep L r (∑ i ∈ s, m i) = ∑ i ∈ s, keep L r (m i) := map_sum (keepHom L r) m s
theorem keep_sub (L : G.Lay) (r : ℕ) (m m' : G.Msg) : keep L r (m - m') = keep L r m - keep L r m' := map_sub (keepHom L r) m m'
theorem keep_neg (L : G.Lay) (r : ℕ) (m : G.Msg) : keep L r (-m) = -keep L r m := map_neg (keepHom L r) m
theorem keep_congr {L : G.Lay} {r : ℕ} {m m' : G.Msg} (h : ∀ p, Uses L r p → m p = m' p) : keep L r m = keep L r m' :=
  funext fun p => by simp only [keep]; split_ifs with k; exact h p k; rfl
theorem keep_term (c : G.F) (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) :
    keep L r (term c L r v I) = term c L r v I := keep_keep _ _ _
theorem keep_message (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) :
    keep L (v.len + 1) (message L v t j) = message L v t j := by
  simp only [message, keep_add, keep_sum, termOf, keep_term, padOf, keep_keep]
theorem Uses.le {L : G.Lay} {r : ℕ} {p : G.Place} (h : Uses L r p) : 1 ≤ r ∧ r ≤ 31 := by
  cases p <;> simp only [Uses] at h <;> omega
theorem round_inj {r r' : ℕ} (h : r ≤ 31) (h' : r' ≤ 31) (e : round r = round r') : r = r' := by
  have := congrArg Fin.val e
  simp only [Setting.round, Fin.val_ofNat] at this
  omega

theorem reply_append (v w : G.Seen) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ v.length) : reply (v ++ w) r = reply v r := by
  unfold reply; rw [List.getElem?_append_left (by omega)]
theorem weight_append (v w : G.Seen) (hr : 30 ≤ v.length) : weight (v ++ w) = weight v := by
  funext a k; unfold Setting.weight; rw [List.getElem?_append_left (by omega)]
theorem mu_append (v w : G.Seen) (I : G.Inputs) (a : G.Ser) {u : ℕ} (h : u ≤ v.length) : mu (v ++ w) I a u = mu v I a u := by
  cases u with
  | zero => rfl
  | succ u => simp only [mu]; rw [reply_append v w (by omega) h]
/-- The terms of a round read the replies and words of earlier rounds only. -/
theorem term_append (c : G.F) (L : G.Lay) {r : ℕ} (v w : G.Seen) (I : G.Inputs) (hr : r ≤ v.length + 1) :
    term c L r (v ++ w) I = term c L r v I := keep_congr fun p hp => by
  cases p with
  | some a => simp only [form]; rw [mu_append v w I a (by omega)]
  | none =>
    obtain rfl : r = 31 := hp
    simp only [form]
    rw [weight_append v w (by omega)]
    refine congrArg (fun y => c * (y - I.mask 31 none)) (sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_)
    rw [mu_append v w I a (by omega), mu_append v w I a (by omega), mu_append v w I a (by omega)]
theorem mu_congr (v : G.Seen) {I I' : G.Inputs} (a : G.Ser) {u : ℕ} (h : I.secret = I'.secret)
    (h' : 1 ≤ u → I.mask u (some a) = I'.mask u (some a)) : mu v I a u = mu v I' a u := by
  cases u with
  | zero => simp only [mu, h]
  | succ u => simp only [mu, h' (by omega)]
/-- The form of a round reads the masks of earlier rounds only. -/
theorem form_congr {L : G.Lay} {r : ℕ} (v : G.Seen) {I I' : G.Inputs} (h : I.secret = I'.secret)
    (h' : ∀ u p, u < r → Uses L u p → I.mask u p = I'.mask u p) {p : G.Place} (hp : Uses L r p) :
    form L r v I p = form L r v I' p := by
  cases p with
  | some a => simp only [form]; rw [h, mu_congr v a h fun k => h' _ _ (by omega) ⟨hp.1, k, by have := hp.2.2; omega⟩]
  | none =>
    obtain rfl : r = 31 := hp
    refine sum_congr rfl fun a ha => sum_congr rfl fun k _ => ?_
    rw [h, mu_congr v a h fun _ => h' _ _ (by omega) ⟨ha, by omega, by omega⟩,
      mu_congr v a h fun _ => h' _ _ (by omega) ⟨ha, by omega, by omega⟩,
      mu_congr v a h fun _ => h' _ _ (by omega) ⟨ha, by omega, by omega⟩]
theorem term_congr (c : G.F) {L : G.Lay} {r : ℕ} (v : G.Seen) {I I' : G.Inputs} (h : I.secret = I'.secret)
    (h' : ∀ u p, u ≤ r → Uses L u p → I.mask u p = I'.mask u p) : term c L r v I = term c L r v I' :=
  keep_congr fun p hp => by rw [form_congr v h (fun u q k => h' u q k.le) hp, h' r p le_rfl hp]

theorem group_injective (L : G.Lay) : Injective (group L : Sets G.T G.f → G.Group) := fun U U' h => by
  have : univ \ U.1 = univ \ U'.1 := map_injective L.S h
  exact Subtype.ext (by simpa [← compl_eq_univ_sdiff] using this)
theorem mem_group (L : G.Lay) (U : Sets G.T G.f) (j : Fin G.T) : L.S j ∈ group L U ↔ j ∉ U.1 := by simp [group]
theorem secret_group (L : G.Lay) (U : Sets G.T G.f) : G.Secret (group L U) ↔ ∀ j, ¬ Honest L j → j ∈ U.1 := by
  simp only [Secret, group, disjoint_left, mem_map, mem_sdiff, mem_univ, true_and, Honest, not_not]
  constructor
  · intro h j hj; by_contra n; exact h ⟨j, n, rfl⟩ hj
  · rintro h _ ⟨j, n, rfl⟩ hj; exact n (h j hj)
theorem secret_pair (L : G.Lay) (j l : Fin G.T) : G.Secret (pair L j l) ↔ Honest L j ∧ Honest L l := by
  simp [Secret, pair, Honest]
theorem pair_comm (L : G.Lay) (j l : Fin G.T) : pair L j l = pair L l j := Finset.pair_comm _ _
theorem pair_eq {L : G.Lay} {j l j' l' : Fin G.T} (h : pair L j l = pair L j' l') :
    (j = j' ∧ l = l') ∨ (j = l' ∧ l = j') := by
  have : ({L.S j, L.S l} : Set G.Party) = {L.S j', L.S l'} := by
    have := congrArg (fun s : Finset G.Party => (s : Set G.Party)) h
    simpa [pair] using this
  simpa [Set.pair_eq_pair_iff] using this
theorem card_corrupt (ok : G.Ok) (L : G.Lay) : #{j | ¬ Honest L j} ≤ G.f := by
  refine le_trans (card_le_card_of_injOn L.S (fun j hj => ?_) L.S.injective.injOn) ok.few
  simpa [Honest] using hj
theorem exists_two_honest (ok : G.Ok) (L : G.Lay) : ∃ j l, j ≠ l ∧ Honest L j ∧ Honest L l := by
  have h := card_filter_add_card_filter_not (s := univ) (Honest L)
  have h1 := card_corrupt ok L
  have h2 := ok.majority
  have h3 := ok.one
  rw [card_univ, Fintype.card_fin] at h
  have h4 : #{j | Honest L j} + #{j | ¬ Honest L j} = G.T := by convert h
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.1 (show 1 < #{j | Honest L j} by omega)
  exact ⟨j, l, ne, by simpa using hj, by simpa using hl⟩

theorem sign_swap {j l : Fin G.T} (ne : j ≠ l) : (sign l j : G.F) = -sign j l := by
  unfold sign
  rcases lt_or_gt_of_ne ne with h | h
  · rw [if_neg h.not_gt, if_pos h]
  · rw [if_pos h, if_neg h.not_gt, neg_neg]
theorem sign_sq (j l : Fin G.T) : (sign j l : G.F) * sign j l = 1 := by unfold sign; split_ifs <;> simp

theorem points_congr {L : G.Lay} {l : Fin G.T} {t t' : G.Table} {pid : G.Dg}
    (h : ∀ U : Sets G.T G.f, l ∉ U.1 → (∀ p, t (.secret pid p) (group L U) = t' (.secret pid p) (group L U)) ∧
      ∀ r p, t (.mask pid r p) (group L U) = t' (.mask pid r p) (group L U)) : points L l t pid = points L l t' pid := by
  unfold points inputs
  congr 1
  · funext p; exact Seeds.Proof.point_congr _ fun U hU => (h U hU).1 p
  · funext r p; exact Seeds.Proof.point_congr _ fun U hU => (h U hU).2 _ p
theorem inputs_congr (how : (Sets G.T G.f → G.F) → G.F) {L : G.Lay} {t t' : G.Table} {pid : G.Dg}
    (h : ∀ p, t (.secret pid p) = t' (.secret pid p)) (h' : ∀ r p, t (.mask pid r p) = t' (.mask pid r p)) :
    inputs how L t pid = inputs how L t' pid := by
  unfold inputs; simp only [h, h']
theorem mix_known {ι : Type} (hid k : ι → G.Group → G.F) (ℓ : ι) {A : G.Group} (h : ¬ G.Secret A) : mix hid k ℓ A = k ℓ A := if_neg h
theorem mix_hid {ι : Type} (hid k : ι → G.Group → G.F) (ℓ : ι) {A : G.Group} (h : G.Secret A) : mix hid k ℓ A = hid ℓ A := if_pos h
theorem mix_secrets (hid k : G.Table) : Table.secrets (mix hid k) = mix hid.secrets k.secrets := rfl

end Pingo.Powers.Proof
