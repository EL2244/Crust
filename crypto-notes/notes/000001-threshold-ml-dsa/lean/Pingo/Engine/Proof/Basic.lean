import Pingo.Engine.Statement.Lemmas
import Pingo.Seeds.Proof.Sharing
/-! Plain facts on messages, rounds, groups and points. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem keep_add (L : G.Lay) (r : ℕ) (m m' : G.Msg) : keep L r (m + m') = keep L r m + keep L r m' := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;>
    simp only [keep, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
theorem keep_zero (L : G.Lay) (r : ℕ) : keep L r (0 : G.Msg) = 0 := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp [keep]
theorem keep_keep (L : G.Lay) (r : ℕ) (m : G.Msg) : keep L r (keep L r m) = keep L r m := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp only [keep] <;> split_ifs <;> rfl
/-- `keep` as a map of groups. -/
def keepHom (L : G.Lay) (r : ℕ) : G.Msg →+ G.Msg := ⟨⟨keep L r, keep_zero L r⟩, keep_add L r⟩
theorem keep_sum {ι : Type} (L : G.Lay) (r : ℕ) (s : Finset ι) (m : ι → G.Msg) :
    keep L r (∑ i ∈ s, m i) = ∑ i ∈ s, keep L r (m i) := map_sum (keepHom L r) m s
theorem keep_term (c : G.F) (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) :
    keep L r (term c L r v I) = term c L r v I := keep_keep _ _ _
theorem keep_message (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) :
    keep L (v.len + 1) (message L v t j) = message L v t j := by
  simp only [message, keep_add, keep_sum, termOf, keep_term, padOf, keep_keep]
theorem msg_add_self (m : G.Msg) : m + m = 0 := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
  · exact CharTwo.add_self_eq_zero (m.1 p a)
  · exact CharTwo.add_self_eq_zero (m.2 k)
theorem bit_up (ok : G.Ok) (b : Bit) : G.bit (up G.F b) = b := by
  have : b = 0 ∨ b = 1 := by revert b; decide
  rcases this with rfl | rfl
  · simp
  · rw [map_one, ok.bit]

theorem number_val (b : Fin 13 → Bit) : (number b).val = ∑ l : Fin 13, 2 ^ l.val * (b l).val := by
  have lt : ∑ l : Fin 13, 2 ^ l.val * (b l).val < 2 ^ 13 := by
    have : ∀ l, (b l).val ≤ 1 := fun l => Nat.lt_succ_iff.1 (ZMod.val_lt (b l))
    calc ∑ l : Fin 13, 2 ^ l.val * (b l).val ≤ ∑ l : Fin 13, 2 ^ l.val * 1 :=
          sum_le_sum fun l _ => Nat.mul_le_mul_left _ (this l)
      _ < 2 ^ 13 := by decide
  have : number b = ((∑ l : Fin 13, 2 ^ l.val * (b l).val : ℕ) : Coin.Score) := by simp [number]
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
theorem bits_sum (n : ℕ) (h : n < 2 ^ 13) : ∑ l : Fin 13, 2 ^ l.val * (n.testBit l).toNat = n := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.toNat_testBit, Fin.val_succ, Fin.val_zero]
  norm_num at h ⊢
  omega
theorem number_digit (d : Coin.Score) : number (digit d) = d := by
  refine ZMod.val_injective _ ?_
  rw [number_val]
  refine Eq.trans (sum_congr rfl fun l _ => ?_) (bits_sum d.val (ZMod.val_lt d))
  unfold digit; cases d.val.testBit l <;> rfl
theorem digit_injective : Injective digit := LeftInverse.injective number_digit
theorem digit_bijective : Bijective digit :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digit_injective, by simp [ZMod.card]⟩
theorem digit_number (b : Fin 13 → Bit) : digit (number b) = b := by
  obtain ⟨d, rfl⟩ := digit_bijective.2 b
  rw [number_digit]

theorem count_eq (L : G.Lay) : count L = G.circ.products.length * L.atts.length + 1 := by
  simp [count, pairs, List.length_flatMap]
theorem levels_le_top (L : G.Lay) : levels (count L) ≤ G.top := by
  refine Nat.clog_mono_right 8 ?_
  rw [count_eq]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ L.nodup.length_le_card)
theorem last_lt (L : G.Lay) : last L < G.circ.depth + G.top + 2 := by
  have := levels_le_top L; unfold last; omega
theorem blocks_le (n i : ℕ) : blocks n i ≤ 8 := by
  unfold blocks
  split_ifs
  · have pos : 0 < span n 1 := by unfold span; positivity
    have : n ≤ 8 * span n 1 := by
      refine (Nat.le_pow_clog (by norm_num : 1 < 8) n).trans ?_
      unfold span levels
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul pos).2 (by omega))
  · rfl

theorem reply_append (v w : G.Seen) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ v.length) : reply (v ++ w) r = reply v r := by
  unfold reply; rw [List.getElem?_append_left (by omega)]
theorem coins_append (v w : G.Seen) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ v.length) : coins (v ++ w) r = coins v r := by
  unfold coins; rw [List.getElem?_append_left (by omega)]

section Circuit
variable {T' : ℕ} {C : Circuit T'} {R : Type} [CommRing R] [CharP R 2] {x : In C.Fair T' → R} {μ : C.P → R} {e e' : C.P → Bit}
theorem wire_congr {w : Wire (In C.Fair T') C.P} (h : ∀ q, .shown q ∈ w → e q = e' q) : C.wire x μ e w = C.wire x μ e' w := by
  unfold Circuit.wire
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  cases s with
  | shown q => simp only [Circuit.src, h q hs]
  | _ => rfl
theorem linear_congr {p : C.P} (h : ∀ q, C.Uses p q → e q = e' q) : C.linear x μ e p = C.linear x μ e' p := by
  unfold Circuit.linear
  rw [wire_congr fun q hq => h q (.inr (.inl hq))]
  refine congrArg _ (congrArg _ (List.map_congr_left fun s hs => ?_))
  rw [h s.1 (.inr (.inr ⟨s, hs, .inl rfl⟩)), wire_congr fun q hq => h q (.inr (.inr ⟨s, hs, .inr hq⟩))]
theorem opened_congr {p : C.P} (h : ∀ q, C.Uses p q → e q = e' q) : C.opened x μ e p = C.opened x μ e' p := by
  unfold Circuit.opened Circuit.form
  rw [linear_congr h]
  refine congrArg (· + _ + _) (congrArg _ (List.map_congr_left fun t ht => ?_))
  rw [wire_congr fun q hq => h q (.inl ⟨t, ht, .inl hq⟩), wire_congr fun q hq => h q (.inl ⟨t, ht, .inr hq⟩)]
end Circuit

theorem replies_append (hR : G.circ.Reads) (v w : G.Seen) (a : G.Att) {p : G.circ.P} (h : G.circ.round p ≤ v.length) :
    replies (v ++ w) a p = replies v a p := by
  unfold replies; rw [reply_append v w (hR.2.2.2.1 p).1 h]
theorem claim_append (hR : G.circ.Reads) (L : G.Lay) {i : ℕ} (v w : G.Seen) (I : G.Inputs)
    (hi : G.circ.depth + i ≤ v.length) : claim L (v ++ w) I i = claim L v I i := by
  induction i with
  | zero =>
    have e : replies (v ++ w) = replies v := funext fun a => funext fun p =>
      replies_append hR v w a ((hR.2.2.2.1 p).2.trans hi)
    have e' : weight L (v ++ w) = weight L v := funext fun p => funext fun a => by
      unfold Setting.weight; rw [coins_append v w ((hR.2.2.2.1 p).1.trans (hR.2.2.2.1 p).2) hi]
    simp only [claim, batch, e, e']
  | succ i ih =>
    simp only [claim]
    rw [ih (by omega), reply_append v w (by omega) (by omega), coins_append v w (by omega) (by omega)]
/-- The terms of a round read the replies and coins of earlier rounds only. -/
theorem term_append (hR : G.circ.Reads) (c : G.F) (L : G.Lay) {r : ℕ} (v w : G.Seen) (I : G.Inputs) (hr : r ≤ v.length + 1) :
    term c L r (v ++ w) I = term c L r v I := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp only [term, keep] <;> split_ifs with h
  · rw [opened_congr fun q hq => replies_append hR v w a (by have := hR.2.2.2.2 p q hq; omega)]
  · rfl
  · unfold element
    split_ifs with e
    · rw [claim_append hR L v w I (by unfold last at e; omega)]
    · have : IsLevel L r := (h.resolve_right fun h => e h.1).1
      simp only
      rw [claim_append hR L v w I (by have := this.1; omega)]
  · rfl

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
theorem exists_secret_without (ok : G.Ok) (L : G.Lay) {i : Fin G.T} (hi : Honest L i) :
    ∃ U : Sets G.T G.f, G.Secret (group L U) ∧ i ∉ U.1 := by
  obtain ⟨U, hU, h⟩ := Seeds.Proof.exists_hidden (C := {j | ¬ Honest L j}) (i := i) ok.majority (card_corrupt ok L)
    (by simpa using hi)
  exact ⟨U, (secret_group L U).2 fun j hj => hU (by simpa using hj), h⟩
theorem exists_two_honest (ok : G.Ok) (L : G.Lay) : ∃ j l, j ≠ l ∧ Honest L j ∧ Honest L l := by
  have h := card_filter_add_card_filter_not (s := univ) (Honest L)
  have h1 := card_corrupt ok L
  have h2 := ok.majority
  have h3 := ok.one
  rw [card_univ, Fintype.card_fin] at h
  have h4 : #{j | Honest L j} + #{j | ¬ Honest L j} = G.T := by convert h
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.1 (show 1 < #{j | Honest L j} by omega)
  exact ⟨j, l, ne, by simpa using hj, by simpa using hl⟩
theorem exists_honest_slot (ok : G.Ok) (L : G.Lay) (a : G.Att) : ∃ s, Honest L (L.act a s) := by
  by_contra n
  have : #(univ : Finset (Fin G.T')) ≤ #{j | ¬ Honest L j} :=
    card_le_card_of_injOn (L.act a) (fun s _ => by simpa using fun h => n ⟨s, h⟩) (L.act a).injective.injOn
  have h1 := card_corrupt ok L
  have h2 := ok.active
  rw [card_univ, Fintype.card_fin] at this
  omega

theorem points_congr {L : G.Lay} {l : Fin G.T} {t t' : G.Table} {pid : G.Dg}
    (h : ∀ A, L.S l ∈ A → t.draw pid A = t'.draw pid A ∧ t.bits pid A = t'.bits pid A) :
    points L l t pid = points L l t' pid := by
  have k := fun (U : Sets G.T G.f) (hU : l ∉ U.1) => h _ ((mem_group L U l).2 hU)
  unfold points inputs
  congr 1
  · funext a i
    rcases i with i | ⟨s, m⟩
    · exact Seeds.Proof.point_congr _ fun U hU => by rw [(k U hU).1]
    · exact Seeds.Proof.point_congr _ fun U hU => by simp only [without, (k U hU).2]
  · funext a p; exact Seeds.Proof.point_congr _ fun U hU => by rw [(k U hU).1]
  · funext i m; exact Seeds.Proof.point_congr _ fun U hU => by rw [(k U hU).1]
  · exact Seeds.Proof.point_congr _ fun U hU => by rw [(k U hU).1]
theorem inputs_congr (how : (Sets G.T G.f → G.F) → G.F) {L : G.Lay} {t t' : G.Table} {pid : G.Dg}
    (h : t.draw pid = t'.draw pid) (h' : t.bits pid = t'.bits pid) : inputs how L t pid = inputs how L t' pid := by
  unfold inputs; rw [h, h']

end Pingo.Engine.Proof
