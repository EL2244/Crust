import Pingo.Engine.Proof.ShowsValues
/-! The true replies fix the matched pieces (Lemma C3 (a)): the circuit first, then Open, then the levels. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {L : G.Lay} {v : G.Seen} {I I' : G.Inputs}

theorem size_le {n i : ℕ} (hi : i < levels n) : size n i ≤ blocks n (i + 1) * span n (i + 1) := by
  unfold size blocks
  have pos : 0 < span n 1 := by unfold span; positivity
  split_ifs with a b b
  · subst a
    have := Nat.div_add_mod (n + span n 1 - 1) (span n 1)
    have := Nat.mod_lt (n + span n 1 - 1) pos
    rw [mul_comm]
    simp only [zero_add]
    omega
  · omega
  · omega
  · unfold span
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem size_at_last (n : ℕ) : size n (levels n) ≤ 1 := by
  unfold size
  split_ifs with a
  · have := Nat.le_pow_clog (by norm_num : 1 < 8) n
    unfold levels at a
    rwa [a] at this
  · simp [span]

theorem lag_ne (ok : G.Ok) {b m : ℕ} (hb : b ≤ 8) (hm : m < b) {z : G.F} (hz : ¬ IsNode G.node z) : lag G.node b m z ≠ 0 := by
  refine prod_ne_zero_iff.2 fun k hk => ?_
  have k1 := mem_range.1 (mem_of_mem_erase hk)
  refine div_ne_zero (sub_ne_zero.2 fun e => hz ⟨k, by omega, e.symm⟩) (sub_ne_zero.2 fun e => ?_)
  exact ne_of_mem_erase hk (ok.node (show k < 15 by omega) (show m < 15 by omega) e.symm)

theorem fold_single {F : Type} [Field F] (ν : ℕ → F) {b B pos : ℕ} (hp : pos < b * B) {X X' : ℕ → F} {y : F}
    (h : ∀ k, X k = X' k + if k = pos then y else 0) (z : F) (k : ℕ) :
    fold ν b B X z k = fold ν b B X' z k + if k = pos % B then lag ν b (pos / B) z * y else 0 := by
  have B0 : 0 < B := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
  unfold fold
  split_ifs with a c c
  · subst c
    simp only [h, mul_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single (pos / B), if_pos (by rw [mul_comm]; exact Nat.div_add_mod pos B)]
    · intro m _ ne
      rw [if_neg, mul_zero]
      intro e
      apply ne
      rw [← e, Nat.add_comm, Nat.add_mul_div_right _ _ B0, Nat.div_eq_of_lt a, zero_add]
    · intro n
      exact absurd (mem_range.2 ((Nat.div_lt_iff_lt_mul B0).2 hp)) n
  · simp only [h, mul_add, sum_add_distrib]
    congr 1
    refine sum_eq_zero fun m _ => ?_
    rw [if_neg, mul_zero]
    intro e
    apply c
    rw [← e, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a]
  · exact absurd (c ▸ Nat.mod_lt _ B0) a
  · simp

theorem claim_Y (hx : I.x = I'.x) (hμ : I.μ = I'.μ) (i : ℕ) : (claim L v I i).Y = (claim L v I' i).Y := by
  induction i with
  | zero => simp only [claim, batch, hx, hμ]
  | succ i ih => simp only [claim, Triple.next, ih]
theorem claim_X (hx : I.x = I'.x) (hμ : I.μ = I'.μ) (hl : I.last = I'.last) (i : ℕ) :
    (claim L v I i).X = (claim L v I' i).X := by
  induction i with
  | zero => simp only [claim, batch, hx, hμ, hl]
  | succ i ih => simp only [claim, Triple.next, ih]

/-- The last mask enters `X` at one entry, with a weight that is not zero if no coin is a node. -/
theorem claim_last (ok : G.Ok) (hx : I.x = I'.x) (hμ : I.μ = I'.μ)
    (hc : ∀ r, IsLevel L r → ¬ IsNode G.node (coins v r G.first)) {i : ℕ} (hi : i ≤ levels (count L)) :
    ∃ pos < size (count L) i, ∃ c : G.F, c ≠ 0 ∧
      ∀ k, (claim L v I i).X k = (claim L v I' i).X k + if k = pos then c * (I.last - I'.last) else 0 := by
  induction i with
  | zero =>
    refine ⟨(pairs L).length, by simp [size, count], 1, one_ne_zero, fun k => ?_⟩
    simp only [claim, batch, hx, hμ]
    cases e : (pairs L)[k]? with
    | none => simp only; split_ifs <;> simp
    | some q =>
      have : k < (pairs L).length := (List.getElem?_eq_some_iff.1 e).1
      simp [this.ne]
  | succ i ih =>
    obtain ⟨pos, hp, c, hc0, h⟩ := ih (by omega)
    have hp' := hp.trans_le (size_le (show i < levels (count L) by omega))
    have B0 : 0 < span (count L) (i + 1) := by unfold span; positivity
    refine ⟨pos % span (count L) (i + 1), by simpa [size] using Nat.mod_lt _ B0,
      lag G.node (blocks (count L) (i + 1)) (pos / span (count L) (i + 1)) (coins v (G.circ.depth + i + 1) G.first) * c,
      mul_ne_zero (lag_ne ok (blocks_le _ _) ((Nat.div_lt_iff_lt_mul B0).2 hp')
        (hc _ ⟨by omega, by unfold last; omega⟩)) hc0, fun k => ?_⟩
    simp only [claim, Triple.next]
    rw [fold_single _ hp' h, mul_assoc]

/-- The messages for the rounds from 1 to `N` are kept, and later ones are zero. -/
def Upto (L : G.Lay) (N : ℕ) (δ : ℕ → G.Msg) : Prop := (∀ r, 1 ≤ r → keep L r (δ r) = δ r) ∧ ∀ r, N < r → δ r = 0

variable (m : Match G L) {pid : G.Dg} {δ δ' : ℕ → G.Msg} {t k : G.Table} {N : ℕ}

/-- Once the shifts agree on the circuit, the true replies at Open and at the levels fix the rest. -/
theorem Match.elements (ok : G.Ok) (hR : G.circ.Reads) (hN : N ≤ last L)
    (hc : N = last L → ∀ r, IsLevel L r → ¬ IsNode G.node (coins v r G.first)) (h : Upto L N δ) (h' : Upto L N δ')
    (bits : ∀ a ∈ L.atts, ∀ p, (δ (G.circ.round p)).1 p a = (δ' (G.circ.round p)).1 p a)
    (elts : ∀ r, 1 ≤ r → r ≤ N → (truth L r v (values L ((m.shift pid δ t).mix k) pid)).2 =
      (truth L r v (values L ((m.shift pid δ' t).mix k) pid)).2) : ∀ r, 1 ≤ r → δ r = δ' r := by
  have all : ∀ a p, (δ (G.circ.round p)).1 p a = (δ' (G.circ.round p)).1 p a := fun a p => by
    by_cases ha : a ∈ L.atts
    · exact bits a ha p
    · rw [← h.1 _ (hR.2.2.2.1 p).1, ← h'.1 _ (hR.2.2.2.1 p).1]; simp [keep, ha]
  have hx : (values L ((m.shift pid δ t).mix k) pid).x = (values L ((m.shift pid δ' t).mix k) pid).x := by
    funext a
    rw [values_x, values_x]
    funext i
    rcases i with i | ⟨s, l⟩
    · rw [m.xb_fair, m.xb_fair]
    · rw [m.xb_bit, m.xb_bit, all]
  have hμ : (values L ((m.shift pid δ t).mix k) pid).μ = (values L ((m.shift pid δ' t).mix k) pid).μ := by
    funext a
    rw [values_μ, values_μ]
    funext p
    rw [m.mb_eq, m.mb_eq, all]
  have op : (δ (last L)).2 0 = (δ' (last L)).2 0 := by
    rcases hN.eq_or_lt with e | e
    · obtain ⟨pos, hp, c, c0, q⟩ := claim_last (v := v) ok hx hμ (hc e) le_rfl
      obtain rfl : pos = 0 := by have := size_at_last (count L); omega
      have := congrFun (elts (last L) (by unfold last; omega) e.ge) 0
      simp only [truth, term, keep, and_self, or_true, if_true, one_mul, element] at this
      rw [q 0, if_pos rfl, add_eq_left, mul_eq_zero, m.last_eq, m.last_eq] at this
      simpa [sub_eq_zero] using this.resolve_left c0
    · rw [h.2 _ e, h'.2 _ e]
  have hl : (values L ((m.shift pid δ t).mix k) pid).last = (values L ((m.shift pid δ' t).mix k) pid).last := by
    rw [m.last_eq, m.last_eq, op]
  intro r r1
  by_cases le : r ≤ N
  swap
  · rw [h.2 r (by omega), h'.2 r (by omega)]
  rw [← h.1 r r1, ← h'.1 r r1]
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun j => ?_) <;> simp only [keep] <;> split_ifs with u
  · obtain ⟨rfl, -⟩ := u; exact all a p
  · rfl
  · rcases u with u | ⟨rfl, rfl⟩
    · have := congrFun (elts r r1 le) j
      simp only [truth, term, keep, u, and_self, true_or, if_true, one_mul, element, if_neg u.1.2.ne, Triple.psi,
        claim_X hx hμ hl, claim_Y hx hμ, m.level_eq pid _ t k u.1] at this
      exact add_left_cancel (add_left_cancel this)
    · exact op
  · rfl

/-- Lemma C3 (a): the true replies of the rounds up to `N` fix the matched pieces. -/
theorem Match.fixes (ok : G.Ok) (good : G.circ.Good) (hN : N ≤ last L)
    (hc : N = last L → ∀ r, IsLevel L r → ¬ IsNode G.node (coins v r G.first)) (h : Upto L N δ) (h' : Upto L N δ')
    (e : ∀ r, 1 ≤ r → r ≤ N → truth L r v (values L ((m.shift pid δ t).mix k) pid) =
      truth L r v (values L ((m.shift pid δ' t).mix k) pid)) : ∀ r, 1 ≤ r → δ r = δ' r := by
  refine m.elements ok good.1 hN hc h h' (fun a ha p => ?_) fun r r1 r2 => congrArg Prod.snd (e r r1 r2)
  obtain ⟨hx, hμ⟩ := good.2.1 (m.slot a) N (replies v a) (xb L ((m.shift pid δ t).mix k) pid a)
    (xb L ((m.shift pid δ' t).mix k) pid a) (mb L ((m.shift pid δ t).mix k) pid a) (mb L ((m.shift pid δ' t).mix k) pid a)
    (fun i => by rw [m.xb_fair, m.xb_fair])
    (fun b l o => by
      rw [m.xb_bit, m.xb_bit]
      rcases o with o | o
      · rw [if_neg o, if_neg o]
      · rw [h.2 _ o, h'.2 _ o])
    (fun p o => by rw [m.mb_eq, m.mb_eq, h.2 _ o, h'.2 _ o])
    fun p o => by
      have := congrFun (congrFun (congrArg Prod.fst (e _ (good.1.2.2.2.1 p).1 o)) p) a
      simpa only [truth_on_bits ok, ha, and_self, if_true] using this
  by_cases o : G.circ.Open p
  · obtain ⟨l, rfl⟩ := o
    have := congrFun hx (.inr (m.slot a, l))
    rw [m.xb_bit, m.xb_bit, if_pos rfl, if_pos rfl] at this
    exact add_left_cancel this
  · have := hμ p o
    rw [m.mb_eq, m.mb_eq] at this
    exact add_left_cancel this

/-- With the bits fixed, the true replies at masked places, at the levels and at Open fix the other matched pieces. -/
theorem Match.fixes_masks (ok : G.Ok) (hR : G.circ.Reads)
    (hc : ∀ r, IsLevel L r → ¬ IsNode G.node (coins v r G.first)) (h : Upto L (last L) δ) (h' : Upto L (last L) δ')
    (z : ∀ r l a, (δ r).1 (G.circ.out l) a = 0) (z' : ∀ r l a, (δ' r).1 (G.circ.out l) a = 0)
    (e : ∀ r, 1 ≤ r → r ≤ last L → (∀ p a, ¬ G.circ.Open p → (truth L r v (values L ((m.shift pid δ t).mix k) pid)).1 p a =
      (truth L r v (values L ((m.shift pid δ' t).mix k) pid)).1 p a) ∧
      (truth L r v (values L ((m.shift pid δ t).mix k) pid)).2 = (truth L r v (values L ((m.shift pid δ' t).mix k) pid)).2) :
    ∀ r, 1 ≤ r → δ r = δ' r := by
  refine m.elements ok hR le_rfl (fun _ => hc) h h' (fun a ha p => ?_) fun r r1 r2 => (e r r1 r2).2
  by_cases o : G.circ.Open p
  · obtain ⟨l, rfl⟩ := o; rw [z, z']
  have hx : xb L ((m.shift pid δ t).mix k) pid a = xb L ((m.shift pid δ' t).mix k) pid a := by
    funext i
    rcases i with i | ⟨s, l⟩
    · rw [m.xb_fair, m.xb_fair]
    · rw [m.xb_bit, m.xb_bit, z, z']
  have := masks_fixed (x := xb L ((m.shift pid δ' t).mix k) pid a) (e := replies v a)
    (μ := mb L ((m.shift pid δ t).mix k) pid a) (μ' := mb L ((m.shift pid δ' t).mix k) pid a) hR (fun q oq => by
      have := (e _ (hR.2.2.2.1 q).1 (by have := (hR.2.2.2.1 q).2; unfold last; omega)).1 q a oq
      simpa only [truth_on_bits ok, ha, and_self, if_true, hx] using this) p
  simp only [Circuit.mask, if_neg o, m.mb_eq] at this
  exact add_left_cancel this

end Pingo.Engine.Proof
