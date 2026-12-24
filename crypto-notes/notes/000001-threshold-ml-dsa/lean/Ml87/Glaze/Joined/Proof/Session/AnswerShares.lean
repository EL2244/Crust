import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Joined.Proof.Session.StepsMasks
import Ml87.Glaze.Joined.Proof.Premises.Crew
-- A copy of `Glaze.Joined.Proof.Session.AnswerShares` at the constants of ML-DSA-87.
/-! # Sessions: sums of shares and of masks, and the ring of verifiers -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ}

theorem share_heldBy (d : Deal Γ.ρ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : (d.heldBy i).share S i = d.share S i :=
  sum_congr rfl fun V hV => by simp only [Deal.heldBy, if_neg (mem_filter.1 hV).2]
theorem modp_add (u v : Common.Vec 7 ℤ) : modp (u + v) = modp u + modp v := funext fun i => by simp [modp]
theorem modp_sum {ι : Type} (s : Finset ι) (z : ι → Common.Vec 7 ℤ) : modp (∑ l ∈ s, z l) = ∑ l ∈ s, modp (z l) := funext fun i => by simp [modp]
theorem modp_scale (c : Chal) (v : Common.Vec 7 ℤ) : modp (scale c v) = scale c (modp v) := funext fun i => by
  simp only [modp, scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ZMod 1048573)), Int.cast_neg, Int.cast_id]
theorem timesShare_add (c : Chal) (x y : Pair) : timesShare (Γ := Γ) c (x + y) = timesShare (Γ := Γ) c x + timesShare (Γ := Γ) c y := by
  simp only [timesShare, Prod.fst_add, modp_add, scale_add, smul_add]
/-- The shares of the hidden members sum to the piece that the open deal lacks, plus their shares in the open deal. -/
theorem shares_sum (hρ : Γ.OnLines) (Z : ℝ) (d : Deal Γ.ρ) {S : Finset (Party Γ.ρ)} (hS : #S = B.line.T') (c : Chal) :
    ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (d.share S l) = scale c (modp d.secret.1) +
      ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (((Γ.test U Z).seen d).share S l) - scale c (modp ((Γ.test U Z).seen d).secret.1) := by
  obtain ⟨c1, c2, -⟩ := Prem.set_card (U := U) hρ hS
  set o : Deal Γ.ρ := ⟨update d.piece U 0, d.estimate⟩ with ho
  have dvd : #(S \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have unit : ∀ ρ ∈ keys, ρ.D.Coprime 1048573 := by decide +kernel
  have s : d.secret = d.piece U + o.secret := by
    rw [Deal.secret, Deal.secret, Prem.sum_update_piece (mem_univ U) (fun _ x => x) rfl, add_sub_assoc]
  have r (i) (hi : i ∈ S \ U.1) : d.share S i = (Γ.ρ.D / #(S \ U.1)) • d.piece U + o.share S i :=
    Prem.sum_update_piece (s := {V | i ∉ V.1}) (U := U) (by simpa using (mem_sdiff.1 hi).2)
      (fun V x => (Γ.ρ.D / #(S \ V.1)) • x) (by simp) d.piece
  have e (m : ℕ) (x : Pair) : modp (m • x).1 = (m : ZMod 1048573) • modp x.1 := funext fun i => by simp [modp]
  have one : #(S \ U.1) • timesShare (Γ := Γ) c ((Γ.ρ.D / #(S \ U.1)) • d.piece U) = scale c (modp (d.piece U).1) := by
    rw [timesShare, e, scale_smul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod 1048573), smul_smul, mul_left_comm, ← Nat.cast_mul,
      Nat.mul_div_cancel' dvd, mul_comm (_ : ZMod _), ZMod.coe_mul_inv_eq_one _ (unit _ hρ.1), one_smul]
  show _ = _ + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (o.share S l) - scale c (modp o.secret.1)
  rw [sum_congr rfl fun i hi => by rw [r i hi, timesShare_add], sum_add_distrib, sum_const, one, s, Prod.fst_add, modp_add, scale_add]
  abel
/-- The masks between hidden members cancel. -/
theorem masks_cancel (K : Party Γ.ρ → Party Γ.ρ → B32) (lab : Dig) (H : Finset (Party Γ.ρ)) (T : Table Γ) :
    ∑ l ∈ H, maskSum (fun l' => K (min l l') (max l l')) lab l (H.erase l) T = 0 := by
  let A (l l' : Party Γ.ρ) : Response := if l < l' then (T (.mask (K l l') lab)).getD 0 else 0
  have e (l) : maskSum (fun l' => K (min l l') (max l l')) lab l (H.erase l) T = ∑ l' ∈ H, (A l l' - A l' l) := by
    rw [← sum_erase (a := l) H (sub_self _)]
    refine sum_congr rfl fun l' h => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase h) with c | c
    · simp only [A, if_pos c, if_neg c.not_gt, zero_sub]; rw [min_eq_right c.le, max_eq_left c.le]
    · simp only [A, if_pos c, if_neg c.not_gt, sub_zero]; rw [min_eq_left c.le, max_eq_right c.le]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]
/-- The link is linear in the shares. -/
theorem linkOf_gap {ι : Type} (lam : Columns) (D : Finset ι) (f : ι → Four × Four) (y : Four × Four) :
    linkOf lam (∑ l ∈ D, f l - y).1 (∑ l ∈ D, f l - y).2 = ∑ l ∈ D, linkOf lam (f l).1 (f l).2 - linkOf lam y.1 y.2 := by
  simp only [linkOf, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply, sub_smul, sum_smul, sum_sub_distrib,
    sum_add_distrib]
  rw [sum_comm]; abel
/-- Each member of `U` in a set lies before some hidden member. -/
theorem exists_verifier {S : Finset (Party Γ.ρ)} (hS : Γ.ρ.T - 1 < #S) {l} (hl : l ∈ S) (hu : l ∈ U.1) : ∃ i ∈ S \ U.1, l ∈ before S i := by
  let r (x : Party Γ.ρ) := #{y ∈ S | y < x}
  have lt {x} (hx : x ∈ S) : r x < #S := card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)
  have mono {x y} (hx : x ∈ S) (h : x < y) : r x < r y := card_lt_card ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans h⟩,
    fun c => lt_irrefl x (mem_filter.1 (c (mem_filter.2 ⟨hx, h⟩))).2⟩
  let f (x) := (r x + #S - r l) % #S
  have val {x} (hx : x ∈ S) : f x = if r l ≤ r x then r x - r l else r x + #S - r l := by
    have := lt hx; have := lt hl
    split_ifs
    · exact (congrArg (· % #S) (by omega)).trans ((Nat.add_mod_right (r x - r l) _).trans (Nat.mod_eq_of_lt (by omega)))
    · exact Nat.mod_eq_of_lt (by omega)
  have inj : Set.InjOn f S := fun x hx y hy e => by_contra fun ne => by
    rw [val hx, val hy] at e
    have := lt hx; have := lt hy; have := lt hl
    rcases lt_or_gt_of_ne ne with c | c
    · have := mono hx c; split_ifs at e <;> omega
    · have := mono hy c; split_ifs at e <;> omega
  have onto : S.image f = range #S := eq_of_subset_of_card_le (image_subset_iff.2 fun _ _ => mem_range.2 (Nat.mod_lt _ (by omega)))
    (by rw [card_image_of_injOn inj, card_range])
  by_contra! c
  have sub : range (Γ.ρ.T - 1 + 1) ⊆ U.1.image f := fun y hy => by
    have hy := mem_range.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (onto ▸ mem_range.2 (by omega) : y ∈ S.image f)
    refine mem_image_of_mem f (by_contra fun e => c x (mem_sdiff.2 ⟨hx, e⟩) (mem_filter.2 ⟨hl, mem_Icc.2 ⟨?_, Nat.le_of_lt_succ hy⟩⟩))
    exact Nat.pos_of_ne_zero fun z => e (inj hx hl (z.trans (by rw [val hl, if_pos le_rfl, Nat.sub_self])) ▸ hu)
  have := (card_le_card sub).trans card_image_le
  rw [card_range, U.2] at this; omega
/-- The key of two hidden parties names the pair. -/
theorem Lone.pair {K : Party Γ.ρ → Party Γ.ρ → B32} (h : Lone U K) {i l i' l'} (ne : i ≠ l) (hi : i ∉ U.1) (hl : l ∉ U.1)
    (e : K (min i l) (max i l) = K (min i' l') (max i' l')) : i = i' ∧ l = l' ∨ i = l' ∧ l = i' := by
  have := h _ _ _ _ (min_lt_max.2 ne) min_le_max (by rcases min_choice i l with c | c <;> rwa [c])
    (by rcases max_choice i l with c | c <;> rwa [c]) e
  rcases le_total i l with c | c <;> rcases le_total i' l' with c' | c' <;>
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, c, c'] at this <;> tauto
theorem mixed_hidden (K K' : Party Γ.ρ → Party Γ.ρ → B32) {i l} (hi : i ∉ U.1) (hl : l ∉ U.1) :
    mixed U K K' (min i l) (max i l) = K' (min i l) (max i l) :=
  if_pos ⟨by rcases min_choice i l with c | c <;> rwa [c], by rcases max_choice i l with c | c <;> rwa [c]⟩
theorem mixed_open (K K' : Party Γ.ρ → Party Γ.ρ → B32) (i) {l} (hl : l ∈ U.1) :
    mixed U K K' (min i l) (max i l) = K (min i l) (max i l) := if_neg fun c => by
  rcases le_total i l with e | e
  · exact c.2 (by rwa [max_eq_right e])
  · exact c.1 (by rwa [min_eq_right e])

end Glaze.Game.Joined.Sess
