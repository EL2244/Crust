import Pingo.Game.Inner.Responses.Release

/-! # Pingo: a response under the masks and locks of `dress` is uniform -/
noncomputable section
namespace Pingo.Game.Resp
open Classical Finset Function
open Common Pads
open Coin (rows)
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ} {vw : Dig} {y : Site Γ}
  {j q : Place Γ} {T T' : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {z v : Vec 5 Fq}

theorem respond_ne' (n : q ≠ j) : Inner.respond vw q ≠ .respond vw j := fun e => n (Inner.respond.inj e).2
theorem gap_self : gap C (⟨.respond vw j, z⟩ :: l) T vw ((valued s vw j v).value vw) y j = z - term C T vw y j - v := by
  simp only [gap, Ledger.got_hit, Option.getD_some, valued, if_true]
theorem gap_other (n : q ≠ j) : gap C (⟨.respond vw j, z⟩ :: l) T vw ((valued s vw j v).value vw) y q = gap C l T vw (s.value vw) y q := by
  simp only [gap, Ledger.got_skip (respond_ne' n), valued, if_neg fun e : (vw, q) = (vw, j) => n (congrArg Prod.snd e)]
theorem mem_tied {u} : q ∈ tied C (⟨.respond vw j, z⟩ :: l) vw u y ↔
    q ∈ tied C l vw u y ∨ q = j ∧ j ∈ hon C y ∧ (j ∈ Γ.keepers y.2.2.1 → u ≠ none) := by
  simp only [tied, mem_filter, Ledger.has_cons, Inner.respond.injEq, true_and]
  constructor
  · rintro ⟨a, rfl | b, c⟩
    exacts [.inr ⟨rfl, a, c⟩, .inl ⟨a, b, c⟩]
  · rintro (⟨a, b, c⟩ | ⟨rfl, a, c⟩)
    exacts [⟨a, .inr b, c⟩, ⟨a, .inl rfl, c⟩]
theorem ne_of_tied {u} (n : ¬ l.Has (.respond vw j)) (m : q ∈ tied C l vw u y) : q ≠ j := fun e => n (e ▸ (mem_filter.1 m).2.1)

variable (g : l.Legal C) (h : l.Allows C T' pick (.respond vw j)) (e : site l vw = some y) (f : s.locks vw = none)
include g h e f
theorem locked_wear (M : Pairs Γ) : locked (lay (wear C l (extra s) M) s) vw j
      (if j ∈ Γ.keepers y.2.2.1 then z - term C s.tapes vw y j - v - Seeds.pads (hon C y) (M vw) j else 0) =
    lay (wear C (⟨.respond vw j, z⟩ :: l) (extra (valued s vw j v)) M) (valued s vw j v) := by
  have k (w : Dig) (n : w ≠ vw) : lockAt C (⟨.respond vw j, z⟩ :: l) s.tapes w ((valued s vw j v).value w) =
      lockAt C l s.tapes w (s.value w) := by rw [lockAt_skip (respond_ne n) g h, valued_other n]
  have a : (locked (lay (wear C l (extra s) M) s) vw j
      (if j ∈ Γ.keepers y.2.2.1 then z - term C s.tapes vw y j - v - Seeds.pads (hon C y) (M vw) j else 0)).lock =
      fun w => lockAt C (⟨.respond vw j, z⟩ :: l) s.tapes w ((valued s vw j v).value w) (M w) := by
    funext w q
    by_cases n : w = vw
    · subst n
      by_cases n' : q = j
      · subst n'
        simp only [locked, if_true, lockAt, site_cons h e, Option.bind_some, Ledger.has_cons, true_or, gap_self]
      · simp only [locked, if_neg fun e : (w, q) = (w, j) => n' (congrArg Prod.snd e), lay, wear, extra, lockAt, site_cons h e, e,
          Option.bind_some, Ledger.has_cons, respond_ne' n', false_or, gap_other n']
    · rw [k w n]; exact if_neg fun e => n (congrArg Prod.fst e)
  have b : (wear C l (extra s) M).locks = (wear C (⟨.respond vw j, z⟩ :: l) (extra (valued s vw j v)) M).locks := by
    funext w
    by_cases n : w = vw
    · subst n; simp only [wear, extra, valued, f, Option.map_none]
    · exact congrArg (fun x => (s.locks w).map fun _ q => (x (M w) q).getD 0) (k w n).symm
  simp only [locked, lay] at a ⊢
  rw [a, b]; rfl
theorem fitted_respond (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (hj : j ∈ hon C y) (n : ¬ l.Has (.respond vw j)) (m : Pairs Γ) :
    fitted C (⟨.respond vw j, z⟩ :: l) (extra (valued s vw j v)) m = fitted C l (extra s) (m + Pi.single vw (toward (kep C y).min fun q =>
      if q = j ∧ j ∉ Γ.keepers y.2.2.1 then z - (term C s.tapes vw y j + v + Seeds.pads (hon C y) (m vw) j) else 0)) := by
  funext w
  by_cases ne : w = vw
  · subst ne
    obtain ⟨k, hk, lead⟩ := exists_lead r few y
    have f' : (valued s w j v).locks w = none := f
    have t' : (valued s w j v).tapes = s.tapes := rfl
    simp only [fitted, extra, f, f', t', maskAt, e, site_cons h e, Option.elim_some, lead, Pi.add_apply, Pi.single_eq_same]
    refine (fix_more (kep_subset hk) (fun q hq => mem_tied.2 (.inl hq)) (fun q hq => ?_) _ fun q _ => ?_).symm
    · rw [goal, goal, gap_other (ne_of_tied n hq)]
    · refine if_ctx_congr ?_ (fun c => ?_) fun _ => rfl
      · rw [mem_sdiff, mem_tied]
        exact ⟨fun c => ⟨.inr ⟨c.1, hj, fun d => (c.2 d).elim⟩, fun d => ne_of_tied n d c.1⟩,
          fun c => (c.1.resolve_left c.2).imp_right fun d k => d.2 k rfl⟩
      · obtain ⟨rfl, -, -⟩ := (mem_tied.1 (mem_sdiff.1 c).1).resolve_left (mem_sdiff.1 c).2
        simp only [goal, gap_self, Option.elim_none, ite_self]; abel
  · have t' : (valued s vw j v).tapes = s.tapes := rfl
    have f' : (valued s vw j v).locks = s.locks := rfl
    simp only [fitted, extra, t', f', valued_other ne, maskAt_skip (respond_ne ne) g h, Pi.add_apply, Pi.single_eq_of_ne ne, add_zero]
omit g f in
theorem pads_fitted (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (hj : j ∈ hon C y) (kj : j ∉ Γ.keepers y.2.2.1) (m : Pairs Γ) :
    Seeds.pads (hon C y) (fitted C (⟨.respond vw j, z⟩ :: l) (extra (valued s vw j v)) m vw) j = z - term C s.tapes vw y j - v := by
  obtain ⟨k, hk, lead⟩ := exists_lead r few y
  simp only [fitted, extra, maskAt, site_cons h e, Option.elim_some, lead]
  have ne : k ≠ j := by rintro rfl; exact kj (mem_filter.1 hk).1
  rw [pads_fix (kep_subset hk) ne, if_pos (mem_tied.2 (.inr ⟨rfl, hj, fun d => (kj d).elim⟩)), goal,
    if_neg kj, sub_zero]
  exact gap_self
omit g e f in
theorem fits_respond (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (g : Good C l s) : Fits C key part l s (.respond vw j) := fun t φ => by
  obtain ⟨y, e, hj, n⟩ := of_respond g.legal h
  have f := g.unset e hj n
  have pd (m) : Seeds.pads (Γ := Vec 5 Fq) (Γ.actives y.2.2.1) (pairAt ((suit C l s m).at C y.2.2.2) y.2.2.2 (.mask vw)) j =
      term C s.tapes vw y j + Seeds.pads (hon C y) (fitted C l (extra s) m vw) j := pads_split r hj ..
  have vl (m) : val part l (suit C l s m) y j = val part l s y j := rfl
  simp only [respond_early e, respond_late e, mean_map, pd, vl]
  generalize val part l s y j = v
  by_cases kj : j ∈ Γ.keepers y.2.2.1
  · rw [if_pos kj, mean_comm (unif (Vec 5 Fq))]
    refine mean_congr _ fun m _ => ?_
    rw [← mean_unif_equiv (Equiv.subRight (v + (term C s.tapes vw y j + Seeds.pads (hon C y) (fitted C l (extra s) m vw) j)))]
    refine mean_congr _ fun z _ => ?_
    have z0 : (fun q => if q = j ∧ j ∉ Γ.keepers y.2.2.1 then z - (term C s.tapes vw y j + v + Seeds.pads (hon C y) (m vw) j) else 0) = 0 :=
      funext fun q => if_neg fun d => d.2 kj
    rw [suit, suit, fitted_respond g.legal h e f r few hj n, z0, toward_zero, Pi.single_zero, add_zero, ← locked_wear g.legal h e f,
      if_pos kj, Equiv.subRight_apply, add_sub_cancel, sub_sub, sub_sub, add_left_comm]
  · rw [if_neg kj, ← mean_move (M := Pairs Γ) (Z := Vec 5 Fq)
      (fun δ => Pi.single vw (toward (kep C y).min fun q => if q = j ∧ j ∉ Γ.keepers y.2.2.1 then δ else 0))
      (fun m => Equiv.subRight (term C s.tapes vw y j + v + Seeds.pads (hon C y) (m vw) j))]
    refine mean_congr _ fun z _ => mean_congr _ fun m _ => ?_
    rw [mean_pure, suit, suit, Equiv.subRight_apply, ← fitted_respond g.legal h e f r few hj n, ← locked_wear g.legal h e f, if_neg kj,
      pads_fitted h e r few hj kj]
    congr 3; abel
end Pingo.Game.Resp
