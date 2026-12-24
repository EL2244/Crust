import Faest.QProof.IcmTreeCond
import Faest.QProof.IcmO2H
/-! A2*: given the history, a point is rarely programmed. -/
namespace Faest.QI.Tr.Hid
open Prog hiding pure bind
open Ideal Ctx
variable {κ M : Nat} {ι β : Type} {φ : ι → β → Fin (M + 1) → List (Chal κ)}

def ciph (E : Cipher κ 128) (css : List (List (Chal κ))) : Cipher κ 128 := css.foldl (fun E cs => prog (slots cs) E) E
def G (φ : ι → β → Fin (M + 1) → List (Chal κ)) (E : Cipher κ 128) (v : List (Fin (M + 1))) : Orc (List (ι × β)) κ 128 :=
  fun s => (ciph E (fill φ s v)).answer

/-- Given the answer, each key is independent of its blocks. -/
def Ok (φ : ι → β → Fin (M + 1) → List (Chal κ)) (a : ι × β) : Prop := ∀ g : List Block → List Block → BitVec κ → Rat,
  avg (fun w => lsum (φ a.1 a.2 w) fun c => g c.ins c.outs c.k) = avg fun w => lsum (φ a.1 a.2 w) fun c => avg (g c.ins c.outs)

theorem all_ok {P : ι → Prog (ChalSig κ) β} (hφ : Cond (fun q => U (P q)) φ) {q b K} (h : CallOK (P q) b K) :
    All (fun r => Ok φ (q, r.1)) (U (P q)) := by
  have a := all_bind.1 (all_pos ((U (P q)).bind fun r => .pure r.1))
  refine a.mono fun r hr g => ?_
  simp only [all_pure, expect_bind, expect_pure] at hr
  have k := h.key fun o i u k => ind (o = r.1) * g i u k
  rw [hφ q, hφ q fun x => lsum x.2 fun c => avg fun k => ind (x.1 = r.1) * g c.ins c.outs k] at k
  have e (f : Chal κ → Rat) : (U (P q)).expect (fun x => avg fun w => lsum (φ q x.1 w) fun c => ind (x.1 = r.1) * f c) =
      (avg fun w => lsum (φ q r.1 w) f) * (U (P q)).expect fun x => ind (x.1 = r.1) := by
    rw [← expect_mul_left]
    congr 1; funext x
    simp only [lsum_mul_left, avg_mul_left]
    by_cases e : x.1 = r.1
    · rw [e, Rat.mul_comm]
    · rw [ind_false e, Rat.zero_mul, Rat.mul_zero]
  simp only [avg_mul_left] at k
  rw [e fun c => g c.ins c.outs c.k, e fun c => avg (g c.ins c.outs)] at k
  generalize (U (P q)).expect (fun x => ind (x.1 = r.1)) = π at *
  have := congrArg (· * π⁻¹) k
  simp only [Rat.mul_assoc, Rat.mul_inv_cancel π (by grind), Rat.mul_one] at this
  exact this

theorem draws_succ (r) (f : List (Fin (M + 1)) → Rat) :
    (draws M (r + 1)).expect f = avg fun w => (draws M r).expect fun v => f (w :: v) := by
  simp only [draws, expect_unif, expect_bind, expect_pure]

theorem keys_free (g : List Block → List Block → BitVec κ → Rat) (r : Nat) (s : List (ι × β)) (hs : ∀ a ∈ s, Ok φ a) :
    (draws M r).expect (fun v => lsum (fill φ s v) fun cs => lsum cs fun c => g c.ins c.outs c.k) =
      (draws M r).expect fun v => lsum (fill φ s v) fun cs => lsum cs fun c => avg (g c.ins c.outs) := by
  induction r generalizing s with
  | zero => simp [draws, fill]
  | succ r ih =>
    cases s with
    | nil => simp [fill]
    | cons a s =>
      have := ih s fun a h => hs a (List.mem_cons_of_mem _ h)
      simp only [fill] at this
      simp only [draws_succ, fill, List.zip_cons_cons, List.map_cons, lsum_cons, expect_add, expect_const, avg_add, avg_const,
        this, hs a List.mem_cons_self g]

theorem valid_prog {E : Cipher κ 128} (h : Valid E) (l) : Valid (prog l E) := by
  induction l with
  | nil => exact h
  | cons s l ih => exact valid_swapOut ih _ _ _

def Touch (E : Cipher κ 128) (c : CipherQ κ 128) (s : Triple κ 128) : Prop :=
  s.1 = c.key ∧ (s.2.1 = pt E c ∨ s.2.2 = ct E c)

theorem prog_answer {E : Cipher κ 128} (hE : Valid E) {c} (l) (h : ∀ s ∈ l, ¬Touch E c s) :
    (prog l E).answer c = E.answer c := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e := ih fun s m => h s (List.mem_cons_of_mem _ m)
    have k := h s List.mem_cons_self
    refine Eq.trans (swapOut_answer (valid_prog hE l) fun hk => ?_) e
    rw [(pt_ct_of_answer e).1, (pt_ct_of_answer e).2]
    exact ⟨fun x => k ⟨hk.symm, .inl x.symm⟩, fun x => k ⟨hk.symm, .inr x.symm⟩⟩

theorem ciph_answer {E : Cipher κ 128} (hE : Valid E) {c} (css : List (List (Chal κ)))
    (h : ∀ s ∈ css.flatMap slots, ¬Touch E c s) : (ciph E css).answer c = E.answer c := by
  induction css generalizing E with
  | nil => rfl
  | cons cs css ih =>
    rw [List.flatMap_cons] at h
    have e := prog_answer hE (slots cs) fun s m => h s (List.mem_append_left _ m)
    refine Eq.trans (ih (valid_prog hE _) fun s m => ?_) e
    have := h s (List.mem_append_right _ m)
    simpa only [Touch, (pt_ct_of_answer e).1, (pt_ct_of_answer e).2] using this

theorem lsum_slots (css : List (List (Chal κ))) (f : Triple κ 128 → Rat) : lsum (css.flatMap slots) f =
    lsum css fun cs => lsum cs fun c => lsum (c.ins.zip c.outs) fun xy => f (c.k, xy) := by
  rw [lsum_flatMap]
  refine lsum_congr fun cs _ => ?_
  rw [slots, lsum_flatMap, lsum_perm (List.reverse_perm cs)]
  simp only [lsum_map]

open Classical in
noncomputable def cutG (φ : ι → β → Fin (M + 1) → List (Chal κ)) (m r : Nat) (E : Cipher κ 128) (v : List (Fin (M + 1))) :
    Orc (List (ι × β)) κ 128 :=
  fun s => if Big φ m r s ∨ ¬∀ a ∈ s, Ok φ a then E.answer else G φ E v s

theorem rare {E : Cipher κ 128} (hE : Valid E) (m r : Nat) :
    Rare (draws M r) (cutG φ m r E) (ans E) (2 * (m + 1) / 2 ^ κ) := fun s c => by
  have pos : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have ki : (0 : Rat) ≤ (2 ^ κ)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 pos)
  have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  by_cases hb : Big φ m r s ∨ ¬∀ a ∈ s, Ok φ a
  · refine expect_le _ fun v => ?_
    rw [ind_false (by simp only [cutG, hb, ite_true, ans]; simp), Rat.div_def]
    exact Rat.mul_nonneg (by grind) ki
  have h0 : ¬Big φ m r s := fun h => hb (.inl h)
  have hs : ∀ a ∈ s, Ok φ a := Classical.byContradiction fun h => hb (.inr h)
  let w (xy : Block × Block) : Rat := ind (xy.1 = pt E c) + ind (xy.2 = ct E c)
  refine Rat.le_trans (expect_mono _ (g := fun v => lsum ((fill φ s v).flatMap slots) fun t => ind (t.1 = c.key) * w t.2)
    fun v => ?_) ?_
  · refine Rat.le_trans (ind_mono (q := ∃ t ∈ (fill φ s v).flatMap slots, Touch E c t) fun h => ?_)
      (Rat.le_trans (ind_exists_le _ _) (lsum_mono fun t _ => ?_))
    · refine Classical.byContradiction fun hn => h ?_
      simp only [cutG, hb, ite_false, G, ans]
      exact ciph_answer hE _ fun t m k => hn ⟨t, m, k⟩
    · rw [Touch, ind_and]
      exact Rat.mul_le_mul_of_nonneg_left (ind_or_le _ _) (ind_nonneg _)
  simp only [lsum_slots]
  rw [keys_free (fun i o k => lsum (i.zip o) fun xy => ind (k = c.key) * w xy) r s hs]
  have e (v) : (lsum (fill φ s v) fun cs => lsum cs fun x => avg fun k => lsum (x.ins.zip x.outs) fun xy => ind (k = c.key) * w xy) =
      (2 ^ κ)⁻¹ * (((((fill φ s v).flatMap slots).countP (·.2.1 = pt E c) : Nat) : Rat) +
        (((fill φ s v).flatMap slots).countP (·.2.2 = ct E c) : Nat)) := by
    rw [← lsum_ind_eq_countP, ← lsum_ind_eq_countP, ← lsum_add, ← lsum_mul_left, lsum_slots]
    simp only [avg_lsum, avg_mul_right, avg_ind_eq, card_bitVec, decide_eq_true_eq, w, Rat.div_def, Rat.one_mul,
      Rat.natCast_pow, Rat.natCast_ofNat]
  simp only [e, expect_mul_left, expect_add]
  have h1 := Rat.not_lt.1 fun h => h0 ⟨pt E c, .inl h⟩
  have h2 := Rat.not_lt.1 fun h => h0 ⟨ct E c, .inr h⟩
  rw [Rat.div_def, Rat.mul_comm (2 * _)]
  exact Rat.mul_le_mul_of_nonneg_left (by grind) ki

theorem fill_append (s t : List (ι × β)) (v) : ∃ u, fill φ (s ++ t) v = fill φ s v ++ u := by
  induction s generalizing v with
  | nil => exact ⟨_, by simp only [fill, List.zip_nil_left, List.map_nil, List.nil_append]; rfl⟩
  | cons a s ih =>
    cases v with
    | nil => exact ⟨[], by simp [fill]⟩
    | cons w v => obtain ⟨u, e⟩ := ih v; exact ⟨u, by simp only [fill] at e; simp [fill, e]⟩

theorem big_append {m r : Nat} {s : List (ι × β)} (h : Big φ m r s) (t) : Big φ m r (s ++ t) := by
  obtain ⟨z, h⟩ := h
  have k (p : Triple κ 128 → Bool) : (draws M r).expect (fun v => (((fill φ s v).flatMap slots).countP p : Nat)) ≤
      (draws M r).expect fun v => (((fill φ (s ++ t) v).flatMap slots).countP p : Nat) := expect_mono _ fun v => by
    obtain ⟨u, e⟩ := fill_append (φ := φ) s t v
    rw [e, List.flatMap_append, List.countP_append]
    exact Rat.natCast_le_natCast.2 (Nat.le_add_right ..)
  refine ⟨z, h.imp (fun h => ?_) fun h => ?_⟩
  · have := k (·.2.1 = z); grind
  · have := k (·.2.2 = z); grind

theorem fill_pre {pre : List (Fin (M + 1))} {s : List (ι × β)} (h : pre.length = s.length) (v) :
    fill φ s (pre ++ v) = fill φ s pre := by
  have := List.zip_append (r₁ := ([] : List (ι × β))) (r₂ := v) h.symm
  simp only [List.append_nil, List.zip_nil_left] at this
  rw [fill, this, fill]

theorem fill_snoc {pre : List (Fin (M + 1))} {s : List (ι × β)} (h : pre.length = s.length) (a w) :
    fill φ (s ++ [a]) (pre ++ [w]) = fill φ s pre ++ [φ a.1 a.2 w] := by
  simp [fill, List.zip_append h.symm]

end Faest.QI.Tr.Hid
