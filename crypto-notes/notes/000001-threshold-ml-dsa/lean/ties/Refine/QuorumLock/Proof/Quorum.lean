import Refine.QuorumLock.Proof.Share
import QuorumLock.Main
/-! # The model's theorem on opening, carried to the code -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
variable {F : Type} [Field F] {U : F}
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
open quorum_lock.vote (Vote)
open _root_.QuorumLock (mult)
open _root_.QuorumLock.Opening
open scoped Classical
variable {K T f : ℕ}

/-- The coefficient of the first variable's power l in the combination, as a polynomial in the second. -/
noncomputable def slice (Φ : Coeffs F K T f) (α : Fin K → F) (l : Fin T) : F[X] :=
  ∑ e : Fin (f + 1), C (∑ k, mult α k * Φ k l e) * X ^ (e : ℕ)

theorem slice_degree (Φ : Coeffs F K T f) (α : Fin K → F) (l : Fin T) : (slice Φ α l).natDegree ≤ f :=
  natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 e.isLt)

theorem row_degree (Φ : Coeffs F K T f) (α : Fin K → F) (a : F) : (row (slice Φ α) a).natDegree ≤ f :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans (slice_degree Φ α l)

theorem row_eval (Φ : Coeffs F K T f) (α : Fin K → F) (a b : F) : (row (slice Φ α) a).eval b = mixed Φ α a b := by
  simp only [row, slice, mixed, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul, mul_sum]
  rw [sum_comm (s := univ (α := Fin (K + 1)))]
  refine sum_congr rfl fun l _ => sum_comm.trans (sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring)

theorem keys_eval (Φ : Coeffs F K T f) (α : Fin K → F) (hT : 0 < T) (b : F) :
    (slice Φ α ⟨0, hT⟩).eval b = mixed Φ α 0 b := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [← row_eval, row, Fin.sum_univ_succ]; simp

theorem poly_degree {l : List Elem} (h : l.length = f + 1) : (poly U l).natDegree ≤ f :=
  natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 he; omega)

theorem xor_xor : ∀ (a b : List U8), b.length ≤ a.length → xor a (xor a b) = b
  | _, [], _ => by simp [xor]
  | x :: a, y :: b, h => by
    have := xor_xor a b (by simpa using h)
    simp only [xor, List.zipWith_cons_cons] at this ⊢
    rw [this, show x ^^^ (x ^^^ y) = y from UScalar.eq_of_val_eq (by simp [← Nat.xor_assoc])]

section
variable [X : Ext] {H : Hashes F} {Φ : Coeffs F K T f} {α : Fin K → F} {p : Params} {inst : Seed} {m : Slice U8}
  {sent : List (alloc.vec.Vec U8)} {votes : Fin p.n.val → Option Vote}

/-- The vote of a party that sent its lock. -/
theorem SentLock.casts (hU : Root U) (hX : Plays U X p H) (hl : Lists p votes sent) (hα : Mults U X (H.digest inst m.val) α)
    {x : Slice U8} {i : Fin p.n.val} (h : SentLock U Φ p inst m x sent i) : ∃ w, votes i = some w ∧
      x.val.length = p.payload.val ∧ w.ciphertext.val.length = p.payload.val ∧
      Casts U H p (mixed Φ α (pt i.val)) (mixed Φ α · (pt i.val)) (H.digest inst m.val) i.val x.val w := by
  obtain ⟨s, seed, b, hs, rfl, rfl, e, hb, hb'⟩ := h
  have := lock_dealt m x seed hU hX hs hα
  rw [hb, spec_ok] at this
  obtain ⟨c, -, w, s1, -, s2⟩ := this
  exact ⟨w, (hl i b hb' w).1 s1, c, s1.2.2.1, e ▸ s2⟩

omit X in
/-- Its own key opens such a vote to its payload. -/
theorem Casts.opens {d : Digest} {r c : F → F} {x : List U8} {i : Fin p.n.val} {w : Vote} (e : votes i = some w)
    (l1 : x.length = p.payload.val) (l2 : w.ciphertext.val.length = p.payload.val) (hw : Casts U H p r c d i.val x w) :
    payloadOf H p d votes i (c 0) = some x := by
  have ok : Passes H p d votes i _ := ⟨w, e, hw.check⟩
  have := congrArg List.length hw.ciphertext
  simp only [xor, List.length_zipWith] at this
  simp only [payloadOf, e, Option.bind_some, if_pos ok, hw.ciphertext]
  rw [xor_xor _ _ (by omega)]
end

theorem if_neg' {A B : Type} {c : Prop} [Decidable c] {o : Option A} {g : A → Option B} (h : ¬ c) :
    (o.bind fun v => if c then g v else none) = none := by simp [h]

theorem open_is_safe' : OpenIsSafe := by
  intro F _ U X H K T f Φ α p inst m sent votes Corrupt Locked x hU hp hX hl d hα hC locked checks
  obtain ⟨v, h1, rfl, rfl⟩ := hp
  have := v.most; have := v.f_lt
  refine spec_mono (open_refines' F U H p inst m sent votes hU v hX hl) ?_
  rintro _ hr o rfl
  obtain ⟨-, -, b, J, a, e, k0, k2, -, hk0, hk, hpay⟩ := hr
  have checks := checks b J a e k0 k2
  obtain ⟨S, k2, pass⟩ : ∃ S : Finset (Fin p.n.val), p.n.val - p.f.val ≤ S.card ∧
      ∀ i ∈ S, Passes H p d votes i ((guess U p votes J).eval (pt i.val)) := ⟨_, k2, fun i hi => (mem_filter.1 hi).2⟩
  generalize guess U p votes J = φ at *
  have h0 : 0 < p.n.val - p.f.val := by omega
  have keys : φ = slice Φ α ⟨0, h0⟩ := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (ι := {i // i ∈ S \ Corrupt}) (f := fun i => pt i.1.val)
      (fun i j h => Subtype.ext (Fin.ext (hU.pt_inj (by omega) (by omega) h))) (fun i => ?_) ?_
    · rw [keys_eval]
      exact (checks i.1 (mem_sdiff.1 i.2).2 (pass _ (mem_sdiff.1 i.2).1)).2
    · have := hk ▸ poly_degree (U := U) hk0.1
      have := slice_degree Φ α ⟨0, h0⟩
      have := le_card_sdiff Corrupt S
      rw [Fintype.card_coe]
      omega
  have pay : ∀ i : Fin p.n.val, (o.payloads.val[i.val]?).map (·.map (·.val)) =
      some (payloadOf H p d votes i (φ.eval (pt i.val))) := fun i => by
    simpa only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, Fin.eta] using congrArg (·[i.val]?) hpay
  refine ⟨k2.trans (card_le_card fun i hi => ?_), fun y => by rw [hk, keys, keys_eval], fun i hi => ?_, fun i hi => ?_⟩
  · by_cases c : i ∈ Corrupt
    exacts [mem_union_right _ c, mem_union_left _ (checks i c (pass i hi)).1]
  · obtain ⟨w, e, l1, l2, hw⟩ := (locked i hi).casts hU hX hl hα
    have := pay i
    rw [keys, keys_eval, hw.opens e l1 l2] at this
    cases h : o.payloads.val[i.val]? <;> simp_all
  · have := pay i
    rw [mem_union, not_or] at hi
    rw [payloadOf, if_neg' fun c => hi.1 (checks i hi.2 c).1] at this
    cases h : o.payloads.val[i.val]? <;> simp_all

theorem quorum_opens' : LocksOpen := by
  intro F _ U X H K T f Φ α p inst m sent votes Corrupt x hU hp hX hn hl d key hα hC hT honest tags checks
  obtain ⟨-, -, hf, -⟩ := hp.bounds
  obtain ⟨v, h1, rfl, rfl⟩ := hp
  have := v.most; have := v.f_lt
  have h0 : 0 < p.n.val - p.f.val := by omega
  have inj : Function.Injective fun i : Fin p.n.val => (pt i.val : F) := fun i j h => Fin.ext (hU.pt_inj (by omega) (by omega) h)
  have same : ∀ {a b : F[X]}, a.natDegree ≤ p.f.val → b.natDegree ≤ p.f.val → (∀ y, a.eval y = b.eval y) → a = b :=
    fun ha hb h => eq_of_natDegree_lt_card_of_eval_eq _ _ inj (fun _ => h _) (by simp; omega)
  have casts := fun i hi => (honest i hi).casts hU hX hl hα
  have deg : ∀ j, (rowOf U p votes j).natDegree ≤ p.f.val := fun j => by
    unfold rowOf
    cases e : votes j with
    | none => simp
    | some w => exact poly_degree ((hl j _ (List.getElem?_eq_getElem (j.isLt.trans_eq hn.symm)) w).2 e).1.1
  let c := slice Φ α
  let rows : Fin p.n.val → F[X] := fun j => if j ∈ voters p votes then rowOf U p votes j else row c (pt j.val)
  let pass : Fin p.n.val → F → Prop := fun i y => Passes H p d votes i y ∧ (i ∉ Corrupt → y = key i)
  have isTrue : ∀ j, j ∉ Corrupt → rows j = row c (pt j.val) := fun j hj => by
    simp only [rows]
    split
    · obtain ⟨w, e, -, -, hw⟩ := casts j (mem_sdiff.2 ⟨‹_›, hj⟩)
      exact same (deg j) (row_degree ..) fun y => by rw [row_eval, rowOf, e]; exact hw.row y
    · rfl
  have guessed : ∀ J ∈ tested U H p d votes, interp J (fun i => pt i.val) rows = guess U p votes J := fun J hJ =>
    sum_congr rfl fun j hj => by simp only [rows, if_pos (sets_subset hJ hj)]
  have quorum : p.n.val - p.f.val ≤ (voters p votes).card := hT.trans (card_le_card sdiff_subset)
  obtain ⟨count, ⟨J, hJ, k1, -⟩, alone⟩ := finds_keys F _ _ (p.f.val / 2 + 1) p.f.val h0 (Rejects U H p d votes) (voters p votes)
    Corrupt (fun i => pt i.val) c rows pass (tested U H p d votes) inj (slice_degree ..)
    (fun j => by simp only [rows]; split; exacts [deg j, row_degree ..])
    ⟨hC, (card_le _).trans (by omega), hT, fun j hj => not_not.2 (isTrue j hj), fun i j hi hj ⟨w, e, hj', ne⟩ => by
        obtain ⟨w', e', -, -, hw⟩ := casts i (mem_sdiff.2 ⟨by simp [voters, e], hi⟩)
        obtain rfl : w = w' := Option.some_inj.1 (e.symm.trans e')
        have := not_not.1 hj
        simp only [rows, if_pos (show j ∈ voters p votes by simpa [voters] using hj')] at this
        exact ne (by rw [hw.tags j j.isLt, this, row_eval]),
      fun j hj ne => tags j hj (by
        by_contra h
        simp only [rows, if_pos hj] at ne
        exact ne (same (deg j) (row_degree ..) fun y => by rw [row_eval]; exact not_not.1 fun c => h ⟨y, c⟩))⟩
    (by omega) (by omega) (by omega) (fun J _ i _ hi h => (h.2 hi).trans (keys_eval ..).symm)
    (fun i hi hi' => by
      obtain ⟨w, e, -, -, hw⟩ := casts i (mem_sdiff.2 ⟨hi, hi'⟩)
      exact ⟨⟨w, e, by rw [keys_eval]; exact hw.check⟩, fun _ => keys_eval ..⟩)
    (search_is_run' _ _ _ _ _ quorum)
  refine spec_mono (open_refines' F U H p inst m sent votes hU v hX hl) fun r hr => ?_
  cases r with
  | Err e =>
    rcases ((if_pos hn).mp hr).2 with h | h
    · omega
    · rw [guessed J hJ] at k1
      exact absurd (k1.trans (card_le_card (monotone_filter_right _ fun _ _ a => a.1))) (h J hJ)
  | Ok o =>
    obtain ⟨-, -, b, J', a, e, k0, k2, ht, -, hk, hpay⟩ := hr
    have hJ' : J' ∈ tested U H p d votes := by rw [show tested U H p d votes = _ from e]; simp
    have keys := (guessed J' hJ').symm.trans (alone J' hJ' (by
      rw [guessed J' hJ']
      exact k2.trans (card_le_card (monotone_filter_right _ fun i hi h =>
        ⟨h, fun c => checks b J' a e k0 i (mem_sdiff.2 ⟨hi, c⟩) h⟩))))
    have len : (tested U H p d votes).length = b.length + (a.length + 1) := by
      rw [show tested U H p d votes = _ from e]; simp
    refine ⟨o, rfl, fun y => by rw [hk, keys, keys_eval], by omega, fun i hi => ?_⟩
    obtain ⟨w, e, l1, l2, hw⟩ := casts i hi
    have := congrArg (·[i.val]?) hpay
    simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, Fin.eta, keys, c, keys_eval] at this
    rw [hw.opens e l1 l2] at this
    cases h : o.payloads.val[i.val]? <;> simp_all

end Refine.QuorumLock
