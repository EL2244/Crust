import Refine.RimeEarned.Proof.Session.Middle.Tools
/-! # The live attempts of Reveal -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

/-- A live attempt with the sum in the bytes b. -/
def enlivened (ρ : Row) (k : Option Kept) (b : Bytes) : Except Why Kept := do
  let S' ← must .malformed (ρ.decB b); let z ← must .refused k; pure { z with S' := S' }
theorem enliven_spec (h : IsRow x ρ) {v : nonce.Nonce} (o : Option session.Kept) (k : Option Kept)
    (ho : Option.Rel (IsKept ρ False · v ·) o k) (b : Slice U8) (hb : b.length = ρ.lenB) :
    session.enliven x o b ⦃ (Gives (IsKept ρ True · v ·) · (enlivened ρ k (bytes b.val))) ⦄ := by
  unfold session.enliven enlivened
  refine spec_bind (take_fine_spec h b hb) fun r hr => ?_
  rcases gives_cases hr with ⟨e, rfl, hs⟩ | ⟨u, S, rfl, hs, e⟩
  · simp only [try_err, bind_tc_ok, residual, spec_ok, hs]; rfl
  simp only [try_ok, bind_tc_ok, hs]
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | some hk =>
    have := of_decode (of_must hs)
    exact (spec_ok _).2 ⟨hk.o, hk.places, ⟨e, fun _ => this.1⟩, hk.y, hk.n⟩
theorem gives_map {α β γ : Type} {r : Res α} {s : Except Why β} (f : β → γ) (h : Gives (fun _ _ => True) r s) :
    Gives (fun _ _ => True) r (f <$> s) := by
  cases r <;> cases s <;> exact h
theorem keep_live_spec (h : IsRow x ρ) (kept : Slice (Option session.Kept)) (live : Slice Bool) (sums : Slice U8)
    {N : List nonce.Nonce} {k : ℕ → Option Kept} (f : ℕ → Except Why Kept) (hk : kept.length = ρ.K) (hl : live.length = ρ.K)
    (hN : N.length = ρ.K) (hs : sums.length = ρ.lenB * live.val.count true)
    (hr : ∀ j, ∀ o ∈ kept.val[j]?, ∀ v ∈ N[j]?, Option.Rel (IsKept ρ False · v ·) o (k j))
    (hf : ∀ j < ρ.K, live.val[j]! = true → f j = enlivened ρ (k j) (part (bytes sums.val) (ρ.lenB * (live.val.take j).count true) ρ.lenB)) :
    session.keep_live x kept live sums ⦃ r kept' =>
      Gives (fun _ _ => True) r (((List.range ρ.K).filter (live.val[·]!)).reverse.mapM f) ∧ kept'.length = ρ.K ∧
      ∀ j, ∀ o ∈ kept'.val[j]?, ∀ v ∈ N[j]?, Option.Rel (IsKept ρ True · v ·) o (if live.val[j]! = true then (f j).toOption else none) ⦄ := by
  unfold session.keep_live session.keep_live_loop
  refine spec_bind (fine_len_spec h) fun len hlen => ?_
  have hk' : kept.val.length = ρ.K := hk
  have hl' : live.val.length = ρ.K := hl
  have hs' : sums.val.length = ρ.lenB * live.val.count true := hs
  refine index_loop _ (fun n (s : Slice (Option session.Kept) × Usize × Res Unit) => s.1.val.length = ρ.K ∧
    s.2.1.val = ρ.lenB * (live.val.take n).count true ∧
    Gives (fun _ _ => True) s.2.2 (((List.range n).filter (live.val[·]!)).reverse.mapM f) ∧
    (∀ j < n, ∀ o ∈ s.1.val[j]?, ∀ v ∈ N[j]?, Option.Rel (IsKept ρ True · v ·) o (if live.val[j]! = true then (f j).toOption else none)) ∧
    ∀ j, n ≤ j → s.1.val[j]? = kept.val[j]?) _ _ _ _ (by simp) ⟨hk', by simp, trivial, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s, p, res⟩ hj e ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4 a5
    have hj : j.val < ρ.K := by simpa [hk'] using hj
    unfold session.keep_live_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, back, ho, hback⟩
    refine spec_bind (Basics.slice_index live j (by omega)) fun b hb => ?_
    have cs := count_take_succ live.val j.val (by omega)
    have cl := count_take_le live.val (j.val + 1)
    have fin {s' : Slice (Option session.Kept)} {z} (e' : s'.val = s.val.set j.val z)
        (hz : ∀ v ∈ N[j.val]?, Option.Rel (IsKept ρ True · v ·) z (if live.val[j.val]! = true then (f j.val).toOption else none)) :
        s'.val.length = ρ.K ∧ (∀ i < j.val + 1, ∀ o ∈ s'.val[i]?, ∀ v ∈ N[i]?,
          Option.Rel (IsKept ρ True · v ·) o (if live.val[i]! = true then (f i).toOption else none)) ∧
        ∀ i, j.val + 1 ≤ i → s'.val[i]? = kept.val[i]? := by
      rw [e']
      refine ⟨by simp [a1], fun i hi o ho v hv => ?_, fun i hi => by rw [List.getElem?_set_ne (by omega), a5 i (by omega)]⟩
      by_cases c : i = j.val
      · subst c
        rw [List.getElem?_set_self (by omega)] at ho
        cases ho; exact hz v hv
      · rw [List.getElem?_set_ne (Ne.symm c)] at ho
        exact a4 i (by omega) o ho v hv
    rw [List.range_succ, List.filter_append, List.reverse_append]
    split
    · rename_i hb'
      have lv : live.val[j.val]! = true := hb ▸ hb'
      rw [lv, if_pos rfl] at cs
      have le : ρ.lenB * (live.val.take j.val).count true + ρ.lenB ≤ sums.val.length := by
        rw [hs', ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have := sums.property
      step as ⟨i, hi⟩
      refine spec_bind (slice_range sums p i ρ.lenB (by omega) (by omega)) fun t ⟨t1, t2⟩ => ?_
      obtain ⟨v, hv⟩ : ∃ v, N[j.val]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h0 : kept.val[j.val]? = some o := by rw [← a5 _ le_rfl, ho, List.getElem?_eq_getElem]
      refine spec_bind (enliven_spec h o _ (hr _ o h0 v hv) t t2) fun r hr' => ?_
      rw [t1, Basics.bytes_part, a2, ← hf _ hj lv] at hr'
      have fl : List.filter (live.val[·]!) [j.val] = [j.val] := List.filter_cons_of_pos lv
      rw [fl, List.reverse_singleton, List.singleton_append, List.mapM_cons]
      rcases gives_cases hr' with ⟨err, rfl, hs⟩ | ⟨u, z, rfl, hs, hu⟩
      · simp only [bind_tc_ok]
        step as ⟨p', hp'⟩
        have := fin (s' := back none) (z := none) (by simp [hback]) (by rw [lv, if_pos rfl, hs]; exact fun _ _ => .none)
        exact ⟨_, rfl, this.1, by dsimp only; rw [hp', a2, hlen, cs, Nat.mul_succ], by rw [hs]; rfl, this.2⟩
      · simp only [bind_assoc]
        have l1 : (back none).val.length = ρ.K := by simp [hback, a1]
        step as ⟨w, ho3, hback1⟩
        obtain ⟨o3, back1⟩ := w
        dsimp only at ho3 hback1
        simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok]
        have l2 : (back1 o3).val.length = ρ.K := by simp [hback1, l1]
        step as ⟨s1, hs1⟩
        step as ⟨p', hp'⟩
        have := fin (s' := s1) (z := some u) (by simp [hs1, hback1, hback])
          (by rw [lv, if_pos rfl, hs]; intro v' hv'; rw [hv] at hv'; cases hv'; exact .some hu)
        exact ⟨_, rfl, this.1, by dsimp only; rw [hp', a2, hlen, cs, Nat.mul_succ], by rw [hs]; exact gives_map (z :: ·) a3, this.2⟩
    · rename_i hb'
      have lv : live.val[j.val]! = false := by rw [← hb]; simpa using hb'
      rw [lv] at cs
      have fl : List.filter (live.val[·]!) [j.val] = [] := List.filter_cons_of_neg (by rw [lv]; decide)
      have := fin (s' := back none) (z := none) (by simp [hback]) (by rw [lv]; exact fun _ _ => .none)
      exact (spec_ok _).2 ⟨_, rfl, this.1, by dsimp only; rw [a2, cs]; rfl, by rw [fl]; exact a3, this.2⟩
  · rintro it it' ⟨s, p, res⟩ e ⟨a1, -, a3, a4, -⟩
    unfold session.keep_live_loop.body
    simp only [e, bind_tc_ok]
    have hn : (Slice.len kept).val = ρ.K := by simp [hk']
    rw [hn] at a3 a4
    refine (spec_ok _).2 ⟨_, rfl, a3, a1, fun j o ho v hv => a4 j ?_ o ho v hv⟩
    exact a1 ▸ (List.getElem?_eq_some_iff.1 ho).1
end Refine.RimeEarned.Middle
