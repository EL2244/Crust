import Adaptive.Proof.ZeroSumBook

set_option linter.unusedSectionVars false

namespace Adaptive.ZeroSum

open Finset

variable {N : ℕ} {L Γ : Type} [DecidableEq L] [AddCommGroup Γ] (S : L → Finset (Fin N))
  (δ : L → Γ)

/-- Each set keeps an honest party. -/
def Alive (as : List (Act N L Γ)) : Prop := ∀ ℓ, ∃ j ∈ S ℓ, j ∉ (book S as).corrupt

theorem Alive.tail {a : Act N L Γ} {as : List (Act N L Γ)} (h : Alive S (a :: as)) :
    Alive S as := fun ℓ =>
  let ⟨j, hj, hc⟩ := h ℓ
  ⟨j, hj, fun e => hc (corrupt_mono S a as e)⟩

/-- What ties the simulator's state to the true book. -/
structure Inv (as : List (Act N L Γ)) (s : Sim N L Γ) : Prop where
  corrupt : s.book.corrupt = (book S as).corrupt
  isSome : ∀ ℓ i, (s.book.sent ℓ i).isSome = ((book S as).sent ℓ i).isSome
  shown : ∀ ℓ, ∀ i ∈ (book S as).corrupt, s.book.sent ℓ i = (book S as).sent ℓ i
  closed : ∀ ℓ, (book S as).Closed S ℓ → s.book.total S ℓ = (book S as).total S ℓ + δ ℓ
  same : ∀ t, replay (ideal S δ) t as =
    replay (gen S fun ℓ i => (s.book.sent ℓ i).getD 0) (t + s.moved) as

theorem total_update (c : Finset (Fin N)) (f : L → Fin N → Option Γ) (ℓ : L) (i : Fin N) (x : Γ)
    (hi : i ∈ S ℓ \ c) (hn : (f ℓ i).isSome = false) :
    Book.total S ⟨c, fun ℓ' j => if ℓ' = ℓ ∧ j = i then some x else f ℓ' j⟩ ℓ =
      Book.total S ⟨c, f⟩ ℓ + x := by
  have hn' : f ℓ i = none := by simpa using hn
  simp only [Book.total, true_and]
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => (f ℓ j).getD 0) hi]
  simp only [if_true, Option.getD_some, hn', Option.getD_none, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem inv_send (as : List (Act N L Γ)) (i : Fin N) (ℓ : L) (v : Γ)
    (h : Inv S δ as (simState S (leaks S δ as))) :
    Inv S δ (.send i ℓ v :: as) (simState S (leaks S δ (.send i ℓ v :: as))) := by
  by_cases hm : (book S as).MaySend S i ℓ
  · have hb : book S (.send i ℓ v :: as) = ⟨(book S as).corrupt,
        fun ℓ' j => if ℓ' = ℓ ∧ j = i then some v else (book S as).sent ℓ' j⟩ := by
      simp [book, Book.step, hm]
    obtain ⟨x, hs, hx⟩ : ∃ x, simState S (leaks S δ (.send i ℓ v :: as)) =
        ⟨⟨(simState S (leaks S δ as)).book.corrupt, fun ℓ' j => if ℓ' = ℓ ∧ j = i then some x
          else (simState S (leaks S δ as)).book.sent ℓ' j⟩, (simState S (leaks S δ as)).moved⟩ ∧
        ((book S (.send i ℓ v :: as)).Closed S ℓ → x = (book S (.send i ℓ v :: as)).total S ℓ + δ ℓ -
          (simState S (leaks S δ as)).book.total S ℓ) := by
      by_cases hc : ((book S as).step S (.send i ℓ v)).Closed S ℓ
      · exact ⟨_, by simp only [leaks, leak, simState, hm, hc, if_true, Sim.step]; rfl,
          fun _ => rfl⟩
      · exact ⟨0, by simp only [leaks, leak, simState, hm, hc, if_true, if_false, Sim.step],
          fun e => absurd e hc⟩
    have hout : ∀ t, ideal S δ as (.send i ℓ v) t =
        .message (x + pad S (t + (simState S (leaks S δ as)).moved) ℓ i) := by
      intro t
      have e : (simState S (leaks S δ as)).step S (leak S δ as (.send i ℓ v)) = _ := hs
      simp only [ideal, leak, hm, if_true, simulator] at e ⊢
      rw [e]; simp
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hb]; exact h.corrupt
    · intro ℓ' j; rw [hb]; simp only; split <;> simp [h.isSome]
    · intro ℓ' j hj
      rw [hb] at hj ⊢
      have : ¬ (ℓ' = ℓ ∧ j = i) := by rintro ⟨rfl, rfl⟩; exact hm.1 hj
      simp only [this, if_false]; exact h.shown ℓ' j hj
    · intro ℓ' hc
      by_cases e : ℓ' = ℓ
      · subst e
        have hi : i ∈ S ℓ' \ (simState S (leaks S δ as)).book.corrupt := by
          rw [h.corrupt]; exact mem_sdiff.mpr ⟨hm.2.1, hm.1⟩
        rw [total_update S _ _ ℓ' i x hi (by rw [h.isSome]; exact hm.2.2), hx hc]
        show (simState S (leaks S δ as)).book.total S ℓ' + _ = _
        abel
      · have hc' : (book S as).Closed S ℓ' := by
          intro j hj
          have := hc j (by rw [hb]; exact hj)
          rw [hb] at this
          simpa [e] using this
        have := h.closed ℓ' hc'
        rw [hb]
        simpa [Book.total, e] using this
    · intro t
      simp only [replay]
      rw [hout t, h.same t]
      congr 1
      · simp [gen, hm]
      · apply gen_congr
        · intro _ _; rfl
        · intro ℓ' j hj
          have : ¬ (ℓ' = ℓ ∧ j = i) := by
            rintro ⟨rfl, rfl⟩
            rw [hm.2.2] at hj; exact absurd hj (by simp)
          simp [this]
  · have hb : book S (.send i ℓ v :: as) = book S as := by simp [book, Book.step, hm]
    have hs : simState S (leaks S δ (.send i ℓ v :: as)) = simState S (leaks S δ as) := by
      simp [leaks, leak, simState, hm, Sim.step]
    rw [hs]
    refine ⟨by rw [hb]; exact h.corrupt, by rw [hb]; exact h.isSome, by rw [hb]; exact h.shown,
      by rw [hb]; exact h.closed, fun t => ?_⟩
    simp only [replay]
    rw [h.same t]
    simp [ideal, leak, hm, simulator, gen]

theorem total_insert (b : Book N L Γ) (i : Fin N) (ℓ : L) (hi : i ∉ b.corrupt) :
    b.total S ℓ = Book.total S ⟨insert i b.corrupt, b.sent⟩ ℓ +
      if i ∈ S ℓ then (b.sent ℓ i).getD 0 else 0 := by
  simp only [Book.total]
  by_cases h : i ∈ S ℓ
  · have : S ℓ \ insert i b.corrupt = (S ℓ \ b.corrupt).erase i := by
      ext j; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [this, if_pos h, sum_erase_add _ _ (mem_sdiff.mpr ⟨h, hi⟩)]
  · have : S ℓ \ insert i b.corrupt = S ℓ \ b.corrupt := by
      ext j; simp only [mem_sdiff, mem_insert]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rintro (rfl | e); exacts [h h1, h2 e]⟩
    rw [this, if_neg h, add_zero]

theorem inv_corrupt (as : List (Act N L Γ)) (i : Fin N) (hA : Alive S (.corrupt i :: as))
    (h : Inv S δ as (simState S (leaks S δ as))) :
    Inv S δ (.corrupt i :: as) (simState S (leaks S δ (.corrupt i :: as))) := by
  have hb : book S (.corrupt i :: as) = ⟨insert i (book S as).corrupt, (book S as).sent⟩ := rfl
  by_cases hi : i ∈ (book S as).corrupt
  · have hb' : book S (.corrupt i :: as) = book S as := by rw [hb, insert_eq_of_mem hi]
    have hs : simState S (leaks S δ (.corrupt i :: as)) = simState S (leaks S δ as) := by
      simp [leaks, leak, simState, hi, Sim.step]
    rw [hs]
    refine ⟨by rw [hb']; exact h.corrupt, by rw [hb']; exact h.isSome, by rw [hb']; exact h.shown,
      by rw [hb']; exact h.closed, fun t => ?_⟩
    simp only [replay]
    rw [h.same t]
    simp [ideal, leak, hi, simulator, gen]
  · set s := simState S (leaks S δ as) with hsdef
    set b := book S as with hbdef
    have hnext : ∀ ℓ, ∃ j : Fin N, (S ℓ \ insert i s.book.corrupt).min = (j : WithTop (Fin N)) ∧
        j ∈ S ℓ ∧ j ≠ i ∧ j ∉ b.corrupt := by
      intro ℓ
      obtain ⟨j, hj, hc⟩ := hA ℓ
      have hne : (S ℓ \ insert i s.book.corrupt).Nonempty :=
        ⟨j, mem_sdiff.mpr ⟨hj, by rw [h.corrupt]; exact hc⟩⟩
      obtain ⟨k, hk⟩ := min_of_nonempty hne
      have := mem_of_min hk
      rw [h.corrupt] at this
      simp only [mem_sdiff, mem_insert, not_or] at this
      exact ⟨k, hk, this.1, this.2.1, this.2.2⟩
    choose nx hnx hnS hni hnc using hnext
    let sums : L → Option Γ := fun ℓ =>
      if b.MaySend S i ℓ ∧ (b.step S (.corrupt i)).Closed S ℓ then
        some ((b.step S (.corrupt i)).total S ℓ + δ ℓ) else none
    let a : L → Γ := fun ℓ => s.amount S i ℓ (sums ℓ) (b.sent ℓ i)
    let mv : Tape N L Γ := fun ℓ j k => if j = i ∧ k = nx ℓ then a ℓ else 0
    have hl : leak S δ as (.corrupt i) = .corrupt i sums (fun ℓ => b.sent ℓ i) := by
      simp only [leak, ← hbdef, hi, if_false, sums]
    have hstep : s.step S (.corrupt i sums (fun ℓ => b.sent ℓ i)) =
        ⟨⟨insert i s.book.corrupt, fun ℓ j => if j = i then b.sent ℓ i
          else if j = nx ℓ then (s.book.sent ℓ j).map (· + a ℓ) else s.book.sent ℓ j⟩,
          s.moved + mv⟩ := by
      simp only [Sim.step, hnx, WithTop.coe_inj]
      congr 1
      · congr 1
        funext ℓ j
        simp only [eq_comm (a := nx ℓ), a]
      · funext ℓ j k
        simp only [eq_comm (a := nx ℓ), a, mv, Pi.add_apply]
    have hs : simState S (leaks S δ (.corrupt i :: as)) =
        s.step S (.corrupt i sums (fun ℓ => b.sent ℓ i)) := by
      show s.step S (leak S δ as (.corrupt i)) = _
      rw [hl]
    rw [hstep] at hs
    have ha0 : ∀ ℓ, i ∉ S ℓ → a ℓ = 0 := by
      intro ℓ hn
      have h1 : b.sent ℓ i = none := by
        by_contra e
        exact hn (sent_mem S as (Option.isSome_iff_ne_none.mpr e))
      have h2 : sums ℓ = none := by
        simp only [sums]; rw [if_neg]; rintro ⟨hm, -⟩; exact hn hm.2.1
      simp [a, h1, h2, Sim.amount]
    have hpad : ∀ ℓ k, pad S mv ℓ k =
        (if k = i then a ℓ else 0) - (if k = nx ℓ then a ℓ else 0) := by
      intro ℓ k
      by_cases hS : i ∈ S ℓ
      · exact pad_edge S mv ℓ i (nx ℓ) (a ℓ) hS (hnS ℓ) (fun _ _ => rfl) k
      · simp [pad, mv, ha0 ℓ hS]
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hb]; simp only [h.corrupt, ← hbdef]
    · intro ℓ j
      rw [hb]; simp only
      split
      · rename_i e; rw [e]
      · split <;> simp [h.isSome, ← hbdef]
    · intro ℓ j hj
      rw [hb] at hj ⊢
      simp only at hj ⊢
      by_cases e : j = i
      · simp [e]
      · have hj' : j ∈ b.corrupt := (mem_insert.mp hj).resolve_left e
        have : j ≠ nx ℓ := by rintro rfl; exact hnc ℓ hj'
        simp only [e, this, if_false]; exact h.shown ℓ j hj'
    · intro ℓ hc
      have hmem : nx ℓ ∈ S ℓ \ insert i b.corrupt := by
        simp only [mem_sdiff, mem_insert, not_or]; exact ⟨hnS ℓ, hni ℓ, hnc ℓ⟩
      have hsome : (s.book.sent ℓ (nx ℓ)).isSome = true := by
        rw [h.isSome]; exact hc _ hmem
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      have hnew : Book.total S ⟨insert i s.book.corrupt, fun ℓ j => if j = i then b.sent ℓ i
          else if j = nx ℓ then (s.book.sent ℓ j).map (· + a ℓ) else s.book.sent ℓ j⟩ ℓ =
          Book.total S ⟨insert i s.book.corrupt, s.book.sent⟩ ℓ + a ℓ := by
        simp only [Book.total, h.corrupt, ← hbdef]
        rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ (fun j => (s.book.sent ℓ j).getD 0) hmem]
        have : ∑ j ∈ (S ℓ \ insert i b.corrupt).erase (nx ℓ), (if j = i then b.sent ℓ i
            else if j = nx ℓ then (s.book.sent ℓ j).map (· + a ℓ) else s.book.sent ℓ j).getD 0 =
            ∑ j ∈ (S ℓ \ insert i b.corrupt).erase (nx ℓ), (s.book.sent ℓ j).getD 0 := by
          refine sum_congr rfl fun j hj => ?_
          simp only [mem_erase, mem_sdiff, mem_insert, not_or] at hj
          simp [hj.1, hj.2.2.1]
        rw [this]
        simp only [hni ℓ, if_false, if_true, hy, Option.map_some, Option.getD_some]
        abel
      show Book.total S _ ℓ = Book.total S ⟨insert i b.corrupt, b.sent⟩ ℓ + δ ℓ
      rw [hnew]
      have t1 := total_insert S s.book i ℓ (by rw [h.corrupt]; exact hi)
      have t2 := total_insert S b i ℓ hi
      by_cases hS : i ∈ S ℓ
      · rw [if_pos hS] at t1 t2
        cases hv : b.sent ℓ i with
        | some v =>
          have hcl : b.Closed S ℓ := by
            intro j hj
            by_cases e : j = i
            · simp [e, hv]
            · apply hc j
              rw [hb]
              simp only [mem_sdiff, mem_insert, not_or] at hj ⊢
              exact ⟨hj.1, e, hj.2⟩
          have t3 := h.closed ℓ hcl
          have ta : a ℓ = (s.book.sent ℓ i).getD 0 - v := by
            simp only [a, hv]; cases sums ℓ <;> rfl
          rw [hv] at t2
          simp only [Option.getD_some] at t2
          rw [ta, add_sub, ← t1, t3, t2]; abel
        | none =>
          have hm : b.MaySend S i ℓ := ⟨hi, hS, by simp [hv]⟩
          have hsum : sums ℓ = some ((b.step S (.corrupt i)).total S ℓ + δ ℓ) := by
            simp only [sums]; rw [if_pos ⟨hm, hc⟩]
          have ta : a ℓ = (b.step S (.corrupt i)).total S ℓ + δ ℓ - s.book.total S ℓ := by
            simp only [a, hv, hsum, Sim.amount]
          have hz : s.book.sent ℓ i = none := by
            have := h.isSome ℓ i
            rw [← hbdef, hv] at this
            simpa using this
          rw [hz] at t1
          simp only [Option.getD_none, add_zero] at t1
          rw [ta, ← t1]
          show _ = (b.step S (.corrupt i)).total S ℓ + δ ℓ
          abel
      · rw [if_neg hS, add_zero] at t1 t2
        have hcl : b.Closed S ℓ := by
          intro j hj
          apply hc j
          rw [hb]
          simp only [mem_sdiff, mem_insert, not_or] at hj ⊢
          exact ⟨hj.1, by rintro rfl; exact hS hj.1, hj.2⟩
        rw [ha0 ℓ hS, add_zero, ← t1, ← t2]
        exact h.closed ℓ hcl
    · intro t
      simp only [replay]
      rw [h.same t]
      congr 1
      · simp only [ideal, hl, simulator, ← hsdef, hstep, gen, ← hbdef, hi, if_false]
      · apply gen_congr
        · intro c hc
          have h1 : c ≠ i := by rintro rfl; exact hi hc
          funext ℓ j
          have h2 : c ≠ nx ℓ := by rintro rfl; exact hnc ℓ hc
          simp [masksOf, mv, h1, h2]
        · intro ℓ j hj
          rw [← add_assoc t, pad_add S (t + s.moved) mv, hpad]
          obtain ⟨v, hv⟩ : ∃ v, b.sent ℓ j = some v := Option.isSome_iff_exists.mp hj
          by_cases e : j = i
          · subst e
            have ta : a ℓ = (s.book.sent ℓ j).getD 0 - v := by
              simp only [a, hv]; cases sums ℓ <;> rfl
            simp only [if_true, hv, Option.getD_some, (hni ℓ).symm, if_false, ta]
            abel
          · by_cases e' : j = nx ℓ
            · have hsome : (s.book.sent ℓ j).isSome = true := by rw [h.isSome]; exact hj
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
              simp only [e, if_false, if_pos e', hy, Option.map_some, Option.getD_some]
              abel
            · simp [e, e']

theorem inv (as : List (Act N L Γ)) (hA : Alive S as) :
    Inv S δ as (simState S (leaks S δ as)) := by
  induction as with
  | nil =>
    refine ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun ℓ hc => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, -⟩ := hA ℓ
    have := hc j (by simp [book, hj])
    simp [book] at this
  | cons a as ih =>
    cases a with
    | send i ℓ v => exact inv_send S δ as i ℓ v (ih hA.tail)
    | corrupt i => exact inv_corrupt S δ as i hA (ih hA.tail)

/-- For a fixed list of acts, a translation of the tape turns the real system into the ideal one,
if the offsets sit at parties that stay honest and sum to the reported offset. -/
theorem shift (extra : L → Fin N → Γ) (as : List (Act N L Γ)) (hA : Alive S as)
    (hx : ∀ ℓ, ∀ i ∈ (book S as).corrupt, extra ℓ i = 0)
    (hδ : ∀ ℓ, δ ℓ = ∑ i ∈ S ℓ, extra ℓ i) :
    ∃ φ : Tape N L Γ ≃ Tape N L Γ,
      ∀ t, replay (real S extra) t as = replay (ideal S δ) (φ t) as := by
  have h := inv S δ as hA
  set s := simState S (leaks S δ as)
  set b := book S as with hbdef
  have hc : ∀ ℓ, ∃ c ∈ S ℓ \ b.corrupt, (b.sent ℓ c).isSome = true → b.Closed S ℓ := by
    intro ℓ
    by_cases hcl : b.Closed S ℓ
    · obtain ⟨j, hj, hn⟩ := hA ℓ
      exact ⟨j, mem_sdiff.mpr ⟨hj, hn⟩, fun _ => hcl⟩
    · simp only [Book.Closed, not_forall] at hcl
      obtain ⟨j, hj, hn⟩ := hcl
      exact ⟨j, hj, fun e => absurd e hn⟩
  choose c hcm hcc using hc
  let w : L → Fin N → Γ := fun ℓ i => (b.sent ℓ i).getD 0 + extra ℓ i
  let d : L → Fin N → Γ := fun ℓ j =>
    if j ∈ (S ℓ \ b.corrupt).erase (c ℓ) then (s.book.sent ℓ j).getD 0 - w ℓ j else 0
  let sh : Tape N L Γ := fun ℓ x y => if y = c ℓ then d ℓ x else 0
  refine ⟨Equiv.subRight (s.moved + sh), fun t => ?_⟩
  rw [h.same, real_eq_gen S extra w t as (fun ℓ i v hv => by simp [w, hbdef, hv])]
  have ht : t = (Equiv.subRight (s.moved + sh) t + s.moved) + sh := by
    simp only [Equiv.subRight_apply]; abel
  generalize Equiv.subRight (s.moved + sh) t + s.moved = u at ht
  subst ht
  apply gen_congr
  · intro i hi
    funext ℓ j
    have h1 : i ≠ c ℓ := by rintro rfl; exact (mem_sdiff.mp (hcm ℓ)).2 hi
    have h2 : d ℓ i = 0 := by
      simp only [d]; rw [if_neg]; intro e; exact (mem_sdiff.mp (mem_erase.mp e).2).2 hi
    simp [masksOf, sh, h1, h2]
  · intro ℓ j hj
    rw [pad_add, pad_star S sh ℓ (c ℓ) (d ℓ) (mem_sdiff.mp (hcm ℓ)).1 (fun _ _ => rfl)]
    have hjS := sent_mem S as hj
    by_cases e : j = c ℓ
    · have hcl := hcc ℓ (e ▸ hj)
      have hd : d ℓ j = 0 := by simp [d, e]
      have hsum : ∑ x ∈ S ℓ, d ℓ x =
          ∑ x ∈ (S ℓ \ b.corrupt).erase (c ℓ), ((s.book.sent ℓ x).getD 0 - w ℓ x) := by
        simp only [d]
        rw [← sum_filter]
        congr 1
        ext x
        simp only [mem_filter, mem_erase, mem_sdiff]
        tauto
      have hext : ∑ x ∈ S ℓ \ b.corrupt, extra ℓ x = δ ℓ := by
        rw [hδ ℓ]
        apply sum_subset sdiff_subset
        intro x hxS hn
        exact hx ℓ x (by by_contra e; exact hn (mem_sdiff.mpr ⟨hxS, e⟩))
      have hall : ∑ x ∈ S ℓ \ b.corrupt, ((s.book.sent ℓ x).getD 0 - w ℓ x) = 0 := by
        have t := h.closed ℓ hcl
        simp only [Book.total, h.corrupt, ← hbdef] at t
        simp only [w, sum_sub_distrib, sum_add_distrib, t, hext]
        abel
      rw [← add_sum_erase _ _ (hcm ℓ), ← hsum, ← e] at hall
      rw [hd, if_pos e]
      have : (s.book.sent ℓ j).getD 0 = w ℓ j - ∑ x ∈ S ℓ, d ℓ x := by
        rw [eq_sub_iff_add_eq, ← sub_eq_zero]
        exact (by abel : _ = (s.book.sent ℓ j).getD 0 - w ℓ j + ∑ x ∈ S ℓ, d ℓ x).trans hall
      rw [this]; abel
    · rw [if_neg e, sub_zero]
      by_cases hjc : j ∈ b.corrupt
      · have hd : d ℓ j = 0 := by
          simp only [d]; rw [if_neg]; intro e; exact (mem_sdiff.mp (mem_erase.mp e).2).2 hjc
        simp [hd, w, hx ℓ j hjc, h.shown ℓ j hjc, hbdef]
      · have hd : d ℓ j = (s.book.sent ℓ j).getD 0 - w ℓ j := by
          simp only [d]; rw [if_pos (mem_erase.mpr ⟨e, mem_sdiff.mpr ⟨hjS, hjc⟩⟩)]
        rw [hd]; abel

theorem claim : Claim := by
  intro N L Γ _ _ _ _ S env n W hW
  refine chance_eq _ _ (Alive S) rfl (fun as hA => shift S 0 0 as hA ?_ ?_) env n W hW <;> simp

theorem offsetClaim : OffsetClaim := by
  intro N L Γ _ _ _ _ S δ h env n W hδ hW
  refine chance_eq _ _ (fun as => h ∉ (book S as).corrupt ∧ Alive S as) rfl
    (fun as hA => shift S δ _ as hA.2 ?_ ?_) env n W hW
  · intro ℓ i hi
    rw [if_neg]; rintro rfl; exact hA.1 hi
  · intro ℓ
    by_cases e : δ ℓ = 0
    · simp [e]
    · simp [hδ ℓ e]

end Adaptive.ZeroSum
