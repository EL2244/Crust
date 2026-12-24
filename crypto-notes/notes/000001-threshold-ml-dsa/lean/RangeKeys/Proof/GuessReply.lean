import RangeKeys.Proof.GuessOpen
/-! # Openings and responses keep the relation -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α β : Type} {g : Cells G} {a : Rho × Mat} {τ κ : Fin G.U} {E : Fin G.f ↪ Party G} {n : ℕ}
  {s s' : State G} {u : Shown G} {T T' : Vecs G} {st : Signs G} {π : Plan G} {e : Label G} {l : Party G}

theorem first_honest_of {w} (h : ∃ i, (π.place w i).1 ∉ G.C) : (π.place w (π.first w)).1 ∉ G.C := by
  rw [Plan.first, dif_pos h]; exact Fin.find_spec h
variable (hG : G.Fit E n)
include hG
omit hG in
theorem openings_eq (τ' : Option (Fin G.U)) (w : Option (ℕ × Request G)) : simulated E a.2 τ' (.openings κ π w l) =
    (others a.2 κ π (w.map (·.1)) >>= fun _ => (if τ' = some κ then display (target κ π (w.map (·.1))) (planted a.2 κ π w)
      else reveal a.2 (target κ π (w.map (·.1)))) >>= fun _ => each G.D fun i =>
        if (π.place (w.map (·.1)) i).1 ∈ G.C then pure 0 else opShare E (κ, π.place (w.map (·.1)) i) l) := by
  simp only [simulated]
  refine congrArg _ (funext fun _ => ?_)
  split <;> rfl
theorem openings_both (h : Rel g a τ s u T st T') {w : Option (ℕ × Request G)} (x : s.HoldsPlan κ l π)
    (y : ∀ v ∈ w, s.HoldsRequest κ l π v.1 v.2) :
    Both g a τ s (simulated E a.2 none (.openings κ π w l)) (simulated E a.2 (some τ) (.openings κ π w l)) u T st T' := by
  have us : π.Uses (w.map (·.1)) := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact (h.inv.req_plan x.1 (v := z.1) (by simp [(y z hz).2.1])).2
  have last : Gentle τ s (each G.D fun i => if (π.place (w.map (·.1)) i).1 ∈ G.C then pure 0
      else opShare E (κ, π.place (w.map (·.1)) i) l) :=
    gentle_each fun i => gentle_ite (fun _ => gentle_pure _) fun _ => gentle_opShare _
  rw [openings_eq, openings_eq, if_neg (by simp)]
  refine Both.seq ((gentle_others a.2 (aside_of x us)).both hG h) (others_mostly a.2 u) fun _ u T st T' m h => ?_
  by_cases c : κ = τ
  · subst c
    rw [if_pos rfl]
    exact Both.seq (plant_both hG h x y m) (RangeKeys.leaves_true _) fun _ _ _ _ _ _ h => last.both hG h
  · rw [if_neg (by simpa using Ne.symm c)]
    exact (gentle_bind (gentle_reveal _ (.inl c) (first_honest_of (h.inv.honest hG x.1 _))) fun _ => last).both hG h
omit hG in
theorem chal_le (mu : Bytes) (x : Pad G.b) (j) : charge (chal g a mu x) j ≤ worst := by
  unfold chal; generalize gH g _ = o; exact (chargeBounds o j).2
omit hG in
/-- The signer's load is at most that of a party which has charged the index. -/
theorem Rel.load_le (h : Rel g a τ s u T st T') {v c} (hv : v < G.L) (k : (s.proc τ l).known v = some c) (j) :
    load st.sessions v j ≤ (s.proc τ l).load v j := by
  have one (i : ℕ) (hi : i ∈ range (v + 1)) : (st.sessions i).elim worst (fun e => charge e.c j) ≤
      ((s.proc τ l).known i).elim (if i < v then worst else 0) (charge · j) := by
    cases hk : (s.proc τ l).known i with
    | some c' => obtain ⟨e, h1, h2⟩ := h.known l i c' hk; rw [h1, ← h2]; exact le_rfl
    | none =>
      have : i < v := lt_of_le_of_ne (Nat.lt_succ_iff.1 (mem_range.1 hi)) fun x => by rw [x, k] at hk; cases hk
      rw [if_pos this]
      cases hs : st.sessions i with
      | none => exact le_rfl
      | some e =>
        obtain ⟨π, x, y, z⟩ := h.slotted i (hs ▸ Option.some_ne_none e)
        obtain ⟨-, _, _, _, -, -, b⟩ := h.slot π i x y z
        have ec := congrArg Session.c (Option.some.inj (hs.symm.trans b))
        dsimp only at ec
        rw [Option.elim_some, Option.elim_none, ec]
        exact chal_le _ _ j
  exact (sum_le_sum one).trans (sum_le_sum_of_subset (range_mono hv))
theorem response_both (h : Rel g a τ s u T st T') {v r c} (x : s.HoldsRequest κ l π v r) (k : (s.proc κ l).known v = some c)
    (b : ∀ j, (s.proc κ l).load v j ≤ G.B * 2 ^ 32) :
    Both g a τ s (simulated E a.2 none (.response κ π v l c)) (simulated E a.2 (some τ) (.response κ π v l c)) u T st T' := by
  obtain ⟨hp, hv⟩ := h.inv.req_plan x.1 (v := v) (by simp [x.2.1])
  have last (top : Vec 5 Fq) : Gentle τ s (do pure (top + (← side E κ π (some v) l) + scale c (← side E κ π none l))) :=
    gentle_bind (gentle_side (aside_of hp (uses_some.2 hv))) fun _ =>
      gentle_bind (gentle_side (aside_of hp (uses_none π))) fun _ => gentle_pure _
  simp only [simulated]
  rw [if_neg (by simp)]
  by_cases z : κ = τ
  swap
  · rw [if_neg (by simpa using Ne.symm z)]
    exact (gentle_bind (gentle_vecShare (.inl z)) fun _ => gentle_bind (gentle_vecShare (.inl z)) fun _ =>
      gentle_bind (gentle_pure _) last).both hG h
  subst z
  rw [if_pos rfl]
  have hh : Held κ s π := ⟨l, hp⟩
  obtain ⟨e, h1, rfl⟩ := h.known l v c k
  obtain ⟨π', x', -, shown⟩ := h.slotted v (by simp [h1])
  obtain rfl := hh.unique hG x'
  obtain ⟨-, _, _, y, -, h2, h3⟩ := h.slot π v hh hv shown
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((h.inv.proc κ l).req v (by simp [x.2.1])).1
  obtain ⟨π', x', keyed⟩ := h.keyed (by simp [h.t l t ht])
  obtain rfl := hh.unique hG x'
  obtain ⟨-, -, h4, h5⟩ := h.key π hh keyed
  have ey : e.y = y.1 ∧ e.g = 0 := by obtain rfl := Option.some.inj (h1.symm.trans h3); exact ⟨rfl, rfl⟩
  have fits : ∀ j, load st.sessions v j ≤ G.signer.B * 2 ^ 32 := fun j =>
    (h.load_le (hv.trans_le (min_le_left _ _)) k j).trans (b j)
  have sL := fun y s x => evL_still g (y := y) x s
  have sR := fun y s x => evR_still g a (y := y) x s
  unfold Both
  show Coupled _ _ _ (lawWith _ ((own (.points (target κ π (some v))) u >>= fun p => own (.vec (target κ π (some v))) p.2 >>=
      fun x => pure (through E (modq x.1.1) (fun n => (p.1 n).2) l, x.2)) >>= fun r =>
      (own (.points (target κ π none)) r.2 >>= fun p => own (.vec (target κ π none)) p.2 >>=
      fun x => pure (through E (modq x.1.1) (fun n => (p.1 n).2) l, x.2)) >>= _) T)
    (lawWith _ (signer (.answer v) u >>= fun z => own (.points (target κ π (some v))) z.2 >>= fun p =>
      own (.points (target κ π none)) p.2 >>= _) _)
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [law_own g sL (z := .points _) trivial, law_vec_some h2, law_own g sL (z := .points _) trivial, law_vec_some h4, law_signer]
  simp only [late, lateStep, step, h1, if_pos fits, Hop.fixed_pure, PMF.pure_bind]
  rw [law_own g sR (z := .points _) trivial, law_own g sR (z := .points _) trivial]
  have := (last (through E (modq y.1) (fun n => (g (.inr (.points (target κ π (some v)))) n).2) l +
    scale e.c (through E (modq st.s.1) (fun n => (g (.inr (.points (target κ π none))) n).2) l))).both hG h
  simp only [ey.1, ey.2, h5, rot_zero, Option.getD_some, modq_add, modq_scale, through_response]
  exact this

end RangeKeys
