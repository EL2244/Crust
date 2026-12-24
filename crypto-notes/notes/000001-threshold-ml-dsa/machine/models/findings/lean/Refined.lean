import Main
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem apartB_union_eq (D : List (Pair N)) (U Z : PSet N) (h : ∀ p ∈ apartB U D, meets Z p = false) :
    apartB (union U Z) D = apartB U D := by
  induction D generalizing U with
  | nil => rfl
  | cons q D ih =>
    simp only [apartB] at h ⊢
    rw [meets_union]
    cases hU : meets U q
    · simp only [hU, Bool.false_eq_true, if_false] at h
      rw [h q (by simp)]
      simp only [Bool.or_false, Bool.false_eq_true, if_false]
      have e : union (union U Z) (ends [q]) = union (union U (ends [q])) Z := by
        rw [union_assoc, union_comm Z, ← union_assoc]
      rw [e, ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    · simp only [hU, if_true] at h
      simp only [Bool.true_or, if_true]; exact ih _ h

theorem not_meets_of_ends {M : List (Pair N)} {X Z : PSet N} (hM : Sub (ends M) X)
    (hZ : ∀ x, Z x = true → X x = false) : ∀ p ∈ M, meets Z p = false := by
  intro p hp
  have a := hM p.1 (mem_ends.2 ⟨p, hp, Or.inl rfl⟩); have b := hM p.2 (mem_ends.2 ⟨p, hp, Or.inr rfl⟩)
  have c := hZ p.1; have d := hZ p.2
  simp only [meets]
  cases h1 : Z p.1 <;> cases h2 : Z p.2 <;> simp_all

theorem PlanOK.early_match {P : Params} {wd : World N} {t : State N} {pl n} (hp : PlanOK P t pl n)
    (hi : Inv0 P wd t) (hj : card wd.B ≤ P.e N) (hs : t.psi ≤ P.j0 N) : Sub (ends pl.Match) pl.X := by
  have e := O2_eq_O1 hi hj (Or.inr hs)
  have hn : n = (apartB t.O1 t.Disp).length := by
    have a := hp.nle; rw [e] at a
    apply Classical.byContradiction; intro h
    refine hp.longest (apartB t.O1 t.Disp).length (by omega) (by rw [e]; exact Nat.le_refl _)
      (fits_of_cover (covers_apartB t.O1 t.Disp) ?_ (by have := card_O1_apart t; have := two_j0_le_e P N; omega))
    rw [State.O3_eq, e, List.take_length]; exact fun _ h => h
  intro x hx
  obtain ⟨p, hp', hx'⟩ := mem_ends.1 hx
  rcases hp.mCases p hp' with h | h
  · apply hp.O3X; rw [State.O3_eq]; simp only [union, Bool.or_eq_true]; exact Or.inr (mem_ends.2 ⟨p, h, hx'⟩)
  · rw [State.O3_eq, e, hn, List.take_length, covers_apartB t.O1 t.Disp p (hp.mDisp p hp').1] at h
    simp at h

def InvR (P : Params) (wd : World N) (s : State N) (n : Nat) : Prop :=
  ∃ m r, n ≤ m + r ∧ G (P.e N) (card wd.B) s.O0 s.Disp m ∧ r ≤ P.j0 N / (P.T - 2 * P.f) + 1 ∧
    (¬ Settled P s → (IsEmpty s.Susp ∨ s.psi ≤ P.j0 N) →
      r * (P.T - 2 * P.f) ≤ card s.Susp ∧ ∀ p ∈ apartB s.O0 s.Disp, meets s.Susp p = false)

theorem InvR.choose1 {P : Params} {wd : World N} {s n} (h : InvR P wd s n) : InvR P wd (choose1 P s) n := by
  obtain ⟨m, r, h1, h2, h3, h4⟩ := h
  refine ⟨m, r, h1, by rw [choose1_O0, choose1_Disp]; exact h2, h3, fun hs _ => ?_⟩
  have hh : ¬ P.f ≤ 2 * card s.Id := fun h => hs (Or.inr (by rw [choose1_Id]; exact h))
  rcases choose1_cases P s with ⟨_, _, c2⟩ | ⟨c0, c1, c2⟩
  · exact absurd (Or.inl (by simp [c2, hh])) hs
  · rw [c1, choose1_O0, choose1_Disp]
    refine h4 (fun h => ?_) c0
    rcases h with h | h
    · exact hs (Or.inl (by simp [c2, hh, h]))
    · exact hh h

theorem InvR.step {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {t pl k fd u n}
    (hi : Inv0 P wd t) (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k)
    (hs : Sound wd pl fd) (hh : HasFinding fd) (hn : Notes P t pl fd u) (h : InvR P wd t n) :
    InvR P wd u (n + 1) := by
  obtain ⟨m, r, h1, h2, h3, h4⟩ := h
  have hO := O2_eq_O1 hi hj hsp
  have early : t.psi ≤ P.j0 N → ¬ Settled P t → Sub (union t.O0 (ends (apartB t.O0 t.Disp))) pl.X := by
    intro a b
    have c := hp.early hi hj a
    rw [State.O1_eq, apartB_union_eq _ _ _ (h4 b hsp).2] at c
    intro x hx; apply c
    simp only [union, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx <;> simp [hx]
  rcases notes_cases hT hN hf hj hi hp hO hs hh hn with ⟨Z, ex, hg⟩ | ho
  · have back : ¬ Settled P u → ¬ Settled P t := fun a b => a (by
      rcases b with b | b
      · exact Or.inl (hg.wide ▸ b)
      · exact Or.inr (by have := card_mono hg.idSub; omega))
    have hX : Sub (union t.O0 (ends ((apartB t.O0 t.Disp).take (P.e N - card wd.B)))) pl.X := by
      by_cases he : IsEmpty t.Susp
      · exact hp.base hi hj he
      · have a := early (hsp.resolve_left he) (fun b => he (settled_noSusp hi hsp b))
        intro x hx; apply a
        simp only [union, Bool.or_eq_true] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · obtain ⟨p, hp', hx'⟩ := mem_ends.1 hx
          exact Or.inr (mem_ends.2 ⟨p, List.mem_of_mem_take hp', hx'⟩)
    refine ⟨m + 1, r, by omega, ?_, h3, fun a _ => ?_⟩
    · rw [hg.o0, hg.disp]
      exact h2.step (fun p hp => (hi.pairs p hp).1) hX hp.covers hp.cardX hg.zX hg.exX hg.some
    · have b := h4 (back a) hsp
      rw [hg.susp]
      refine ⟨b.1, ?_⟩
      by_cases he : IsEmpty t.Susp
      · intro p _; simp [meets, he p.1, he p.2]
      · have c := early (hsp.resolve_left he) (back a)
        rw [hg.o0, hg.disp, apartB_append, apartB_union_eq _ _ _
          (not_meets_of_ends (fun x hx => c x (by simp [union, hx])) hg.zX)]
        intro p hp'
        rcases List.mem_append.1 hp' with hp' | hp'
        · exact b.2 p hp'
        · exact not_meets_of_sub hp.SuspX (hg.exX p (mem_apartB hp').1)
  · have hset : ¬ Settled P t := fun h' => by
      rcases h' with h' | h'
      · simp [ho.notWide] at h'
      · exact ho.notHalf h'
    have b := h4 hset hsp
    have e0 : u.O0 = t.O0 := by simp [State.O0, ho.id, ho.late]
    have hS : card t.Susp ≤ P.j0 N := by
      rcases hsp with h | h
      · rw [card_eq_zero_iff.2 h]; omega
      · have : card t.Susp ≤ card t.O1 := card_mono (fun x hx => by simp [State.O1, union, hx])
        rw [State.psi_eq] at h; omega
    have hr : r ≤ P.j0 N / (P.T - 2 * P.f) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    refine ⟨m, r + 1, by omega, by rw [e0, ho.disp]; exact h2, by omega, fun a c => ?_⟩
    rcases ho.res with ⟨hw, _, _⟩ | ⟨_, Z, z1, z2, z3, _, z5⟩
    · exact absurd (Or.inl hw) a
    · have e1 := ho.o1 z1
      have hpsi : t.psi ≤ P.j0 N := by
        rcases c with c | c
        · obtain ⟨x, hx⟩ := z2
          have := c x
          simp [z1, union, hx] at this
        · have hmono := psi_mono t.O1 Z t.Disp []
          rw [State.psi_eq, e1, ho.disp] at c
          rw [List.append_nil] at hmono
          rw [State.psi_eq]; omega
      have d := z5 (hp.early_match hi hj hpsi)
      have d2 : card (union t.Susp Z) = card t.Susp + card Z := card_union_disj (fun x hx => by
        have a := hp.SuspX x hx; have b := z3 x
        cases h : Z x <;> simp_all)
      refine ⟨by rw [z1, d2, Nat.add_mul]; omega, ?_⟩
      rw [e0, ho.disp, z1]
      intro p hp'
      rw [meets_union, b.2 p hp', not_meets_of_ends (fun x hx => early hpsi hset x (by simp [union, hx])) z3 p hp']
      rfl

/-- **Sharper bound** (Theorem 3 of `proofs/moulin-majority-rules.md`): at most `Φ + ⌊j0/(T − 2f)⌋ + 1` sets fail with a finding. -/
theorem failed_sets_sharp {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {s n} (h : Run P wd s n) :
    n ≤ Phi (P.e N) (card wd.B) + P.j0 N / (P.T - 2 * P.f) + 1 := by
  have inv : InvR P wd s n := by
    induction h with
    | init => exact ⟨0, 0, by omega, G_zero _ _ _ _, Nat.zero_le _, fun _ _ => ⟨by omega, by simp [State.init, apartB]⟩⟩
    | finding fd hr hc hs hh hn ih =>
      obtain ⟨k, hp⟩ := hc.planOK
      have e := hc.eq_choose1
      subst e
      exact InvR.step hT hN hf hj (hr.inv0 hf).choose1 (choose1_susp _ _) hp hs hh hn ih.choose1
    | noFinding hr hc hn ih =>
      have e := hc.eq_choose1
      subst e
      rw [notes_none (hr.inv0 hf).choose1 hn]; exact ih.choose1
    | retire _ hc ih => rw [hc.eq_choose1]; exact ih.choose1
    | signed _ ih => exact ih
  obtain ⟨m, r, h1, h2, h3, _⟩ := inv
  have := h2.le_Phi hj (h.inv0 hf).O0B (h.inv0 hf).coversB
  omega

theorem sharp_values :
    Phi ((majority 17).e 25) 8 + (majority 17).j0 25 / (17 - 2 * 8) + 1 = 49 ∧
    Phi ((majority 86).e 128) 42 + (majority 86).j0 128 / (86 - 2 * 42) + 1 = 956 := by decide

#print axioms failed_sets_sharp

end Moulin.Ident
