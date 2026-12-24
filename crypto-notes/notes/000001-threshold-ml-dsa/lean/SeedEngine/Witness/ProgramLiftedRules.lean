import SeedEngine.Witness.ProgramLiftedValues

/-! # The program with a lifted bit meets the rules -/
noncomputable section
namespace SeedEngine.Witness.Lifted
open Finset Function Classical Setting Setting.Program Proof.Plain

variable {Z : Sizes}

/-- The sum of the known pieces. -/
def others {V : Type} [AddCommMonoid V] (g : Strand → V) (t : (G Z).Sets → Strand) : V := ∑ U ∈ univ.erase Z.plus, g (t U)

section Sums
variable {V : Type} [AddCommGroup V] (g : Strand → V) {t t' : (G Z).Sets → Strand}

theorem total_eq (t : (G Z).Sets → Strand) : total Z g t = g (t Z.plus) + others g t := (add_sum_erase _ _ (mem_univ _)).symm

theorem others_congr (hk : known (G := G Z) t = known t') : others g t = others g t' := sum_congr rfl fun U hU => by
  have := congrFun hk U
  simp only [known, if_neg (show U ≠ (G Z).plus from ne_of_mem_erase hU), Option.some.injEq] at this
  rw [this]

theorem total_iff (hk : known (G := G Z) t = known t') : total Z g t = total Z g t' ↔ g (t Z.plus) = g (t' Z.plus) := by
  rw [total_eq, total_eq, others_congr g hk, add_left_inj]

theorem known_pick (a : Strand) (t : (G Z).Sets → Strand) : known (G := G Z) (pick a t) = known t := funext fun U => by
  unfold known pick
  split_ifs <;> rfl

theorem pick_plus (a : Strand) (t : (G Z).Sets → Strand) : pick (G := G Z) a t Z.plus = a := if_pos rfl

theorem total_pick (a : Strand) (t : (G Z).Sets → Strand) : total Z g (pick (G := G Z) a t) = g a + others g t := by
  rw [total_eq, pick_plus, others_congr g (known_pick a t)]
end Sums

variable {h h' : (G Z).Hand}

theorem alike_square (H : (matching Z).Alike h h') :
    total Z (·.1) h.t ^ 2 + total Z (·.1) h.t = total Z (·.1) h'.t ^ 2 + total Z (·.1) h'.t := congrArg Prod.fst H.2.1

theorem alike_bit (H : (matching Z).Alike h h') (i : Fin 3) : total Z (·.2.2 i) h.t = total Z (·.2.2 i) h'.t :=
  (total_iff _ H.1).2 (congrFun (congrArg Prod.snd H.2.1) i)

theorem alike_rho (H : (matching Z).Alike h h') (c : (matching Z).piece h.t .gate = (matching Z).piece h'.t .gate) :
    total Z (·.1) h.t = total Z (·.1) h'.t := pair_inj _ _ (alike_square H) c

variable (Z)

theorem splits : (program Z).Splits (matching Z) := fun t => by
  refine ⟨fun a hr hp => ?_, fun m => ?_⟩
  · have e₁ := (total_iff (·.1) (known_pick a t)).1 (pair_inj _ _ (congrArg Prod.fst hr) (hp .gate trivial))
    have e₂ : (pick (G := G Z) a t Z.plus).2.1 = (t Z.plus).2.1 := hp .tag trivial
    have e₃ : (pick (G := G Z) a t Z.plus).2.2 = (t Z.plus).2.2 := (Prod.ext_iff.1 hr).2
    rw [pick_plus] at e₁ e₂ e₃
    exact Prod.ext e₁ (Prod.ext e₂ e₃)
  · obtain ⟨b, hb, hv⟩ := pair_onto (total Z (·.1) t) (m .gate)
    have e : total Z (·.1) (pick (G := G Z) (b - others (·.1) t, m .tag, (t Z.plus).2.2) t) = b := by
      rw [total_pick, sub_add_cancel]
    refine ⟨(b - others (·.1) t, m .tag, (t Z.plus).2.2), Prod.ext ?_ (congrArg (·.2.2) (pick_plus _ t)), ?_⟩
    · exact (congrArg (fun y => y ^ 2 + y) e).trans hb
    · rintro (_ | _ | _ | _) c
      exacts [c.elim, (congrArg par e).trans hv, c.elim, congrArg (·.2.1) (pick_plus _ t)]

theorem ordered : (program Z).Ordered (matching Z) := by
  rintro h h' x e (_ | _ | _ | _) - H - c low
  · exact c.elim
  · rw [truth_gate, truth_gate, alike_bit H, alike_bit H, sub_right_inj]
    rfl
  · exact c.elim
  · rw [truth_tag, truth_tag, alike_rho H (low .gate trivial one_pos), sub_right_inj]
    exact total_iff _ H.1

theorem unread : (program Z).Unread (matching Z) := by
  refine ⟨fun h h' _ H => ⟨?_, fun e e' p _ _ _ _ _ => (summed_zero h e p).trans (summed_zero h' e' p).symm, ?_, ?_,
    fun _ => rfl⟩, ?_⟩
  · rintro x x' e e' (_ | _ | _ | _) ⟨S, φ, c⟩ <;> cases c
    rw [truth_square, truth_square, alike_square H]
  · rintro j x e y (_ | _ | _ | _) <;> rfl
  · rintro (_ | _ | _ | _) j value x e d c <;> cases c
  · rintro (_ | _ | _ | _) ⟨S, φ, c⟩ <;> cases c

variable {Z} (h) (x : Fin Z.N → Unit) (named : (G Z).Replies) {r : ℕ}

theorem run_gate (hr : 1 ≤ r) : (program Z).run h x named r .gate =
    total Z (·.2.2 0) h.t * total Z (·.2.2 1) h.t - par (total Z (·.1) h.t) :=
  (run_formed (program Z) h x named (p := .gate) le_rfl hr trivial).trans (truth_gate h x _)

theorem run_square (hr : 1 ≤ r) : (program Z).run h x named r .square = total Z (·.1) h.t ^ 2 + total Z (·.1) h.t :=
  (run_formed (program Z) h x named (p := .square) le_rfl hr trivial).trans (truth_square h x _)

theorem run_lift (hr : 1 ≤ r) : lift ((program Z).run h x named r .gate) ((program Z).run h x named r .square)
    (total Z (·.1) h.t) = (total Z (·.2.2 0) h.t * total Z (·.2.2 1) h.t).val := by
  rw [run_gate h x named hr, run_square h x named hr, lift_true]

variable (Z)

theorem cancels : (program Z).Cancels (matching Z) := by
  intro h h' x named r _ H _ e e' _
  refine ⟨fun p hp => ⟨?_, (summed_zero h e p).trans (summed_zero h' e' p).symm⟩, fun hr => ⟨fun c => c.elim,
    funext fun ι => ι.2.elim, fun _ => rfl, fun loose => ?_⟩⟩
  · rcases p with _ | _ | _ | _ <;> rintro ⟨S, φ, c⟩ <;> cases c
    have hr : 1 ≤ r := Nat.le_of_succ_le_succ hp
    rw [truth_shown, truth_shown, show e .gate = _ from run_gate h x named hr, show e' .gate = _ from run_gate h' x named hr,
      alike_bit H, alike_bit H, alike_bit H 2, add_sub_cancel, add_sub_cancel]
  · have hr : 1 ≤ r := one_le_two.trans hr
    have l : lift (e .gate) (e .square) (total Z (·.1) h.t) = lift (e' .gate) (e' .square) (total Z (·.1) h'.t) := by
      rw [run_lift h x named hr, run_lift h' x named hr, alike_bit H, alike_bit H 1]
    rintro (_ | _ | _ | _) (_ | _) u c <;> cases c
    · exact (val_lifted h e).trans ((congrArg _ l).trans (val_lifted h' e').symm)
    · have := loose .tag ⟨_, _, _, rfl⟩
      rw [truth_tag, truth_tag, l, sub_right_inj] at this
      exact (val_mask h e).trans ((congrArg _ this).trans (val_mask h' e').symm)

theorem apart : (program Z).Apart (matching Z) := by
  intro _ h h' e _ H c Same
  have ρ := alike_rho H (c .gate trivial fun ⟨_, _, _, d⟩ => by cases d)
  have a : Same (rho Z) := (val_rho h e).trans ((congrArg _ ρ).trans (val_rho h' e).symm)
  have b (i) : Same (bit Z i) := (val_bit h e i).trans ((congrArg _ (alike_bit H i)).trans (val_bit h' e i).symm)
  have g : Same (gate Z) := by
    change _ = _
    rw [val_gate, val_gate, ρ]
  refine ⟨?_, fun c => c.elim, fun j hj => (notMem_empty j hj).elim, fun ι => ι.2.elim⟩
  rintro (_ | _ | _ | _)
  · refine ⟨⟨fun t ht => ?_, fun w hw => ?_⟩, rfl⟩
    · cases List.mem_singleton.1 ht
      exact ⟨a, a, rfl⟩
    · cases List.mem_singleton.1 hw
      exact a
  · refine ⟨⟨fun t ht => ?_, by simp⟩, by rw [masked_gate, masked_gate, ρ]⟩
    cases List.mem_singleton.1 ht
    exact ⟨b 0, b 1, rfl⟩
  · refine ⟨⟨by simp, fun w hw => ?_⟩, rfl⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    exacts [g, b 2]
  · trivial

theorem fields_le {S : Setting} (y : S.Request) (h : ∀ s c, y.prog.reads s c = none) : #y.fields ≤ Fintype.card S.H := by
  rw [Request.fields, filter_false_of_mem (fun _ _ ⟨s, c, hc, _⟩ => by simp [h s c] at hc), union_empty]
  exact card_image_le.trans (card_le_univ _)

/-- **A profile with a lifted bit meets the premises,** for each corrupt set and each `C⁺`. -/
theorem lifted_ok : (G Z).Ok ∧ ∃ M, (Sizes.profile (n := names Z.N) (parse Z) Z.N).Ok M := by
  refine ⟨Z.setting_ok _, fun _ => matching Z, Sizes.profile_ok _ _ _ (by have := Z.one; have := Z.many; omega) fun x y hy => ?_⟩
  cases hy
  refine ⟨⟨shape Z _, (framed Z).separates, fun _ _ _ c => c.elim, splits Z, ordered Z, unread Z, cancels Z, apart Z,
    fun c => (unlinked Z c).elim⟩, ?_⟩
  exact (fields_le (S := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)

/-- What the program holds: a fixed square, a kept product whose mask is the parity of the piece of `ϱ`, a bare place, and a
loose place and an output on the lifted wire. -/
theorem lifted_holds : (program Z).role .square = .opened univ ⟨[(rho Z, rho Z)], [rho Z]⟩ .fixed ∧
    (program Z).role .gate = .kept univ ⟨[(bit Z 0, bit Z 1)], []⟩ ∧ (∀ t : Strand, (program Z).mask .gate t = par t.1) ∧
    (program Z).Opens .shown .bare ∧ (program Z).role .tag = .loose univ ⟨[], [lifted Z]⟩ none ∧
    (∃ u, (program Z).out .word false = some u ∧ u.wire = lifted Z) ∧ ¬ (program Z).Sealed :=
  ⟨rfl, rfl, fun _ => rfl, ⟨_, _, rfl⟩, rfl, ⟨_, rfl, rfl⟩, fun h => h .shown⟩

/-- **On the run the lifted wire is the bit of the kept place,** and the public test holds. -/
theorem lifted_bit (h : (G Z).Hand) (x named) :
    let e := (program Z).run h x named 2
    Z.word.pr ((program Z).wire (lifted Z) none h e) =
      ZMod.val (n := 2) (Z.bit.pr ((program Z).wire (bit Z 0) none h e * (program Z).wire (bit Z 1) none h e)) ∧
    (program Z).test 1 ((program Z).pub e) := by
  intro e
  refine ⟨?_, ?_⟩
  · rw [val_lifted, Z.word.pr_up, run_lift h x named one_le_two, val_bit, val_bit]
    exact congrArg (fun y : ZMod 2 => (y.val : ZMod 16))
      ((congrArg _ (map_mul (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm).trans (Z.bit.pr_up _)).symm
  · change par (e .square) = 0
    rw [show e .square = _ from run_square h x named one_le_two]
    exact (by decide +kernel : ∀ a : ZMod 16, par (a ^ 2 + a) = 0) _

end SeedEngine.Witness.Lifted
