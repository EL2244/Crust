import RobustTables.Witness.Run.Values

/-! # The run for `u`: the entries of a tally on a false `e_u`

The check has no fold, and the known pieces of the blinds are zero. The first reply is off by 1 at one place of one attempt. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course Run
open RobustTools (Tallying holding only entry)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {G : Y.Ground} {b : Name}
  {u : Y.Sight} {ε : ℝ}
namespace Falsely

/-- The value 1 at the place `c` of the attempt `a`, and zero elsewhere. -/
def bump (a : Name) (c : Fin 256) : Name → Fin 256 → Short := fun a' c' => if a' = a ∧ c' = c then 1 else 0
/-- A true entry, with the pieces of its blinds. -/
theorem entered_form (t : (Y.tallying C).Table) (u : Y.Sight) : ∃ r : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ, ∀ j, entered C U G b t u j () =
    entry Y.slotsΛ default (X.crew b) (fun i => update (G.offer.blinds i) U (t.2 u.name () i)) (u.tested U.1 G b j) r j := by
  refine ⟨fun V => if V ∈ holding p.f C then t.1 u.last () V else G.known.tally u.last V, fun j => ?_⟩
  rw [(RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ Y.slotsΛ p.f 0 default C (X.crew b) U (holding p.f C) _ (u.tested U.1 G b) 0 _).1]
  have e₂ : only (holding p.f C) (fun V => if V ∈ holding p.f C then t.1 u.last () V else G.known.tally u.last V) = only (holding p.f C) (t.1 u.last ()) :=
    funext fun V => by by_cases h : V ∈ holding p.f C <;> simp [only, h]
  simp only [entered, Tallying.real, Sight.entering, mem_univ, if_true, update_self, e₂]
  congr 3
  · funext i V; by_cases h : V = U <;> simp [h]
  · funext V; by_cases h : V ∈ holding p.f C <;> simp [only, h]
/-- The tested value is minus the weight of the false place. -/
theorem tested_false (ok : Y.Ok) (flat : Y.blocks b = none) {a c} (ha : a ∈ X.attempts b)
    (first : ∀ a' ∈ X.attempts b, u.first.1 a' = trueReply G.under a' + bump a c a') (j : p.Party) : ∑ s, u.tested ∅ G b j none s = -u.weight a c := by
  simp only [Sight.tested, flat, Passes.start_error _ j le_rfl]
  refine (sum_fiberwise_of_maps_to (t := univ) (g := Y.slotOf) (fun _ _ => mem_univ _) _).trans ?_
  rw [sum_eq_single_of_mem a (List.mem_toFinset.2 ha), sum_eq_single_of_mem c (mem_univ _)]
  · simp [Passes.form_value j ok.twice, first a ha, trueReply, bump]
  · intro c' _ ne
    simp [Passes.form_value j ok.twice, first a ha, trueReply, bump, ne]
  · intro a' h ne
    refine sum_eq_zero fun c' _ => ?_
    simp [Passes.form_value j ok.twice, first a' (List.mem_toFinset.1 h), trueReply, bump, ne]
end Falsely
open Falsely

/-- **On a false `e_u` the entries do not cancel.** Take a batch with no fold, zeros for the known pieces of the blinds, and a view whose first reply is the true `e_u` plus 1 at the
place `c` of the attempt `a`. The entries that the code of the preparers gives sum to minus the hidden piece of the blind times the weight of this place. -/
theorem false_sum (fine : X.Fine C U.1 ε) (ok : Y.Ok) (flat : Y.blocks b = none) (blank : G.offer.blinds = 0) {a c} (ha : a ∈ X.attempts b)
    (first : ∀ a' ∈ X.attempts b, u.first.1 a' = trueReply G.under a' + bump a c a') (t : (Y.tallying C).Table) :
    ∑ j ∈ X.crew b, entered C U G b t u j () = -(t.2 u.name () none * u.weight a c) := by
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide fine.ok fine.card (b := b); omega)
  obtain ⟨r, e⟩ := entered_form (U := U) (G := G) (b := b) t u
  obtain ⟨d, hd, sh⟩ := Passes.tested_shared (u := u) (G := G) (b := b) j₀ fine.ok fine.card ok
  simp only [e]
  rw [((RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ Y.slotsΛ p.f d default C _ U ∅ _ _ _ r).2 hd sh).2, Fintype.sum_option,
    tested_false ok flat ha first, sum_update_of_mem (mem_univ U)]
  simp [blank, Sight.tested, flat]

end RobustTables.Witness
