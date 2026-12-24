import GyreHelped.Engine.Proof.Carry.Key.Alike
import GyreHelped.Engine.Proof.Carry.Key.Counts
import GyreHelped.Engine.Proof.Carry.Step.Held
import GyreHelped.Engine.Proof.KeyTrue
/-! # A helper's key generation, read on the cell's plan

A helper's process reads, at a prefix `W` of its view, the values of the takes that `W` has made, and these are the values of the
cell's plan on all five takes (`held_cell`, `forms_cell`). Since a plan reads a take only after it, the process sends at `W` what the
cell's plan sends there (`sends_cell`, `sealed_cell`), on any table; after five takes it is the cell's plan (`keyAt_cell`). Once a
helper stands at batch 1's last echo, what it keeps of batch 1 is the result of the cell's batch 1 (`batch1Out_cell`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

/-- A plan that deals and then takes stands at a round of shows only after a take. -/
theorem show_after_take {κ : ℕ} {S α : Type} {r n : ℕ} {c : Plan κ S α} {W : List (Input κ)} {v : List (Show S)}
    {k : List (Fin κ → Fq) → Plan κ S α} (h : (Plan.deal r n (.take c)).run W = .show v k) : 1 ≤ takesIn W := by
  rcases W with _ | ⟨i, _ | ⟨i', W⟩⟩
  · cases h
  · cases i <;> cases h
  · cases i with
    | dealt =>
      cases i' with
      | taken => simp [takesIn]
      | _ => exact absurd ((run_stop W).symm.trans h) (by simp)
    | _ => exact absurd ((run_stop (i' :: W)).symm.trans h) (by simp)

section Skeleton
variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M)
/-- The cell's plan, read through the map to no values, is the plan with no values. -/
theorem cellPlan_skel : (cellPlan E sl ω π r b).map (0 : Fq →ₗ[Fq] PUnit) (Key.Held.map (0 : Fq →ₗ[Fq] PUnit)) = keySkel E sl p := by
  unfold cellPlan keySkel
  rw [Plan.map, Key.natural.2.2 Check.natural, LinearMap.zero_comp]
  rfl
theorem cellPlan_run_skel (W : List (Input 1)) : ((cellPlan E sl ω π r b).run W).map (0 : Fq →ₗ[Fq] PUnit)
    (Key.Held.map (0 : Fq →ₗ[Fq] PUnit)) = (keySkel E sl p).run W := by
  rw [← Plan.run_map, cellPlan_skel]
/-- The cell's batch 1, read through the map to no values, is batch 1 with no values. -/
theorem cellBatch1_skel : (cellBatch1 sl ω π r b).map (0 : Fq →ₗ[Fq] PUnit)
    (Option.map (Key.Out1.map (0 : Fq →ₗ[Fq] PUnit))) = batch1Skel p := by
  unfold cellBatch1 batch1Skel
  rw [keyOn_map Check.natural Key.natural, LinearMap.zero_comp]
  rfl
theorem keyBatch1_skel (y : Proc p 1) (W : List (Input 1)) : (keyBatch1 ω y b W).map (0 : Fq →ₗ[Fq] PUnit)
    (Option.map (Key.Out1.map (0 : Fq →ₗ[Fq] PUnit))) = batch1Skel p := by
  unfold keyBatch1 batch1Skel
  dsimp only
  rw [keyOn_map Check.natural Key.natural, LinearMap.zero_comp]
  rfl
/-- After the forms, the cell's plan is its batch 1 followed by the rest. -/
theorem cellPlan_run_head (U : List (Input 1)) : (cellPlan E sl ω π r b).run (.dealt :: .taken :: U) =
    ((cellBatch1 sl ω π r b).bind (Key.rest sl p.N p.M p.h p.levels E (pubAt b) (cellForms sl ω π r b) (cellTape sl ω π r b 3)
      (cellTape sl ω π r b 4))).run U := rfl
variable {π r} in
/-- In a cell of the common shape, batch 1 passes, live, at each helper on any table. -/
theorem CellShape.cellBatch1_pass {U₁ : List (Input 1)} {pc pf pr pt : List Fq[X]} {δ : Ext Fq}
    (hc : CellShape π r U₁ pc δ pf pr pt) : ∃ o, (cellBatch1 sl ω π r b).run (U₁ ++ [.echoed]) = .pass (some o) := by
  obtain ⟨o₀, h₀⟩ := hc.pass
  rw [← cellBatch1_skel sl ω π r b, Plan.run_map] at h₀
  obtain ⟨o, ho, e⟩ := Plan.map_eq_pass h₀
  cases o with
  | none => cases e
  | some o => exact ⟨o, ho⟩
end Skeleton

section Cell
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω₀ : Table p L} {π : State p L} {r : Run p} {b : Fin p.M}
  {y : Proc p 1} (hπ : Reached H E sl ω₀ π) (hy : π.keyProc (.inl b) r = some y) (ω : Table p L) {W : List (Input 1)}
include hy in
theorem cellProc_eq : cellProc sl π r b = { y with counts := (List.range 5).map (keyCount p.N sl.d) } := by
  unfold cellProc
  rw [hy]
  rfl
include hπ hy
/-- What a helper holds of a take that a prefix of its view has made is the cell's. -/
theorem held_cell (hW : W <+: y.view) {k : ℕ} (hk : k < takesIn W) :
    y.held ω (.inr ()) W k = (cellTape sl ω π r b k, cellCover sl ω π r b k) := by
  obtain ⟨hm, hp, -⟩ := keyProc_mem hy
  obtain ⟨hc, h5⟩ := hπ.keyCounts y hm (by rw [hp]; rfl)
  have hct := (hπ.core.key y hm).counted
  have hd : k < dealsIn y.view := by
    have := hct.counts
    rw [(hct.deals (by rw [hp]; rfl)).2] at this
    exact (hk.trans_le (takesIn_mono hW)).trans_le this
  have e : y.counts.getD k ⟨0, 0⟩ = ((List.range 5).map (keyCount p.N sl.d)).getD k ⟨0, 0⟩ := by
    rw [hc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
      List.getElem?_range hd, List.getElem?_range (by omega)]
  show _ = (cellProc sl π r b).held ω (.inr ()) fiveTakes k
  rw [cellProc_eq hy]
  have hs : Proc.streams ω { y with counts := (List.range 5).map (keyCount p.N sl.d) } = Proc.streams ω y := rfl
  unfold Proc.held
  dsimp only
  rw [hs, hp]
  dsimp only
  rw [if_pos hk, if_pos (show k < takesIn fiveTakes from lt_of_lt_of_le hd h5), e]
omit hπ in
/-- A helper's points of the dealings, once taken, are the cell's. -/
theorem forms_cell (hk : 1 ≤ takesIn W) : y.forms sl ω W = cellForms sl ω π r b := by
  obtain ⟨-, hp, -⟩ := keyProc_mem hy
  unfold cellForms
  rw [cellProc_eq hy]
  have hs : Proc.stream ω { y with counts := (List.range 5).map (keyCount p.N sl.d) } = Proc.stream ω y := rfl
  unfold Proc.forms
  dsimp only
  rw [hs, hp]
  dsimp only
  rw [if_pos (show 0 < takesIn W from hk), if_pos (show 0 < takesIn fiveTakes by decide)]
omit hπ in
theorem keyPlan_eq : y.keyPlan E sl ω W = .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (pubAt b) (y.forms sl ω W)
    (y.held ω (.inr ()) W 1).1 (y.held ω (.inr ()) W 2).1 (y.held ω (.inr ()) W 3).1 (y.held ω (.inr ()) W 4).1) := by
  unfold Proc.keyPlan
  rw [(keyProc_mem hy).2.1]
/-- A helper's plan at a prefix of its view and the cell's plan are alike until the next take. -/
theorem keyPlan_alike_cell (hW : W <+: y.view) : Alike (takesIn W + 1) (y.keyPlan E sl ω W) (cellPlan E sl ω π r b) := by
  rw [keyPlan_eq hy]
  exact keyPlan_alike sl _ _ _ _ E _ _ _ (fun k => (y.held ω (.inr ()) W k).1) (cellTape sl ω π r b) _
    (forms_cell hy ω) fun k hk => by rw [held_cell hπ hy ω hW hk]
theorem cell_alike_keyPlan (hW : W <+: y.view) : Alike (takesIn W + 1) (cellPlan E sl ω π r b) (y.keyPlan E sl ω W) := by
  rw [keyPlan_eq hy]
  exact keyPlan_alike sl _ _ _ _ E _ _ _ (cellTape sl ω π r b) (fun k => (y.held ω (.inr ()) W k).1) _
    (fun h => (forms_cell hy ω h).symm) fun k hk => by rw [held_cell hπ hy ω hW hk]
/-- **What a helper sends at a prefix of its view is what the cell's plan sends there**, on any table. -/
theorem sends_cell (hW : W <+: y.view) : Hide.sends (y.keyPlan E sl ω W) (fun k => (y.held ω (.inr ()) W k).2) W =
    Hide.sends (cellPlan E sl ω π r b) (cellCover sl ω π r b) W := by
  rw [(keyPlan_alike_cell hπ hy ω hW).sends (Nat.lt_succ_self _)]
  unfold Hide.sends
  split
  · rename_i v k h
    have h1 := show_after_take h
    dsimp only
    rw [held_cell hπ hy ω hW (show takesIn W - 1 < takesIn W by omega)]
  all_goals rfl
/-- At a sealed list, the cell's plan stands at a sealed list of the same values. -/
theorem sealed_cell (hW : W <+: y.view) {v : List (Fq × ℕ)} {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)}
    (h : y.keyAt E sl ω W = .sealed v k) : ∃ k', (cellPlan E sl ω π r b).run W = .sealed v k' :=
  (keyPlan_alike_cell hπ hy ω hW).sealed_eq (Nat.lt_succ_self _) h
theorem cell_sealed (hW : W <+: y.view) {v : List (Fq × ℕ)} {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)}
    (h : (cellPlan E sl ω π r b).run W = .sealed v k) : ∃ k', y.keyAt E sl ω W = .sealed v k' :=
  (cell_alike_keyPlan hπ hy ω hW).sealed_eq (Nat.lt_succ_self _) h
/-- After five takes a helper's plan is the cell's. -/
theorem keyPlan_cell (hW : W <+: y.view) (h5 : 5 ≤ takesIn W) : y.keyPlan E sl ω W = cellPlan E sl ω π r b := by
  rw [keyPlan_eq hy, forms_cell hy ω (by omega), held_cell hπ hy ω hW (k := 1) (by omega), held_cell hπ hy ω hW (k := 2) (by omega),
    held_cell hπ hy ω hW (k := 3) (by omega), held_cell hπ hy ω hW (k := 4) (by omega)]
  rfl
theorem keyAt_cell (hW : W <+: y.view) (h5 : 5 ≤ takesIn W) : y.keyAt E sl ω W = (cellPlan E sl ω π r b).run W := by
  rw [Proc.keyAt, keyPlan_cell hπ hy ω hW h5]
/-- After three takes a helper's batch 1 is the cell's. -/
theorem keyBatch1_cell (hW : W <+: y.view) (h3 : 3 ≤ takesIn W) : keyBatch1 ω y b W = cellBatch1 sl ω π r b := by
  unfold keyBatch1
  rw [held_cell hπ hy ω hW (k := 1) (by omega), held_cell hπ hy ω hW (k := 2) (by omega)]
  rfl
end Cell

/-! ## The last echoes -/

/-- A plan that passes after one more input, an echo, stands at its last echo. -/
theorem echo_of_pass {κ : ℕ} {S α : Type} {c : Plan κ S α} {U : List (Input κ)} {a : α}
    (h : c.run (U ++ [.echoed]) = .pass a) : c.run U = .echo (.pass a) := by
  rw [Shape.run_append] at h
  generalize c.run U = d at h
  cases d <;> first | exact congrArg Plan.echo h | cases h
/-- Before its last echo such a plan has neither passed nor reached an echo that ends it. -/
theorem not_last_before {κ : ℕ} {S α : Type} {c : Plan κ S α} {U U₁ : List (Input κ)} {a : α}
    (h : c.run (U₁ ++ [.echoed]) = .pass a) (hU : U <+: U₁) :
    (∀ o, c.run U ≠ .pass o) ∧ c.run U ≠ .stop ∧ (U ≠ U₁ → ∀ o, c.run U ≠ .echo (.pass o)) := by
  obtain ⟨T, rfl⟩ := hU
  rw [List.append_assoc, Shape.run_append] at h
  refine ⟨fun o e => ?_, fun e => ?_, fun hne o e => ?_⟩ <;> rw [e] at h
  · simpa using (Shape.run_pass h).1
  · rw [run_stop] at h; cases h
  · rcases T with _ | ⟨i, T⟩
    · exact hne (List.append_nil _).symm
    rw [List.cons_append, Shape.run_cons] at h
    cases i with
    | echoed => simpa using (Shape.run_pass (a := o) h).1
    | _ => simp only [Plan.after, run_stop] at h; cases h
/-- Key generation makes its five takes before its last echo. -/
theorem five_takes_of_last {E : Rho → Mat} {sl : Key.Slots L} {W : List (Input 1)} {o : Key.Held PUnit p.N L.ℓ sl.d}
    (h : (keySkel E sl p).run W = .echo (.pass o)) : 5 ≤ takesIn W := by
  have hp : (keySkel E sl p).run (W ++ [.echoed]) = .pass o := by rw [Shape.run_append, h]; rfl
  have := (needs_keyPlan sl _ _ _ _ E _ _ _ _ _ _).takes hp
  rwa [takesIn_snoc] at this

section Batch1
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω₀ ω₁ : Table p L} {s π : State p L} {r : Run p}
  {U₁ : List (Input 1)} {pc pf pr pt : List Fq[X]} {δ : Ext Fq}
theorem CellShape.takes (hc : CellShape π r U₁ pc δ pf pr pt) : 2 ≤ takesIn U₁ := by
  obtain ⟨o, ho⟩ := hc.pass
  have := (needs_batch _ _ _ _ _ _ _).takes ho
  rwa [takesIn_snoc] at this
/-- Once an honest helper has passed batch 1's last echo, every honest helper stands at that echo or later. -/
theorem past_batch1_of_echo (hs : Reached H E sl ω₁ s) {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x)
    (hV : .dealt :: .taken :: U₁ ++ [.echoed] <+: x.view) {b : Fin p.M} (hb : b ∉ p.Ch) :
    ∃ y ∈ s.keyProc (.inl b) r, .dealt :: .taken :: U₁ <+: y.view := by
  obtain ⟨y, hy, hW, -⟩ := (hs.basic.said _ _ (hs.basic.keyEchoed r a x _ hx hV b hb)).2
  exact ⟨y, hy, hW⟩
/-- An honest helper at a sealed list has passed batch 1's last echo. -/
theorem echo_of_sealed (hs : Reached H E sl ω₁ s) (e : Extends s π) (hc : CellShape π r U₁ pc δ pf pr pt) {a : Fin p.M}
    (ha : a ∉ p.Ch) {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x) (ω : Table p L) {v : List (Fq × ℕ)}
    {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)} (h : x.keyAt E sl ω x.view = .sealed v k) :
    .dealt :: .taken :: U₁ ++ [.echoed] <+: x.view := by
  obtain ⟨y, R, hy, hv⟩ := hc.views a ha
  obtain ⟨y', hy', g⟩ := e.keyProc hx
  obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
  have h1 : .dealt :: .taken :: U₁ ++ [.echoed] <+: y'.view := by
    rw [hv]; exact ⟨.listed pc :: .coin δ :: R, by simp⟩
  rcases List.prefix_or_prefix_of_prefix h1 g.view with h2 | h2
  · exact h2
  by_cases he : x.view = .dealt :: .taken :: U₁ ++ [.echoed]
  · rw [he]
  exfalso
  have h3 : x.view <+: .dealt :: .taken :: U₁ := (List.prefix_concat_iff.1 h2).resolve_left he
  have hp := (keyProc_mem hx).2.1
  generalize x.view = W at h h3
  rcases W with _ | ⟨i, _ | ⟨i', U⟩⟩
  · rw [Proc.keyAt, keyPlan_eq hx] at h; cases h
  · rw [Proc.keyAt, keyPlan_eq hx] at h; cases i <;> cases h
  obtain ⟨rfl, h4⟩ := List.cons_prefix_cons.1 h3
  obtain ⟨rfl, h5⟩ := List.cons_prefix_cons.1 h4
  obtain ⟨rest, e1⟩ := Proc.keyAt_batch1 E sl ω hp U
  obtain ⟨o, ho⟩ := hc.pass
  rw [← keyBatch1_skel ω a x (.dealt :: .taken :: U), Plan.run_map] at ho
  obtain ⟨o', ho', -⟩ := Plan.map_eq_pass ho
  obtain ⟨n1, n2, -⟩ := not_last_before ho' h5
  rw [e1, Plan.run_bind_of_ne_stop rest U _ n2] at h
  generalize e2 : (keyBatch1 ω x a (.dealt :: .taken :: U)).run U = d at h n1
  cases d with
  | sealed v' k' => exact Shape.batch_not_sealed _ _ _ _ _ _ _ e2
  | pass o => exact n1 o rfl
  | _ => cases h
/-- **What a helper keeps of batch 1**, once it stands at batch 1's last echo or later, is the result of the cell's batch 1, on any
table. -/
theorem batch1Out_cell (hs : Reached H E sl ω₁ s) (e : Extends s π) (hπ : Reached H E sl ω₀ π)
    (hc : CellShape π r U₁ pc δ pf pr pt) {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y)
    (hV : .dealt :: .taken :: U₁ <+: y.view) (ω : Table p L) {o : Option (Key.Out1 Fq)}
    (ho : (cellBatch1 sl ω π r b).run (U₁ ++ [.echoed]) = .pass o) : batch1Out ω s b r = o := by
  obtain ⟨y', hy', g⟩ := e.keyProc hy
  have hct := (hs.core.key y (keyProc_mem hy).1).counted
  have h3 : 3 ≤ takesIn (.dealt :: .taken :: U₁) := by rw [takesIn_head]; have := hc.takes; omega
  have e1 : (keyBatch1 ω y b (.dealt :: .taken :: U₁)).run U₁ = .echo (.pass o) := by
    rw [← keyBatch1_stable ω g hct b (takesIn_mono hV), keyBatch1_cell hπ hy' ω (hV.trans g.view) h3]
    exact echo_of_pass ho
  have e2 : lastOut (fun W => (keyBatch1 ω y b W).run (W.drop 2)) (.dealt :: .taken :: U₁) = some o := by
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1
      (lastOut_isSome (f := fun W => (keyBatch1 ω y b W).run (W.drop 2)) List.prefix_rfl e1)
    rw [ho']
    obtain ⟨W, hW, hm⟩ := List.exists_of_findSome?_eq_some ho'
    have hW' := (List.mem_inits _ _).1 hW
    obtain ⟨o₀, h₀⟩ := hc.pass
    rw [← keyBatch1_skel ω b y W, Plan.run_map] at h₀
    obtain ⟨o₁, h₁, -⟩ := Plan.map_eq_pass h₀
    have hd : W.drop 2 <+: U₁ := by simpa using hW'.drop 2
    obtain ⟨n1, -, n3⟩ := not_last_before h₁ hd
    by_cases he : W.drop 2 = U₁
    · have hWe : W = .dealt :: .taken :: U₁ := by
        refine hW'.eq_of_length ?_
        have h2 := congrArg List.length he
        have hl : 2 ≤ U₁.length := hc.takes.trans (List.length_filter_le _ _)
        simp only [List.length_drop, List.length_cons] at h2 ⊢
        omega
      subst hWe
      dsimp only at hm
      rw [show List.drop 2 (.dealt :: .taken :: U₁) = U₁ from rfl, e1] at hm
      exact hm.symm
    · exfalso
      dsimp only at hm
      split at hm
      · exact n3 he _ ‹_›
      · exact n1 _ ‹_›
      · cases hm
  unfold batch1Out
  rw [hy, Option.bind_some, lastOut_stable e2 (fun _ _ => rfl) hV]
  rfl
/-- In the cell, what each honest helper keeps of batch 1 is the result of the cell's batch 1. -/
theorem batch1Out_self (hπ : Reached H E sl ω₀ π) (hc : CellShape π r U₁ pc δ pf pr pt) {b : Fin p.M} (hb : b ∉ p.Ch)
    (ω : Table p L) {o : Option (Key.Out1 Fq)} (ho : (cellBatch1 sl ω π r b).run (U₁ ++ [.echoed]) = .pass o) :
    batch1Out ω π b r = o := by
  obtain ⟨y, R, hy, hv⟩ := hc.views b hb
  exact batch1Out_cell hπ (Extends.refl π) hπ hc hy (by rw [hv]; exact ⟨.echoed :: .listed pc :: .coin δ :: R, by simp⟩) ω ho
/-- Once an honest helper has passed batch 1's last echo, what each honest helper keeps of batch 1 is what it keeps in the cell. -/
theorem batch1Out_eq_cell (hs : Reached H E sl ω₁ s) (e : Extends s π) (hπ : Reached H E sl ω₀ π)
    (hc : CellShape π r U₁ pc δ pf pr pt) {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x)
    (hV : .dealt :: .taken :: U₁ ++ [.echoed] <+: x.view) (ω : Table p L) {b : Fin p.M} (hb : b ∉ p.Ch) :
    batch1Out ω s b r = batch1Out ω π b r := by
  obtain ⟨y, hy, hW⟩ := past_batch1_of_echo hs hx hV hb
  obtain ⟨o, ho⟩ := hc.cellBatch1_pass sl ω b
  rw [batch1Out_cell hs e hπ hc hy hW ω ho, batch1Out_self hπ hc hb ω ho]
end Batch1
end GyreHelped.Engine
