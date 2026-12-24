import RobustTables.Proof.Run.CheckValues

/-! # The run for `u`: what a round shows, and the masks that hide it -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {u u' : Y.Sight} {v : Under} {μ μ' o : Y.Masks} {b : Name} {l : List ℕ}

/-- The levels from `n` on lead to the last claim. -/
theorem levels_foldedV {n : ℕ} (hn : n ≤ l.length) :
    Triple.levels Y.node default (l.drop n) (foldedV u v μ b l n) (fun i => (fun m => maskAt μ (n + i) m + u.kept (n + i) m, u.coin (n + i))) =
      foldedV u v μ b l l.length := by
  induction hn using Nat.decreasingInduction with
  | self => rw [List.drop_length]; rfl
  | of_succ k hk ih =>
    rw [List.drop_eq_getElem_cons hk, Triple.levels, ← ih, foldedV, List.getD_eq_getElem _ _ hk]
    simp only [add_zero, add_assoc, add_comm 1]

omit [Fintype X.R.Slot] in
theorem getD_last {Λ : Type} [AddCommGroup Λ] (A : List Λ) (x δ : Λ) :
    (fun k => (A ++ [x + δ]).getD k 0) = update (fun k => (A ++ [x]).getD k 0) A.length ((A ++ [x]).getD A.length 0 + δ) := by
  funext k
  rcases lt_trichotomy k A.length with h | rfl | h
  · rw [update_of_ne h.ne, List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · simp
  · rw [update_of_ne h.ne', List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

/-- A shift of the masks of Open moves the last left factors by a unit times the shift. -/
theorem last_shift (ok : Y.Ok) (hl : Y.blocks b = some l) (fair : ∀ i < l.length, ¬ SeedEngine.Meets Y.node (u.coin i)) :
    ∃ w : Y.Λˣ, ∀ μ δ : Y.Masks, ∀ s ∈ Y.zone b, (foldedV u v (μ + part Y none δ) b l l.length).X s 0 = (foldedV u v μ b l l.length).X s 0 + w * δ.2 s := by
  obtain ⟨w, hw⟩ := SeedEngine.Proof.lastMask X.R.Slot Y.Λ Y.node ok.ring.2.1 default l (blocks_ok ok hl).2.1 2816 (blocks_ok ok hl).2.2 u.coin fair
  refine ⟨w, fun μ δ s hs => ?_⟩
  have := (hw (startV u v μ b) (fun s => if s ∈ Y.zone b then δ.2 s else 0) (fun i m => maskAt μ i m + u.kept i m)
    (fun i m => maskAt (μ + part Y none δ) i m + u.kept i m) (startV u v (μ + part Y none δ) b).Z).1 s
  have eX : (startV u v (μ + part Y none δ) b).X =
      fun s => update ((startV u v μ b).X s) 2816 ((startV u v μ b).X s 2816 + if s ∈ Y.zone b then δ.2 s else 0) := by
    funext s
    have len : (List.ofFn (u.joined b (fun a i => ((v.x a).1 i : X.R.R₁)) s) ++
      List.ofFn (u.joined b (fun a i => Y.twice ((v.x a).2 i : X.R.R₂)) s)).length = 2816 := by rw [List.length_append, List.length_ofFn, List.length_ofFn]
    have e : (if s ∈ Y.zone b then (μ + part Y none δ).2 s else 0) = (if s ∈ Y.zone b then μ.2 s else 0) + if s ∈ Y.zone b then δ.2 s else 0 := by
      split_ifs <;> simp [part]
    simp only [startV]
    generalize List.ofFn _ ++ List.ofFn _ = A at len ⊢
    rw [e, ← len]
    exact getD_last ..
  have eY : (startV u v (μ + part Y none δ) b).Y = (startV u v μ b).Y := by simp only [startV]
  have eta (c : Triple X.R.Slot Y.Λ) : (⟨c.X, c.Y, c.Z⟩ : Triple X.R.Slot Y.Λ) = c := rfl
  rw [← eX, ← eY, eta] at this
  have h₁ := levels_foldedV (u := u) (v := v) (μ := μ) (b := b) (l := l) (Nat.zero_le _)
  have h₂ := levels_foldedV (u := u) (v := v) (μ := μ + part Y none δ) (b := b) (l := l) (Nat.zero_le _)
  simp only [List.drop_zero, zero_add, foldedV] at h₁ h₂
  rw [← h₁, ← h₂]
  simpa only [if_pos hs] using this

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem part_some {n : ℕ} : part Y (some n) μ = part Y (some n) μ' ↔ ∀ x : Fin Y.deep × Fin 15, x.1.val = n → μ.1 x = μ'.1 x := by
  simp only [part, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, and_true, funext_iff]
  exact forall_congr' fun x => by split_ifs with h <;> simp [h]
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem part_none : part Y none μ = part Y none μ' ↔ μ.2 = μ'.2 := by simp [part]

theorem map_of_equiv {M : Type} [Fintype M] [Nonempty M] {f g : M → M} (e : M ≃ M) (h : ∀ δ, f δ = g (e δ)) : (unif M).map f = (unif M).map g := by
  rw [funext h]
  conv_rhs => rw [← unif_map_equiv e, PMF.map_comp]
  rfl

theorem masked (Y : X.Course) (C : Finset p.Party) (U : Sets p.Party p.f) : Masked Y C U := by
  intro fit u v b ne len
  have pos : 0 < u.said.length := List.length_pos_iff.2 ne
  obtain ⟨l, hl⟩ : ∃ l, Y.blocks b = some l := by
    cases h : Y.blocks b with
    | none => simp only [Sight.rounds, h, Option.elim] at len; omega
    | some l => exact ⟨l, rfl⟩
  simp only [Sight.rounds, hl, Option.elim] at len
  have same {u' : Y.Sight} (h : Before u u') {n : ℕ} (hn : n < u.said.length) (μ) : foldedV u v μ b l n = foldedV u' v μ b l n :=
    foldedV_congr fun k hk => by obtain ⟨t, e⟩ := h.2; rw [← e, List.getElem?_append_left (by omega)]
  unfold cell
  rw [levels_eq hl]
  split_ifs with lv
  · refine ⟨fun u' μ h => part_some.2 fun x hx => ?_, fun μ μ' h₁ h₂ => part_some.2 fun x hx => ?_, fun _ μ => ?_⟩
    · simp only [opens, levels_eq hl, same h (show x.1.val < _ by omega)]
    · have := foldedV_factors (u := u) (v := v) (b := b) (l := l) (part_none.1 h₂) x.1
      simp only [opens, levels_eq hl, Triple.part, this.1, this.2, part_some.1 h₁ x hx]
    · refine map_of_equiv (Equiv.subLeft (opens u v μ b)) fun δ => part_some.2 fun x hx => ?_
      have := foldedV_factors (u := u) (v := v) (b := b) (l := l) (μ := μ + part Y (some (u.said.length - 1)) δ) (μ' := μ) (by simp [part]) x.1
      simp only [opens, levels_eq hl, Triple.part, this.1, this.2, Equiv.subLeft_apply, Prod.fst_sub, Pi.sub_apply]
      simp [part, hx, sub_sub]
  · refine ⟨fun u' μ h => part_none.2 ?_, fun μ μ' _ h₂ => part_none.2 ?_, fun fair μ => ?_⟩
    · simp only [opens, levels_eq hl, same h (show l.length < _ by omega)]
    · simp only [opens, levels_eq hl, (foldedV_factors (part_none.1 h₂) _).1, part_none.1 h₂]
    · obtain ⟨w, hw⟩ := last_shift (u := u) (v := v) fit.ok hl fun i hi => fair i (by rwa [levels_eq hl]) (by omega)
      let e : Y.Masks ≃ Y.Masks := (Equiv.refl _).prodCongr (Equiv.piCongrRight fun s =>
        (if s ∈ Y.zone b then w.mulLeft else Equiv.refl _).trans (Equiv.addLeft ((opens u v μ b).2 s)))
      refine map_of_equiv e fun δ => part_none.2 (funext fun s => ?_)
      by_cases hs : s ∈ Y.zone b
      · simp [e, opens, levels_eq hl, hs, hw μ δ s hs]
      · simp [e, opens, hs, part]

end RobustTables.Run
