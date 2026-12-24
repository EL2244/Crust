import NunatakCores.Plain.Proof.Late.Code
/-! # The detached functionality is the code over cells that are drawn at once -/
noncomputable section
namespace NunatakCores.Plain.Late
open Classical Function Common Common.KeyOnly
open NunatakCores.Late (coupled_both Cell Cells asNonce asCore blank reads sets run run_reads run_reads_pure run_reads_map
  run_sets_late run_sets_early)
open Plain.Store (Turn turned)
open scoped ENNReal
variable {p : Profile} {ω : Widths} {α : Type}

/-- The cells hold the values of the vault. -/
structure Holds (s : Seen p) (V : Vault p) (u : Unit × Cells p) : Prop where
  nonces : ∀ n, u.2 (.inl (.nonce n)) = .pure (asNonce (V.nonces n))
  cores : ∀ b, u.2 (.inl (.block b)) = .pure (asCore (V.cores b))
  tries : ∀ a, (s.tries a).number ≠ none → ∃ X, V.copies a = some X ∧ u.2 (.inr a) = .pure ⟨X, V.masks a, V.dithers a⟩

theorem Holds.draw {s : Seen p} {V : Vault p} {u : Unit × Cells p} (h : Holds s V u) {a : Name} (e : (s.tries a).number ≠ none) :
    u.2 (.inr a) = .pure (s.draw V a) ∧ V.copies a ≠ none := by
  obtain ⟨X, e1, e2⟩ := h.tries a e
  simp [Seen.draw, e1, e2]
theorem Holds.same {s s' : Seen p} {V : Vault p} {u : Unit × Cells p} (h : Holds s V u)
    (e : ∀ a, (s'.tries a).number = (s.tries a).number) : Holds s' V u := ⟨h.nonces, h.cores, fun a n => h.tries a (e a ▸ n)⟩
theorem Holds.renew {s : Seen p} {V : Vault p} {c : Cells p} (h : Holds s V ((), c)) (n : Name) (x : Nonce p) :
    Holds s { V with nonces := update V.nonces n x } ((), update c (.inl (.nonce n)) (.pure (asNonce x))) := by
  refine ⟨fun n' => ?_, fun b => by simpa using h.cores b, fun a e => by simpa using h.tries a e⟩
  by_cases e : n' = n
  · subst e; simp
  · simpa [e] using h.nonces n'
theorem opened_eq {β : Type} [Fintype β] [Nonempty β] {s : Seen p} {V : Vault p} {a : Name} (h : V.copies a ≠ none) (c : Chal) (v : β) :
    s.opened V a c v = opening (s.tries a) c v := by
  by_cases e : (s.tries a).chal = some c <;> simp [Seen.opened, opening, h, e, pure]

theorem early_le (hr : Rounding) (hb : Behind) (Q : ℕ) (g : Bytes → Out) (key : Key) (D : Asker p α)
    {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q (answer ω g key fun _ => copyEntry ω key.1.2) {} D F ≤ value ω Q (onStore (fun _ => False) (code ω g key .read)) blank D F := by
  refine value_le' (Rel := Holds) ?_ ⟨fun _ => rfl, fun _ => rfl, fun _ e => (e rfl).elim⟩ D one
  rintro x s V ⟨⟨⟩, c⟩ w h rel
  rw [onStore_code]
  cases x with
  | nonce n v v' U =>
    rw [direct_nonce, code, run_sets_early]
    have e' : ((unif _).bind fun y => ((turned v v' U y).map asNonce).map (y, ·)) =
        (newNonce v).map fun x => (arcOf x v' U, asNonce x) := by
      have := congrArg (PMF.map fun z : Vec 5 (ZMod 8) × Nonce p => (z.1, asNonce z.2)) (hr p v v' U)
      simpa only [PMF.map_comp, PMF.map_bind, comp_def, turned] using this.symm
    rw [e', PMF.map_comp]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, (rel.renew n x).same fun _ => rfl⟩
  | early n v =>
    rw [direct_early, code, run_sets_early, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, (rel.renew n x).same fun _ => rfl⟩
  | arc n v U =>
    obtain ⟨a, ha⟩ := h.1
    have d := rel.draw (w.holder ha).1
    rw [direct_arc, Seen.holder_eq ha, if_neg d.2]
    simp only [run, code, arcing, Seen.holder_eq ha, lawWith_seq, lawWith_map, law_get_point _ d.1, PMF.pure_map, PMF.pure_bind,
      law_put_early (late := fun _ => False) id, PMF.bind_map, PMF.map_comp, comp_def, lawWith_pure, PMF.map_bind]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, (rel.renew n x).same fun _ => rfl⟩
  | block b v =>
    rw [direct_block, code, run_sets_early, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, fun n' => ?_, fun b' => ?_, fun a e => ?_⟩
    · simpa using rel.nonces n'
    · by_cases e : b' = b
      · subst e; simp
      · simpa [e] using rel.cores b'
    · simpa using rel.tries a e
  | enter a π =>
    rw [direct_enter, code, run_sets_early, ← hb, PMF.map_comp, copyEntry, PMF.monad_map_eq_map]
    refine coupled_both _ _ _ fun x _ => ⟨by simp only [comp_def], fun n' => ?_, fun b' => ?_, fun a' e => ?_⟩
    · simpa [Vault.copy, Vault.keep] using rel.nonces n'
    · simpa [Vault.copy, Vault.keep] using rel.cores b'
    · by_cases e' : a' = a
      · subst e'; exact ⟨x.items, by simp [Vault.copy], by simp [Vault.copy, Vault.keep]⟩
      · have : (s.tries a').number ≠ none := by simpa [Seen.note, Seen.mark, e'] using e
        simpa [Vault.copy, Vault.keep, e'] using rel.tries a' this
  | showNonce n =>
    rw [direct_showNonce, code, run_reads_pure _ _ (rel.nonces n), PMF.pure_map]
    exact .pure ⟨rfl, rel.same fun _ => rfl⟩
  | showBlock b =>
    rw [direct_showBlock, code, run_reads_pure _ _ (rel.cores b), PMF.pure_map]
    exact .pure ⟨rfl, rel.same fun _ => rfl⟩
  | spoil a =>
    rw [direct_spoil, code, run_reads_pure _ _ (rel.draw (entered_of_held w h.2)).1, PMF.pure_map]
    exact .pure ⟨rfl, rel.same fun _ => rfl⟩
  | settle a msg ρ =>
    rw [direct_settle, code, run_reads_pure _ _ (rel.draw (entered_of_held w h.2.1)).1, PMF.pure_map]
    refine .pure ⟨rfl, rel.same fun a' => ?_⟩
    by_cases e : a' = a
    · subst e; simp [Seen.note]
    · simp [Seen.note, e]
  | low a b ch =>
    have d := rel.draw (w.entered h.1)
    rw [direct_low, code, run_reads_pure _ _ d.1, PMF.map_comp, opened_eq d.2]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.same fun _ => rfl⟩
  | resp a ch =>
    have d := rel.draw (w.entered h.1)
    rw [direct_resp, code, run_reads_pure _ _ d.1, opened_eq d.2]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.same fun _ => rfl⟩
  | release a =>
    obtain ⟨ch, e, -⟩ := h
    rw [direct_release, code, run_reads_pure _ _ (rel.draw (w.entered (by simp [e]))).1, PMF.pure_map]
    exact .pure ⟨rfl, rel.same fun _ => rfl⟩
end NunatakCores.Plain.Late
