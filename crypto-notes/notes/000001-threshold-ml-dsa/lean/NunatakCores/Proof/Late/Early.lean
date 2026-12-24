import NunatakCores.Proof.Late.Code
/-! # The detached functionality is the code over cells that are drawn at once -/
noncomputable section
namespace NunatakCores.Late
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α : Type}

/-- The cells of a fresh entry may be drawn first. -/
theorem entry_law (hb : Behind) (ok : p.Ok) (σ : Setting p) (A : Mat) :
    (σ.fresh >>= onItems).map (fun x => (p.cells (x.term A σ.R), x)) =
      ((unif _).map p.cells).bind fun o => (behindCells A σ o).map (o, ·) := by
  obtain ⟨h1, h2⟩ := hb p σ A ok
  have e1 := congrArg (PMF.map fun z : Vec 6 Fq × Draw p => (p.cells z.1, z.2)) h1
  have e2 := congrArg (fun μ => PMF.bind μ fun z : Option (Vec 6 ℕ) × Vec 6 Fq => (σ.behind A z.2).map (z.1, ·)) h2
  simp only [PMF.map_comp, PMF.map_bind, comp_def, PMF.bind_map, PMF.bind_bind] at e1 e2
  rw [e1, e2, PMF.bind_map]
  refine congrArg _ (funext fun d => ?_)
  simp only [comp_def, behindCells, bind, PMF.map_bind]

/-- The cells hold the values of the vault. -/
structure Holds (s : Seen p) (V : Vault p) (u : Unit × Cells p) : Prop where
  nonces : ∀ n, u.2 (.inl (.nonce n)) = .pure (asNonce (V.nonces n))
  cores : ∀ b, u.2 (.inl (.block b)) = .pure (asCore (V.cores b))
  tries : ∀ a, (s.tries a).number ≠ none → ∃ X, V.copies a = some X ∧ u.2 (.inr a) = .pure ⟨X, V.masks a, V.dithers a⟩

theorem Holds.draw {s : Seen p} {V : Vault p} {u : Unit × Cells p} (h : Holds s V u) {a : Name} (e : (s.tries a).number ≠ none) :
    u.2 (.inr a) = .pure (V.draw s a) ∧ V.copies a ≠ none := by
  obtain ⟨X, e1, e2⟩ := h.tries a e
  simp [Vault.draw, e1, e2]
theorem Holds.same {s s' : Seen p} {V : Vault p} {u : Unit × Cells p} (h : Holds s V u)
    (e : ∀ a, (s'.tries a).number = (s.tries a).number) : Holds s' V u := ⟨h.nonces, h.cores, fun a n => h.tries a (e a ▸ n)⟩
theorem opened_eq {β : Type} [Fintype β] [Nonempty β] {s : Seen p} {V : Vault p} {a : Name} (h : V.copies a ≠ none) (c : Chal) (v : β) :
    V.opened s a c v = opening (s.tries a) c v := by
  by_cases e : (s.tries a).chal = some c <;> simp [Vault.opened, opening, h, e, pure]

theorem early_le (hr : Rounding) (hb : Behind) (ok : p.Ok) (Q : ℕ) (g : Bytes → Out) (key : Key) (D : Caller p α)
    {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value Q (direct g key fun _ => copyEntry key.1.2) {} D F ≤ value Q (onStore (fun _ => False) (code g key)) blank D F := by
  refine value_le' (Rel := Holds) ?_ ⟨fun _ => rfl, fun _ => rfl, fun _ e => (e rfl).elim⟩ D one
  rintro x s V ⟨⟨⟩, c⟩ w h rel
  rw [onStore_code]
  cases x with
  | key =>
    rw [direct_key, show run _ (code g key .key s ()) c = .pure (key.pub, (), c) from PMF.pure_map _ _]
    exact .pure ⟨rfl, rel⟩
  | nonce n v rest =>
    rw [direct_nonce, code, run_sets_early]
    have e := hr p v rest
    have e' : ((unif _).bind fun y => ((Birth.again ⟨v, rest, y⟩).map asNonce).map (y, ·)) =
        (newNonce v).map fun x => (x.arc v rest, asNonce x) := by
      have := congrArg (PMF.map fun z : Vec 5 (ZMod 8) × Nonce p => (z.1, asNonce z.2)) e
      simpa only [PMF.map_comp, PMF.map_bind, comp_def] using this.symm
    rw [e', PMF.map_comp]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, fun n' => ?_, fun b => ?_, fun a e => ?_⟩
    · by_cases e : n' = n
      · subst e; simp
      · simpa [e] using rel.nonces n'
    · simpa using rel.cores b
    · simpa using rel.tries a e
  | block b v =>
    rw [direct_block, code, run_sets_early, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, fun n' => ?_, fun b' => ?_, fun a e => ?_⟩
    · simpa using rel.nonces n'
    · by_cases e : b' = b
      · subst e; simp
      · simpa [e] using rel.cores b'
    · simpa using rel.tries a e
  | enter a π R =>
    rw [direct_enter, code, run_sets_early, ← entry_law hb ok, PMF.map_comp, copyEntry, PMF.monad_map_eq_map]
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
    rw [direct_settle, code, run_reads_pure _ _ (rel.draw (w.entered h.1)).1, PMF.pure_map]
    refine .pure ⟨rfl, rel.same fun a' => ?_⟩
    by_cases e : a' = a
    · subst e; simp [Seen.note]
    · simp [Seen.note, e]
  | low a b ch =>
    have d := rel.draw (entered_of_chal w h.1)
    rw [direct_low, code, run_reads_pure _ _ d.1, PMF.map_comp, opened_eq d.2]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.same fun _ => rfl⟩
  | resp a ch =>
    have d := rel.draw (entered_of_chal w h.1)
    rw [direct_resp, code, run_reads_pure _ _ d.1, opened_eq d.2]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.same fun _ => rfl⟩
  | release a =>
    obtain ⟨ch, e, -⟩ := h
    rw [direct_release, code, run_reads_pure _ _ (rel.draw (entered_of_chal w (by simp [e]))).1, PMF.pure_map]
    exact .pure ⟨rfl, rel.same fun _ => rfl⟩
end NunatakCores.Late
