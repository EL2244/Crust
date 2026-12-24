import RobustTables.Proof.Rate.Late

/-! # The run on the vault and the run on cells -/
noncomputable section
namespace RobustTables.Rate
namespace Late
open Common Common.KeyOnly MoulinTables Finset Function Classical
open scoped ENNReal
variable {p : Profile} {α β : Type} {key : Key} {s : Faces p} {T : Table p} {u : Ghost p}

/-! ## New items -/
theorem vault_nonce (a : Name) (r : Cover p.seeds) (c : Pair × Vec 5 Fq) :
    vaultOf key { s with covers := update s.covers a (some r) } (update T (.nonce a) (some c)) =
      { vaultOf key s T with nonces := update (vaultOf key s T).nonces a (nonceOf key.2 r c) } := by
  simp only [vaultOf, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  congr 1
  funext b
  by_cases e : b = a
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, update_of_ne (by simpa using e)]
theorem vault_kit (κ : Name) (φ : Face p.seeds) (c : (Fp × Fp) × ℕ × ℕ) :
    vaultOf key { s with faces := update s.faces κ (some φ) } (update T (.kit κ) (some c)) =
      { vaultOf key s T with kits := update (vaultOf key s T).kits κ ⟨φ, c.1, c.2⟩ } := by
  simp only [vaultOf, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  congr 1
  funext b
  by_cases e : b = κ
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, update_of_ne (by simpa using e)]
theorem vault_coin (n : Name) (c : Toss) : vaultOf key { s with coins := insert n s.coins } (update T (.coin n) (some c)) =
    { vaultOf key s T with coins := update (vaultOf key s T).coins n c } := by
  simp only [vaultOf, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  congr 1
  funext b
  by_cases e : b = n
  · subst e; simp
  · rw [update_of_ne e, update_of_ne (by simpa using e)]; simp [e]
theorem Full.newNonce (h : Full s T) (a r c) : Full { s with covers := update s.covers a (some r) } (update T (.nonce a) (some c)) := by
  refine ⟨fun b => ?_, fun b => by rw [update_of_ne (by simp)]; exact h.kit b, fun b => by rw [update_of_ne (by simp)]; exact h.coin b⟩
  by_cases e : b = a
  · subst e; simp
  · rw [update_of_ne (by simpa using e)]; simpa [e] using h.nonce b
theorem Full.newKit (h : Full s T) (a r c) : Full { s with faces := update s.faces a (some r) } (update T (.kit a) (some c)) := by
  refine ⟨fun b => by rw [update_of_ne (by simp)]; exact h.nonce b, fun b => ?_, fun b => by rw [update_of_ne (by simp)]; exact h.coin b⟩
  by_cases e : b = a
  · subst e; simp
  · rw [update_of_ne (by simpa using e)]; simpa [e] using h.kit b
theorem Full.newCoin (h : Full s T) (a c) : Full { s with coins := insert a s.coins } (update T (.coin a) (some c)) := by
  refine ⟨fun b => by rw [update_of_ne (by simp)]; exact h.nonce b, fun b => by rw [update_of_ne (by simp)]; exact h.kit b, fun b => ?_⟩
  by_cases e : b = a
  · subst e; simp
  · rw [update_of_ne (by simpa using e)]; simpa [e] using h.coin b
theorem Made.newNonce (h : Made u s) (a r) : Made { u with made := insert (.attempt a) u.made } { s with covers := update s.covers a r } :=
  ⟨fun b e => (update_of_ne (fun z : b = a => e (.inl (congrArg _ z))) ..).trans (h.nonce b fun z => e (.inr z)), fun b e => h.kit b fun z => e (.inr z),
    fun b e => h.coin b fun z => e (.inr z)⟩
theorem Made.newKit (h : Made u s) (a r) : Made { u with made := insert (.kit a) u.made } { s with faces := update s.faces a r } :=
  ⟨fun b e => h.nonce b fun z => e (.inr z), fun b e => (update_of_ne (fun z : b = a => e (.inl (congrArg _ z))) ..).trans (h.kit b fun z => e (.inr z)),
    fun b e => h.coin b fun z => e (.inr z)⟩
theorem Made.newCoin (h : Made u s) (a) : Made { u with made := insert (.coin a) u.made } { s with coins := insert a s.coins } :=
  ⟨fun b e => h.nonce b fun z => e (.inr z), fun b e => h.kit b fun z => e (.inr z),
    fun b e w => w.elim (fun z => e (z ▸ Set.mem_insert ..)) (h.coin b fun z => e (.inr z))⟩

/-- The reply `e_u` is uniform and apart from the nonce. -/
theorem law_nonce (V : Vault p) (a : Name) (known) (F : (Fin 256 → Short) × Vault p → ℝ≥0∞) : mean (Vault.answer key (.nonce a known) V) F =
    mean (unif (Fin 256 → Short)) fun e => mean (Cell.law (p := p) (.nonce a)) fun c =>
      F (e, { V with nonces := update V.nonces a (nonceOf key.2 ⟨known, e⟩ c) }) := by
  simp only [Vault.answer, Cell.law, Hidden.law, mean_bind', mean_pure']
  rw [mean_comm (unif (Fin 256 → Short))]
  refine mean_congr _ fun x _ => ?_
  rw [← mean_unif_equiv (Equiv.subLeft ((fun i => (product x key.2 i : Short)) - ∑ U, known U))]
  refine mean_congr _ fun e _ => mean_congr _ fun μ _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, nonceOf]
/-- The reply `e_o` is uniform and apart from the hidden values of the kit. -/
theorem law_kit (V : Vault p) (κ : Name) (known) (F : ((Fin p.seeds → Fp) × Dial) × Vault p → ℝ≥0∞) : mean (Vault.answer key (.kit κ known) V) F =
    mean (unif ((Fin p.seeds → Fp) × Dial)) fun r => mean (Cell.law (p := p) (.kit κ)) fun c =>
      F (r, { V with kits := update V.kits κ ⟨⟨fun U => (known U, r.1 U), r.2⟩, c.1, c.2⟩ }) := by
  simp only [Vault.answer, Cell.law, Hidden.law, mean_bind', mean_pure']
  rw [mean_unif_prod (α := Fin p.seeds → Fp)]
  refine mean_congr _ fun υ _ => ?_
  rw [mean_comm (unif Dial)]
  refine mean_congr _ fun hid _ => ?_
  rw [mean_comm (unif Dial)]
  refine mean_congr _ fun E _ => ?_
  rw [← mean_unif_equiv (Equiv.subRight ((E.1 : Dial) + scaledSum (fun U => (known U, υ U)) hid)) fun e : Dial =>
    F ((υ, e), { V with kits := update V.kits κ ⟨⟨fun U => (known U, υ U), e⟩, hid, E⟩ })]
  simp only [Equiv.subRight_apply, sub_sub]

/-! ## The run -/
theorem run_eq (D : Draws p) {t : α → Ghost p → Prop} (last : α → Reader p β) (φ : β → ℝ≥0∞) (c : Steps p α) (r : Ruled t c u) (h : Full s T) (m : Made u s) :
    mean (lazy fair (c.serve (keepBy key D) (vaultOf key s T) >>= fun r => Prod.fst <$> (last r.1).serve reads r.2) (hashOf T)) φ =
      mean (lazy Cell.law (c.serve (lateBy key D) s >>= fun r => (last r.1).via (fromCells key r.2)) T) φ := by
  induction c generalizing u s T with
  | ret a => exact last_eq (last a) φ h
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b (r b) h m).trans (mean_bind ..).symm)
  | ask x k ih =>
    obtain ⟨ok, r⟩ := r
    have e₁ : (Prog.ask x k).serve (keepBy key D) (vaultOf key s T) = keepBy key D x (vaultOf key s T) >>= fun o => (k o.1).serve (keepBy key D) o.2 := rfl
    have e₂ : (Prog.ask x k).serve (lateBy key D) s = lateBy key D x s >>= fun o => (k o.1).serve (lateBy key D) o.2 := rfl
    rw [e₁, e₂, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean_lazy_seq, mean_lazy_seq]
    rcases x with z | x | y
    · simp only [keepBy, lateBy, cell, mean_lawWith_map, lawWith_call]
      exact step_hash (key := key) h z fun o T' f v => by rw [← v]; exact ih o (r o) f m
    · cases x with
      | key =>
        simp only [keepBy, lateBy, mean_lawWith_sample, Vault.answer, mean_pure', mean_lawWith_pure]
        exact ih _ (r _) h m
      | nonce a known =>
        simp only [keepBy, lateBy, mean_lawWith_map, mean_lawWith_sample]
        refine (law_nonce ..).trans (mean_congr _ fun e _ => ?_)
        rw [lazy_early Cell.law (.nonce a) _ ((h.nonce a).2 (m.nonce a ok))]
        refine mean_congr _ fun c _ => ?_
        rw [← vault_nonce, ← hash_other (z := .nonce a) (by simp) (some c)]
        exact ih e (r e) (h.newNonce ..) (m.newNonce ..)
      | kit κ known =>
        simp only [keepBy, lateBy, mean_lawWith_map, mean_lawWith_sample]
        refine (law_kit ..).trans (mean_congr _ fun e _ => ?_)
        rw [lazy_early Cell.law (.kit κ) _ ((h.kit κ).2 (m.kit κ ok))]
        refine mean_congr _ fun c _ => ?_
        rw [← vault_kit, ← hash_other (z := .kit κ) (by simp) (some c)]
        exact ih e (r e) (h.newKit ..) (m.newKit ..)
      | coin n =>
        simp only [keepBy, lateBy, mean_lawWith_pure, mean_lawWith_sample, Vault.answer, mean_bind', mean_pure']
        rw [lazy_early Cell.law (.coin n) _ ((h.coin n).2 (m.coin n ok))]
        refine mean_congr _ fun c _ => ?_
        rw [← vault_coin, ← hash_other (z := .coin n) (by simp) (some c)]
        exact ih () (r ()) (h.newCoin ..) (m.newCoin ..)
      | commit a C w =>
        simp only [keepBy, lateBy, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample, read_nonce h, mean_pure]
        exact mean_congr _ fun e _ => ih e (r e) h ⟨m.nonce, m.kit, m.coin⟩
      | plus κ l i =>
        simp only [keepBy, lateBy, cell, mean_lawWith_map, mean_lawWith_sample, lawWith_call]
        exact step_shift h key κ l i fun y T' f v => by rw [← v]; exact ih y (r y) f m
      | complete l =>
        simp only [keepBy, lateBy, mean_lawWith_map, mean_lawWith_sample, read_coin h, mean_pure, Vault.answer, mean_pure']
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
      | mask a κ c =>
        simp only [keepBy, lateBy, mean_lawWith_seq, mean_lawWith_sample, read_nonce h, read_kit h, mean_pure, Vault.answer, mean_pure', mean_lawWith_pure]
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
      | verdict a κ c d =>
        simp only [keepBy, lateBy, mean_lawWith_seq, mean_lawWith_sample, read_nonce h, read_kit h, mean_pure, Vault.answer, mean_pure', mean_lawWith_pure]
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
    · cases y with
      | attempt a =>
        simp only [keepBy, lateBy, mean_lawWith_map, read_nonce h, mean_pure, mean_lawWith_pure]
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
      | kit κ =>
        simp only [keepBy, lateBy, mean_lawWith_map, read_kit h, mean_pure, mean_lawWith_pure]
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
      | coin n =>
        simp only [keepBy, lateBy, mean_lawWith_pure]
        exact ih _ (r _) h ⟨m.nonce, m.kit, m.coin⟩
end Late

open Common MoulinTables in
theorem drawLate : DrawLate := fun p key D α c t last r => by
  have := Late.run_eq (key := key) (s := {}) (T := fun _ => none) D last ind c r ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id⟩
  rw [mean_ind_true, mean_ind_true] at this
  have v : Late.vaultOf key ({} : Faces p) (fun _ => none) = {} := by
    simp only [Late.vaultOf, Option.elim, Set.mem_empty_iff_false, if_false]; rfl
  rw [law_eq_lazy, ← this, v]
  exact le_rfl

end RobustTables.Rate
