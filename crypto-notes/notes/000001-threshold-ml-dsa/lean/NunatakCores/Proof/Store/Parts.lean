import NunatakCores.Proof.Store.Code
/-! # The cells of a vault, and the parts of the code on a store -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile}

/-- Answers on a state and on an image of it. -/
theorem value_image {α τ τ' : Type} {Q : ℕ} {ans : Answers p τ} {ans' : Answers p τ'} (f : τ → τ') {Inv : Seen p → τ → Prop}
    (step : ∀ x s t, s.Wf Q → s.Allows Q x → Inv s t → ans' x s (f t) = (ans x s t).map (fun r => (r.1, f r.2)) ∧
      ∀ r ∈ (ans x s t).support, Inv (s.note x r.1) r.2)
    {t : τ} (start : Inv {} t) (D : Caller p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value Q ans t D F = value Q ans' (f t) D F := by
  refine le_antisymm (value_le' (Rel := fun s t u => u = f t ∧ Inv s t) ?_ ⟨rfl, start⟩ D one)
    (value_le' (Rel := fun s u t => u = f t ∧ Inv s t) ?_ ⟨rfl, start⟩ D one)
  · rintro x s t _ w h ⟨rfl, i⟩
    obtain ⟨e, k⟩ := step x s t w h i
    rw [e]
    have := Coupled.map (f := id) (g := fun r : x.Shows × τ => (r.1, f r.2))
      (Rel := fun r r' => r.1 = r'.1 ∧ r'.2 = f r.2 ∧ Inv (s.note x r.1) r.2)
      ((coupled_support (.refl (ans x s t))).mono (fun a _ e => e.1 ▸ ⟨rfl, rfl, k a e.2.1⟩) le_rfl le_rfl)
    rwa [PMF.map_id] at this
  · rintro x s _ t w h ⟨rfl, i⟩
    obtain ⟨e, k⟩ := step x s t w h i
    rw [e]
    have := Coupled.map (g := id) (f := fun r : x.Shows × τ => (r.1, f r.2))
      (Rel := fun r r' => r.1 = r'.1 ∧ r.2 = f r'.2 ∧ Inv (s.note x r.1) r'.2)
      ((coupled_support (.refl (ans x s t))).mono (fun a _ e => e.1 ▸ ⟨rfl, rfl, k a e.2.1⟩) le_rfl le_rfl)
    rwa [PMF.map_id] at this

/-! ## The cells of a vault -/
section Cells
variable (V : Vault p)
theorem cells_orig (π : Plan p) (o) : cellsOf V (orig π o) = .pure (valAt (V.items π) o) := Fin.cases rfl (fun _ => rfl) o
theorem cells_nonce (n x) :
    cellsOf { V with nonces := update V.nonces n x } = update (cellsOf V) (.item (.nonce n)) (.pure (asN x)) := by
  funext i
  rcases i with (n' | b) | ⟨a, o⟩ | a
  · by_cases e : n' = n <;> simp [cellsOf, e]
  all_goals rw [update_of_ne (by simp)]; rfl
theorem cells_core (b x) :
    cellsOf { V with cores := update V.cores b x } = update (cellsOf V) (.item (.block b)) (.pure (asC x)) := by
  funext i
  rcases i with (n' | b') | ⟨a, o⟩ | a
  · rw [update_of_ne (by simp)]; rfl
  · by_cases e : b' = b <;> simp [cellsOf, e]
  all_goals rw [update_of_ne (by simp)]; rfl
theorem cells_keep (a x) : cellsOf (V.keep a x) = update (cellsOf V) (.dither a) (.pure (asD x.dither)) := by
  funext i
  rcases i with (n' | b') | ⟨a', o⟩ | a'
  case dither => by_cases e : a' = a <;> simp [cellsOf, Vault.keep, e]
  all_goals rw [update_of_ne (by simp)]; rfl
theorem cells_copy (a) (x : Draw p) : cellsOf (V.copy a x) =
    update (extend (Cell.copy a) (fun o => .pure (valAt x.items o)) (cellsOf V)) (.dither a) (.pure (asD x.dither)) := by
  funext i
  rcases i with (n' | b') | ⟨a', o⟩ | a'
  · rw [update_of_ne (by simp), extend_apply' _ _ _ (by simp)]; rfl
  · rw [update_of_ne (by simp), extend_apply' _ _ _ (by simp)]; rfl
  · rw [update_of_ne (by simp)]
    by_cases e : a' = a
    · subst e; rw [(copy_injective a').extend_apply]; simp [cellsOf, Vault.copy]
    · rw [extend_apply' _ _ _ (by simp [Ne.symm e])]; simp [cellsOf, Vault.copy, e]
  · by_cases e : a' = a
    · simp [cellsOf, Vault.copy, Vault.keep, e]
    · rw [update_of_ne (by simp [e]), extend_apply' _ _ _ (by simp)]; simp [cellsOf, Vault.copy, Vault.keep, e]
theorem cells_plant (a π) (x : Draw p) : cellsOf (V.plant a π x) =
    update (extend (orig π) (fun o => .pure (valAt x.items o)) (cellsOf V)) (.dither a) (.pure (asD x.dither)) := by
  funext i
  rcases i with (n' | b') | ⟨a', o⟩ | a'
  · rw [update_of_ne (by simp)]
    by_cases e : n' = π.nonce
    · subst e
      rw [show Cell.item (.nonce π.nonce) = orig π 0 from rfl, (orig_injective π).extend_apply]
      simp [cellsOf, Vault.plant, orig, valAt]
    · rw [extend_apply' (f := orig π) _ _ _ fun ⟨o, h⟩ => (names_iff.2 ⟨o, Cell.item.inj h⟩).elim (fun h => e (Item.nonce.inj h))
        fun ⟨_, h⟩ => nomatch h]
      simp [cellsOf, Vault.plant, e]
  · rw [update_of_ne (by simp)]
    by_cases e : b' = π.block b'.2
    · rw [e, show Cell.item (.block (π.block b'.2)) = orig π b'.2.succ from rfl, (orig_injective π).extend_apply]
      simp [cellsOf, Vault.plant, orig, valAt, Plan.block]
    · rw [extend_apply' (f := orig π) _ _ (.item (.block b')) fun ⟨o, h⟩ => (names_iff.2 ⟨o, Cell.item.inj h⟩).elim (fun h => nomatch h)
        fun ⟨_, h⟩ => e (by cases Item.block.inj h; rfl)]
      simp only [cellsOf, Vault.plant, if_neg e]
  · rw [update_of_ne (by simp), extend_apply' _ _ _ (by simp [orig])]; rfl
  · by_cases e : a' = a
    · simp [cellsOf, Vault.plant, Vault.keep, e]
    · rw [update_of_ne (by simp [e]), extend_apply' _ _ _ (by simp [orig])]; simp [cellsOf, Vault.plant, Vault.keep, e]
end Cells

/-! ## The parts of the code -/
theorem pbind {α β : Type} (l : PMF α) (f : α → PMF β) : l >>= f = l.bind f := rfl
theorem ppure {α : Type} (a : α) : (pure a : PMF α) = .pure a := rfl
theorem each_map_law {α β : Type} {n : ℕ} (l : Fin n → PMF α) (f : α → β) :
    each n (fun i => (l i).map f) = (each n l).map fun v i => f (v i) := by
  induction n with
  | zero => exact (congrArg PMF.pure (Subsingleton.elim _ _)).trans (PMF.pure_map _ _).symm
  | succ n ih =>
    simp only [each, ih, pbind, ppure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg PMF.pure (funext fun i => ?_)))
    exact Fin.cases rfl (fun _ => rfl) i
theorem each_laws (σ : Setting p) : each _ (laws σ) = σ.fresh.map valAt := by
  show (σ.birth.again.map asN).bind (fun a => (each _ fun b => (newCore (σ.named b)).map asC).bind fun v => .pure (Fin.cons (α := fun _ => Val p) a v)) = _
  simp only [each_map_law, Setting.fresh, pbind, ppure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  rfl
variable (late : Cell p → Prop)
theorem law_getItems {h : Pos p → Cell p} {c : Cells p} {X : Items p} (e : ∀ o, c (h o) = .pure (valAt X o)) :
    lawWith (store late) (getItems h) c = .pure (X, c) := by
  rw [getItems, lawWith_map, law_gets_points late h e, PMF.pure_map]; rfl
theorem law_putItems {h : Pos p → Cell p} (hi : Injective h) (hl : ∀ o, ¬ late (h o)) (σ : Setting p) (c : Cells p) :
    lawWith (store late) (putItems h σ) c = σ.fresh.map fun X => ((), extend h (fun o => .pure (valAt X o)) c) := by
  rw [putItems, lawWith_map, law_puts_early late hi hl, each_laws, PMF.map_comp, PMF.map_comp]; rfl
abbrev early : Cell p → Prop := fun _ => False
theorem law_putDither (a : Name) (c : Cells p) :
    lawWith (store early) (putDither a) c = (unif High).map fun u => ((), update c (.dither a) (.pure (asD u))) := by
  rw [putDither, law_put_early (late := early) id, PMF.map_comp]; rfl
theorem law_reading (key : Key) (σ : Setting p) (a : Name) {h : Pos p → Cell p} (m) {c : Cells p} {X : Items p}
    (e : ∀ o, c (h o) = .pure (valAt X o)) : lawWith (store early) (reading key σ a h m) c = (onItems X).map fun x =>
      ((p.cells (x.term key.1.2 σ.R), update m a x.masks), update c (.dither a) (.pure (asD x.dither))) := by
  simp only [reading, lawWith_seq, law_getItems early e, PMF.pure_bind, lawWith_sample, PMF.bind_map, comp_def, law_putDither,
    law_get_point early (update_self (Cell.dither a) _ c), lawWith_pure, onItems, pbind, ppure, PMF.map_bind, PMF.pure_map]
  rfl

end NunatakCores.Store
