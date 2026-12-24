import NunatakCores.Plain.Proof.Store.Parts
/-! # The functionality equals the code over a store whose cells are drawn at once -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
open scoped ENNReal
variable {p : Profile} {ω : Widths} (late : Cell p → Prop)

variable (key : Key) (mode : ℕ → Mode)
/-- The vault holds copies for the attempts that were entered on copies. -/
def Flags (s : Seen p) (V : Vault p) : Prop := ∀ a, V.copies a ≠ none ↔ Copied mode s a
variable {mode} {s : Seen p} {V : Vault p}
theorem Flags.home (i : Flags mode s V) (a o) : cellsOf V (home mode s a o) = .pure (valAt (s.draw V a).items o) := by
  unfold Store.home
  split_ifs with h
  · obtain ⟨X, e⟩ := Option.ne_none_iff_exists'.1 ((i a).2 h)
    simp only [cellsOf, Seen.draw, e, Option.getD_some]
  · have e : V.copies a = none := by_contra fun e => h ((i a).1 e)
    simp only [cells_orig, Seen.draw, e, Option.getD_none]
theorem Flags.getDraw (i : Flags mode s V) (a) :
    lawWith (store late) (getDraw mode s V.masks a) (cellsOf V) = .pure (s.draw V a, cellsOf V) := by
  simp only [Store.getDraw, lawWith_seq, law_getItems late (i.home a), PMF.pure_bind,
    law_get_point late (show cellsOf V (.dither a) = _ from rfl), lawWith_pure]
  rfl
/-- The state of the code. -/
def image' (V : Vault p) : (Name → Pair) × Cells p := (V.masks, cellsOf V)

theorem enter_eq (X : Mode) (σ : Start p) (a π) (V : Vault p) :
    (lawWith (store early) (entering ω key X σ a π V.masks) (cellsOf V)).map (fun r => (r.1.1, r.1.2, r.2)) =
      (X.entry ω key.1.2 σ a π V).map fun r => (r.1, image' r.2) := by
  cases X with
  | real =>
    simp only [entering, law_reading key a _ (cells_orig V π), Mode.entry, trueEntry, PMF.monad_map_eq_map, PMF.map_comp, comp_def,
      image', cells_keep]
    rfl
  | copy =>
    simp only [entering, lawWith_seq, law_putItems early (copy_injective a) fun _ => id, PMF.bind_map, comp_def, Mode.entry, copyEntry,
      law_reading key a _ fun o => (copy_injective a).extend_apply _ _ o, PMF.monad_map_eq_map, pbind, PMF.map_bind, PMF.map_comp, image']
    refine congrArg _ (funext fun X => ?_)
    simp only [onItems, pbind, ppure, PMF.map_bind, PMF.pure_map, cells_copy]
    rfl
  | redraw =>
    simp only [entering, lawWith_seq, law_putItems early (orig_injective π) fun _ => id, PMF.bind_map, comp_def, Mode.entry, redrawEntry,
      law_reading key a _ fun o => (orig_injective π).extend_apply _ _ o, PMF.monad_map_eq_map, pbind, PMF.map_bind, PMF.map_comp, image']
    refine congrArg _ (funext fun X => ?_)
    simp only [onItems, pbind, ppure, PMF.map_bind, PMF.pure_map, cells_plant]
    rfl
  | blind c =>
    cases c
    · simp only [entering, target_false, lawWith_seq, lawWith_sample, law_putItems early (orig_injective π) fun _ => id, PMF.bind_map,
        comp_def, Mode.entry, blindEntry, law_putDither, lawWith_pure, onItems, pbind, ppure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, image', cells_plant, Bool.false_eq_true, if_false]
      rfl
    · simp only [entering, target_true, lawWith_seq, lawWith_sample, law_putItems early (copy_injective a) fun _ => id, PMF.bind_map,
        comp_def, Mode.entry, blindEntry, law_putDither, lawWith_pure, onItems, pbind, ppure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, image', cells_copy, if_true]
      rfl
theorem entry_copies {X : Mode} {A : Mat} {σ : Start p} {a π} {V : Vault p} {r} (hr : r ∈ (X.entry ω A σ a π V).support) :
    (X.Copies → ∃ Y, r.2.copies = update V.copies a (some Y)) ∧ (¬ X.Copies → r.2.copies = V.copies) := by
  cases X with
  | real => obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨fun h => h.elim, fun _ => rfl⟩
  | copy => obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨fun _ => ⟨_, rfl⟩, fun h => (h trivial).elim⟩
  | redraw => obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨fun h => h.elim, fun _ => rfl⟩
  | blind c =>
    simp only [Mode.entry, blindEntry, pbind, ppure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨own, -, x, -, rfl⟩ := hr
    cases c
    · exact ⟨fun h => h.elim, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨_, rfl⟩, fun h => (h trivial).elim⟩
/-- Only an entry changes the number of an attempt. -/
theorem note_number (s : Seen p) (x : Ask p) (r : x.Shows) (hx : ∀ a π, x ≠ .enter a π) (a : Name) :
    ((s.note x r).tries a).number = (s.tries a).number := by
  cases x with
  | enter a π => exact (hx a π rfl).elim
  | settle a' msg ρ =>
    show (update s.tries a' _ a).number = _
    by_cases e : a = a'
    · rw [e, update_self]
    · rw [update_of_ne e]
  | _ => rfl
theorem Flags.same {V' : Vault p} (i : Flags mode s V) (x : Ask p) (r : x.Shows) (hx : ∀ a π, x ≠ .enter a π)
    (e : V'.copies = V.copies) : Flags mode (s.note x r) V' := fun a => by
  rw [e, Copied, note_number s x r hx]; exact i a
theorem Flags.enter {Q : ℕ} (i : Flags mode s V) {a π} (h : s.Allows ω Q (.enter a π)) {A : Mat} {r}
    (hr : r ∈ ((mode s.count).entry ω A (s.start π) a π V).support) : Flags mode (s.note (.enter a π) r.1) r.2 := fun a' => by
  obtain ⟨e, e'⟩ := entry_copies hr
  have none : V.copies a = none := by_contra fun c => by obtain ⟨j, n, -⟩ := (i a).1 c; rw [h.1] at n; cases n
  show _ ↔ ∃ j, (update s.tries a _ a').number = some j ∧ _
  by_cases b : a' = a
  · subst b
    rw [update_self]
    by_cases c : (mode s.count).Copies
    · obtain ⟨Y, e⟩ := e c
      rw [e, update_self]; exact iff_of_true nofun ⟨_, rfl, c⟩
    · rw [e' c, none]; exact iff_of_false (fun h => h rfl) fun ⟨j, n, c'⟩ => c (Option.some.inj n ▸ c')
  · rw [update_of_ne b]
    by_cases c : (mode s.count).Copies
    · obtain ⟨Y, e⟩ := e c
      rw [e, update_of_ne b]; exact i a'
    · rw [e' c]; exact i a'
theorem onSlot_low (κ : Scene p) (x : Draw p) (s : Pair) (c b) : onSlot b (lowOf s κ.D c (x.items.2 b).xi) = onSlot b (κ.low x s c) :=
  funext fun i => by
    unfold onSlot
    split_ifs with h
    · subst h; rfl
    · rfl

/-- The functionality is the code over a store. -/
theorem link (h : Rounding) (Q : ℕ) (g : Bytes → Out) (key : Key) (mode : ℕ → Mode) {α : Type} (D : Asker p α)
    {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) : value ω Q (answer ω g key fun j => (mode j).entry ω key.1.2) {} D F =
      worth ω g key mode (fun _ => False) (fun _ => .read) Q (fun _ => False) D F := by
  refine value_image image' (Inv := Flags mode) ?_ (fun a => iff_of_false (fun h => h rfl) fun ⟨_, n, _⟩ => nomatch n) D one
  intro x s V wf ok i
  have same {r : x.Shows} {V' : Vault p} (hx : ∀ a π, x ≠ .enter a π) (e : V'.copies = V.copies) := i.same x r hx e
  cases x with
  | nonce n v v' U =>
    refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
    have := congrArg (PMF.map fun z : Vec 5 (ZMod 8) × Nonce p => (z.1, image' { V with nonces := update V.nonces n z.2 })) (h p v v' U)
    simp only [PMF.map_comp, PMF.map_bind, comp_def, image', cells_nonce] at this
    simp only [onStore, code, arcing, turned, lawWith_map, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def,
      law_put_early (late := early) id, lawWith_pure, direct_nonce, PMF.map_comp, PMF.map_bind, PMF.pure_map, image', cells_nonce]
    exact this.symm
  | early n v =>
    refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_seq, PMF.bind_map, comp_def, law_put_early (late := early) id, lawWith_pure,
      direct_early, PMF.map_comp, PMF.map_bind, PMF.pure_map, image', cells_nonce]
    rfl
  | arc n v U =>
    rw [direct_arc]
    have get := law_get_point early (i.home (s.holder n) 0)
    split_ifs with c
    · refine ⟨?_, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact same nofun rfl⟩
      simp only [onStore, code, arcing, lawWith_map, lawWith_seq, image', get, PMF.pure_map, PMF.pure_bind,
        if_neg fun e => (i _).2 e c, lawWith_pure]
      rfl
    · refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
      simp only [onStore, code, arcing, lawWith_map, lawWith_seq, image', get, PMF.pure_map, PMF.pure_bind, if_pos ((i _).1 c),
        law_put_early (late := early) id, PMF.map_comp, comp_def, cells_nonce]
      rfl
  | block b v =>
    refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_seq, PMF.bind_map, comp_def, law_put_early (late := early) id, lawWith_pure,
      direct_block, PMF.map_comp, PMF.map_bind, PMF.pure_map, image', cells_core]
    rfl
  | enter a π => rw [direct_enter]; exact ⟨enter_eq key _ _ a π V, fun r hr => i.enter ok hr⟩
  | showNonce n =>
    refine ⟨?_, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', law_get_point early (show cellsOf V (.item (.nonce n)) = _ from rfl),
      direct_showNonce, PMF.pure_map]
    rfl
  | showBlock b =>
    refine ⟨?_, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', law_get_point early (show cellsOf V (.item (.block b)) = _ from rfl),
      direct_showBlock, PMF.pure_map]
    rfl
  | spoil a =>
    refine ⟨?_, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', i.getDraw, direct_spoil, PMF.pure_map]
  | settle a msg ρ =>
    refine ⟨?_, fun r hr => by rw [direct_settle, PMF.mem_support_pure_iff] at hr; rw [hr]; exact same nofun rfl⟩
    simp only [onStore, code, and_false, exists_false, if_false, lawWith_map, image', i.getDraw, direct_settle, PMF.pure_map]
  | low a b c =>
    refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', direct_low, Seen.opened, i a]
    split_ifs
    · simp only [lawWith_sample, PMF.map_comp, comp_def]
    · simp only [lawWith_map, law_get_point early (i.home a b.succ), PMF.pure_map, ppure, ← onSlot_low]; rfl
  | resp a c =>
    refine ⟨?_, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', direct_resp, Seen.opened, i a]
    split_ifs
    · simp only [lawWith_sample, PMF.map_comp, comp_def]
    · simp only [lawWith_map, law_get_point early (i.home a 0), PMF.pure_map, ppure]; rfl
  | release a =>
    refine ⟨?_, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact same nofun rfl⟩
    simp only [onStore, code, lawWith_map, image', i.getDraw, direct_release, PMF.pure_map]
end NunatakCores.Plain.Store
