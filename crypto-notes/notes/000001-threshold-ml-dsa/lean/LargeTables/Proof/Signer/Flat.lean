import LargeTables.Proof.Signer.Large
import MoulinTables.Proof.Flat.Sums
import MoulinTables.Proof.Flat.Lens

/-! # The summed image is drawn first -/
noncomputable section
namespace LargeTables.Signer
open MoulinTables
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Good smoothFactor one_le_smoothFactor)
open scoped ENNReal
namespace Flat
open MoulinTables.Flat (Idle Cell parts kept_late kept_ratio smooth_ge dev_ge indep_zero imageFirst commit_ratio spread sum_panels)
variable {p : Profile} {N : Counts} {key : Key} {ball : Seed → Out}

/-! ## What the rules keep -/
section Kept
variable {F : Form}
/-- Committed attempts were made, and the attempts of complete lists are committed. -/
structure Sound (s : Seen F p) : Prop where
  made : ∀ a, s.commits a ≠ none → s.covers a ≠ none
  listed : ∀ n e, s.lists n = some e → ∀ x ∈ e.list.positions, s.commits x.attempt ≠ none
theorem sound_start : Sound ({} : Seen F p) := ⟨fun _ h => absurd rfl h, fun _ _ h => nomatch h⟩
theorem Sound.note {s : Seen F p} (i : Sound s) {Q : ℕ} {x : Use F p} (al : s.Rules Q x) (r : x.Reply) (o : Drawn) : Sound (s.note x r o) := by
  cases x with
  | nonce a v => exact ⟨fun b h => by by_cases c : b = a <;> simp [Seen.note, Seen.after, c, update_apply]; exact i.made b h, i.listed⟩
  | commit a v =>
    have up (b) (h : s.commits b ≠ none) : (s.note (.commit a v) r o).commits b ≠ none := by
      by_cases c : b = a <;> simp [Seen.note, Seen.after, c, update_apply]; exact h
    refine ⟨fun b h => ?_, fun n e h x hx => up _ (i.listed n e h x hx)⟩
    by_cases c : b = a
    · exact c ▸ al.1
    · exact i.made b (by simpa [Seen.note, Seen.after, c] using h)
  | complete l =>
    refine ⟨i.made, fun n e h x hx => ?_⟩
    by_cases c : n = l.coin
    · subst c
      obtain rfl : _ = e := by simpa [Seen.note, Seen.after] using h
      exact (al.2.2.2.2 x hx).1
    · exact i.listed n e (by simpa [Seen.note, Seen.after, c] using h) x hx
  | verdict a κ c D =>
    refine ⟨i.made, fun n e h x hx => ?_⟩
    simp only [Seen.note, Seen.after] at h
    split_ifs at h
    · obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact i.listed n e' h' x hx
    · exact i.listed n e h x hx
  | _ => exact ⟨i.made, i.listed⟩
theorem Sound.at {s : Seen F p} (i : Sound s) {a κ e j} (h : s.At a κ e j) : s.commits a ≠ none := by
  obtain ⟨-, h, x, hx, rfl, -⟩ := h
  exact i.listed _ e h x (List.mem_of_getElem? hx)

end Kept


theorem update_classical {β : Type} (m : Name → β) (a : Name) (v : β) :
    @update Name (fun _ => β) (fun a b => propDecidable (a = b)) m a v = update m a v := by congr; exact Subsingleton.elim _ _
abbrev Both (p : Profile) := Seen₁ p × Vault p
def masks (s : Both p) (a : Name) : Vec 5 Fq := s.2.masks a
def put (s : Both p) (m : Name → Vec 5 Fq) : Both p := (s.1, { s.2 with masks := m })
def clean (s : Both p) : Both p := (s.1, { s.2 with masks := 0, shifts := fun _ => none })
/-- The mask of an attempt that is made and not committed is uniform. -/
def post (s : Both p) (a : Name) : PMF (Vec 5 Fq) := if s.1.covers a ≠ none ∧ s.1.commits a = none then unif _ else .pure (masks s a)
/-- The members' draws. -/
def draws (C : Finset p.Party) (split : Split p) (a : Name) (X : Name → Pair) : PMF (Fin p.N → Pair) :=
  each p.N fun j => if j ∈ C then pure 0 else split.noise a X j
/-- Commit draws the mask again. -/
def midAnswer (key : Key) : (x : Ask p) → Both p → PMF (x.Reply × Both p)
  | .commit a C split, s => (unif (Vec 5 Fq)).bind fun μ => (draws C split a s.2.nonces).map fun y =>
    let r := (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + key.1.2.app μ)
    (r, s.1.note (.commit a (split.moves C a)) r, { s.2 with masks := update s.2.masks a μ })
  | x, s => plainAnswer key x s

/-- The record after an answer. -/
theorem seen_after {h : (x : Ask p) → Both p → PMF (x.Reply × Both p)}
    (hh : ∀ x s, ∀ r ∈ (h x s).support, r.2.1 = s.1.note x.use (x.up r.1)) (x : Ask p) (s : Both p) :
    ∀ r ∈ (vaultAnswer ball key.1.2 h x s).support, ∀ t ∈ r.2, ∃ y o, t.1 = s.1.note x.use y o := by
  intro r hr t ht
  cases x with
  | complete l =>
    simp only [vaultAnswer] at hr
    split_ifs at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      cases ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      cases ht; exact ⟨_, _, rfl⟩
  | _ =>
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases ht; exact ⟨_, _, hh _ s w hw⟩
theorem mid_seen (x : Ask p) (s : Both p) : ∀ r ∈ (midAnswer key x s).support, r.2.1 = s.1.note x.use (x.up r.1) := by
  intro r hr
  cases x with
  | commit a C split =>
    obtain ⟨μ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl
  | _ =>
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl

theorem cells (x : Ask p) (s : Both p) (i : Sound s.1) (al : s.1.Allows N x.use) :
    Idle masks put clean post (vaultAnswer ball key.1.2 (plainAnswer key)) (vaultAnswer ball key.1.2 (midAnswer key)) x s ∨
    Cell masks put clean post (vaultAnswer ball key.1.2 (plainAnswer key)) (vaultAnswer ball key.1.2 (midAnswer key)) x s := by
  cases x with
  | complete l =>
    refine .inl ⟨fun m => ?_, fun r hr t ht => ?_⟩
    · have e : (put (clean s) m).1.Guessed ((put (clean s) m).2.coins l.coin) l ↔ s.1.Guessed (s.2.coins l.coin) l := Iff.rfl
      simp only [vaultAnswer, e]
      split_ifs
      · refine (PMF.pure_map _ _).trans (Eq.trans ?_ (PMF.pure_map _ _).symm)
        rfl
      · refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
        rfl
    · simp only [vaultAnswer] at hr
      split_ifs at hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        cases ht
      · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        cases ht; rfl
  | key | coin | kit | plus | number =>
    refine .inl ⟨fun m => ext_mean fun g => ?_, fun r hr t ht => ?_⟩
    · simp only [vaultAnswer, midAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind', mean_pure']
      rfl
    · simp only [vaultAnswer, midAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, bind, pure, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, ⟨_, hw, rfl⟩, rfl⟩ := hr
      cases ht
      first
        | (obtain rfl := hw; rfl)
        | (obtain ⟨_, -, rfl⟩ := hw; rfl)
        | (obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hw; rfl)
  | nonce a =>
    have no : s.1.covers a = none := al.1
    have nc : s.1.commits a = none := by_contra fun h => i.made a h no
    let L := plainAnswer key (.nonce a) s
    refine .inr ⟨a, fun _ => L.map fun r => ((r.1, []), clean r.2, masks r.2 a), L.map fun r => ((r.1, []), r.2), ?_, fun m => ?_, ?_, fun r hr b hb => ?_⟩
    · refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      rfl
    · refine ext_mean fun g => ?_
      simp only [L, vaultAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind', mean_pure', parts, Option.map_some,
        masks, clean, put, update_self, update_classical]
      rfl
    · rw [PMF.bind_const]
      refine ext_mean fun g => ?_
      have e (r) (V : Vault p) : post (s.1.note (Ask.nonce a).use r, V) a = unif _ := if_pos ⟨by simp [Ask.use, Seen.note, Seen.after], nc⟩
      simp only [L, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind, mean_bind', mean_pure', masks, clean, update_self, e,
        mean_const]
    · simp only [L, plainAnswer, Vault.answer, PMF.monad_map_eq_map, bind, pure, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩, rfl⟩ := hr
      simp only [post, masks, Ask.use, Seen.note, Seen.after, update_of_ne hb]
  | commit a C split =>
    let reply (μ : Vec 5 Fq) (y : Fin p.N → Pair) := (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + key.1.2.app μ)
    refine .inr ⟨a, fun μ => (draws C split a s.2.nonces).map fun y =>
      ((reply μ y, []), clean (s.1.note (.commit a (split.moves C a)) (reply μ y), s.2), μ),
      (midAnswer key (.commit a C split) s).map fun r => ((r.1, []), r.2), ?_, fun m => ?_, ?_, fun r hr b hb => ?_⟩
    · refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      rfl
    · refine ext_mean fun g => ?_
      simp only [vaultAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind', mean_pure', parts, Option.map_some,
        update_eq_self]
      rfl
    · rw [post, if_pos ⟨al.1.1, al.1.2.1⟩]
      refine ext_mean fun g => ?_
      have e (r) (V : Vault p) : post (s.1.note (.commit a (split.moves C a)) r, V) a = .pure (V.masks a) :=
        if_neg fun h => by simpa [Seen.note, Seen.after] using h.2
      simp only [midAnswer, mean_map, mean_bind, e, mean_pure, update_self]
      rfl
    · simp only [midAnswer, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
      obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := hr
      simp only [post, masks, Seen.note, Seen.after, update_of_ne hb]
  | verdict a κ c D =>
    obtain ⟨e, at', -⟩ := al.1.2
    have cm : s.1.commits a ≠ none := i.at at'
    let reply (μ : Vec 5 Fq) := if (s.2.kits κ).Passes (index D) then some (μ + modq (scale c key.2.1)) else none
    let s' (μ : Vec 5 Fq) : Both p := (s.1.note (.verdict a κ c D) (reply μ), { s.2 with shifts := s.1.shifts })
    refine .inr ⟨a, fun μ => .pure ((reply μ, []), clean (s' μ), μ), .pure ((reply (masks s a), []), s' (masks s a)), ?_, fun m => ?_, ?_,
      fun r hr b _ => ?_⟩
    · refine ext_mean fun g => ?_
      simp only [vaultAnswer, midAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_pure', mean_pure]
      rfl
    · refine ext_mean fun g => ?_
      simp only [vaultAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_pure', mean_pure, update_eq_self]
      rfl
    · have e (μ) : post (s' μ) a = .pure (masks s a) := if_neg fun h => cm h.2
      rw [post, if_neg fun h => cm h.2, PMF.pure_bind, PMF.pure_bind, e, PMF.pure_map]
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      rfl

theorem plain_eq_mid (D : Prog (Ask p) Ask.Shown Prop) : (kept (vaultWith N ball key.1.2 (plainAnswer key)) ({}, {})).odds D =
    (kept (vaultWith N ball key.1.2 (midAnswer key)) ({}, {})).odds D :=
  kept_late masks put clean post (fun s => Sound s.1) (fun _ _ => Iff.rfl)
    (fun x s => by
      cases x with
      | complete l =>
        have e : (put (clean s) (masks s)).1.Guessed ((put (clean s) (masks s)).2.coins l.coin) l ↔ s.1.Guessed (s.2.coins l.coin) l := Iff.rfl
        simp only [vaultAnswer, e]
        split_ifs
        · rfl
        · refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
          rfl
      | _ => rfl)
    (fun x s i al r hr t ht => by
      obtain ⟨y, o, e⟩ := seen_after mid_seen x s r hr t ht
      exact e ▸ i.note al.1 y o)
    (fun x s i al => cells x s i al) _ sound_start (fun _ => if_neg fun h => h.1 rfl) D

/-- The centres of the honest members sum to the grid point and the known offset, up to a multiple of q. -/
theorem centres_sum {ι : Type} (H : Finset ι) (share : ι → Short) (base : Short) (move : ι → ℝ) (y : ℤ) (h : ∑ j ∈ H, share j = y + base) :
    ∃ t : ℤ, ∑ j ∈ H, (q * (share j).val / 2 ^ 17 + move j : ℝ) = q / 2 ^ 17 * y + (q * base.val / 2 ^ 17 + ∑ j ∈ H, move j) + (q * t : ℤ) := by
  have d : ((2 ^ 17 : ℕ) : ℤ) ∣ ∑ j ∈ H, ((share j).val : ℤ) - y - base.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, h]
    ring
  obtain ⟨t, e⟩ := d
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] at e' ⊢
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sub_eq_iff_eq_add.1 (sub_eq_iff_eq_add.1 e')]
  field_simp
  ring

theorem commit_large (ok : p.Ok) (g : Good key.1.2) {a C} {split : Split p} (s : Both p) (fit : (split.moves C a).fit)
    (w : (split.moves C a).Wide .three) :
    RatioLe (.ofReal smoothFactor) (midAnswer key (.commit a C split) s) (flatAnswer key (.commit a C split) s) := by
  have t1 : p.T₁ ≤ 256 := by have := card_le_univ (p.wide a 0); rw [(ok.panels a).1, Fintype.card_fin] at this; exact this.trans ok.sizes.1
  have t2 : p.T₂ ≤ 256 := by have := card_le_univ (p.narrow a 0); rw [(ok.panels a).2, Fintype.card_fin] at this; exact this.trans ok.sizes.1
  obtain ⟨s1, s2⟩ := smooth_ge .three
  have ne {H : Finset p.Party} {T : ℕ} (h : #H = T) (l : p.f + 1 ≤ T) : (H \ C).Nonempty :=
    card_pos.1 (by have := le_card_sdiff C H; have := fit.1; omega)
  let X := s.2.nonces
  have e1 (i) : ∃ t : ℤ, ∑ j ∈ p.wide a i \ C, (q * (split.share₁ X j i).val / 2 ^ 17 + split.move₁ j i : ℝ) =
      Row.three.step₁ * (X a).1 i + (split.moves C a).offset.1 i + (q * t : ℤ) := by
    obtain ⟨t, e⟩ := centres_sum _ (split.share₁ X · i) (split.base₁ i) (split.move₁ · i) (Row.three.k₁ * (X a).1 i) (by rw [(fit.2 X).1 i]; push_cast; rfl)
    refine ⟨t, e.trans ?_⟩
    simp only [Split.moves, Row.step₁, Row.n]; push_cast; ring
  have e2 (i) : ∃ t : ℤ, ∑ j ∈ p.narrow a i \ C, (q * (split.share₂ X j i).val / 2 ^ 17 + split.move₂ j i : ℝ) =
      Row.three.step₂ * (X a).2 i + (split.moves C a).offset.2 i + (q * t : ℤ) := by
    obtain ⟨t, e⟩ := centres_sum _ (split.share₂ X · i) (split.base₂ i) (split.move₂ · i) (2 * Row.three.k₂ * (X a).2 i) (by rw [(fit.2 X).2 i]; push_cast; rfl)
    refine ⟨t, e.trans ?_⟩
    simp only [Split.moves, Row.step₂, Row.n]; push_cast; ring
  have r₀ := commit_ratio w g (X a) (sum_panels (σ := p.dev)
    (dev_ge ok.widths.1 (h := p.T₁ - p.f) (by omega) (by linarith) ok.widths.2.2.1)
    (dev_ge ok.widths.2.1 (h := p.T₂ - p.f) (by omega) (by linarith) ok.widths.2.2.2) ok.sizes.1
    (fun i => ne ((ok.panels a).1 i) ok.sizes.2.1) (fun i => ne ((ok.panels a).2 i) ok.sizes.2.2) _ _ _ _ e1 e2)
  simp only [PMF.map_comp, comp_def] at r₀
  have r := r₀.map fun y => (y.1, s.1.note (.commit a (split.moves C a)) y.1, { s.2 with masks := update s.2.masks a y.2 })
  convert r using 1
  · rw [PMF.map_bind, midAnswer]
    refine congrArg _ (funext fun μ => ?_)
    rw [PMF.map_comp, draws]
    congr 2
    funext j
    by_cases c : j ∈ C
    · simp only [c, if_true, mem_sdiff, not_true_eq_false, and_false, if_false, indep_zero]
    · simp only [c, if_false, mem_sdiff, not_false_eq_true, and_true, Split.noise, X]
  · refine ext_mean fun φ => ?_
    simp only [flatAnswer, imageFirst, mean_map, mean_bind, mean_bind', mean_pure']
    exact congrArg _ (funext fun e => mean_comm _ _ _)
end Flat
open LargeTables.Signer.Flat
open MoulinTables.Flat (kept_ratio)

theorem stepFlat : StepFlat := by
  intro p N ball key ok g D
  rw [plain_eq_mid]
  refine kept_ratio one_le_smoothFactor (fun s : Both p => N.tries - s.1.tries) (fun x s al => ?_) _ D
  have after := seen_after (ball := ball) (key := key) (mid_seen (key := key)) x s
  cases x with
  | commit a C split =>
    refine .inr ⟨(commit_large ok g.1 s al.1.2.2.2.1 al.1.2.2.2.2).map _, by have := al.1.2.2.1; omega, fun r hr t ht => ?_⟩
    obtain ⟨y, o, e⟩ := after r hr t ht
    have : t.1.tries = s.1.tries + 1 := e ▸ rfl
    have := al.1.2.2.1
    omega
  | _ =>
    refine .inl ⟨by simp only [vaultAnswer, midAnswer, flatAnswer], fun r hr t ht => ?_⟩
    obtain ⟨y, o, e⟩ := after r hr t ht
    exact le_of_eq (congrArg (N.tries - ·) (e ▸ rfl))

end LargeTables.Signer
