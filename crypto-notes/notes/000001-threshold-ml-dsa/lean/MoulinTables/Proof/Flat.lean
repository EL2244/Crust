import MoulinTables.Proof.Three
import MoulinTables.Proof.Flat.Sums
import MoulinTables.Proof.Flat.Lens

/-! # The summed image is drawn first, in three rounds -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Good smoothFactor one_le_smoothFactor)
open scoped ENNReal
namespace Flat
variable {p : Profile} {N : Counts} {key : Key} {ball : Seed → Out}

abbrev Both (p : Profile) := Seen₃ p × Vault p
def masks (s : Both p) (a : Name) : Vec 5 Fq := (s.2.nonces a).mask
def put (s : Both p) (m : Name → Vec 5 Fq) : Both p := (s.1, { s.2 with nonces := fun a => { s.2.nonces a with mask := m a } })
def clean (s : Both p) : Both p := (s.1, { s.2 with nonces := fun a => { s.2.nonces a with mask := 0 }, shifts := fun _ => none })
/-- The mask of an attempt that is made and not committed is uniform. -/
def post (s : Both p) (a : Name) : PMF (Vec 5 Fq) := if s.1.covers a ≠ none ∧ s.1.commits a = none then unif _ else .pure (masks s a)
/-- The members' draws. -/
def draws (C : Finset p.Party) (split : Split p) (a : Name) (x : Pair) : PMF (Fin p.N → Pair) :=
  each p.N fun j => if j ∈ C then pure 0 else split.noise a x j
/-- Commit draws the mask again. -/
def midAnswer (key : Key) : (x : Ask p) → Both p → PMF (x.Reply × Both p)
  | .commit a C split, s => (unif (Vec 5 Fq)).bind fun μ => (draws C split a (s.2.nonces a).x).map fun y =>
    let r := (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + key.1.2.app μ)
    (r, s.1.note (.commit a (split.moves C a)) r, { s.2 with nonces := update s.2.nonces a { s.2.nonces a with mask := μ } })
  | x, s => plainAnswer key x s

theorem update_classical {β : Type} (m : Name → β) (a : Name) (v : β) :
    @update Name (fun _ => β) (fun a b => propDecidable (a = b)) m a v = update m a v := by congr; exact Subsingleton.elim _ _
theorem clean_update (s : Seen₃ p) (n : Name → Nonce p.seeds) (a : Name) (v : Nonce p.seeds) (k c t) : clean (s, ⟨update n a v, k, c, t⟩) =
    (s, ⟨update (fun b => { n b with mask := 0 }) a { v with mask := 0 }, k, c, fun _ => none⟩) := by
  simp only [clean, Prod.mk.injEq, true_and, Vault.mk.injEq, and_true]
  funext b
  by_cases c : b = a
  · subst c; simp only [update_self]
  · simp only [update_of_ne c]
theorem masks_update (s : Seen₃ p) (n : Name → Nonce p.seeds) (a : Name) (v : Nonce p.seeds) (k c t) :
    masks (s, ⟨update n a v, k, c, t⟩) = update (fun b => (n b).mask) a v.mask := funext fun b => by
  by_cases c : b = a
  · subst c; simp only [masks, update_self]
  · simp only [masks, update_of_ne c]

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
  | key | coin | kit | plus | mask =>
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
  | nonce a known =>
    have no : s.1.covers a = none := al.1
    have nc : s.1.commits a = none := by_contra fun h => i.made a h no
    let L := plainAnswer key (.nonce a known) s
    refine .inr ⟨a, fun _ => L.map fun r => ((r.1, []), clean r.2, masks r.2 a), L.map fun r => ((r.1, []), r.2), ?_, fun m => ?_, ?_, fun r hr b hb => ?_⟩
    · refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      rfl
    · refine ext_mean fun g => ?_
      simp only [L, vaultAnswer, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind', mean_pure', parts, Option.map_some,
        masks_update, clean_update, update_self, update_classical]
      rfl
    · rw [PMF.bind_const]
      refine ext_mean fun g => ?_
      have e (r) (V : Vault p) : post (s.1.note (Ask.nonce a known).use r, V) a = unif _ := if_pos ⟨by simp [Ask.use, Seen.note, Seen.after], nc⟩
      simp only [L, plainAnswer, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_bind, mean_bind', mean_pure', masks_update, clean_update, update_self, e,
        mean_const]
    · simp only [L, plainAnswer, Vault.answer, PMF.monad_map_eq_map, bind, pure, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, ⟨_, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩, rfl⟩ := hr
      simp only [post, masks, Ask.use, Seen.note, Seen.after, update_of_ne hb]
  | commit a C split =>
    let reply (μ : Vec 5 Fq) (y : Fin p.N → Pair) := (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + key.1.2.app μ)
    refine .inr ⟨a, fun μ => (draws C split a (s.2.nonces a).x).map fun y =>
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
      have e (r) (V : Vault p) : post (s.1.note (.commit a (split.moves C a)) r, V) a = .pure (V.nonces a).mask :=
        if_neg fun h => by simpa [Seen.note, Seen.after] using h.2
      have u : update (fun b => ({ s.2.nonces b with mask := 0 } : Nonce p.seeds)) a { s.2.nonces a with mask := 0 } =
        fun b => { s.2.nonces b with mask := 0 } := update_eq_self a _
      simp only [midAnswer, mean_map, mean_bind, e, mean_pure, update_self, clean_update, u]
      rfl
    · simp only [midAnswer, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
      obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := hr
      simp only [post, masks, Seen.note, Seen.after, update_of_ne hb]
  | verdict a κ c D =>
    obtain ⟨e, at', -⟩ := al.1.2
    have cm : s.1.commits a ≠ none := i.at at'
    let reply (μ : Vec 5 Fq) := if (s.2.kits κ).Passes .three (index p.seeds D) then some (μ + modq (scale c key.2.1)) else none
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

theorem commit_three (ok : p.Ok) (g : Good key.1.2) {a C} {split : Split p} (s : Both p) (fit : (split.moves C a).fit)
    (w : (split.moves C a).Wide .three) :
    RatioLe (.ofReal smoothFactor) (midAnswer key (.commit a C split) s) (flatAnswer key (.commit a C split) s) := by
  have t1 : p.T₁ ≤ 256 := by have := card_le_univ (p.wide a 0); rw [(ok.panels a).1, Fintype.card_fin] at this; exact this.trans ok.sizes.1
  have t2 : p.T₂ ≤ 256 := by have := card_le_univ (p.narrow a 0); rw [(ok.panels a).2, Fintype.card_fin] at this; exact this.trans ok.sizes.1
  obtain ⟨s1, s2⟩ := smooth_ge .three
  have ne {H : Finset p.Party} {T : ℕ} (h : #H = T) (l : p.f + 1 ≤ T) : (H \ C).Nonempty :=
    card_pos.1 (by have := le_card_sdiff C H; have := fit.1; omega)
  have r := (members_ratio (r := .three) (v := split.moves C a) (n₁ := 17) (n₂ := 16) (k₁ := Row.three.k₁) (k₂ := Row.three.k₂) ok.sizes.1
    (dev_ge ok.widths.1 (h := p.T₁ - p.f) (by omega) (by linarith) ok.widths.2.2.1)
    (dev_ge ok.widths.2.1 (h := p.T₂ - p.f) (by omega) (by linarith) ok.widths.2.2.2) rfl rfl
    split.unit₁ split.base₁ split.unit₂ split.base₂ split.move₁ split.move₂ (fun i => ne ((ok.panels a).1 i) ok.sizes.2.2.1)
    (fun i => ne ((ok.panels a).2 i) ok.sizes.2.2.2) fit.2.1 fit.2.2 rfl rfl w g (s.2.nonces a).x).map fun y =>
      (y.1, s.1.note (.commit a (split.moves C a)) y.1, { s.2 with nonces := update s.2.nonces a { s.2.nonces a with mask := y.2 } })
  convert r using 1
  · rw [PMF.map_bind, midAnswer]
    refine congrArg _ (funext fun μ => ?_)
    rw [PMF.map_comp, draws]
    congr 2
    funext j
    by_cases c : j ∈ C
    · simp only [c, if_true, mem_sdiff, not_true_eq_false, and_false, if_false, indep_zero]
    · simp only [c, if_false, mem_sdiff, not_false_eq_true, and_true, Split.noise]
  · refine ext_mean fun φ => ?_
    simp only [flatAnswer, imageFirst, mean_map, mean_bind, mean_bind', mean_pure']
    exact congrArg _ (funext fun e => mean_comm _ _ _)
end Flat
open Flat

theorem stepFlat : StepFlat := by
  intro p N ball key ok g D
  rw [plain_eq_mid]
  refine kept_ratio one_le_smoothFactor (fun s : Both p => N.tries - s.1.tries) (fun x s al => ?_) _ D
  have after := seen_after (ball := ball) (key := key) (mid_seen (key := key)) x s
  cases x with
  | commit a C split =>
    refine .inr ⟨(commit_three ok g.1 s al.1.2.2.2.1 al.1.2.2.2.2).map _, by have := al.1.2.2.1; omega, fun r hr t ht => ?_⟩
    obtain ⟨y, o, e⟩ := after r hr t ht
    have : t.1.tries = s.1.tries + 1 := e ▸ rfl
    have := al.1.2.2.1
    omega
  | _ =>
    refine .inl ⟨by simp only [vaultAnswer, midAnswer, flatAnswer], fun r hr t ht => ?_⟩
    obtain ⟨y, o, e⟩ := after r hr t ht
    exact le_of_eq (congrArg (N.tries - ·) (e ▸ rfl))

end MoulinTables
