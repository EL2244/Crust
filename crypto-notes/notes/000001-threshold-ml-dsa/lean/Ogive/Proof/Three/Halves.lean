import Ogive.Proof.Three.HalvesSends
import Common.Tools.Mean
/-! # Halves are uniform until the last honest party sends Release on the label -/
noncomputable section
namespace Ogive.Three.Proof.HalvesStep
open Classical Finset Function Common Common.Hop Three.Front CoreTie
variable {Γ : Setting} {α : Type} {A : Mat} {w : Written Γ}

def IsMsk : Cell Γ → Prop | .msk .. => True | _ => False
theorem free_pub (z : Ora .three Γ) : Only (¬ IsMsk ·) (pub w z) := by
  rcases z with y | x | x
  exacts [only_call id, only_elim (only_call id) fun _ _ => trivial, only_call id]
theorem free_low {p : Three.Code Γ α} (h : NoDraw p) : Only (¬ IsMsk ·) (low .late A w p) := only_via (only_of_noDraw (U := fun _ => True) h fun _ => trivial) fun z _ => by
  by_cases c : ∃ k pid G x, z = pt (.stream k pid G x)
  · obtain ⟨k, pid, G, x, rfl⟩ := c
    rw [look_stream, hidden_late]; exact only_ite (fun _ => free_pub _) fun _ => only_call id
  by_cases c' : ∃ G pid, z = ky (.pool G pid)
  · obtain ⟨G, pid, rfl⟩ := c'; exact only_ite (fun _ => only_call id) fun _ => trivial
  rw [look_pub _ A w (fun k pid G x e => c ⟨k, pid, G, x, e⟩) fun G pid e => c' ⟨G, pid, e⟩]; exact free_pub _
theorem free_halves {S pid r x₀ x c lb} : Only (¬ IsMsk ·) (lowHalves A w S pid r x₀ x c lb) :=
  only_bind (free_low soft_responses.noDraw) fun _ => only_map _ (only_ite (fun _ => free_low soft_common.noDraw) fun _ => only_call id)
theorem free_covered {pid S p lb} : Only (¬ IsMsk ·) (low .late A w (covered pid S p lb)) := free_low (settled_covered (β := .start)).noDraw
theorem free_seals {P c} : Only (¬ IsMsk ·) (low .late A w (allSeals P c)) := free_low (noDraw_each fun _ => (settled_sealOf (β := .start)).noDraw)
theorem free_ending {β : Books Γ} {i d P told pb c keys m s w} : Only (¬ IsMsk ·) (ending β i d P told pb c keys m s w) :=
  only_map _ (only_via (U := fun _ => True) (only_H trivial) fun _ _ => free_pub _)
/-- A shut mask that was read belongs to a Release, and is its half less the true half while the seal is shut. -/
structure Masked (g : Table Γ) (A : Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (w : Written Γ) (T : Tab (Cell.Ans (Γ := Γ))) : Prop where
  fresh : ∀ pb S p lb, (T (.msk pb S p lb)).isSome → ∃ d y, β.gave (S p, d) = some y ∧ y.pb = pb
  value : ∀ d l q y c x pk key, β.lists (l.more.S q, d) = some l → β.gave (l.more.S q, d) = some y → e.lbs (l.more.S q, d) = some c →
    Called e (l.more.S q, d) c.2.1 x pk → β.key = some key → β.sealed (l.more.S q, d) = none →
    T (.msk y.pb l.more.S q c.2.2) = some (y.z - Hop.eval g (lowHalves A w l.more.S l.pid key.1 x₀ x pk.c c.2.2) q)
variable {g : Table Γ} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {w' : Written Γ} {T : Tab (Cell.Ans (Γ := Γ))}
theorem Masked.frame (t : Tidy even β e) (f : Frame β e β' e') (k : Kept β w w') (h : Masked g A x₀ β e w T) : Masked g A x₀ β' e' w' T := by
  refine ⟨by rw [f.gave]; exact h.fresh, fun d l q y c x pk key h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  rw [f.gave] at h₂; rw [f.lbs] at h₃; rw [f.sealed] at h₆
  obtain ⟨a, b⟩ := f.same _ d (by rw [h₂]; rfl)
  rw [a] at h₁; rw [Called, b] at h₄; rw [f.key (at_of_listed t h₁).2] at h₅
  rw [lowHalves_kept g k (Called.pool t rfl h₁ h₄)]
  exact h.value d l q y c x pk key h₁ h₂ h₃ h₄ h₅ h₆
theorem lazyT_shut {ν} {S : Seats Γ} {lb} (s : Fin 3 → Key) (val : Hash × Fin 3 → Resp) (L : List (Hash × Fin 3)) (h : ∀ y ∈ L, T (.msk y.1 S y.2 lb) = some (val y)) :
    lazyT ν ((L.mapM fun y : Hash × Fin 3 => (do pure ⟨.mask y.1 (S y.2) (s y.2), ← cell (.msk y.1 S y.2 lb)⟩ : Proof.L Γ ((x : Point .three Γ) × x.Ans))).via
      (fixOff IsMsk g)) T =
      .pure (L.map fun y => ⟨.mask y.1 (S y.2) (s y.2), val y⟩, T) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [List.mapM_cons, Common.via_bind, lazyT_bind, cell, via_call, fixOff_on (sp := IsMsk) (z := .msk y.1 S y.2 lb) trivial,
      lazyT_call_some (h y (by simp)), PMF.pure_bind, Common.via_pure, lazyT_pure]
    simp only [cell] at ih
    rw [ih fun z hz => h z (by simp [hz]), PMF.pure_bind]; rfl
theorem unmasked_eq (P : Pool Γ) (d s m) : unmasked β P d s m =
    (waiting β d P).map fun y => ⟨.mask y.1 (P.S y.2) (s y.2), (β.gave (P.S y.2, d)).elim 0 (·.z) - m y.2⟩ := by
  rw [unmasked, waiting]
  induction (honest P.S).filter (· ≠ P.p) with
  | nil => rfl
  | cons q L ih => cases h : β.gave (P.S q, d) <;> simp [h, ih]
theorem mem_waiting {P : Pool Γ} {d y} (h : y ∈ waiting β d P) : y.2 ≠ P.p ∧ P.S y.2 ≠ Γ.u ∧ ∃ z, β.gave (P.S y.2, d) = some z ∧ z.pb = y.1 := by
  simp only [waiting, honest, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff, decide_eq_true_eq] at h
  obtain ⟨q, ⟨⟨-, a⟩, b⟩, z, c, rfl⟩ := h
  exact ⟨b, a, z, c, rfl⟩
variable {i : Γ.Party} {d pb : Hash} {key l} {P : Pool Γ} {x pk} {c : Told Γ × ℕ × Hash} {told}
theorem gave_old (new : β.gave (i, d) = none) {y z y'} (h : β.gave y = some z) : update β.gave (i, d) y' y = some z := by
  rw [update_of_ne fun e => by rw [e, new] at h; cases h]; exact h
theorem Masked.early (k : Calls even β e i d key l P x pk pb c) (h : Masked g A x₀ β e w T) (keys v) (new : T (.msk pb P.S P.p c.2.2) = none) :
    Masked g A x₀ (noteGave β i d ⟨c.2.1, told, pb, Hop.eval g (lowHalves A w P.S l.pid key.1 x₀ x pk.c c.2.2) P.p + v, keys⟩) (afterGave e i d c) w
      (update T (.msk pb P.S P.p c.2.2) (some v)) := by
  refine ⟨fun pb' S p lb s => ?_, fun d' l' q y c' x' pk' key' h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · by_cases eq : Cell.msk pb' S p lb = .msk pb P.S P.p c.2.2
    · cases eq; exact ⟨d, _, by rw [k.own]; exact update_self .., rfl⟩
    · rw [update_of_ne eq] at s
      obtain ⟨d', y, a, b⟩ := h.fresh _ _ _ _ s
      exact ⟨d', y, gave_old k.new a, b⟩
  · by_cases eq : (l'.more.S q, d') = (i, d)
    · obtain ⟨eq', rfl⟩ := Prod.mk.inj eq
      clear eq; have eq := eq'
      rw [eq] at h₁ h₂ h₃ h₄
      cases k.list.symm.trans h₁; cases k.key.symm.trans h₅
      cases (update_self ..).symm.trans h₂; cases (update_self ..).symm.trans h₃
      obtain ⟨rfl, rfl⟩ := Called.unique k.place h₄
      rw [k.set] at eq ⊢
      cases StrictMono.injective k.seated (eq.trans k.own.symm)
      exact (update_self ..).trans (congrArg some (add_sub_cancel_left ..).symm)
    · exact ext_update new v _ _ (h.value d' l' q y c' x' pk' key' h₁ ((update_of_ne eq ..).symm.trans h₂) ((update_of_ne eq ..).symm.trans h₃) h₄ h₅ h₆)
theorem Masked.last (k : Calls even β e i d key l P x pk pb c) (h : Masked g A x₀ β e w T) (y s) (kp : Kept β w w') :
    Masked g A x₀ (unsealed (noteGave β i d y) P d s) (afterGave e i d c) w' T := by
  refine ⟨fun pb' S p lb s => ?_, fun d' l' q y c' x' pk' key' h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · obtain ⟨d', y, a, b⟩ := h.fresh _ _ _ _ s
    exact ⟨d', y, gave_old k.new a, b⟩
  · obtain ⟨h₆, n⟩ := unsealed_none h₆
    have eq : (l'.more.S q, d') ≠ (i, d) := fun eq => n ⟨⟨(Prod.mk.inj eq).2, by rw [(Prod.mk.inj eq).1]; exact k.honest⟩, P.p, k.own.trans (Prod.mk.inj eq).1.symm⟩
    rw [lowHalves_kept g kp (Called.pool k.tidy rfl h₁ h₄)]
    exact h.value d' l' q y c' x' pk' key' h₁ ((update_of_ne eq ..).symm.trans h₂) ((update_of_ne eq ..).symm.trans h₃) h₄ h₅ h₆
theorem send_halves (k : Calls even β e i d key l P x pk pb c) (h : Masked g A x₀ β e w T) :
    Le (lazyT (Cell.law true) ((under .late A w (sends even A x₀ β e i d key.1 l P x pk told pb c)).via (fixOff IsMsk g)) T)
      (fixed g (under .late A w (sends halved A x₀ β e i d key.1 l P x pk told pb c))) fun y y' =>
        y.1 = y' ∧ (Kept β w y.1.2 → Masked g A x₀ y.1.1.2 (afterGave e i d c) y.1.2 y.2) := by
  rw [sends_even, sends_halved, lazyT_quiet free_covered, fixed_quiet free_covered.noDraw, lazyT_quiet free_halves]
  split_ifs with last
  · rw [fixed_quiet free_halves.noDraw, lazyT_quiet free_seals, fixed_quiet free_seals.noDraw, Common.via_bind, lazyT_bind, shut, unmasked_eq,
      lazyT_shut _ (fun y => (β.gave (P.S y.2, d)).elim 0 (·.z) - Hop.eval g (lowHalves A w P.S l.pid key.1 x₀ x pk.c c.2.2) y.2) _ fun y hy => ?_,
      PMF.pure_bind, lazyT_off free_ending.within]
    · refine Le.mapLeft ((Le.same _).mono fun y y' e => ⟨e.1, fun kp => ?_⟩)
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ e.2)
      exact h.last k _ _ kp
    · obtain ⟨a, b, z, hz, e'⟩ := mem_waiting hy
      obtain ⟨h₁, h₂, h₃, h₄, -⟩ := k.last rfl last a b
      have := h.value d l y.2 z c x pk key (by rwa [k.set]) (by rwa [k.set]) (by rwa [k.set]) (by rwa [k.set]) k.key (by rwa [k.set])
      rw [k.set, e'] at this
      rw [this, hz]; rfl
  · have new : T (.msk pb P.S P.p c.2.2) = none := Option.not_isSome_iff_eq_none.1 fun s => by
      obtain ⟨d', y, a, b⟩ := h.fresh _ _ _ _ s
      exact k.same.2 d' y (by rwa [k.own] at a) b
    rw [Common.via_map, lazyT_map, cell, via_call, fixOff_on (sp := IsMsk) (z := .msk pb P.S P.p c.2.2) trivial, lazyT_call_none new, fixed_map, fixed_sample, PMF.map_comp,
      ← unif_map_add (Hop.eval g (lowHalves A w P.S l.pid key.1 x₀ x pk.c c.2.2) P.p), PMF.map_comp]
    exact Le.map ((Le.same (unif Resp)).mono fun v _ e => e.1 ▸ ⟨rfl, fun _ => h.early k _ v new⟩)
end HalvesStep
open HalvesStep in
theorem halves' (mix : Mixes) (td : Tidies) (stl : Settles) : Halves :=
  hop_label mix td stl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (by decide) IsMsk (fun _ z h => by cases z <;> trivial) Masked
    (fun _ _ _ _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ _ _ h => nomatch h⟩) (fun _ _ _ _ _ _ _ _ _ _ _ t f k h => h.frame t f k)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k h => ⟨by
      rw [sends_halved]
      exact within_bind free_covered.within fun _ => within_ite (fun _ => (only_bind free_halves fun _ => only_bind free_seals fun _ => free_ending).within)
        fun _ => within_map _ (within_sample _), send_halves k h⟩
end Ogive.Three.Proof
