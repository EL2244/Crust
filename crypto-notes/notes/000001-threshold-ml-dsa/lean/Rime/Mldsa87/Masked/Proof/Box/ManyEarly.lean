import Rime.Mldsa87.Masked.Proof.Box.Guard
import Rime.Mldsa87.Masked.Proof.Box.OneEarlyBase
open Common.Hop Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Mix
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (g : Table) (O : Bytes → Out) (rho : Key) (A : Mat)

theorem each_support {β : Type} {n : ℕ} {f : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (each n f).support) (k : Fin n) :
    x k ∈ (f k).support := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    cases k using Fin.cases with
    | zero => exact ha
    | succ k => exact ih hv k
structure Sound (c : Sums.Content ρ W) : Prop where
  x : ∀ i, ∀ x ∈ c.x i, i ∈ c.S.1 ∧ ∀ k, x k ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support
  picks : ∀ p ∈ c.picks, (∀ k, ∀ y ∈ p k, Picked y.c) ∧ ∀ j ∈ c.honest, (c.x j).isSome
def Checked (shares : Fin ρ.n → Option (Pieces ρ W)) : Prop :=
  ∀ i, ∀ E ∈ shares i, ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S)
def Dead (s : Sums.State ρ W) : Prop := s.lost ∨ s.star = some none ∧ s.img = none
inductive Mixed : Sums.State ρ W → ℝ≥0∞ → PMF (State ρ W (Sums.Content ρ W)) → Prop
  | before : Mixed ⟨rho, A, none, none, fun _ => none, false, []⟩ (.ofReal (1 / passRate (Masked.setting ρ W)))
      (ahead (Masked.setting ρ W) fun r E => ⟨⟨rho, A, g, r, E⟩, false, none, fun _ => none, false, [], fun _ => none⟩)
  | dead (s p) : Dead s → Mixed s 0 p
  | live (r E img shares cs) : Checked shares → (∀ c ∈ cs, Sound c) → Mixed ⟨rho, A, some (some (r, E)), img, shares, false, cs⟩ 1
      (.pure ⟨⟨rho, A, g, r, E⟩, true, img, shares, false, cs, fun _ => none⟩)
theorem dead_stays (x : Sums.Call ρ W) (s : Sums.State ρ W) (h : Dead s) : Leaves (fun r => Dead r.2) (Sums.answer C' x s) := by
  obtain ⟨rho, A, star, img, shares, lost, cs⟩ := s
  cases x with
  | f y => exact leaves_map _ fun _ => h
  | tries =>
    simp only [Sums.answer]; split_ifs with c
    · exact leaves_map _ fun _ => h.elim .inl fun e => by simp [c] at e
    · exact h
  | deal rest => rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩; simp only [Sums.answer]; split <;> exact .inl h
  | load j e =>
    rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩
    simp only [Sums.answer]; split
    · split_ifs <;> first | exact .inl h | exact .inl rfl
    · exact .inl h
  | start S mu => simp only [Sums.answer]; split_ifs <;> exact h
  | bind m i off =>
    simp only [Sums.answer]; split
    · exact leaves_if (leaves_any _ fun _ => leaves_if (leaves_any _ fun _ => leaves_pure h) (leaves_any _ fun _ => leaves_pure h)) h
    · exact h
  | sign m i c =>
    simp only [Sums.answer]; split
    · split
      · exact leaves_any _ fun _ => leaves_pure h
      · exact h
    · exact h
theorem sound_set {cs : List (Sums.Content ρ W)} (h : ∀ c ∈ cs, Sound c) (m : ℕ) {c} (e : Sound c) : ∀ c' ∈ cs.set m c, Sound c' :=
  fun c' hc => (List.mem_or_eq_of_mem_set hc).elim (h c') fun x => x ▸ e
theorem picked_pickOn {hidden key mu C o} {y : Pick} (h : y ∈ pickOn g hidden key mu C o) : Picked y.c := by
  simp only [pickOn, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  have a := choose_admissible hj
  refine ⟨⟨g (B.take 64 (o j)), ?_⟩, ?_⟩
  · simp only [pickAt]
  · simpa only [pickAt] using a
theorem picked_steered {c : Fin ρ.K → Option Out} {k ch} (h : steered c k = some ch) : Picked ch := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨o, -, e⟩ := Option.map_eq_some_iff.1 a
  exact ⟨⟨o, e.symm⟩, b⟩
theorem any_congr {β : Type} {o : Option β} {f f' : β → Bool} (h : ∀ a, o = some a → f a = f' a) : o.any f = o.any f' := by
  cases o with
  | none => rfl
  | some a => exact h a rfl
section Steps
variable {g rho A} {κ : Type} {F : κ × Sums.State ρ W → ℝ≥0∞} {F' : κ × State ρ W (Sums.Content ρ W) → ℝ≥0∞}
  (H : ∀ r s c p, Mixed g rho A s c p → F (r, s) ≤ mix c p fun t => F' (r, t))
include H
theorem dead_zero {r s} (h : Dead s) : F (r, s) ≤ 0 :=
  (H r s 0 (.pure ⟨⟨rho, A, g, 0, 0⟩, false, none, fun _ => none, false, [], fun _ => none⟩) (.dead _ _ h)).trans (by simp [mix])
theorem alive {y r E img shares cs} (h : Checked shares) (h' : ∀ c ∈ cs, Sound c) :
    F (y, ⟨rho, A, some (some (r, E)), img, shares, false, cs⟩) ≤ F' (y, ⟨⟨rho, A, g, r, E⟩, true, img, shares, false, cs, fun _ => none⟩) :=
  (H _ _ _ _ (.live r E img shares cs h h')).trans (mix_pure ..).le
theorem sure {y r E img shares cs} (h : Checked shares) (h' : ∀ c ∈ cs, Sound c) :
    Common.avg (.pure (y, ⟨rho, A, some (some (r, E)), img, shares, false, cs⟩)) F ≤
      Common.avg (.pure (y, ⟨⟨rho, A, g, r, E⟩, true, img, shares, false, cs, fun _ => none⟩)) F' := by
  rw [avg_pure, avg_pure]; exact alive H h h'
theorem idle {y : κ} {law : State ρ W (Sums.Content ρ W) → PMF (κ × State ρ W (Sums.Content ρ W))}
    (e : ∀ r E, law ⟨⟨rho, A, g, r, E⟩, false, none, fun _ => none, false, [], fun _ => none⟩ =
      .pure (y, ⟨⟨rho, A, g, r, E⟩, false, none, fun _ => none, false, [], fun _ => none⟩)) :
    Common.avg (.pure (y, ⟨rho, A, none, none, fun _ => none, false, []⟩)) F ≤ mix (.ofReal (1 / passRate (Masked.setting ρ W)))
      (ahead (Masked.setting ρ W) fun r E => ⟨⟨rho, A, g, r, E⟩, false, none, fun _ => none, false, [], fun _ => none⟩)
      fun t => Common.avg (law t) F' := by
  rw [avg_pure]
  refine (H _ _ _ _ .before).trans ?_
  simp only [mix, avg_ahead, e, avg_pure, le_refl]
end Steps
theorem reads (y : Bytes) (t : State ρ W (Sums.Content ρ W)) (h : t.k.g = g) (h' : t.set = fun _ => none) :
    fixed O (held C' .early (.f y) t) = .pure (Mix.laid g O y, t) := by
  simp only [held, fixed_map, h, h', fixed_read, PMF.pure_map]
theorem step (few : W.C.card < ρ.t) (cut : ∀ N, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∀ c, Picked c →
      ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u, acceptCut ρ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u)
    (x : Sums.Call ρ W) (s c p) (F : x.Reply × Sums.State ρ W → ℝ≥0∞) (F' : x.Reply × State ρ W (Sums.Content ρ W) → ℝ≥0∞)
    (rel : Mixed g rho A s c p) (H : ∀ r s c p, Mixed g rho A s c p → F (r, s) ≤ mix c p fun t => F' (r, t)) :
    Common.avg (fixed (Mix.laid g O) (Sums.answer C' x s)) F ≤ mix c p fun t => Common.avg (fixed O (held C' .early x t)) F' := by
  cases rel with
  | dead s p h => exact avg_zero (fun r hr => dead_zero H (leaves_fixed _ (dead_stays C' x s h) r hr)) _
  | before =>
    cases x with
    | f y => exact idle H fun r E => reads C' g O y _ rfl rfl
    | tries =>
      simp only [Sums.answer, if_true, fixed_map, fixed_sample, avg_map']
      refine (avg_piece _ _ (dead_zero H (.inr ⟨rfl, rfl⟩))).trans ?_
      rw [mix, avg_ahead]
      exact mul_le_mul_right (avg_mono _ fun r => avg_mono _ fun E =>
        (alive H (fun _ _ e => by cases e) fun _ e => by cases e).trans (Eq.ge (avg_pure _ _))) _
    | deal rest => exact idle H fun r E => by simp [held, deal, fixed_pure]
    | load j e => exact idle H fun r E => rfl
    | start S mu =>
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (few.trans_eq S.2.symm)
      have no : ¬ (0 < W.qS ∧ ∀ i ∉ W.C, (none : Option (Pieces ρ W)).isSome) := fun c => nomatch c.2 i hi
      simp only [Sums.answer, List.length_nil, no, if_false]
      exact idle H fun r E => by simp only [held, start, List.length_nil, no, if_false]; rfl
    | bind m i off => exact idle H fun r E => rfl
    | sign m i c => exact idle H fun r E => rfl
  | live r E img shares cs h h' =>
    rw [mix_pure]
    cases x with
    | f y => rw [reads C' g O y _ rfl rfl]; exact sure H h h'
    | tries => simp only [Sums.answer, reduceCtorEq, if_false]; exact sure H h h'
    | deal rest => cases img <;> simp only [held, deal, reduceCtorEq, and_self, and_false, if_true, if_false] <;> exact sure H h h'
    | load i e =>
      cases img with
      | none => exact sure H h h'
      | some img =>
        simp only [Sums.answer, held, load]
        refine ite_le (fun _ => ite_le (fun c => sure H (fun j e' he S hS => ?_) h')
          fun _ => (avg_pure _ _).le.trans ((dead_zero H (.inl rfl)).trans zero_le)) fun _ => sure H h h'
        by_cases ji : j = i
        · subst ji; rw [update_self] at he; exact Option.some.inj he ▸ c.2 S hS
        · rw [update_of_ne ji] at he; exact h j e' he S hS
    | start S mu =>
      simp only [Sums.answer, held, start]
      refine ite_le (fun _ => sure H h fun c hc => ?_) fun _ => sure H h h'
      rcases List.mem_append.1 hc with hc | hc
      · exact h' c hc
      · obtain rfl := List.mem_singleton.1 hc; exact ⟨fun _ _ e => (nomatch e), fun _ e => nomatch e⟩
    | bind m i off =>
      cases img with
      | none => exact sure H h h'
      | some img =>
        simp only [Sums.answer, held]
        cases e : cs[m]? with
        | none => exact sure H h h'
        | some c =>
          have hc := h' c (List.mem_of_getElem? e)
          simp only [Bool.false_eq_true, not_false_eq_true, true_and, if_true, reduceCtorEq, if_false]
          by_cases b : i ∈ c.honest ∧ c.x i = none
          swap
          · rw [if_neg b, if_neg b]; exact sure H h h'
          rw [if_pos b, if_pos b, fixed_draw, fixed_draw, avg_bind', avg_bind']
          refine avg_le_avg fun x hx => ?_
          have hx' (j) : ∀ y ∈ update c.x i (some x) j, j ∈ c.S.1 ∧ ∀ k, y k ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support := by
            by_cases ji : j = i
            · subst ji; rw [update_self]; exact fun y e => ⟨(Finset.mem_sdiff.1 b.1).1, Option.some.inj e ▸ each_support hx⟩
            · rw [update_of_ne ji]; exact hc.x j
          split_ifs with d
          · simp only [fixed_bind, fixed_map, fixed_steers, fixed_calls, PMF.pure_map, PMF.pure_bind, fixed_pure]
            exact sure H h (sound_set h' m ⟨hx', fun p e => ⟨Option.some.inj e ▸ fun k y => picked_pickOn g, d.2⟩⟩)
          · have n : c.picks = none := Option.eq_none_iff_forall_not_mem.2 fun p hp => by simpa [b.2] using (hc.picks p hp).2 i b.1
            simp only [n]
            exact sure H h (sound_set h' m ⟨hx', fun _ e => nomatch e⟩)
    | sign m i c₀ =>
      simp only [Sums.answer, held]
      cases e : cs[m]? with
      | none => exact sure H h h'
      | some c =>
        have hc := h' c (List.mem_of_getElem? e)
        dsimp only
        rcases e₁ : c.x i with _ | x
        · exact sure H h h'
        rcases e₂ : shares i with _ | e'
        · exact sure H h h'
        rcases c.flags i with _ | f
        swap
        · exact sure H h h'
        have same (u : Fin ρ.K → Fin 64 → B 8) (k : Fin ρ.K) :
            ((c.picks.elim (steered c₀ k) fun p => (p k).map (·.c)).any fun ch => acceptCut ρ ch (shareOf e' i c.S) (x k) (u k)) =
            (c.picks.elim (steered c₀ k) fun p => (p k).map (·.c)).any fun ch => accept ρ.Z ρ.L ρ.lnMZ ch (shareOf e' i c.S) (x k) (u k) := by
          refine any_congr fun ch e₃ => cut _ (h i e' e₂ c.S (hc.x i x e₁).1) ch ?_ _ ((hc.x i x e₁).2 k) _
          rcases e₄ : c.picks with _ | p <;> rw [e₄] at e₃
          · exact picked_steered e₃
          · obtain ⟨y, hy, e₅⟩ := Option.map_eq_some_iff.1 (show (p k).map (·.c) = some ch from e₃)
            rw [← e₅]
            exact (hc.picks p (Option.mem_def.2 e₄)).1 k y (Option.mem_def.2 hy)
        simp only [same, fixed_draw, avg_bind']
        exact avg_mono _ fun u => sure H h (sound_set h' m ⟨hc.x, hc.picks⟩)
def ends (weak : Bool) (o : Bytes × Bytes) (s : Sums.State ρ W) : P Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Sums.Wins weak s x)) <$> pointOf call ⟨s.rho, s.A, high (∑ C, img C)⟩ o.1 o.2
def wins (weak : Bool) (c : Sums.Content ρ W) (x : Bytes) : Prop :=
  if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x
theorem last (weak : Bool) (o s c p) (rel : Mixed (W := W) g rho A s c p) :
    fixed (Mix.laid g O) (ends weak o s) true ≤ mix c p fun t => fixed O (ending (wins weak) o t) true := by
  have no (s : Sums.State ρ W) (h : s.img = none) (c : ℝ≥0∞) : fixed (Mix.laid g O) (ends weak o s) true ≤ c := by
    simp [ends, h, fixed_pure]
  cases rel with
  | before => exact no _ rfl _
  | dead s p h =>
    rcases h with h | h
    · cases k : s.img with
      | none => exact no _ k _
      | some t => simp [ends, k, h, fixed_map, PMF.map_apply]
    · exact no _ h.2 _
  | live r E img shares cs h h' =>
    cases img with
    | none => exact no _ rfl _
    | some t =>
      simp only [mix_pure, ends, ending, Option.elim, fixed_map, map_true, fixed_pointOf]
      exact avg_mono _ fun y => ind_le id
theorem tries_eq (weak : Bool) : triesMasked ρ W C' weak = Game.on (fun _ : Bytes => unif Out)
    (sample (unif (Key × Mat)) >>= fun i => pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, []⟩)) (Sums.answer C') (ends weak) := rfl
theorem stage_eq (φ : Figures) (weak : Bool) : stage C' φ .early false weak = Game.on (fun _ : Bytes => unif Out)
    (sample (startLaw (Masked.setting ρ W) false) >>= fun k =>
      pure ((k.rho, k.A), ⟨k, false, none, fun _ => none, false, [], fun _ => none⟩)) (held C' .early) (ending (wins weak)) := rfl
theorem early (T : Tools) : Early := fun ρ W C' φ _ _ B weak t sub H => by
  have few : W.C.card < ρ.t := (Finset.card_le_card sub).trans_lt (C'.2.trans_lt (Nat.sub_lt t Nat.one_pos))
  beta_reduce
  rw [tries_eq, stage_eq]
  exact early_le T _ _ _ _ _ _ _ B fun O g i =>
    val_le_mix (Mixed g i.1 i.2) (last g O i.1 i.2 weak) (step C' g O i.1 i.2 few H.cut) (B i) _ _ _ .before
end Rime.Mldsa87.MaskedForm.Core.Many
