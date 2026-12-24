import Graupel.Flat.Proof.False.Soon
/-! # Flat Graupel: the challenge and the verdict come first -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields Smooth phi yields_digest val_le_scaled one_le_phi phi_nonneg rough smooth_few
  eSmooth avg_le_one lazy_same)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable (C : Caps) (k : Holder) (g : (z : Inner) → z.Ans)

/-- An opened attempt in the two games. -/
def Opened (d : Try × Values) (d' : Try) : Prop :=
  d.1.gk = d'.gk ∧ d.1.μ = d'.μ ∧ d.1.W = d'.W ∧ Option.Rel Same d.1.held d'.held
structure Twins (s : Tries PlainBlock (Try × Values) × Cover × Unit) (s' : Tries PlainBlock Try × Cover) : Prop where
  (blocks : s.1.blocks = s'.1.blocks) (used : s.1.used = s'.1.used) (freed : s.1.freed = s'.1.freed) (set : s.2.1 = s'.2)
  (short : Short s'.2) (stage : ∀ τ, Both (Ahead k g) Opened (fun d => Like d.1) (s.1.stage τ) (s'.1.stage τ))
def left (s : Tries PlainBlock (Try × Values) × Cover × Unit) : ℝ≥0∞ := .ofReal phi ^ (C.tries - s.1.used.length)
/-- The call tell shows the same in both games, and leaves attempts that show the same at close. -/
theorem tells_le {d d'} (h : Opened d d') (r set) {F F' : Option (Fin P4 × Try) → ℝ≥0∞} (no : F none ≤ F' none)
    (yes : ∀ v e e', Like e e' → F (some (v, e)) ≤ F' (some (v, e'))) :
    avg (fixed g (telling (blind k.toGiven (read call set)) d.1 r)) F ≤
      avg (fixed g (telling (blind k.toGiven (read call set)) d' r)) F' := by
  obtain ⟨gk, μ, W, held⟩ := h
  unfold telling
  by_cases n : r.Names d.1.gk
  · rw [if_pos n, if_pos (gk ▸ n), fixed_pure, fixed_pure, avg_pure, avg_pure]
    generalize e : d.1.held = a at held ⊢
    generalize e' : d'.held = a' at held ⊢
    cases held with
    | none => exact no
    | some same => simp only [Option.map_some, ← same.1]; exact yes _ _ _ ⟨rfl, gk, _, rfl, _, rfl, fun _ => same⟩
  · rw [if_neg n, if_neg (gk ▸ n)]
    refine le_of_eq_of_le (congrArg (avg · F) (yields_pick (fixed_read g set) _ _ _ _))
      (le_of_le_of_eq ?_ (congrArg (avg · F') (yields_pick (fixed_read g set) _ _ _ _)).symm)
    dsimp only
    rw [μ, W]
    cases pickOf (seen g set) _ with
    | none => exact (avg_pure ..).trans_le (no.trans_eq (avg_pure ..).symm)
    | some c =>
      simp only [Option.elim_some, fixed_map, avg_map']
      exact avg_le_avg fun v _ => yes _ _ _ ⟨rfl, gk, _, rfl, _, rfl, fun c => (n c).elim⟩
theorem unlocked_state {σ : Type} (M shut) (x : Close) (d : Try) (s : σ) :
    unlocked (R := Inner.Ans) C M shut x d s = (fun y => (y.1, s)) <$> unlocked C M shut x d () := by
  unfold unlocked closing
  cases d.held <;> split_ifs <;> rfl
theorem twins_step (T : k.t = image k.A k.s) (G : Smooth k.A) (x s s' F F') (h : Twins k g s s')
    (u : ∀ r t t', Twins k g t t' → F (r, t) ≤ left C t * F' (r, t')) :
    avg (fixed g ((moved16 C k).serve C k.pk x s)) F ≤ left C s * avg (fixed g ((sooner C k).serve C k.pk x s')) F' := by
  obtain ⟨t, set, ⟨⟩⟩ := s; obtain ⟨t', _⟩ := s'; obtain ⟨hb, hu, hf, rfl, sh, hs⟩ := h
  dsimp only at hb hu hf sh hs
  have same : Twins k g (t, set, ()) (t', set) := ⟨hb, hu, hf, rfl, sh, hs⟩
  rcases x with z | nb | y
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, avg_map', avg_map', ← avg_mul]
    refine le_of_eq_of_le ((congrArg (avg · _) (fixed_map ..)).trans (avg_map' ..))
      (le_of_le_of_eq ?_ ((congrArg (avg · _) (fixed_map ..)).trans (avg_map' ..)).symm)
    exact avg_le_avg fun r _ => u _ _ _ same
  · rw [serve_more, serve_more, fixed_map, fixed_map, avg_map', avg_map', ← avg_mul, ← hb]
    simp only [moved16, ahead, lateCode, late, sooner, shooting, soon, fresh]
    split_ifs
    · simp only [fixed_bind, fixed_map, avg_bind', avg_map']
      exact avg_le_avg fun ids _ => avg_le_avg fun b _ => u _ _ _ ⟨congrArg (· ++ _) hb, hu, hf, rfl, sh, hs⟩
    · rw [fixed_pure, fixed_pure, avg_pure, avg_pure]; exact u _ _ _ same
  rcases use_cases C t y with no | ⟨x, b, rfl, r⟩ | ⟨τ, m, W, d, rfl, e⟩ | ⟨τ, r, μ, d, rfl, f, e⟩ | ⟨x, μ, d, rfl, e⟩
  · rw [serve_refused _ _ _ _ no, serve_refused _ _ _ _ (no.across (congrArg _ hb) hu hs), fixed_pure, fixed_pure, avg_pure,
      avg_pure]
    exact u _ _ _ same
  · have r' : Ready C x t' b := ⟨hb ▸ r.1, (hs _).new_iff.1 r.2.1, hu ▸ r.2.2⟩
    have more : left C (t, set, ()) = .ofReal phi * .ofReal phi ^ (C.tries - (t.used.length + 1)) := by
      have := r.2.2.2
      rw [left, ← pow_succ']; congr 1; dsimp only; omega
    rw [more, serve_fix _ _ _ _ r, serve_fix _ _ _ _ r', fixed_map, fixed_map, avg_map', avg_map']
    refine fixes_le C k g T G x b sh _ fun w d d' a => u _ _ _ ?_
    exact ⟨hb, congrArg (_ :: ·) hu, hf, rfl, sh, Both.update _ (fun τ _ => hs τ) (.fixed a)⟩
  · obtain ⟨d', e', gk, o, held⟩ := (hs τ).of_fixed e
    rw [serve_opens _ _ _ _ e, serve_opens _ _ _ _ e']
    refine le_of_eq_of_le (congrArg (avg · F) (yields_digest (fixed_read g set) _ _ _))
      (le_of_le_of_eq ?_ (congrArg (_ * avg · F') (yields_digest (fixed_read g set) _ _ _)).symm)
    refine le_of_eq_of_le (congrArg (avg · F) (((yields_picked (fixed_read g set) k d.1 d.2).map _).map _ |>.map _).fixed) ?_
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (congrArg (_ * ·) (avg_pure ..)).symm)
    rw [sh.pick, ← gk, ← o]
    exact u _ _ _ ⟨hb, hu, hf, rfl, sh.put (points_long _ _ _ _) _,
      Both.update _ (fun τ _ => hs τ) (.opened _ ⟨rfl, rfl, rfl, held⟩)⟩
  · obtain ⟨d', e', o⟩ := (hs τ).of_opened e
    rw [serve_tell _ _ _ _ e f, serve_tell _ _ _ _ e' f, fixed_map, fixed_map, avg_map', avg_map', ← avg_mul]
    refine le_of_eq_of_le ((congrArg (avg · _) (fixed_map ..)).trans (avg_map' ..)) (tells_le k g o r set ?_ fun v a a' l => ?_)
    · exact u _ _ _ ⟨hb, hu, hf, rfl, sh, Both.update _ (fun τ _ => hs τ) .over⟩
    · exact u _ _ _ ⟨hb, hu, hf, rfl, sh, Both.update _ (fun τ _ => hs τ) (.told _ l)⟩
  · obtain ⟨d', e', l⟩ := (hs x.τ).of_told e
    rw [serve_close _ _ _ _ e, serve_close _ _ _ _ e', fixed_map, fixed_map, avg_map', avg_map', ← avg_mul]
    refine le_of_eq_of_le ((congrArg (avg · _) (fixed_map ..)).trans (avg_map' ..)) ?_
    refine le_of_eq_of_le (congrArg (fun p => avg (fixed g p) _) (l.unlocked C k.zMatrix x ())) ?_
    rw [show (sooner C k).closes x d' _ = _ from unlocked_state C k.zMatrix _ x d' set, fixed_map, avg_map']
    refine avg_le_avg fun y _ => u _ _ _ ?_
    exact ⟨hb, hu, if_congr (l.released x) (congrArg _ hf) hf, rfl, sh, Both.update _ (fun τ _ => hs τ) .over⟩
theorem worth_le (B) (T : k.t = image k.A k.s) (G : Smooth k.A) :
    worth C (lateCode C .blinded) (fun _ => none, ()) B k ≤ .ofReal phi ^ C.tries * worth C (sooner C) (fun _ => none) B k := by
  refine (lazy_le _ _ (run (sooner C k) C k.pk (B k.toGiven) fun _ => none) (pure false) (.ofReal phi ^ C.tries) 0
    fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [run_ahead 0 _ (opening k) C k.pk g (v := fun s => seen g s.1) (fun s => fixed_read g s.1) (opens_eq C k), run, run,
    fixed_run, fixed_run]
  refine val_le_scaled (Twins k g) (left C) (fun o s t h => ?_) (twins_step C k g T G) _ _ _
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .new⟩
  refine le_of_eq_of_le (congrArg (· true) ((yields_forges (fixed_read g s.2.1) _ _ o).fixed.trans ?_))
    (le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi)))
  rw [h.set, h.freed]
  exact (yields_forges (fixed_read g t.2) _ _ o).fixed.symm
theorem avg_holders (F : Holder → ℝ≥0∞) : avg holders F = avg (unif ZMatrix) fun M => avg (unif (Key × Mat × WMatrix)) fun x =>
    avg testedKey fun s => avg (roundedGamma (gammaCentre s)) fun Γ => avg Lock.secrets fun D =>
      F ⟨⟨x.1, x.2.1, image x.2.1 s, x.2.2, M⟩, s, Γ, D⟩ := by
  simp only [holders, holder, avg_bind', avg_map']
theorem rough_few : avg holders (fun k => rough k.A) ≤ .ofReal eSmooth := by
  rw [avg_holders]; simp only [avg_const]
  rw [Common.unif_prod, avg_bind']; simp only [avg_map', avg_const]
  rw [Common.unif_prod, avg_bind']; simp only [avg_map', avg_const]
  refine le_of_eq_of_le ?_ smooth_few
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
end Swap
open Swap Graupel.Proof.Sign Common
theorem earlyHop : Early := fun C B => by
  have top {β σ} (c : Holder → InCode β σ) (s) : avg holders (worth C c s B) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one (worth_le_one C c s B))
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := C.tries) (ENNReal.ofReal_ne_top (r := phi)))
    (top (sooner C) fun _ => none)
  rw [lateGame, early, tried_eq, tried_eq, ← eSmooth, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add_right rough_few _)
  rw [← Proof.Hops.Core.avg_mul, ← Proof.Hops.Core.avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun M _ => avg_le_avg fun x _ => avg_le_avg fun s _ => avg_le_avg fun Γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(Swap.worth_le C _ B rfl G).trans le_self_add, (worth_le_one ..).trans le_add_self]
end Graupel.Flat.Signer
