import Common.Tools.Law
import MoulinHelped.Adaptive.Proof.WrapWorld
import MoulinHelped.Adaptive.Proof.WrapReply
import MoulinHelped.Adaptive.Proof.WrapPass
import MoulinHelped.Adaptive.Proof.WrapOnRound
/-! # The static adversary has the value of the adversary with falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

theorem follows (S : Set K g C) : ∀ x, Follows K g C x
  | .fall j => follows_fall S j
  | .move (.start j t) => follows_start S j t
  | .move (.abort c) => follows_abort S c
  | .move .look => follows_look S
  | .move (.online (.fastSign c ts msg x)) => follows_brief S c ts msg x
  | .move (.online (.fastNext c r x)) => follows_onward S c r x
  | .move (.online (.ora x)) => follows_online S (.ora x) (by simp)
  | .move (.online (.next c r p)) => follows_online S (.next c r p) (by simp)
  | .move (.online (.sign c ts msg)) => follows_online S (.sign c ts msg) (by simp)
  | .move (.online .look) => follows_online S .look (by simp)
  | .move (.online (.peek c r)) => follows_online S (.peek c r) (by simp)
  | .move (.reply c r p) => fun z b y good => by
    by_cases h : ∃ q, hearsAt z.1 c r (z.1.names c p) = some (.inr q)
    · obtain ⟨q, h⟩ := h
      by_cases hq : ∃ κ, q = .done κ
      · obtain ⟨κ, rfl⟩ := hq
        exact reply_pass S good h
      · exact reply_go S good h fun κ e => hq ⟨κ, e⟩
    · exact reply_stop S good fun q e => h ⟨q, e⟩
theorem capped_at {z : Stand G} (h : z.fallen = C) (cap : z.Capped) : CappedAt C z := by subst h; exact cap.last
theorem capped_congr {z : Stand G} {w : World G}
    (e : w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)) :
    Stand.Capped { z with w := w } ↔ z.Capped := by
  refine forall₂_congr fun D _ => and_congr (forall_congr' fun t => ?_) Iff.rfl
  have := congrArg (List.countP fun y : Party G × Task G => leads D y.2 y.1 ∧ y.2.cap.1 = t.cap.1) e
  rw [List.countP_map, List.countP_map] at this
  exact this ▸ Iff.rfl
theorem capped_veil (z : Stand G) : (veil C z).Capped ↔ z.Capped :=
  capped_congr (z := z) (w := veilW C z.w) (by simp only [veilW, List.map_map, comp_def, veilP_party, veilP_transcript])
theorem counts_veil (z : Stand G) (o : Win) : (veil C z).Counts o ↔ z.Counts o := by
  refine and_congr (capped_veil z) ?_
  simp only [veil, veilS, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨fun h y e => h (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0) ⟨y, e, rfl⟩, fun h _ ⟨y, e, e'⟩ => e' ▸ h y e⟩
theorem moved_veil (s : State G) (o : Win) : moved C (veilS C s) o = moved C s o := by
  simp only [moved, veilS, ← List.map_take, List.countP_map]; rfl
theorem final_veil (z : Stand G) (o : Win) : final C (veil C z) o = if z.fallen = C ∧ z.Counts o then moved C z.s o else junk := by
  rw [final, counts_veil]; exact if_congr Iff.rfl (moved_veil ..) rfl
theorem val_seq {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    val h fin (p >>= f) s = avg (lawWith h p s) fun r => val h fin (f r.1) r.2 := by
  rw [Hop.val, lawWith_seq, avg_bind]; rfl
theorem val_zero {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {D : σ → Prop}
    (keep : ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2) (nil : ∀ a s, D s → fin a s = 0) (p : Prog Q R α) {s : σ} (hs : D s) : val h fin p s = 0 :=
  le_antisymm ((avg_le_avg fun r hr => (nil _ _ (lawWith_inv keep p hs r hr)).le).trans (avg_const _ _).le) zero_le
variable {α β : Type} (S : Set K g C) (fin : Stand G → α → β) (stop : β) (pay : α → Stand G × τ → ℝ≥0∞) (pay' : β → Held G × τ → ℝ≥0∞)
  (A : Prog (Act G) Act.Reply α) {t : τ} (inv : K.Inv t)
include S inv
theorem lazy_le_static (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C ∧ z.1.Capped)
    (h1 : ∀ o z h, z.1.Sane → Far K C z.1.s z.1.links z.1.opened h → h.lost = false → pay o z ≤ pay' (fin (veil C z.1) o) (h, z.2)) :
    val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) ≤
      val (K.static g C) (fun o y => pay' o y.2) (wrapWith g C fin stop A ⟨.init, []⟩) (.empty, .init, t) := by
  suffices h : ∀ z b y, Good K C z b y → val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) ≤
      val (K.static g C) (fun o y => pay' o y.2) (wrapWith g C fin stop A b) y from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrapWith, val_ret, val_ret, if_pos rfl, good.mind]
    have := h1 o z y.2.1 good.sane.1 good.far good.lost
    rwa [← good.same.1] at this
  | draw p k ih => intro z b y good; rw [wrapWith, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrapWith, val_ask, val_seq]
    refine (follows S x z b y good).1 _ _ fun l r e => ?_
    rcases e with ⟨dead, -⟩ | ⟨b', e, flag, good'⟩
    · refine (val_zero (fun x s => dead_stays x) (fun o s hs => ?_) _ dead).trans_le zero_le
      split_ifs with hf
      · by_contra hn
        obtain ⟨e, cap⟩ := h0 o s.1 hn
        rcases hs with hs | hs | hs
        exacts [by simp [hf] at hs, hs e.le, hs (capped_at e cap)]
      · rfl
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
theorem static_le_lazy (h0 : ∀ y, pay' stop y = 0) (hl : ∀ o y, y.1.lost = true → pay' o y = 0)
    (h1 : ∀ o z h, z.1.Sane → Far K C z.1.s z.1.links z.1.opened h → h.lost = false → pay' (fin (veil C z.1) o) (h, z.2) ≤ pay o z) :
    val (K.static g C) (fun o y => pay' o y.2) (wrapWith g C fin stop A ⟨.init, []⟩) (.empty, .init, t) ≤
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  suffices h : ∀ z b y, Good K C z b y → val (K.static g C) (fun o y => pay' o y.2) (wrapWith g C fin stop A b) y ≤
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrapWith, val_ret, val_ret, if_pos rfl, good.mind]
    have := h1 o z y.2.1 good.sane.1 good.far good.lost
    rwa [← good.same.1] at this
  | draw p k ih => intro z b y good; rw [wrapWith, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrapWith, val_ask, val_seq]
    refine (follows S x z b y good).2 _ _ fun l r e => ?_
    rcases e with ⟨-, e | e⟩ | ⟨b', e, flag, good'⟩
    · simp only [e]; rw [val_ret]; exact (h0 _).trans_le zero_le
    · exact (val_zero (D := fun y => y.2.1.lost = true) (fun x s => lost_stays x) (fun o s hs => hl o _ hs) _ e).trans_le zero_le
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
end MoulinHelped.Adaptive.Wrap
