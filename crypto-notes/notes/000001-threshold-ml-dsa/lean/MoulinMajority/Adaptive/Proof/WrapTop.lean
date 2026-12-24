import Common.Tools.Law
import MoulinMajority.Adaptive.Proof.WrapWorld
import MoulinMajority.Adaptive.Proof.WrapReply
import MoulinMajority.Adaptive.Proof.WrapPass
/-! # The static adversary has the value of the adversary with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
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
  | .move (.online x) => follows_online S x
  | .move (.reply c r p) => fun z b y good => by
    by_cases h : ∃ q, hearsAt z.1 c r (z.1.names c p) = some (.inr q)
    · obtain ⟨q, h⟩ := h
      by_cases hq : ∃ κ, q = .done κ
      · obtain ⟨κ, rfl⟩ := hq
        exact reply_pass S good h
      · exact reply_go S good h fun κ e => hq ⟨κ, e⟩
    · exact reply_stop S good fun q e => h ⟨q, e⟩
theorem capped_iff {z : Stand G} (h : z.fallen = C) : z.Capped ↔ CappedAt C z := by subst h; rfl
theorem counts_veil (z : Stand G) (o : Win) : (veil C z).Counts o ↔ z.Counts o := by
  refine and_congr (and_congr (forall_congr' fun t => ?_) Iff.rfl) ?_
  · simp only [veil, veilW, List.countP_map]
    rw [show ∀ P Q : PrepRun G → Bool, P = Q → ∀ n, (z.w.runs.countP P ≤ n ↔ z.w.runs.countP Q ≤ n) from fun _ _ e _ => by rw [e]]
    funext a; simp only [comp_apply, veilP]; split_ifs <;> rfl
  · simp only [veil, veilS, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff]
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
variable (S : Set K g C) (pay : Win → Stand G × τ → ℝ≥0∞) (pay' : Win → Held G × τ → ℝ≥0∞) (A : Prog (Act G) Act.Reply Win) {t : τ} (inv : K.Inv t)
include S inv
theorem lazy_le_static (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C ∧ z.1.Counts o)
    (h1 : ∀ o z h, Far C z.1.s z.1.opened h → h.lost = false → z.1.fallen = C → z.1.Counts o → pay o z ≤ pay' (moved C z.1.s o) (h, z.2)) :
    val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) ≤
      val (K.static g C) (fun o y => pay' o y.2) (wrap g C A ⟨.init, []⟩) (.empty, .init, t) := by
  suffices h : ∀ z b y, Good K C z b y → val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) ≤
      val (K.static g C) (fun o y => pay' o y.2) (wrap g C A b) y from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrap, val_ret, val_ret, if_pos rfl, good.mind, final_veil]
    by_cases h : pay o z = 0
    · exact h.trans_le zero_le
    · rw [if_pos (h0 o z h)]
      have := h1 o z y.2.1 good.far good.lost (h0 o z h).1 (h0 o z h).2
      rwa [← good.same.1] at this
  | draw p k ih => intro z b y good; rw [wrap, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrap, val_ask, val_seq]
    refine (follows S x z b y good).1 _ _ fun l r e => ?_
    rcases e with ⟨dead, -⟩ | ⟨b', e, flag, good'⟩
    · refine (val_zero (fun x s => dead_stays x) (fun o s hs => ?_) _ dead).trans_le zero_le
      split_ifs with hf
      · by_contra hn
        obtain ⟨e, cap⟩ := h0 o s.1 hn
        rcases hs with hs | hs | hs
        exacts [by simp [hf] at hs, hs e.le, hs ((capped_iff e).1 cap.1)]
      · rfl
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
theorem static_le_lazy (h0 : ∀ y, pay' junk y = 0) (hl : ∀ o y, y.1.lost = true → pay' o y = 0)
    (h1 : ∀ o z h, Far C z.1.s z.1.opened h → h.lost = false → z.1.fallen = C → z.1.Counts o → pay' (moved C z.1.s o) (h, z.2) ≤ pay o z) :
    val (K.static g C) (fun o y => pay' o y.2) (wrap g C A ⟨.init, []⟩) (.empty, .init, t) ≤
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  suffices h : ∀ z b y, Good K C z b y → val (K.static g C) (fun o y => pay' o y.2) (wrap g C A b) y ≤
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrap, val_ret, val_ret, if_pos rfl, good.mind, final_veil]
    split_ifs with h
    · have := h1 o z y.2.1 good.far good.lost h.1 h.2
      rwa [← good.same.1] at this
    · exact (h0 _).trans_le zero_le
  | draw p k ih => intro z b y good; rw [wrap, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrap, val_ask, val_seq]
    refine (follows S x z b y good).2 _ _ fun l r e => ?_
    rcases e with ⟨-, e | e⟩ | ⟨b', e, flag, good'⟩
    · simp only [e]; rw [val_ret]; exact (h0 _).trans_le zero_le
    · exact (val_zero (D := fun y => y.2.1.lost = true) (fun x s => lost_stays x) (fun o s hs => hl o _ hs) _ e).trans_le zero_le
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
end MoulinMajority.Adaptive.Wrap
