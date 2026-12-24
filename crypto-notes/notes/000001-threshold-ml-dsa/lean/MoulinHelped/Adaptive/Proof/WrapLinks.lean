import MoulinHelped.Adaptive.Proof.WrapLate
import MoulinHelped.Adaptive.Proof.WrapLinksMove
/-! # Streams for pads between parties outside C may be drawn late -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {t : τ} {b : Bool} {x : Act G}

/-- The mean of V over the streams for pads that have not been read. -/
def smear (C : Finset (Party G)) (V : x.Reply × (Stand G × τ) × Bool → ℝ≥0∞) (y : x.Reply × (Stand G × τ) × Bool) : ℝ≥0∞ :=
  avg (redrawn C (Used C y.2.1.1.s) y.2.1.1.links) fun L => V (y.1, (linked y.2.1.1 L, y.2.1.2), y.2.2)
variable (K g C) in
/-- The move H says nothing, or it is one step of four rounds. -/
def Turning (H : Bool → Stand G × τ → PMF (Response G × Stand G × τ)) (z : Stand G) : Prop :=
  (∀ late L t, H late (linked z L, t) = PMF.pure (.quiet, linked z L, t)) ∨ ∃ c a v p s o, s.fast.marks = z.s.fast.marks ∧ ∀ late L t,
    H late (linked z L, t) = (K.turn g C late z.fallen c a v p s L t).map fun r => (r.1, { z with s := r.2.1, opened := o, links := r.2.2.1 }, r.2.2.2)
theorem brief_turning (c ts msg v) : Turning K g C (fun late => K.brief g C late c ts msg v) z := by
  simp only [Turning, Kit.brief]
  rcases z.s.runs[c]? with _ | a
  · exact .inl fun _ _ _ => rfl
  simp only [Option.elim_some]
  rcases a.result.join with _ | pool
  · exact .inl fun _ _ _ => rfl
  simp only [Option.elim_some]
  by_cases h : Briefs a pool ts
  · exact .inr ⟨_, _, _, _, briefed z.s c a pool ts msg, _, rfl, fun _ _ _ => if_pos h⟩
  · exact .inl fun _ _ _ => if_neg h
theorem onward_turning (c r v) : Turning K g C (fun late => K.onward g C late c r v) z := by
  simp only [Turning, Kit.onward]
  rcases z.s.runs[c]? with _ | a
  · exact .inl fun _ _ _ => rfl
  simp only [Option.elim_some]
  rcases z.s.fast.waits.lookup c with _ | k
  · exact .inl fun _ _ _ => rfl
  · exact .inr ⟨_, _, _, _, z.s.onward c a r, z.opened, rfl, fun _ _ _ => rfl⟩
section
variable {H : Bool → Stand G × τ → PMF (Response G × Stand G × τ)} (h : Turning K g C H z)
include h
theorem Turning.mem {late y} (hy : y ∈ (H late (z, t)).support) : y.2.1.falls = z.falls ∧ y.2.1.w = z.w ∧
    ((z.links.map (·.1)).Nodup → (y.2.1.links.map (·.1)).Nodup) := by
  rcases h with h | ⟨c, a, v, p, s, o, -, h⟩ <;> rw [show H late (z, t) = _ from h late z.links t] at hy
  · cases (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, rfl, id⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨rfl, rfl, fun nd => turn_keys nd r hr⟩
theorem Turning.late (nd : (z.links.map (·.1)).Nodup) (V : Response G × Stand G × τ → ℝ≥0∞) :
    avg (redrawn C (Used C z.s) z.links) (fun L => avg (H false (linked z L, t)) V) =
      avg (H true (z, t)) fun y => avg (redrawn C (Used C y.2.1.s) y.2.1.links) fun L => V (y.1, linked y.2.1 L, y.2.2) := by
  rcases h with h | ⟨c, a, v, p, s, o, e, h⟩ <;> rw [show H true (z, t) = _ from h true z.links t]
  · simp only [h, avg_pure]
  · simp only [h, avg_map]
    rw [← used_congr e]
    exact turn_late nd (V ∘ fun r => (r.1, { z with s := r.2.1, opened := o, links := r.2.2.1 }, r.2.2.2))
theorem Turning.flag (nd : (z.links.map (·.1)).Nodup) (V : Response G × (Stand G × τ) × Bool → ℝ≥0∞) :
    avg (redrawn C (Used C z.s) z.links) (fun L => avg ((H false (linked z L, t)).map fun r => (r.1, r.2, b || decide ((linked z L).Spoils r.2.1))) V) =
      avg ((H true (z, t)).map fun r => (r.1, r.2, b || decide (z.Spoils r.2.1))) fun y =>
        avg (redrawn C (Used C y.2.1.1.s) y.2.1.1.links) fun L => V (y.1, (linked y.2.1.1 L, y.2.1.2), y.2.2) := by
  simp only [avg_map]
  exact h.late nd fun r => V (r.1, r.2, b || decide (z.Spoils r.2.1))
end
theorem step_links (nd : (z.links.map (·.1)).Nodup) (ok : ∀ j, x = .fall j → z.May j → j ∈ C) (V : x.Reply × (Stand G × τ) × Bool → ℝ≥0∞) :
    avg (redrawn C (Used C z.s) z.links) (fun L => avg (flagged (K.eager g C) x ((linked z L, t), b)) V) =
      avg (flagged (K.host g C) x ((z, t), b)) (smear C V) := by
  by_cases long : Rounded x
  · match x with
    | .move (.online (.fastSign c ts msg v)) => exact (brief_turning c ts msg v).flag nd V
    | .move (.online (.fastNext c r v)) => exact (onward_turning c r v).flag nd V
  · rw [avg_congr_on (F' := fun L => avg (K.host g C x (z, t)) fun y => V (y.1, (linked y.2.1 L, y.2.2), b || decide (z.Spoils y.2.1))) fun L hL => ?_,
      mean_swap, flagged, avg_map]
    · refine avg_congr_on fun y hy => ?_
      obtain ⟨e, e'⟩ := (host_plain (P := fun _ => True) (L := []) long).2.1 y hy
      simp only [smear, comp, used_congr e', e]
    · obtain ⟨e, -, e'⟩ := host_plain (K := K) (g := g) (t := t) (z := z) (P := Used C z.s) (L := L) long
      rw [flagged, avg_map, e]
      erw [e' ok (redrawn_akin _ _ hL)]
      rw [avg_map]
      rfl
theorem host_keys (nd : (z.links.map (·.1)).Nodup) : ∀ y ∈ (K.host g C x (z, t)).support, (y.2.1.links.map (·.1)).Nodup := by
  intro y hy
  by_cases long : Rounded x
  · match x with
    | .move (.online (.fastSign c ts msg v)) => exact ((brief_turning c ts msg v).mem (late := true) hy).2.2 nd
    | .move (.online (.fastNext c r v)) => exact ((onward_turning c r v).mem (late := true) hy).2.2 nd
  · exact ((host_plain (P := fun _ => True) (L := []) long).2.1 y hy).1 ▸ nd
theorem eager_grows (x : Act G) {z : Stand G × τ} : ∀ y ∈ (K.eager g C x z).support, z.1.fallen ⊆ y.2.1.fallen := by
  intro y hy
  by_cases long : Rounded x
  · match x with
    | .move (.online (.fastSign c ts msg v)) =>
      exact (congrArg List.toFinset ((brief_turning (z := z.1) c ts msg v).mem (late := false) (t := z.2) hy).1).ge
    | .move (.online (.fastNext c r v)) =>
      exact (congrArg List.toFinset ((onward_turning (z := z.1) c r v).mem (late := false) (t := z.2) hy).1).ge
  · rw [(host_plain (z := z.1) (t := z.2) (P := fun _ => True) (L := []) long).1] at hy
    exact (host_grows x y hy).1
section
variable {α : Type} (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
  (hp : ∀ o (z : Stand G) l t, pay o ({ z with links := l }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α)
include h0 hp
theorem links_val : ∀ (z : Stand G) t b, (z.links.map (·.1)).Nodup →
    avg (redrawn C (Used C z.s) z.links) (fun L => val (flagged (K.eager g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((linked z L, t), b)) =
      val (flagged (K.host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((z, t), b) := by
  induction A with
  | ret o =>
    intro z t b _
    simp only [val_ret, hp, avg_const]
  | draw q k ih =>
    intro z t b hz
    simp only [val_draw]
    rw [mean_swap]
    exact avg_congr_on fun y _ => ih y z t b hz
  | ask x k ih =>
    intro z t b hz
    simp only [val_ask]
    by_cases ok : ∀ j, x = .fall j → z.May j → j ∈ C
    · rw [step_links hz ok]
      refine avg_congr_on fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ih _ _ _ _ (host_keys hz v hv)
    · simp only [not_forall] at ok
      obtain ⟨j, rfl, may, hj⟩ := ok
      have out (z' : Stand G) (e : z'.falls = z.falls) {v} (hv : v ∈ (K.host g C (.fall j) (z', t)).support) : ¬ v.2.1.fallen ⊆ C := by
        rw [host_fall hv, if_pos (show z'.May j by unfold Stand.May Stand.fallen; rw [e]; exact may)]
        exact fun s => hj (s (by rw [Stand.fallen_without]; exact mem_insert_self _ _))
      rw [avg_congr_on (F' := fun _ => 0) fun L _ => ?_, avg_const, avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
      · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact val_out pay h0 (fun x z y hy => (host_grows x y hy).1) _ _ (out z rfl hv)
      · rw [avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact val_out pay h0 (fun x z y hy => eager_grows x y hy) _ _ (out (linked z L) rfl hv)
end
/-- The late draw does not change the value of a payoff that reads no stream for pads and is 0 unless the final set is C. -/
theorem eager_eq_host {α : Type} (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
    (hp : ∀ o (z : Stand G) l t, pay o ({ z with links := l }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α) (t : τ) :
    val (flagged (K.eager g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) =
      val (flagged (K.host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  rw [← links_val pay h0 hp A .init t false List.nodup_nil]
  exact (avg_pure [] fun L => val (flagged (K.eager g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((linked .init L, t), false)).symm
end MoulinHelped.Adaptive.Wrap
