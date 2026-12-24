import Refine.FrazilLarge.Proof.Joined.Plans.Base
/-! # The calls of the builder -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
variable {c : Program} {j u k : ℕ} {ρ : Ring} {s : Shape} {w : Wire} [W : Fact Words64] (h : St c j) (hj : j + u < 262144)
include h hj

theorem source (a : Admits c.plan.terms.slots.val ρ s) (k0 : 0 < k) (hc : 2 * (k + 1) ≤ 65536 * u) :
    Does (Script.source ρ s k) c (j + u) fun d w => Has d.plan w ρ k s := by
  have v : (word k).val = k := word_val (by omega)
  refine h.call (.source ρ s k) hc hj (fun m => ?_) rfl ?_ (has_new (P := withWords c.plan _ k) (by have := h.facts.2.1; simp; omega) h.tests (by omega))
  · have := (((Build.calls_holds W.out).2 c).2.2.2.1 ρ s (word k)).1
    rw [v] at this; exact this m
  · simp only [Call.next, Build.source, Build.bind_run, Build.plan_run, Build.rule_run, Build.takeWords_run, Build.addNode_run,
      Build.ruled_refused]
    exact ⟨⟨h.1, a⟩, k0⟩
theorem given (a : Admits c.plan.terms.slots.val ρ s ∧ ρ ≠ .Huge) (k0 : 0 < k) (hc : k + 1 ≤ 65536 * u) :
    Does (Script.given ρ s k) c (j + u) fun d w => Has d.plan w ρ k s := by
  have v : (word k).val = k := word_val (by omega)
  have e : Build.given ρ s k c = _ := node_run a k0 _ _
  refine h.node (.given ρ s k) hc hj e rfl (by omega) (fun m => ?_)
  have := (((Build.calls_holds W.out).2 c).2.2.2.1 ρ s (word k)).2.1
  rw [v] at this; exact this m
theorem chosen (a : Laned' s) (two : 1 < c.plan.terms.slots.val) (hρ : ρ ≠ .Huge) (k0 : 0 < k) (hc : k + 1 ≤ 65536 * u) :
    Does (Script.chosen ρ s k) c (j + u) fun d w => Has d.plan w ρ k s := by
  have v : (word k).val = k := word_val (by omega)
  have e : Build.chosen ρ s k 1#usize c = _ := node_run ⟨a, by simp, two, hρ⟩ k0 _ _
  refine h.node (.chosen ρ s k 1#usize) hc hj e rfl (by omega) (fun m => ?_)
  have := (((Build.calls_holds W.out).2 c).2.2.2.1 ρ s (word k)).2.2 1#usize
  rw [v] at this; exact this m
theorem sum {l : List (Wire × ℕ)} (a : ℕ) (hl : l ≠ []) (hw : ∀ x ∈ l, Has c.plan x.1 ρ k s) (hs : Laned' s) (hρ : ρ ≠ .Q)
    (hc : k + l.length + 1 ≤ 65536 * u) : Does (Script.sum l a) c (j + u) fun d w => Has d.plan w ρ k s := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
  have k0 := (h.count (hw x hx)).1
  have hw' : ∀ x ∈ l.map fun x => (x.1, Script.long x.2), Has c.plan x.1 ρ k s := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hw y hy
  have hl' : (l.map fun x => (x.1, Script.long x.2)) ≠ [] := by simpa using hl
  rw [← List.length_map fun x => (x.1, Script.long x.2)] at hc
  unfold Script.sum
  generalize (l.map fun x => (x.1, Script.long x.2)) = l' at hw' hl' hc
  have v : (slice l').val = l' := slice_val (by omega)
  obtain ⟨r, e⟩ := sum_run (a := Script.long a) hl' hw' hs hρ k0
  have e2 := (first_has (P := c.plan) (l := l'.map (·.1)) (by simpa using hl') fun w h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? h); exact hw' x hx).2.1
  refine h.node (.sum l' (Script.long a)) (by simp only [Call.cost, e2]; exact hc) hj e rfl (by omega) (fun m => ?_)
  have := ((Build.calls_holds W.out).2 c).2.2.2.2.1 (slice l') (Script.long a)
  rw [v] at this; exact this m
theorem part {n a : ℕ} (hw : Has c.plan w ρ n s) (k0 : 0 < k) (hk : a + k ≤ n) (hc : k + 1 ≤ 65536 * u) :
    Does (Script.part w a k) c (j + u) fun d w => Has d.plan w ρ k s := by
  have := h.count hw
  have v : (word k).val = k := word_val (by omega)
  have e : Build.part w (word a) k c = _ := node_run ⟨hw.1, by rw [word_val (by omega)]; exact hk.trans hw.2.2.1.ge⟩ k0 _ _
  simp only [hw.2.1, hw.2.2.2] at e
  refine h.node (.part w (word a) k) hc hj e rfl (by omega) (fun m => ?_)
  have := ((Build.calls_holds W.out).2 c).2.2.2.2.2.1 w (word a) (word k)
  rw [v] at this; exact this m
theorem join {l : List Wire} {n : List ℕ} (hl : l ≠ []) (hw : List.Forall₂ (Has c.plan · ρ · s) l n) (hk : n.sum = k)
    (hc : k + l.length + 1 ≤ 65536 * u) : Does (Script.join l) c (j + u) fun d w => Has d.plan w ρ k s := by
  have v : (slice l).val = l := slice_val (by omega)
  have all : ∀ w ∈ l, Has c.plan w ρ (countAt c.plan w) s := Frazil.Joined.Depth.left_of hw fun _ _ a => a.2.2.1.symm ▸ a
  have cnt : l.map (countAt c.plan) = n := by
    clear * - hw
    induction hw with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, ih, a.2.2.1]
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have a := all x (by simp)
  have k0 : 0 < k := by have := (h.count a).1; rw [← hk, ← cnt]; simp; omega
  obtain ⟨r, e⟩ : ∃ r, Build.join (x :: l') c = (word c.plan.nodes.val.length, { c with plan := withNode c.plan ⟨ρ, word k, s, .Join (vec (x :: l')), r⟩ }) := by
    have e1 : (firstOf c.plan (x :: l')).ring = ρ := a.2.1
    have e2 : (firstOf c.plan (x :: l')).shape = s := a.2.2.2
    simp only [Build.join, Build.bind_run, Build.plan_run, Build.rule_run, e1, e2, cnt, hk]
    exact ⟨_, node_run (p := _ ∧ _) ⟨hl, fun w a => ⟨(all w a).1, (all w a).raw⟩⟩ k0 _ _⟩
  refine h.node (.join (x :: l')) (by simp only [Call.cost, cnt, hk]; exact hc) hj e rfl (by omega) (fun m => ?_)
  have := ((Build.calls_holds W.out).2 c).2.2.2.2.2.2.1 (slice (x :: l'))
  rw [v] at this; exact this m
theorem pick {n : ℕ} {l : List (ℕ × Bool)} (hw : Has c.plan w ρ n s) (hs : Laned' s) (hl : ∀ x ∈ l, x.1 < n) (hk : l.length = k) (k0 : 0 < k)
    (hc : k + 1 ≤ 65536 * u) : Does (Script.pick w l) c (j + u) fun d w => Has d.plan w ρ k s := by
  have := h.count hw
  have v : (vec (l.map fun x => (word x.1, x.2))).val = _ := vec_val (by simp; omega)
  have len : (vec (l.map fun x => (word x.1, x.2))).val.length = k := by rw [v]; simpa
  have e : Build.pick w (vec (l.map fun x => (word x.1, x.2))) c = _ := node_run ⟨hw.1, hw.2.2.2.symm ▸ hs, fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (v ▸ hx)
    have := hl y hy
    rw [word_val (by omega)]; exact this.trans_eq hw.2.2.1.symm⟩ (len ▸ k0) _ _
  simp only [hw.2.1, hw.2.2.2, len] at e
  exact h.node (.pick w _) (by simp only [Call.cost, len]; exact hc) hj e rfl (by omega) (((Build.calls_holds W.out).2 c).2.2.2.2.2.2.2.1 w _)

end Refine.FrazilLarge.Plans
