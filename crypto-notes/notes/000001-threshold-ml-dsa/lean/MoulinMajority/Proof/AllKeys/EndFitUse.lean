import MoulinMajority.Proof.AllKeys.EndFit
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}

theorem sum_set' {γ : Type} (f : γ → ℕ) {l : List γ} {i : ℕ} (a : γ) {b : γ} (h : l[i]? = some b) :
    ((l.set i a).map f).sum + f b = (l.map f).sum + f a := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact sum_set f l i a lt
theorem nodup_at {js : List ℕ} (h : js.Nodup) {i j κ : ℕ} (hi : js[i]? = some κ) (hj : js[j]? = some κ) : i = j := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.1 hj
  rw [← h.idxOf_getElem i li, ← h.idxOf_getElem j lj, ei, ej]
theorem mus_set {j : ℕ} {k : Kept} (hk : ks[j]? = some k) {t' : Attempts} (sub : ∀ mu ∈ k.tries.mus, mu ∈ t'.mus) :
    (∀ mu ∈ musOf (ks.map Kept.tries), mu ∈ musOf ((ks.set j { k with tries := t' }).map Kept.tries)) ∧
      ∀ mu ∈ t'.mus, mu ∈ musOf ((ks.set j { k with tries := t' }).map Kept.tries) := by
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have new : { k with tries := t' } ∈ ks.set j { k with tries := t' } := List.mem_of_getElem? (List.getElem?_set_self lt)
  simp only [musOf, List.mem_flatMap, List.mem_map]
  refine ⟨?_, fun mu m => ⟨_, ⟨_, new, rfl⟩, m⟩⟩
  rintro mu ⟨_, ⟨k0, hk0, rfl⟩, m⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk0
  by_cases c : i = j
  · subst c
    obtain rfl : k0 = k := Option.some.inj (hi.symm.trans hk)
    exact ⟨_, ⟨_, new, rfl⟩, sub mu m⟩
  · exact ⟨_, ⟨k0, List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm c)).trans hi), rfl⟩, m⟩
theorem fit_use (h : Fit l js ks cov ss) {j κ : ℕ} {k : Kept} {x : Seen} (hj : js[j]? = some κ) (hk : ks[j]? = some k)
    (hx : ss[κ]? = some x) (hl : x.live ≠ none) {t' : Attempts} {cov' : Cover}
    (g : t'.mus = k.tries.mus ∧ cov' = cov ∨ ∃ mu r A wt o, mu.length = 64 ∧ t'.mus = mu :: k.tries.mus ∧
      cov' = cov.put (points r A mu wt) o) :
    Fit l js (ks.set j { k with tries := t' }) cov' (ss.set κ { x with attempts := t' }) := by
  obtain ⟨κ', h0, x0, a, b, d, e⟩ := h.kept j k hk
  obtain rfl : κ' = κ := Option.some.inj (a.symm.trans hj)
  obtain rfl : x0 = x := Option.some.inj (d.symm.trans hx)
  have ltx := (List.getElem?_eq_some_iff.1 hx).1
  have as (i : ℕ) : (ss.set κ' { x0 with attempts := t' })[i]? = if i = κ' then some { x0 with attempts := t' } else ss[i]? := by
    by_cases c : i = κ'
    · subst c; rw [if_pos rfl, List.getElem?_set_self ltx]
    · rw [if_neg c, List.getElem?_set_ne (Ne.symm c)]
  have sub : ∀ mu ∈ k.tries.mus, mu ∈ t'.mus := by
    rcases g with ⟨g, -⟩ | ⟨mu, -, -, -, -, -, g, -⟩ <;> rw [g] <;> intro mu' m
    exacts [m, List.mem_cons_of_mem _ m]
  obtain ⟨old, now⟩ := mus_set hk sub
  refine ⟨by simp [h.len], h.range, h.bare, h.shown, ?_, ?_, h.joined, h.nodup, by simp [h.klen], ?_, ?_, ?_, ?_⟩
  · intro i k0 x1 hk0 hx1
    rw [as] at hx1
    split_ifs at hx1 with c
    · subst c; cases hx1; exact h.seen i k0 x0 hk0 hx
    · exact h.seen i k0 x1 hk0 hx1
  · intro x1 hx1 e'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx1
    rw [as] at hi
    split_ifs at hi
    · cases hi; exact (hl e').elim
    · exact h.fresh x1 (List.mem_of_getElem? hi) e'
  · intro j0 k0 hk0
    by_cases c : j0 = j
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1] at hk0
      cases hk0
      exact ⟨κ', h0, _, a, b, (as κ').trans (if_pos rfl), e.1, e.2.1, rfl, e.2.2.2⟩
    · rw [List.getElem?_set_ne (Ne.symm c)] at hk0
      obtain ⟨κ0, h1, x1, a1, b1, d1, e1⟩ := h.kept j0 k0 hk0
      have ne : κ0 ≠ κ' := fun q => c (nodup_at h.nodup a1 (q ▸ a))
      exact ⟨κ0, h1, x1, a1, b1, (as κ0).trans (if_neg ne) ▸ d1, e1⟩
  · have u := sum_set' (fun y : Seen => y.attempts.blocks.length) { x0 with attempts := t' } hx
    have v := sum_set' (fun y : Kept => y.tries.blocks.length) { k with tries := t' } hk
    simp only [e.2.2.1] at v
    have := h.blocks
    dsimp only at u v ⊢
    omega
  · have u := sum_set' (fun y : Seen => y.attempts.mus.length) { x0 with attempts := t' } hx
    have v := sum_set' (fun y : Kept => y.tries.mus.length) { k with tries := t' } hk
    simp only [e.2.2.1] at v
    have := h.mus
    dsimp only at u v ⊢
    omega
  · rcases g with ⟨-, rfl⟩ | ⟨mu, r, A, wt, o, l64, m, rfl⟩
    · exact written_mono h.cells old
    · intro y hy
      rcases Chain.put_ne hy with c | ⟨i, rfl⟩
      · obtain ⟨mu', a', b'⟩ := h.cells y c; exact ⟨mu', old mu' a', b'⟩
      · exact ⟨mu, now mu (m ▸ List.mem_cons_self), l64, _, rfl⟩
end MoulinMajority.AllKeys.End
