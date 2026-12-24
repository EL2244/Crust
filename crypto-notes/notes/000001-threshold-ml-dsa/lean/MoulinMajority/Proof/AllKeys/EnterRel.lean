import MoulinMajority.Proof.AllKeys.EnterBase
import MoulinMajority.Proof.AllKeys.Plan
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
variable (C : Caps)

structure Matches (k : KeyState) (kk : Kept) : Prop where
  cls : k.cls = kk.cls
  s : k.s = kk.s
  live : k.live = some (kk.pk, kk.T)
  tries : k.tries = kk.tries
  good : Good kk.cls kk.A
structure Fits (l l' : List KeyState) (js : List ℕ) (bad : Bool) (ks : List Kept) (cov : Cover) : Prop where
  untried : l' = l.map untried
  ok : bad = false
  cover : cov = fun _ => none
  nodup : js.Nodup
  len : js.length = ks.length
  joined : ∀ (i κ : ℕ) (kk : Kept), js[i]? = some κ → ks[i]? = some kk → ∃ k, l[κ]? = some k ∧ Matches k kk
  rest : ∀ (κ : ℕ) (k : KeyState), l[κ]? = some k → κ ∉ js → k.live = none ∧ k.tries = ⟨[], []⟩
  range : ∀ k ∈ l, InRange k.s
  shown : ∀ k ∈ l, k.live.isSome → k.shown.isSome
def Rel (l : List KeyState) (t : (List KeyState × List ℕ × Bool) × Store) : Prop :=
  Fits l t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
def Lost (l : List KeyState) : Prop := ∃ (κ : ℕ) (k : KeyState) (x : PK × Vec 6 Fq), l[κ]? = some k ∧ k.shown.isSome ∧ k.live = some x ∧ ¬ Good k.cls x.1.A

theorem sum_erase' {α : Type} {l : List α} {i : ℕ} {a : α} (F : α → ℕ) (e : l[i]? = some a) :
    ((l.eraseIdx i).map F).sum + F a = (l.map F).sum := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact sum_erase l F lt

namespace Fits
variable {l l' : List KeyState} {js : List ℕ} {bad : Bool} {ks : List Kept} {cov : Cover}
  (h : Fits l l' js bad ks cov)
include h
theorem js_of {i : ℕ} {kk : Kept} (e : ks[i]? = some kk) : ∃ κ, js[i]? = some κ :=
  ⟨_, List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
theorem ks_of {i κ : ℕ} (e : js[i]? = some κ) : ∃ kk, ks[i]? = some kk :=
  ⟨_, List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
theorem at_of_mem {κ : ℕ} (m : κ ∈ js) : ∃ kk k, ks[js.idxOf κ]? = some kk ∧ l[κ]? = some k ∧ Matches k kk := by
  have hi := List.getElem?_idxOf m
  obtain ⟨kk, e⟩ := h.ks_of hi
  obtain ⟨k, hk, hm⟩ := h.joined _ _ _ hi e
  exact ⟨kk, k, e, hk, hm⟩
theorem sum_eq (f : Attempts → ℕ) (f0 : f ⟨[], []⟩ = 0) :
    (l.map fun k => f k.tries).sum = (ks.map fun k => f k.tries).sum := by
  have sub : js.toFinset ⊆ Finset.range l.length := fun κ m => by
    obtain ⟨kk, k, -, hk, -⟩ := h.at_of_mem (List.mem_toFinset.1 m)
    exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hk).1
  rw [sum_getD, ← sum_subset sub, List.sum_toFinset _ h.nodup]
  · congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    rcases e : js[i]? with _ | κ
    · rcases e' : ks[i]? with _ | kk
      · rfl
      · obtain ⟨κ, e''⟩ := h.js_of e'; rw [e] at e''; cases e''
    · obtain ⟨kk, e'⟩ := h.ks_of e
      obtain ⟨k, hk, hm⟩ := h.joined _ _ _ e e'
      simp [e', hk, hm.tries]
  · intro κ _ n
    rcases e : l[κ]? with _ | k
    · simp
    · simp [(h.rest _ _ e fun m => n (List.mem_toFinset.2 m)).2, f0]
theorem mem_mus (x : Bytes) : x ∈ musOf (l.map KeyState.tries) ↔ x ∈ musOf (ks.map Kept.tries) := by
  simp only [musOf, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
    obtain ⟨κ, e⟩ := List.mem_iff_getElem?.1 hk
    by_cases m : κ ∈ js
    · obtain ⟨kk, k', e', hk', hm⟩ := h.at_of_mem m
      rw [e] at hk'; cases hk'
      exact ⟨_, ⟨kk, List.mem_of_getElem? e', rfl⟩, hm.tries ▸ hx⟩
    · rw [(h.rest _ _ e m).2] at hx; simp at hx
  · rintro ⟨_, ⟨kk, hkk, rfl⟩, hx⟩
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hkk
    obtain ⟨κ, e'⟩ := h.js_of e
    obtain ⟨k, hk, hm⟩ := h.joined _ _ _ e' e
    exact ⟨_, ⟨k, List.mem_of_getElem? hk, rfl⟩, hm.tries.symm ▸ hx⟩
end Fits

section
variable {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (r : Row) (s : Pair) (pk : PK) (t : Attempts)
theorem use_shut_block (no : ℕ) (a : Fin 4 → Both Moulin.Fp) (hb : ¬ t.blocks.length < C.blocks) :
    use C H r s pk (.block no a) t = pure none := by
  simp only [use]; rw [if_neg fun c => hb c.2]
theorem use_shut_next1 (no : ℕ) (i : Fin 4) (m : Bytes) (W : Vec 6 Fq) (ho : ¬ t.mus.length < C.opens) :
    use C H r s pk (.commit no i m W) t = pure none := by
  simp only [use]; split
  · rw [if_neg ho]
  · rfl
end
end MoulinMajority.AllKeys
