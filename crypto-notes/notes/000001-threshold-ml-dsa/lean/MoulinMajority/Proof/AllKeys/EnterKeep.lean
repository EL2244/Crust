import MoulinMajority.Proof.AllKeys.EnterRel
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)

namespace Fits
variable {l : List KeyState} {js : List ℕ} {ks : List Kept} (h : Fits l (l.map AllKeys.untried) js false ks fun _ => none)
include h
omit h in
theorem get_set {α : Type} {l : List α} {κ : ℕ} {a b : α} (e : l[κ]? = some a) : (l.set κ b)[κ]? = some b := by
  rw [List.getElem?_set, if_pos rfl, if_pos (List.getElem?_eq_some_iff.1 e).1]
omit h in
theorem get_set_ne {α : Type} {l : List α} {κ κ' : ℕ} {b : α} (n : κ ≠ κ') : (l.set κ b)[κ']? = l[κ']? := by
  rw [List.getElem?_set, if_neg n]
theorem add (cls : Moulin.Proof.Class) {s : Pair} (hs : InRange s) :
    let l₁ := l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]; Fits l₁ (l₁.map AllKeys.untried) js false ks fun _ => none := by
  refine ⟨rfl, rfl, rfl, h.nodup, h.len, fun i κ kk e e' => ?_, fun κ k e m => ?_, fun k m => ?_, fun k m => ?_⟩
  · obtain ⟨k, hk, hm⟩ := h.joined i κ kk e e'
    exact ⟨k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1).trans hk, hm⟩
  · by_cases lt : κ < l.length
    · exact h.rest κ k ((List.getElem?_append_left lt).symm.trans e) m
    · rw [List.getElem?_append_right (not_lt.1 lt)] at e
      obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 e
      simp
  · rcases List.mem_append.1 m with m | m
    · exact h.range k m
    · rw [List.mem_singleton.1 m]; exact hs
  · rcases List.mem_append.1 m with m | m
    · exact h.shown k m
    · rw [List.mem_singleton.1 m]; simp
theorem set {κ : ℕ} {k k' : KeyState} (hk : l[κ]? = some k) (hcls : k'.cls = k.cls) (hs : k'.s = k.s)
    (ht : k'.tries = k.tries) (hl : κ ∈ js → k'.live = k.live) (hl' : κ ∉ js → k'.live = none)
    (hsh : k'.live.isSome → k'.shown.isSome) :
    let l₁ := l.set κ k'; Fits l₁ (l₁.map AllKeys.untried) js false ks fun _ => none := by
  refine ⟨rfl, rfl, rfl, h.nodup, h.len, fun i κ' kk e e' => ?_, fun κ' k'' e m => ?_, fun k'' m => ?_, fun k'' m => ?_⟩
  · obtain ⟨k'', hk'', hm⟩ := h.joined i κ' kk e e'
    by_cases n : κ = κ'
    · subst n
      rw [hk] at hk''; cases hk''
      exact ⟨k', get_set hk, ⟨hcls.trans hm.cls, hs.trans hm.s, (hl (List.mem_of_getElem? e)).trans hm.live,
        ht.trans hm.tries, hm.good⟩⟩
    · exact ⟨k'', (get_set_ne n).trans hk'', hm⟩
  · by_cases n : κ = κ'
    · subst n
      rw [get_set hk] at e; cases e
      exact ⟨hl' m, ht.trans (h.rest κ k hk m).2⟩
    · exact h.rest κ' k'' ((get_set_ne n).symm.trans e) m
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.range _ m
    · rw [hs]; exact h.range _ (List.mem_of_getElem? hk)
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.shown _ m
    · exact hsh
theorem tries {κ : ℕ} {k : KeyState} {kk : Kept} (m : κ ∈ js) (hk : l[κ]? = some k) (hkk : ks[js.idxOf κ]? = some kk)
    (hm : Matches k kk) (t : Attempts) :
    Fits (l.set κ { k with tries := t }) (l.map AllKeys.untried) js false (ks.set (js.idxOf κ) { kk with tries := t })
      fun _ => none := by
  have hi := List.getElem?_idxOf m
  have ne {i κ' : ℕ} (e : js[i]? = some κ') (n : i ≠ js.idxOf κ) : κ ≠ κ' := by
    rintro rfl
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    exact n (e ▸ (h.nodup.idxOf_getElem i lt).symm)
  refine ⟨?_, rfl, rfl, h.nodup, by rw [List.length_set, h.len], fun i κ' kk' e e' => ?_, fun κ' k'' e n => ?_,
    fun k'' m' => ?_, fun k'' m' => ?_⟩
  · refine List.ext_getElem? fun j => ?_
    rw [List.map_set, List.getElem?_set]
    split_ifs with a b
    · subst a; rw [List.getElem?_map, hk]; rfl
    · subst a; exact (b (by simpa using (List.getElem?_eq_some_iff.1 hk).1)).elim
    · rfl
  · by_cases n : i = js.idxOf κ
    · subst n
      rw [hi] at e; cases e
      rw [get_set hkk] at e'; cases e'
      exact ⟨_, get_set hk, ⟨hm.cls, hm.s, hm.live, rfl, hm.good⟩⟩
    · rw [get_set_ne (Ne.symm n)] at e'
      obtain ⟨k'', hk'', hm'⟩ := h.joined i κ' kk' e e'
      exact ⟨k'', (get_set_ne (ne e n)).trans hk'', hm'⟩
  · have : κ ≠ κ' := fun e => n (e ▸ m)
    exact h.rest κ' k'' ((get_set_ne this).symm.trans e) n
  · rcases List.mem_or_eq_of_mem_set m' with m' | rfl
    · exact h.range _ m'
    · exact h.range k (List.mem_of_getElem? hk)
  · rcases List.mem_or_eq_of_mem_set m' with m' | rfl
    · exact h.shown _ m'
    · exact h.shown k (List.mem_of_getElem? hk)
theorem join {κ : ℕ} {k k' : KeyState} {kk : Kept} (hk : l[κ]? = some k) (n : κ ∉ js) (hcls : k'.cls = k.cls)
    (hs : k'.s = k.s) (ht : k'.tries = k.tries) (hl : k'.live = some (kk.pk, kk.T)) (hsh : k'.shown.isSome)
    (hkc : kk.cls = k.cls) (hks : kk.s = k.s) (hkt : kk.tries = ⟨[], []⟩) (good : Good kk.cls kk.A) :
    let l₁ := l.set κ k'; Fits l₁ (l₁.map AllKeys.untried) (js ++ [κ]) false (ks ++ [kk]) fun _ => none := by
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  refine ⟨rfl, rfl, rfl, ?_, by simp [h.len], fun i κ' kk' e e' => ?_, fun κ' k'' e m => ?_, fun k'' m => ?_,
    fun k'' m => ?_⟩
  · rw [← List.concat_eq_append]; exact h.nodup.concat n
  · by_cases li : i < js.length
    · rw [List.getElem?_append_left li] at e
      rw [List.getElem?_append_left (h.len ▸ li)] at e'
      obtain ⟨k'', hk'', hm⟩ := h.joined i κ' kk' e e'
      have : κ ≠ κ' := fun c => n (c ▸ List.mem_of_getElem? e)
      exact ⟨k'', (get_set_ne this).trans hk'', hm⟩
    · rw [List.getElem?_append_right (not_lt.1 li)] at e
      rw [List.getElem?_append_right (h.len ▸ not_lt.1 li)] at e'
      have hj : i - js.length = 0 := by
        by_contra c; rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
      have hj' : i - ks.length = 0 := by rw [← h.len]; exact hj
      rw [hj] at e; rw [hj'] at e'
      obtain rfl : κ = κ' := Option.some.inj e
      obtain rfl : kk = kk' := Option.some.inj e'
      refine ⟨k', get_set hk, ⟨?_, ?_, ?_, ?_, good⟩⟩
      · simp [hcls, hkc]
      · simp [hs, hks]
      · simpa using hl
      · simp [ht, (h.rest κ k hk n).2, hkt]
  · have m' : κ' ∉ js := fun c => m (List.mem_append_left _ c)
    have : κ ≠ κ' := fun c => m (c ▸ List.mem_append_right _ (List.mem_singleton_self _))
    exact h.rest κ' k'' ((get_set_ne this).symm.trans e) m'
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.range _ m
    · rw [hs]; exact h.range _ (List.mem_of_getElem? hk)
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.shown _ m
    · exact fun _ => hsh
end Fits
end MoulinMajority.AllKeys
