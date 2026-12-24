import Moulin.Proof.Chain.OneLate
import MoulinMajority.Proof.AllKeys.EndBase
open Common Moulin.Proof Moulin.Proof.OneKey
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal

structure Fit (l : List KeyState) (js : List ℕ) (ks : List Kept) (cov : Cover) (ss : List Seen) : Prop where
  len : ss.length = l.length
  range : ∀ h ∈ l, InRange h.s
  bare : ∀ h ∈ l, h.tries = ⟨[], []⟩
  shown : ∀ h ∈ l, h.shown = none → h.live = none
  seen : ∀ (κ : ℕ) (h : KeyState) (x : Seen), l[κ]? = some h → ss[κ]? = some x → x.cls = h.cls ∧ x.live = h.live ∧
    ∀ ω ∈ omega0 h, x.rho = rhoOf ω
  fresh : ∀ x ∈ ss, x.live = none → x.attempts = ⟨[], []⟩
  joined : ∀ κ : ℕ, κ ∈ js ↔ ∃ h ∈ l[κ]?, h.live ≠ none
  nodup : js.Nodup
  klen : ks.length = js.length
  kept : ∀ (j : ℕ) (k : Kept), ks[j]? = some k → ∃ (κ : ℕ) (h : KeyState) (x : Seen), js[j]? = some κ ∧ l[κ]? = some h ∧ ss[κ]? = some x ∧ k.cls = h.cls ∧
    k.s = h.s ∧ k.tries = x.attempts ∧ h.live = some (k.pk, k.T)
  blocks : (ss.map (·.attempts.blocks.length)).sum = (ks.map (·.tries.blocks.length)).sum
  mus : (ss.map (·.attempts.mus.length)).sum = (ks.map (·.tries.mus.length)).sum
  cells : Written cov (musOf (ks.map Kept.tries))
theorem fit_nil : Fit [] [] [] (fun _ => none) [] where
  len := rfl
  range := nofun
  bare := nofun
  shown := nofun
  seen := by simp
  fresh := nofun
  joined := by simp
  nodup := .nil
  klen := rfl
  kept := by simp
  blocks := rfl
  mus := rfl
  cells := fun _ h => (h rfl).elim
variable {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
theorem Fit.lt (h : Fit l js ks cov ss) {κ : ℕ} {x : Seen} (hx : ss[κ]? = some x) : κ < l.length :=
  h.len ▸ (List.getElem?_eq_some_iff.1 hx).1
theorem fit_key (h : Fit l js ks cov ss) (cls : Moulin.Proof.Class) {s : Pair} (hs : InRange s) :
    Fit (l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) js ks cov (ss ++ [⟨cls, 0, none, ⟨[], []⟩⟩]) where
  len := by simp [h.len]
  range k hk := (List.mem_append.1 hk).elim (h.range k) fun e => by rw [List.mem_singleton.1 e]; exact hs
  bare k hk := (List.mem_append.1 hk).elim (h.bare k) fun e => by rw [List.mem_singleton.1 e]
  shown k hk := (List.mem_append.1 hk).elim (h.shown k) fun e => by rw [List.mem_singleton.1 e]; exact fun _ => rfl
  seen κ k x hk hx := by
    by_cases c : κ < l.length
    · rw [List.getElem?_append_left c] at hk
      rw [List.getElem?_append_left (h.len ▸ c)] at hx
      exact h.seen κ k x hk hx
    · rw [List.getElem?_append_right (by omega)] at hk
      rw [List.getElem?_append_right (by rw [h.len]; omega), h.len] at hx
      rcases e : κ - l.length with _ | i
      · simp only [e, List.getElem?_cons_zero, Option.some.injEq] at hk hx
        subst hk hx
        exact ⟨rfl, rfl, by simp [omega0]⟩
      · simp [e] at hk
  fresh := by
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl) e
    exacts [h.fresh x hx e, rfl]
  joined κ := by
    rw [h.joined κ]
    by_cases c : κ < l.length
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by omega : l.length ≤ κ), List.getElem?_append_right (by omega)]
      rcases e : κ - l.length with _ | i <;> simp
  nodup := h.nodup
  klen := h.klen
  kept j k hk := by
    obtain ⟨κ, k', x, a, b, c, d⟩ := h.kept j k hk
    have lt := (List.getElem?_eq_some_iff.1 b).1
    exact ⟨κ, k', x, a, by rw [List.getElem?_append_left lt, b], by rw [List.getElem?_append_left (h.len ▸ lt), c], d⟩
  blocks := by simp [h.blocks]
  mus := by simp [h.mus]
  cells := h.cells
theorem Fit.get (h : Fit l js ks cov ss) {κ : ℕ} {k : KeyState} (hk : l[κ]? = some k) : ∃ x, ss[κ]? = some x :=
  ⟨_, List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 hk).1)⟩
theorem map_same {β : Type} (f : Seen → β) {ss ss' : List Seen} {κ : ℕ} {x x' : Seen} (hx : ss[κ]? = some x)
    (hx' : ss'[κ]? = some x') (e : f x' = f x) (ne : ∀ i, i ≠ κ → ss'[i]? = ss[i]?) :
    ss'.map f = ss.map f := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  by_cases c : i = κ
  · subst c; rw [hx, hx']; simp [e]
  · rw [ne i c]
theorem fit_set (h : Fit l js ks cov ss) {κ : ℕ} {k k' : KeyState} (hk : l[κ]? = some k)
    (ec : k'.cls = k.cls) (es : k'.s = k.s) (el : k'.live = k.live) (et : k'.tries = k.tries)
    (esh : k'.shown = none → k'.live = none) {ss' : List Seen} (len : ss'.length = ss.length)
    (ne : ∀ i, i ≠ κ → ss'[i]? = ss[i]?) (hx : ∀ x, ss[κ]? = some x → ∃ x', ss'[κ]? = some x' ∧ x'.cls = x.cls ∧
      x'.live = x.live ∧ x'.attempts = x.attempts ∧ ∀ ω ∈ omega0 k', x'.rho = rhoOf ω) :
    Fit (l.set κ k') js ks cov ss' := by
  have lt : κ < l.length := (List.getElem?_eq_some_iff.1 hk).1
  have hmem : k ∈ l := List.mem_of_getElem? hk
  obtain ⟨x, hxs⟩ := h.get hk
  obtain ⟨x', hx', c1, c2, c3, c4⟩ := hx x hxs
  have al (i : ℕ) : (l.set κ k')[i]? = if i = κ then some k' else l[i]? := by
    by_cases c : i = κ
    · subst c; rw [if_pos rfl, List.getElem?_set_self lt]
    · rw [if_neg c, List.getElem?_set_ne (Ne.symm c)]
  have at' (i : ℕ) : ss'[i]? = if i = κ then some x' else ss[i]? := by
    by_cases c : i = κ
    · subst c; simp [hx']
    · simp [c, ne i c]
  have sk := h.seen κ k x hk hxs
  refine ⟨by simp [len, h.len], ?_, ?_, ?_, ?_, ?_, ?_, h.nodup, h.klen, ?_, ?_, ?_, h.cells⟩
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.range k0 e, es ▸ h.range k hmem]
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.bare k0 e, et ▸ h.bare k hmem]
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.shown k0 e, esh]
  · intro i k0 x0 hk0 hx0
    rw [al] at hk0; rw [at'] at hx0
    split_ifs at hk0 hx0 with c
    · cases hk0; cases hx0
      exact ⟨c1.trans (sk.1.trans ec.symm), c2.trans (sk.2.1.trans el.symm), c4⟩
    · exact h.seen i k0 x0 hk0 hx0
  · intro x0 hx0 e
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx0
    rw [at'] at hi
    split_ifs at hi
    · cases hi; rw [c3]; exact h.fresh x (List.mem_of_getElem? hxs) (c2 ▸ e)
    · exact h.fresh x0 (List.mem_of_getElem? hi) e
  · intro i
    rw [h.joined i, al]
    split_ifs with c
    · subst c; simp [hk, el]
    · rfl
  · intro j k0 hk0
    obtain ⟨i, h0, x0, a, b, d, e⟩ := h.kept j k0 hk0
    by_cases c : i = κ
    · subst c
      obtain rfl : h0 = k := Option.some.inj (b.symm.trans hk)
      obtain rfl : x0 = x := Option.some.inj (d.symm.trans hxs)
      exact ⟨i, k', x', a, by simp [al], hx', e.1.trans ec.symm, e.2.1.trans es.symm, e.2.2.1.trans c3.symm,
        el.trans e.2.2.2⟩
    · exact ⟨i, h0, x0, a, by simp [al, c, b], by simp [at', c, d], e⟩
  · rw [← h.blocks, map_same _ hxs hx' (by simp [c3]) ne]
  · rw [← h.mus, map_same _ hxs hx' (by simp [c3]) ne]
theorem written_mono {cov : Cover} {mus mus' : List Bytes} (h : Written cov mus) (e : ∀ mu ∈ mus, mu ∈ mus') :
    Written cov mus' := fun y hy => let ⟨mu, a, b⟩ := h y hy; ⟨mu, e mu a, b⟩
theorem fit_join (h : Fit l js ks cov ss) {κ : ℕ} {k : KeyState} (hk : l[κ]? = some k) (hsh : k.shown = none)
    {x : Seen} (hx : ss[κ]? = some x) (sh : Moulin.Proof.Quotient × Vec 6 Moulin.Fp) {ω : Omega} (hω : omega0 k = some ω) (A : Mat) :
    Fit (l.set κ { k with shown := some sh, live := some (⟨rhoOf ω, A, high (Common.image A k.s)⟩, Common.image A k.s) }) (js ++ [κ])
      (ks ++ [⟨k.cls, rhoOf ω, A, k.s, ⟨[], []⟩⟩]) cov
      (ss.set κ { x with live := some (⟨rhoOf ω, A, high (Common.image A k.s)⟩, Common.image A k.s) }) := by
  have lt : κ < l.length := (List.getElem?_eq_some_iff.1 hk).1
  have hmem : k ∈ l := List.mem_of_getElem? hk
  have dead : k.live = none := h.shown k hmem hsh
  have sk := h.seen κ k x hk hx
  have out : κ ∉ js := fun m => by
    obtain ⟨k0, e, n⟩ := (h.joined κ).1 m
    obtain rfl : k0 = k := Option.some.inj (e.symm.trans hk)
    exact n dead
  have tx : x.attempts = ⟨[], []⟩ := h.fresh x (List.mem_of_getElem? hx) (sk.2.1.trans dead)
  have al (i : ℕ) {k' : KeyState} : (l.set κ k')[i]? = if i = κ then some k' else l[i]? := by
    by_cases c : i = κ
    · subst c; rw [if_pos rfl, List.getElem?_set_self lt]
    · rw [if_neg c, List.getElem?_set_ne (Ne.symm c)]
  have as (i : ℕ) {x' : Seen} : (ss.set κ x')[i]? = if i = κ then some x' else ss[i]? := by
    by_cases c : i = κ
    · subst c; rw [if_pos rfl, List.getElem?_set_self (h.len ▸ lt)]
    · rw [if_neg c, List.getElem?_set_ne (Ne.symm c)]
  have hs := List.getElem?_set_self (a := { x with live := some (⟨rhoOf ω, A, high (Common.image A k.s)⟩, Common.image A k.s) }) (h.len ▸ lt)
  refine ⟨by simp [h.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [h.klen], ?_, ?_, ?_, ?_⟩
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.range k0 e, h.range k hmem]
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.bare k0 e, h.bare k hmem]
  · intro k0 hk0
    rcases List.mem_or_eq_of_mem_set hk0 with e | rfl
    exacts [h.shown k0 e, nofun]
  · intro i k0 x0 hk0 hx0
    rw [al] at hk0; rw [as] at hx0
    split_ifs at hk0 hx0 with c
    · cases hk0; cases hx0
      exact ⟨sk.1, rfl, fun ω' e => sk.2.2 ω' e⟩
    · exact h.seen i k0 x0 hk0 hx0
  · intro x0 hx0 e
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx0
    rw [as] at hi
    split_ifs at hi
    · cases hi; cases e
    · exact h.fresh x0 (List.mem_of_getElem? hi) e
  · intro i
    rw [List.mem_append, List.mem_singleton, h.joined i, al]
    split_ifs with c
    · subst c; simp
    · simp [c]
  · exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact out ha⟩
  · intro j k0 hk0
    by_cases c : j < ks.length
    · rw [List.getElem?_append_left c] at hk0
      obtain ⟨i, h0, x0, a, b, d, e⟩ := h.kept j k0 hk0
      have ne : i ≠ κ := fun e' => out (e' ▸ List.mem_of_getElem? a)
      exact ⟨i, h0, x0, by rw [List.getElem?_append_left (h.klen ▸ c), a], by rw [al, if_neg ne, b],
        by rw [as, if_neg ne, d], e⟩
    · rw [List.getElem?_append_right (by omega)] at hk0
      obtain ⟨e, rfl⟩ : j - ks.length = 0 ∧ _ := by
        rcases e : j - ks.length with _ | i
        · simp [e] at hk0; exact ⟨rfl, hk0.symm⟩
        · simp [e] at hk0
      have hj : j = js.length := by rw [← h.klen]; omega
      subst hj
      exact ⟨κ, _, _, List.getElem?_concat_length, (al κ).trans (if_pos rfl), (as κ).trans (if_pos rfl), rfl, rfl, tx.symm, rfl⟩
  · rw [map_same _ hx hs rfl fun i c => List.getElem?_set_ne (Ne.symm c), h.blocks]
    simp
  · rw [map_same _ hx hs rfl fun i c => List.getElem?_set_ne (Ne.symm c), h.mus]
    simp
  · exact written_mono h.cells fun mu m => by simp only [musOf, List.map_append, List.flatMap_append]; exact List.mem_append_left _ m
end MoulinMajority.AllKeys.End
