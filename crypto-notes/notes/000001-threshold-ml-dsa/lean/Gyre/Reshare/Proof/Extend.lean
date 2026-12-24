import Gyre.Engine.Proof.Extend
import Gyre.Reshare.Proof.Safe
import Gyre.Reshare.Proof.Basic
/-! # Later states extend earlier ones -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {s s' s'' : State p}

/-- One process and its later form. -/
def Proc.Grows (x x' : Proc p) : Prop := x'.party = x.party ∧ x'.task = x.task ∧
  (∀ M, x.members = some M → x'.members = some M ∧ x'.own = x.own) ∧ x.view <+: x'.view ∧ (x.halted → x'.halted ∧ x'.view = x.view)
theorem Proc.Grows.refl (x : Proc p) : x.Grows x := ⟨rfl, rfl, fun _ h => ⟨h, rfl⟩, List.prefix_rfl, fun h => ⟨h, rfl⟩⟩
theorem Extends.refl (s : State p) : Extends s s :=
  ⟨fun _ x h => ⟨x, h, Proc.Grows.refl x⟩, List.suffix_rfl, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl⟩
theorem Extends.trans (h : Extends s s') (h' : Extends s' s'') : Extends s s'' := by
  refine ⟨fun n x hx => ?_, h.said.trans h'.said, h.disclosed.trans h'.disclosed, h.disk.trans h'.disk, h.first.trans h'.first⟩
  obtain ⟨y, hy, a1, a2, a3, a4, a5⟩ := h.procs n x hx
  obtain ⟨z, hz, b1, b2, b3, b4, b5⟩ := h'.procs n y hy
  refine ⟨z, hz, b1.trans a1, b2.trans a2, fun M hM => ?_, a4.trans b4, fun hh => ?_⟩
  · exact ⟨(b3 M (a3 M hM).1).1, (b3 M (a3 M hM).1).2.trans (a3 M hM).2⟩
  · exact ⟨(b5 (a5 hh).1).1, (b5 (a5 hh).1).2.trans (a5 hh).2⟩
theorem grows_set {l : List (Proc p)} {n : ℕ} {x x' : Proc p} (hx : l[n]? = some x) (hg : x.Grows x') (m : ℕ) (y : Proc p)
    (hy : l[m]? = some y) : ∃ y', (l.set n x')[m]? = some y' ∧ y.Grows y' := by
  by_cases h : n = m
  · subst h
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    exact ⟨x', by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], hg⟩
  · exact ⟨y, by rw [List.getElem?_set_ne h, hy], Proc.Grows.refl y⟩
theorem grows_next {x : Proc p} (h : x.halted = false) (e : Event p) : x.Grows { x with view := x.view ++ [e] } :=
  ⟨rfl, rfl, fun _ h => ⟨h, rfl⟩, List.prefix_append _ _, fun hh => by simp [h] at hh⟩
theorem grows_halt (x : Proc p) : x.Grows { x with halted := true } :=
  ⟨rfl, rfl, fun _ h => ⟨h, rfl⟩, List.prefix_rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem extends_next {n x} (hx : s.procs[n]? = some x) (h : x.halted = false) (e) : Extends s (s.next n x e) :=
  { Extends.refl s with procs := grows_set hx (grows_next h e) }
theorem extends_halt {n x} (hx : s.procs[n]? = some x) : Extends s (s.halt n x) :=
  { Extends.refl s with procs := grows_set hx (grows_halt x) }
theorem extends_say (s : State p) (j sid y) : Extends s (s.say j sid y) := { Extends.refl s with said := List.suffix_cons _ _ }
theorem extends_keep (s : State p) (j name v) : Extends s (s.keep j name v) :=
  { Extends.refl s with disk := List.prefix_append _ _ }
theorem extends_mark (s : State p) (sid V k) : Extends s (s.mark sid V k) :=
  { Extends.refl s with first := by unfold State.mark; dsimp only; split; exacts [List.suffix_rfl, List.suffix_cons _ _] }
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}
theorem Change.extends (h : Change Γ H E ω s s') : Extends s s' := by
  cases h with
  | same => exact .refl _
  | start i task =>
    exact { Extends.refl s with procs := fun n x hx => ⟨x, by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx, Proc.Grows.refl x⟩ }
  | deal n x M γ hx hm =>
    exact { Extends.refl s with procs := grows_set hx ⟨rfl, rfl, fun _ h => by simp [hm] at h, List.prefix_rfl, fun h => ⟨h, rfl⟩⟩ }
  | vote n x M hA => exact (extends_halt hA.proc).trans (extends_say ..)
  | disclose => exact { Extends.refl s with disclosed := List.suffix_cons _ _ }
  | refuse n x M hA => exact extends_halt hA.proc
  | test n x M D h hA h1 => exact extends_next hA.proc h1 _
  | sums n x M o v k hA h1 => exact extends_next hA.proc h1 _
  | coin n x M r k hA h1 => exact extends_next hA.proc h1 _
  | vouch => exact extends_say ..
  | pass n x M k hA h1 => exact extends_next hA.proc h1 _
  | message n x M m k hA h1 => exact extends_next hA.proc h1 _
  | showOpen => exact extends_say ..
  | showLocked => exact (extends_mark ..).trans (extends_say ..)
  | give n x M v k old new hA h1 => exact ((extends_next hA.proc h1 _).trans (extends_mark ..)).trans (extends_say ..)
  | receive => exact extends_keep ..
  | tellOpen n x M v k hA h1 => exact (extends_next hA.proc h1 _).trans (extends_say ..)
  | tellLocked n x M v k hA h1 => exact ((extends_next hA.proc h1 _).trans (extends_mark ..)).trans (extends_say ..)
  | take n x M P v note k hA h1 => exact extends_next hA.proc h1 _
  | store n x M P v note k rho t s1 hA h1 => exact (extends_next hA.proc h1 _).trans (extends_keep ..)
theorem Later.extends (h : Later Γ H E ω s s') : Extends s s' := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (change_of_next _ _ _ _ h).extends
theorem Extends.lucky (h : Extends s s') (hl : Lucky Γ H E ω s) : Lucky Γ H E ω s' := by
  obtain ⟨x, hx, fit, M, hM, D, hd, V, hV, hl⟩ := hl
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  obtain ⟨y, hy, -, a2, a3, ⟨W, a4⟩, -⟩ := h.procs n x hn
  refine ⟨y, List.mem_of_getElem? hy, a2 ▸ fit, M, (a3 M hM).1, D, hd, V ++ W, by rw [← a4, hV]; rfl, hl.imp (a2 ▸ id) ?_⟩
  rintro ⟨V₀, r, h1, h2, h3⟩
  refine ⟨V₀, r, h1.trans (List.prefix_append _ _), by rw [a2]; exact h2, ?_⟩
  rw [a2, ← a4, hV]; rw [hV] at h3
  exact Plan.locked_mono _ (List.prefix_append V W) h3

/-! ## What stays -/
theorem member_iff {sid : Sid p} {j x} : s.member sid j = some x ↔
    ∃ n, sid.2 j = some n ∧ s.procs[n]? = some x ∧ x.party = j ∧ x.task = sid.1 ∧ x.members = some sid.2 := by
  simp only [State.member, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨n, a, b⟩, c⟩ => ⟨n, a, b, c⟩, fun ⟨n, a, b, c⟩ => ⟨⟨n, a, b⟩, c⟩⟩
theorem Extends.member (h : Extends s s') {sid j x} (hx : s.member sid j = some x) : ∃ x', s'.member sid j = some x' ∧ x.Grows x' := by
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := member_iff.1 hx
  obtain ⟨y, hy, g⟩ := h.procs n x h2
  exact ⟨y, member_iff.2 ⟨n, h1, hy, g.1.trans h3, g.2.1.trans h4, (g.2.2.1 _ h5).1⟩, g⟩
theorem Extends.valid (h : Extends s s') {sid y j} (hv : s.valid sid y j) : s'.valid sid y j :=
  ⟨hv.1, hv.2.imp id fun m => h.said.subset m⟩
theorem Extends.count (h : Extends s s') (sid y) : s.count sid y ≤ s'.count sid y :=
  card_le_card fun j => by simp only [mem_filter, mem_univ, true_and]; exact h.valid
theorem Extends.stored (h : Extends s s') {j name v} (hv : s.stored j name = some v) : s'.stored j name = some v := by
  obtain ⟨l, hl⟩ := h.disk
  unfold State.stored at hv ⊢
  rw [← hl, List.find?_append]
  rcases hf : s.disk.find? _ with _ | y
  · rw [hf] at hv; cases hv
  · rw [hf] at hv; simpa using hv
theorem Extends.isSome (h : Extends s s') {j name} (hv : (s.stored j name).isSome) : (s'.stored j name).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
  rw [h.stored hv]; rfl
/-- The place of a member in its program does not change with the state, once it holds the share that its task names. -/
theorem Extends.node (h : Extends s s') {sid : Sid p} {j} (hs : ∀ n ∈ sid.1.name, (s.stored j n).isSome) (V) :
    node Γ H E ω s' sid j V = node Γ H E ω s sid j V := by
  unfold Reshare.node
  rcases hn : sid.1.name with _ | name
  · rfl
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs name hn)
    simp only [Option.bind_some, hv, h.stored hv]
theorem mem_born {sid : Sid p} : sid ∈ s.born ↔ (∃ c, sid.1.kind = .keygen c) ∧ ∃ V k, (sid, V, k) ∈ s.first := by
  unfold State.born
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨sid', V, k⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i c hc; cases h2; exact ⟨⟨c, hc⟩, V, k, List.mem_reverse.1 h1⟩
    · cases h2
  · rintro ⟨⟨c, hc⟩, V, k, h⟩; exact ⟨_, List.mem_reverse.2 h, by simp only [hc]⟩
theorem Extends.born (h : Extends s s') {M} (hM : M ∈ s.born) : M ∈ s'.born := by
  obtain ⟨a, V, k, hV⟩ := mem_born.1 hM
  exact mem_born.2 ⟨a, V, k, h.first.subset hV⟩
theorem Extends.takes (h : Extends s s') {sid j V v P} (ht : Takes s sid j V v P) : Takes s' sid j V v P :=
  ⟨ht.length, ht.cut, h.valid ht.own, ht.many.trans (card_le_card fun i => by simp only [mem_filter, mem_univ, true_and]; exact h.valid)⟩
end Gyre.Reshare
