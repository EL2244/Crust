import Sponge.ShortBadD
import Sponge.FiveBadC
/-! The invariant, and one call of the simulator. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
/-- l: the chunks that were asked; n: the calls that are left. -/
structure Kept (L : Nat) (T : List (St × St)) (N : Nat) (s : Sim) (τ : Tab) (l : List XQ) (n : Nat) : Prop where
  inv : InvS L T s
  apart : Apart τ
  keys : ∀ e ∈ τ, e.1 ∈ touched l ∨ e.1 ∈ s.labels5
  tie : ∀ m ∈ s.nodes, is128 m.2 = true → ∃ e ∈ τ, parse m.2 = some e.1 ∧ front 168 m.1 = front 168 e.2
  cover : Covered l N
  count : s.labels5.length + n ≤ N ∧ s.nodes.length + n ≤ N + 2
theorem size_le {N : Nat} {τ : Tab} {l K : List XQ} (h : (τ.map (·.1)).Nodup) (hl : Covered l N) (hk : ∀ e ∈ τ, e.1 ∈ touched l ∨ e.1 ∈ K) :
    τ.length ≤ N + K.length := by
  have a := touched_le hl (h.filter (· ∈ touched l)) fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
  have b := List.Nodup.length_le_of_subset (h.filter (· ∉ touched l)) (l₂ := K) fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    exact (hk e he).resolve_left (of_decide_eq_true (List.mem_filter.1 hp).2)
  have c := filter_split (τ.map (·.1)) (p := fun p => decide (p ∈ touched l)) (q := fun p => decide (p ∉ touched l)) (r := fun _ => true)
    fun p => by by_cases z : p ∈ touched l <;> simp [z]
  rw [List.filter_eq_self.2 fun _ _ => rfl, List.length_map] at c
  omega
theorem pot_mono (N : Nat) (s : Sim) (τ : Tab) (m : Nat) : pot N s τ m ≤ pot N s τ (m + 1) := by
  have e := e32_nonneg
  have h2 := Rat.mul_nonneg e e
  have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) h2
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := N)) h2
  have h5 := Rat.mul_nonneg (Rat.natCast_nonneg (a := s.pairs.length)) h2
  unfold pot
  rw [cast_succ]
  grind

variable {T : List (St × St)} {L N m : Nat} {s : Sim} {τ : Tab} {l : List XQ}
theorem Kept.size {n : Nat} (h : Kept L T N s τ l n) : τ.length + n ≤ 2 * N := by
  have := size_le h.apart.keys h.cover h.keys
  have := h.count.1
  omega
/-- The potential after an answer that is fresh, and 1 otherwise. -/
noncomputable def after (L : Nat) (T : List (St × St)) (N : Nat) (l : List XQ) (m : Nat) (s : Sim) (p : PQ) (r : (St × Sim) × Tab) : Rat :=
  cap (s.Fresh (NewS L) p r.1.1 ∧ Kept L T N r.1.2 r.2 l m) (pot N r.1.2 r.2 m)
theorem after_le {p : PQ} {a : St} {s' : Sim} {τ' : Tab} (hτ : τ'.length ≤ 2 * N) (h : NewS L s p a → Kept L T N s' τ' l m) :
    after L T N l m s p ((a, s'), τ') ≤ (if NewS L s p a then 0 else 1) + pot N s' τ' m := by
  have := pot_nonneg (N := N) s' hτ m
  by_cases c : NewS L s p a
  · rw [if_pos c, Rat.zero_add]; exact cap_le ⟨.inr c, h c⟩ _
  · rw [if_neg c]; exact Rat.le_trans (cap_one ..) (by grind)
theorem step_known (h : Kept L T N s τ l (m + 1)) {p : PQ} {b : St} (hk : (s.known p).isSome) : after L T N l m s p ((b, s), τ) ≤ pot N s τ (m + 1) := by
  have := h.count
  have k : Kept L T N s τ l m := { h with count := by omega }
  exact Rat.le_trans (cap_le ⟨.inl hk, k⟩ _) (pot_mono ..)
/-- A new pair without a node. -/
theorem step_plain (h : Kept L T N s τ l (m + 1)) {p : PQ} (hp : ¬s.makes5 L p) (x y : St → St)
    (e : ∀ u, s.add (capped L) p u = { s with pairs := (x u, y u) :: s.pairs }) :
    (unifT St).E (fun u => after L T N l m s p ((u, { s with pairs := (x u, y u) :: s.pairs }), τ)) ≤ pot N s τ (m + 1) := by
  have z := h.size
  have c := h.count
  exact Rat.le_trans (E_mono _ fun u => after_le (by omega) fun k =>
      { h with inv := e u ▸ h.inv.add (.inr k), count := ⟨by show s.labels5.length + m ≤ N; omega, by show s.nodes.length + m ≤ _; omega⟩ })
    (coin_wide hp (by omega) id (fun _ => rfl) _ (fun _ => rfl) (fun _ => free_cons rfl) fun u => by
      have : 0 ≤ lsum τ fun e => if mid u = mid e.2 then (1 : Rat) else 0 := lsum_nonneg fun _ _ => bit_nonneg _
      show s.waits5 τ ≤ _
      grind)
/-- A new node, with the bytes b from the table τ'. -/
theorem step_node (h : Kept L T N s τ l (m + 1)) {x : St} {q : List Bytes} (hx : s.known (true, x) = none) (hq : capped L s x = some q)
    {τ' : Tab} (ha : Apart τ') (ho : ∀ e ∈ τ, e ∈ τ') (hn : ∀ e ∈ τ', e ∈ τ ∨ parse q = some e.1) {b : Bytes}
    (hb : (parse q = none ∧ b = []) ∨ ∃ k v, parse q = some k ∧ (k, v) ∈ τ' ∧ b = front (rate k.1 k.2.1) v) :
    (unifT St).E (fun u => after L T N l m s (true, x) ((over b u, ⟨(x, over b u) :: s.pairs, (over b u, q) :: s.nodes⟩), τ')) ≤
      pot N s τ' (m + 1) := by
  have c := h.count
  have lab : ∀ a, ∀ k, k ∈ Sim.labels5 ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ ↔ parse q = some k ∨ k ∈ s.labels5 := fun a k => by
    simp only [Sim.labels5, List.mem_filterMap, List.mem_cons, exists_eq_or_imp]
  have len : ∀ a, (Sim.labels5 ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩).length ≤ s.labels5.length + 1 := fun a => by
    simp only [Sim.labels5, List.filterMap_cons]; split <;> simp
  have keys : ∀ a, ∀ e ∈ τ', e.1 ∈ touched l ∨ e.1 ∈ Sim.labels5 ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ := fun a e he =>
    (hn e he).elim (fun k => (h.keys e k).imp id fun j => (lab a _).2 (.inr j)) fun k => .inr ((lab a _).2 (.inl k))
  have z : τ'.length ≤ 2 * N := by have := size_le ha.keys h.cover (keys zero); have := len zero; omega
  have kept : ∀ a, (is128 q = true → ∃ e ∈ τ', parse q = some e.1 ∧ front 168 a = front 168 e.2) → NewS L s (true, x) a →
      Kept L T N ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ τ' l m := fun a t k => by
    have i := h.inv.add (p := (true, x)) (a := a) (.inr k)
    simp only [Sim.add, hx, hq, Option.isSome_none, Bool.false_eq_true, if_false] at i
    refine ⟨i, ha, keys a, List.forall_mem_cons.2 ⟨t, fun n hn j => ?_⟩, h.cover, by have := len a; omega, by
      show s.nodes.length + 1 + m ≤ _; omega⟩
    obtain ⟨e, he, w⟩ := h.tie n hn j
    exact ⟨e, ho e he, w⟩
  cases j : is128 q with
  | false =>
    have bl : b.length ≤ 136 := by
      rcases hb with ⟨-, rfl⟩ | ⟨⟨d, M, i⟩, v, a, -, rfl⟩
      · exact Nat.zero_le _
      · have : rate d M ≤ 136 := h.inv.kind (capped_some.1 hq).1 j d M i a
        exact Nat.le_trans (Nat.le_of_eq (length_front (Nat.le_trans this (by decide)) v)) this
    have nm : ¬s.makes5 L (true, x) := fun ⟨_, q', a, w⟩ => by
      rw [hq] at a; cases a; exact Bool.noConfusion (j.symm.trans w)
    have fr : ∀ a, Sim.fronts5 ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ = s.fronts5 := fun a => by
      simp only [Sim.fronts5, List.filter_cons, j, Bool.false_eq_true, if_false]
    have mo : ∀ u, mid (over b u) = mid u := fun u => by unfold mid; rw [wide_over bl]
    exact Rat.le_trans (E_mono _ fun u => after_le z (kept _ fun w => Bool.noConfusion (j.symm.trans w)))
      (coin_wide nm z _ (wide_over bl) _ (fun _ => rfl) (fun u => free_cons (fr _)) fun u => mo u ▸ waits_other)
  | true =>
    obtain ⟨M, i, hM, a⟩ := h.inv.parse128 (capped_some.1 hq).1 j
    rcases hb with ⟨w, -⟩ | ⟨k, v, w, he, hb⟩
    · exact nomatch a.symm.trans w
    obtain rfl : k = (.shake128, M, i) := Option.some.inj (w.symm.trans a)
    obtain rfl : b = front 168 v := hb.trans (congrArg (front · v) (rate_168.2 ⟨rfl, hM⟩))
    have nl : (Dom.shake128, M, i) ∉ s.labels5 := fun g => by
      obtain ⟨n, hn, g⟩ := List.mem_filterMap.1 g
      exact h.inv.path_new hx (capped_some.1 hq).1 (List.mem_map.2 ⟨n, hn, (path_parse g).symm.trans (path_parse a)⟩)
    refine Rat.le_trans (E_mono _ fun u => after_le z (kept _ fun _ => ⟨_, he, a, front_over v u⟩))
      (coin_block ⟨rfl, q, hq, j⟩ j a nl he fun g => ?_)
    obtain ⟨n, hn, g⟩ := List.mem_map.1 g
    obtain ⟨e, he', w1, w2⟩ := h.tie n (List.mem_filter.1 hn).1 (List.mem_filter.1 hn).2
    have := MM.injOn_of_nodup_map _ ha.vals e (ho e he') _ he (w2.symm.trans g)
    exact nl (List.mem_filterMap.2 ⟨n, (List.mem_filter.1 hn).1, by rw [w1, this]⟩)
/-- One call of the simulator keeps the potential, in the mean. -/
theorem step_pot (h : Kept L T N s τ l (m + 1)) (p : PQ) :
    ((s.stepB5 (capped L) p).run (lazy (MM.univ St)) τ).E (after L T N l m s p) ≤ pot N s τ (m + 1) := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.stepB5] <;> split <;> rename_i e
  · rw [Prog.run, E_pure]; exact step_known h (by simp [Sim.known, e])
  · simp only [Prog.run, E_bind, E_pure]
    exact step_plain h (fun k => Bool.noConfusion k.1) id (fun _ => x) fun u => by simp [Sim.add, Sim.known, e]
  · rw [Prog.run, E_pure]; exact step_known h (by simp [Sim.known, e])
  · have hx : s.known (true, x) = none := by simp [Sim.known, e]
    rcases hq : capped L s x with _ | q
    · simp only [Prog.run, E_bind, E_pure]
      exact step_plain h (fun ⟨_, _, k, _⟩ => nomatch hq.symm.trans k) (fun _ => x) id fun u => by simp [Sim.add, hx, hq]
    · rcases hk : parse q with _ | k
      · simp only [hk, Option.elim, Prog.map, Prog.bind, Prog.run, E_bind, E_pure]
        exact step_node h hx hq h.apart (fun _ a => a) (fun _ a => .inl a) (.inl ⟨hk, rfl⟩)
      · simp only [hk, Option.elim, Prog.map, Prog.bind, Prog.run, E_bind, E_pure]
        rw [E_comm]
        have z := h.size
        have c := h.count
        exact sample h.apart (by omega) k (fun _ => by omega) (fun _ => E_le_const _ (by decide) fun _ _ => cap_one ..) fun v τ' g =>
          step_node h hx hq g.apart g.old (fun e he => (g.new e he).imp id fun a => hk.trans (congrArg some a.symm)) (.inr ⟨k, v, hk, g.has, rfl⟩)
end Threshold.Sponge.Five
