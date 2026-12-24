import MoulinHelped.Adaptive.Witness.Falls
import MoulinMajority.Proof.AlgFit
/-! # One fall too many gives the key -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Correct (Tables)
variable {G : Setup}

theorem lookup_unique {α β : Type} [BEq α] [LawfulBEq α] {a : α} {v : β} :
    ∀ {l : List (α × β)}, (a, v) ∈ l → (∀ u, (a, u) ∈ l → u = v) → l.lookup a = some v
  | (b, u) :: l, h, e => by
    by_cases c : a = b
    · subst c; rw [List.lookup_cons_self, e u List.mem_cons_self]
    · rw [List.lookup_cons, beq_false_of_ne c]
      exact lookup_unique ((List.mem_cons.1 h).resolve_left fun x => c (Prod.mk.inj x).1) fun u m => e u (List.mem_cons_of_mem _ m)
theorem lookup_shown {j : Party G} : ∀ {l : List (Party G)} {z : Stand G}, j ∈ l →
    ∃ y : Stand G, y.s.stored = z.s.stored ∧ (l.zip (showsAll z l)).lookup j = some (some (y.history j))
  | i :: l, z, h => by
    by_cases c : j = i
    · subst c; exact ⟨z, rfl, List.lookup_cons_self⟩
    · obtain ⟨y, e, f⟩ := lookup_shown (z := z.without i) ((List.mem_cons.1 h).resolve_left c)
      exact ⟨y, e, by rw [showsAll, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne c, f]⟩
theorem small_back {x : ℤ} (h : x.natAbs ≤ 4) : ((x : ℤ) : Moulin.Fp).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [Moulin.P, Set.mem_Ioc]; omega⟩
theorem key_back (r : Row) {s : Pair} (h : InRange s) : both (fun i => (keyAndGram r s i).1.valMinAbs) = s := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have := k.2
  · simp only [both, keyAndGram, cut, show k.val < 2944 by omega, show k.val < 2816 by omega, if_true, flat, show k.val < 1280 by omega,
      nth, dif_pos, Prod.fst_intCast]
    exact small_back ((le_sup (f := fun i => (s.1 i).natAbs) (mem_univ k)).trans h.1)
  · simp only [both, keyAndGram, cut, show 1280 + k.val < 2944 by omega, show 1280 + k.val < 2816 by omega, if_true, flat,
      show ¬ 1280 + k.val < 1280 by omega, if_false, Nat.add_sub_cancel_left, nth, k.2, dif_pos, Prod.fst_intCast]
    exact small_back ((le_sup (f := fun i => (s.2 i).natAbs) (mem_univ k)).trans h.2)
theorem both_cut (v : Vals) : both (fun i => (cut (2944, 1280) v i).1.valMinAbs) = both fun i => (v i).1.valMinAbs := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have := k.2
  · simp only [both, cut, show k.val < 2944 by omega, if_true]
  · simp only [both, cut, show 1280 + k.val < 2944 by omega, if_true]
/-- A set within one committee meets no other. -/
theorem card_within {F : Finset (Party G)} {κ : ℕ} (h : F ⊆ G.members κ) (ρ : ℕ) : #(G.members ρ ∩ F) = if ρ = κ then #F else 0 := by
  split_ifs with e
  · rw [e, inter_eq_right.2 h]
  · exact card_eq_zero.2 (eq_empty_of_forall_notMem fun j m =>
      e ((mem_filter.1 (mem_inter.1 m).1).2.symm.trans (mem_filter.1 (h (mem_inter.1 m).2)).2))

theorem thief_wins (G : Setup) (g : Tables) (z : Stand G) (key : KeyInfo) (s : Pair) (c) (l : List (Party G)) (no : ℕ) (fit : G.Fit)
    (h0 : z.falls = []) (hk : Holds g z key s c) (hn : l.Nodup) (hl : l.length = G.f key.committee + 1)
    (hs : l.toFinset ⊆ G.members key.committee) (hno : ∃ y ∈ z.s.stored[no]?, y.1 ∉ l ∧ y.2.1 = key) (cap : Stand.Capped { z with falls := l }) :
    (∃ y, (thief l no key).serve loose z = pure (.key no s, y) ∧ y.falls = l ∧ ∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure true) ∧
    ∃ o y, (thief l no key).serve Stand.answer z = pure (o, y) ∧ y.falls = l.dropLast := by
  have hc : #l.toFinset = G.f key.committee + 1 := (List.toFinset_card_of_nodup hn).trans hl
  have hf : (afterAll z l).falls = l := by rw [afterAll_falls, h0, List.nil_append]
  refine ⟨⟨afterAll z l, ?_, hf, fun onMu => ?_⟩, ?_⟩
  · rw [thief, Up.serve_bind, serve_fallAll loose l z fun l₁ j l₂ e => congrArg pure (if_pos ⟨?_, fun ρ => ?_⟩)]
    · refine congrArg (fun k => (pure (Win.key no k, afterAll z l) : X _)) ?_
      rw [← key_back (G.params key.committee).row hk.1.1, ← hk.2.1.1, both_cut]
      have e : through G.point l.toFinset (fun j => (((l.zip (showsAll z l)).lookup j).join.bind fun y => y.stored.lookup key).getD 0) 0 = c 0 := by
        rw [show c 0 = curve (G.f key.committee) c 0 by simp [curve, sum_range_succ'], ← through_curve (x := G.point) (s := l.toFinset)
          ((fit.2 key.committee).1.injOn.mono hs) (fun a _ => (fit.1 a).2) hc.ge]
        refine sum_congr rfl fun j hj => congrArg _ ?_
        obtain ⟨y, e, f⟩ := lookup_shown (z := z) (List.mem_toFinset.1 hj)
        have m (v) : (key, v) ∈ (y.history j).stored ↔ v = _ := ((shows_any G y j).1 key v).trans (e ▸ hk.2.2 j (hs hj) v)
        simp only [f, Option.join_some, Option.bind_some, lookup_unique ((m _).2 rfl) fun u => (m u).1, Option.getD_some]
      exact congrArg (fun v : Vals => both fun i => (v i).1.valMinAbs) e
    · rw [Stand.fallen, afterAll_falls, h0, List.nil_append, List.mem_toFinset]
      exact fun m => (List.nodup_append.1 (e ▸ hn)).2.2 j m j List.mem_cons_self rfl
    · have sub : insert j (afterAll z l₁).fallen ⊆ l.toFinset := fun i hi => by
        simp only [e, h0, Stand.fallen, afterAll_falls, mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons, List.nil_append] at hi ⊢
        tauto
      refine (card_le_card (inter_subset_inter_left sub)).trans ?_
      rw [card_within hs]
      split_ifs with e
      · rw [e, hc]
      · exact Nat.zero_le _
  · obtain ⟨⟨i, key', v⟩, hy, hi, rfl⟩ := hno
    have hy' : (afterAll z l).s.stored[no]? = some (i, key', v) := by rw [afterAll_stored]; exact hy
    have cn : (afterAll z l).Counts (.key no s) := ⟨capped_congr (z := { z with falls := l }) (congrArg List.toFinset hf) (afterAll_opened l z) (afterAll_runs l z) cap,
      fun y e => by
        obtain rfl : (i, key', v) = y := Option.some.inj (hy'.symm.trans e)
        rwa [Stand.fallen, hf, List.mem_toFinset]⟩
    simp only [stock, Stand.wins, if_pos cn, adversaryWins, hy', Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map, Win.Stock,
      decide_eq_true hk.1, decide_true, Bool.and_self]
  · obtain ⟨l, j, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at hl)
    have sub : l.toFinset ⊆ G.members key.committee := fun i hi => hs (by simp [List.mem_toFinset.1 hi])
    have hc' : #l.toFinset = G.f key.committee := (List.toFinset_card_of_nodup (List.nodup_append.1 hn).1).trans (by simpa using hl)
    have hj : G.committee j = key.committee := (mem_filter.1 (hs (by simp))).2
    rw [thief, Up.serve_bind, serve_refused (by rwa [h0]) (fun ρ => by
      rw [h0, List.nil_append, card_within sub]
      split_ifs with e
      · rw [e, hc']
      · exact Nat.zero_le _) (by rw [h0, List.nil_append, card_within sub, if_pos hj, hj, hc'])]
    exact ⟨_, _, rfl, by rw [afterAll_falls, h0, List.dropLast_concat]; rfl⟩
end MoulinHelped.Adaptive.Witness
