import Model.PW.Stmt
import Model.PF2.CountGood
import Model.PF2.ChalIxA
/-! The pool of the hidden values of rows. The first byte of a point names its string. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2
attribute [local instance] Semiring.natCast Ring.intCast
set_option exponentiation.threshold 600

def useOf (x : Bytes) : Nat := if 249 ≤ x.headD 0 then 254 - x.headD 0 else if 247 ≤ x.headD 0 then 6 else 7
theorem use_core {u : Nat} (hu : u < 8) {k : List FP} {x : Bytes} (h : x ∈ usePts u k) : useOf x = u ∧ x.tail.dropLast = six k := by
  unfold usePts at h
  split at h
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
    refine ⟨?_, by simp [encRespPt]⟩
    have e : (encRespPt u k c).headD 0 = 254 - u := rfl
    unfold useOf; rw [e, if_pos (by omega)]; omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hc
    refine ⟨?_, by simp [partPt]⟩
    have e : (partPt (u - 5) k c).headD 0 = 250 - 2 * (u - 5) - c / 256 := rfl
    unfold useOf; rw [e, if_neg (by omega)]; split <;> omega
theorem use_len (u : Nat) (k : List FP) : (usePts u k).length = if u < 6 then 85 else 268 := by
  unfold usePts tab; split <;> rw [List.length_map, List.length_range]
theorem use_nodup {u : Nat} (hu : u < 8) (k : List FP) : (usePts u k).Nodup := by
  unfold usePts
  split
  · exact (pts_ok 85 fun a b e => by simpa [encRespPt] using e).2
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne ?_) List.nodup_range)
    have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    have e1 : 250 - 2 * (u - 5) - a / 256 = 250 - 2 * (u - 5) - b / 256 := congrArg (·.headD 0) e
    have e2 : a % 256 = b % 256 := by
      have := List.append_cancel_left (List.cons.inj e).2
      exact (List.cons.inj this).1
    omega
theorem nodup_on {α β : Type} {l : List α} (f : α → List β) (g : β → α) (hn : l.Nodup) (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : ∀ a ∈ l, ∀ b ∈ f a, g b = a) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 a List.mem_cons_self, ih hn.2 (fun a m => h1 a (List.mem_cons_of_mem _ m)) fun a m => h2 a (List.mem_cons_of_mem _ m),
      fun x hx y hy e => ?_⟩
    obtain ⟨c, hc, hy⟩ := List.mem_flatMap.1 hy
    subst e
    exact hn.1 (by rw [← h2 a List.mem_cons_self x hx, h2 c (List.mem_cons_of_mem _ hc) x hy]; exact hc)
theorem all_ok (kf : Nat → List FP) : ((List.range 8).flatMap fun u => usePts u (kf u)).length = 1046 ∧
    ((List.range 8).flatMap fun u => usePts u (kf u)).Nodup := by
  refine ⟨?_, nodup_on _ useOf List.nodup_range (fun _ m => use_nodup (List.mem_range.1 m) _) fun _ m _ h => (use_core (List.mem_range.1 m) h).1⟩
  simp only [List.length_flatMap, use_len]
  decide
theorem all_meet {kf kg : Nat → List FP} {x : Bytes} (h : x ∈ (List.range 8).flatMap fun u => usePts u (kf u))
    (h' : x ∈ (List.range 8).flatMap fun u => usePts u (kg u)) : ∃ u ∈ List.range 8, six (kg u) = six (kf u) := by
  obtain ⟨u, hu, a⟩ := List.mem_flatMap.1 h
  obtain ⟨v, hv, b⟩ := List.mem_flatMap.1 h'
  obtain ⟨a1, a2⟩ := use_core (List.mem_range.1 hu) a
  obtain ⟨b1, b2⟩ := use_core (List.mem_range.1 hv) b
  obtain rfl : u = v := a1.symm.trans b1
  exact ⟨u, hu, b2.symm.trans a2⟩
theorem cancel_c {x a b c : FP} (hc : c ≠ 0) (h : x + c * a = x + c * b) : a = b := by grind
theorem moved_six {x a b : List FP} {c : FP} (la : a.length = 10) (lb : b.length = 10)
    (h : six (moved x a (if c = 0 then 1 else c)) = six (moved x b (if c = 0 then 1 else c))) : a = b := by
  have hc : (if c = 0 then 1 else c) ≠ 0 := by
    split
    · exact small_ne 1 (by omega) (by omega)
    · assumption
  generalize (if c = 0 then 1 else c) = d at h hc
  have e := six_inj (by simp [moved, tab]) h
  refine List.ext_getElem (la.trans lb.symm) fun j h1 h2 => ?_
  have g : (moved x a d).getD j 0 = (moved x b d).getD j 0 := by rw [e]
  unfold moved at g
  rw [getD_tab _ _ _ (la ▸ h1), getD_tab _ _ _ (la ▸ h1)] at g
  have := cancel_c hc g
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
attribute [local irreducible] unifT key10 in
theorem eight (q : Nat → List FP → Prop) (hq : ∀ u a b, a.length = 10 → b.length = 10 → q u a → q u b → a = b) (p : List FP → Prop)
    (d : ∀ k, Decidable (p k)) (h : ∀ k, p k → ∃ u ∈ List.range 8, q u k) : key10.E (fun k => ind (@decide (p k) (d k))) ≤ 8 * ρ ^ 10 := by
  refine Rat.le_trans (E_mono _ (g := fun k => Skel.lsum (List.range 8) fun u => ind (decide (q u k))) fun k => ?_) ?_
  · by_cases c : p k
    · obtain ⟨u, hu, e⟩ := h k c
      have e' : ind (decide (q u k)) = 1 := by rw [decide_eq_true e]; rfl
      exact Rat.le_trans (ind_le_one _) (e' ▸ le_lsum_of_mem (f := fun u => ind (decide (q u k))) (fun _ _ => ind_nonneg _) hu)
    · exact ind_no c (lsum_nonneg fun _ _ => ind_nonneg _)
  · rw [E_lsum]
    refine Rat.le_trans (Skel.lsum_le (g := fun _ => ρ ^ 10) fun u _ => key10_once (q u) (hq u)) ?_
    rw [Skel.lsum_const, List.length_range]; exact Rat.le_refl
theorem rows_len (n : Nat) (c) : ((rowPool n).fix c).ix.length ≤ n * 9216 := by
  have a : (rowPool n).ix.length = n / 8 * 32 := (prod_length ..).trans (by rw [List.length_range, List.length_range])
  have b : (rowPool n).sx.length = 256 * 9 := (prod_length ..).trans (by rw [List.length_finRange, List.length_range])
  have e : ((rowPool n).fix c).ix.length = (rowPool n).ix.length * (rowPool n).sx.length := prod_length ..
  rw [e, a, b]; omega

attribute [local irreducible] unifT key10 usePts moved keyX cf in
theorem rows : StRows := fun n => by
  have nd : (rowPool n).ix.Nodup := prod_nodup List.nodup_range List.nodup_range
  have ns : (rowPool n).sx.Nodup := prod_nodup (List.nodup_finRange 256) List.nodup_range
  refine ⟨nd, (PF.mass_map _ _).trans (@PF.unifT_mass _ _ ⟨fun _ _ _ => 0⟩), fun c => ?_⟩
  let kf := fun (i : (Nat × Nat) × Id × Nat) (d : List FP) (u : Nat) =>
    moved (keyX (c i.1 i.2.1 i.2.1) u) d (if cf i.2.2 u = 0 then 1 else cf i.2.2 u)
  refine good_of ((rowPool n).fix c) rfl (prod_nodup nd ns) (fun i k => all_ok (kf i k)) (u := 8 * ρ ^ 10)
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg ρ_nonneg)) (fun i x a b la lb ha hb => ?_) (fun i j a p d h => ?_) n 9216 (rows_len n c)
    (by unfold ρ; decide +kernel) (by unfold ρ; decide +kernel)
  · obtain ⟨u, -, e⟩ := all_meet (kf := kf i b) (kg := kf i a) hb ha
    exact moved_six la lb e
  · refine eight (fun u k => six (kf j k u) = six (kf i a u)) (fun u x y lx ly hx hy => moved_six lx ly (hx.trans hy.symm)) p d fun k hk => ?_
    obtain ⟨x, x1, x2⟩ := h k hk
    exact all_meet (kf := kf i a) (kg := kf j k) x1 x2

end E2E.PW
