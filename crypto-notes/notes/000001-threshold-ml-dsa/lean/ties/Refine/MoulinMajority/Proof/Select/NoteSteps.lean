import Refine.MoulinMajority.Proof.Decode.Lists
import Refine.MoulinMajority.Proof.Select.Map
/-! # The steps of note -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

@[step] theorem is_party_spec (n : Usize) (s : U8) : select.is_party n s ⦃ r => r = decide (1 ≤ s.val ∧ s.val ≤ n.val) ⦄ := by
  unfold select.is_party
  split_ifs with h
  · step as ⟨i, hi⟩
    have : i.val = s.val := by rw [hi]; simp
    have h' : 1 ≤ s.val := h
    simp [h', this]
  · have h' : ¬ 1 ≤ s.val := h
    simp [h']
@[step] theorem has_pair_spec (l : Slice (U8 × U8)) (a b : U8) : select.has_pair l a b ⦃ r => r = decide ((a, b) ∈ l.val) ⦄ := by
  unfold select.has_pair select.has_pair_loop
  refine spec_mono (any_loop l.val (· = (a, b)) true false _ _ (by simp) ?_ ?_) ?_
  · intro i it it' h n
    simp only [select.has_pair_loop.body, n, bind_tc_ok]
    step as ⟨u, w, hp⟩
    split_ifs with h1 h2 h2
    · step as ⟨u', w', hp'⟩
      rw [h2] at hp'; obtain ⟨-, rfl⟩ := Prod.mk.inj hp'
      simp
    · step as ⟨u', w', hp'⟩
      rw [if_neg]; · simp
      rintro rfl
      rw [← hp] at hp' h2; obtain ⟨-, rfl⟩ := Prod.mk.inj hp'
      exact h2 (by rw [h1])
    · rw [h2] at hp; exact absurd (Prod.mk.inj hp).1 h1
    · simp
  · intro it n; simp only [select.has_pair_loop.body, n, bind_tc_ok]; rfl
  · rintro r rfl; by_cases h : (a, b) ∈ l.val <;> simp [h]
abbrev meet (l : List (U8 × U8)) (s : U8) : ℕ := l.countP fun p => p.1 = s ∨ p.2 = s
@[step] theorem meeting_spec (l : Slice (U8 × U8)) (s : U8) : select.meeting l s ⦃ r => r.val = meet l.val s ⦄ := by
  unfold select.meeting select.meeting_loop
  refine span_loop _ (fun i (c : Usize) => c.val = meet (l.val.take i) s) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' c _ hi e hI
    simp only [select.meeting_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have hc : c.val ≤ i.val := by rw [hI]; exact List.countP_le_length.trans (List.length_take_le _ _)
    have hm : i.val < Usize.max := by clear * - hi; scalar_tac
    step as ⟨u, w, hp⟩
    split_ifs with h1
    · step as ⟨d, hd⟩
      rw [hd, hI, take_snoc hi', ← hp]; simp [meet, h1, -List.take_append_getElem]
    · step as ⟨u', w', hp'⟩
      rw [← hp] at hp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
      split_ifs with h2
      · step as ⟨d, hd⟩
        rw [hd, hI, take_snoc hi', ← hp]; simp [meet, h2, -List.take_append_getElem]
      · rw [spec_ok]; dsimp only; rw [hI, take_snoc hi', ← hp]; simp [meet, h1, h2, -List.take_append_getElem]
  · intro it c e hI
    simp only [select.meeting_loop.body, e, bind_tc_ok]
    simpa using hI

def lowFirst (p : U8 × U8) : U8 × U8 := if p.1.val ≤ p.2.val then p else p.swap
def joined (l new : List (U8 × U8)) : List (U8 × U8) := new.foldl (fun o p => if lowFirst p ∈ o then o else o ++ [lowFirst p]) l
def Two (n : ℕ) (l : List (U8 × U8)) : Prop := ∀ p ∈ l, p.1.val ∈ Icc 1 n ∧ p.2.val ∈ Icc 1 n ∧ p.1 ≠ p.2
theorem edge_lowFirst (p : U8 × U8) : edge (lowFirst p) = edge p := by
  unfold lowFirst; split_ifs
  · rfl
  · exact pair_comm _ _
theorem joined_snoc (l new : List (U8 × U8)) (p : U8 × U8) :
    joined l (new ++ [p]) = if lowFirst p ∈ joined l new then joined l new else joined l new ++ [lowFirst p] := by
  unfold joined; rw [List.foldl_append]; rfl
theorem Two.low {n : ℕ} {l : List (U8 × U8)} (h : Two n l) {p} (hp : p ∈ l) :
    1 ≤ (lowFirst p).1.val ∧ (lowFirst p).1.val < (lowFirst p).2.val ∧ (lowFirst p).2.val ≤ n := by
  obtain ⟨h1, h2, h3⟩ := h p hp
  have : p.1.val ≠ p.2.val := fun e => h3 (UScalar.eq_of_val_eq e)
  rw [mem_Icc] at h1 h2
  unfold lowFirst; split_ifs <;> (try simp only [Prod.fst_swap, Prod.snd_swap]) <;> omega
theorem joined_sound {n : ℕ} {l new : List (U8 × U8)} (h : Plain n l) (hd : l.Nodup) (hn : Two n new) :
    Plain n (joined l new) ∧ (joined l new).Nodup ∧ ∃ r, joined l new = l ++ r ∧ ∀ q ∈ r, ∃ p ∈ new, q = lowFirst p := by
  induction new using List.reverseRecOn with
  | nil => exact ⟨h, hd, [], by simp [joined], by simp⟩
  | append_singleton new p ih =>
    obtain ⟨h1, h2, r, h3, h4⟩ := ih fun q hq => hn q (List.mem_append_left _ hq)
    rw [joined_snoc]; split_ifs with hm
    · exact ⟨h1, h2, r, h3, fun q hq => (h4 q hq).imp fun _ x => ⟨List.mem_append_left _ x.1, x.2⟩⟩
    · refine ⟨fun q hq => ?_, List.nodup_append.2 ⟨h2, by simp, fun a ha b hb => ?_⟩, r ++ [lowFirst p], by rw [h3]; simp, fun q hq => ?_⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact h1 q hq
        · rw [List.mem_singleton.1 hq]; exact hn.low (by simp)
      · rw [List.mem_singleton.1 hb]; rintro rfl; exact hm ha
      · rcases List.mem_append.1 hq with hq | hq
        · exact (h4 q hq).imp fun _ x => ⟨List.mem_append_left _ x.1, x.2⟩
        · exact ⟨p, by simp, List.mem_singleton.1 hq⟩
theorem pair_spec (P : select.Selector) (new : Slice (U8 × U8)) (hn : P.n.val ≤ 128) (h : Plain P.n.val P.pairs.val) (hd : P.pairs.val.Nodup)
    (h2 : Two P.n.val new.val) : select.Selector.pair P new ⦃ Q => ∃ v, Q = { P with pairs := v } ∧ v.val = joined P.pairs.val new.val ⦄ := by
  unfold select.Selector.pair select.Selector.pair_loop
  refine span_loop _ (fun i (Q : select.Selector) => ∃ v, Q = { P with pairs := v } ∧ v.val = joined P.pairs.val (new.val.take i))
    _ _ _ _ (by simp) ⟨P.pairs, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hi e ⟨v, rfl, hv⟩
    simp only [select.Selector.pair_loop.body, e, bind_tc_ok]
    have hi' : i.val < new.val.length := by simpa using hi
    obtain ⟨a1, a2, a3⟩ := h2 _ (List.getElem_mem hi')
    obtain ⟨b1, b2, -⟩ := joined_sound h hd (new := new.val.take i.val) fun q hq => h2 q (List.mem_of_mem_take hq)
    have hl : v.val.length < Usize.max := by
      have := b1.length_le b2
      have h3 : P.n.val * P.n.val ≤ 128 * 128 := Nat.mul_le_mul hn hn
      rw [hv]; clear * - this h3; scalar_tac
    step as ⟨u, w, hp⟩
    step as ⟨u', w', again⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hp.trans again.symm)
    clear again
    rw [← hp] at a1 a2 a3
    dsimp only at a1 a2 a3
    rw [mem_Icc] at a1 a2
    step as ⟨lo, hlo⟩
    step as ⟨hi, hhi⟩
    have hlo' : lo.val = min u.val w.val := by rw [hlo]; simp
    have hhi' : hi.val = max u.val w.val := by rw [hhi]; simp
    have e2 : (lo, hi) = lowFirst (u, w) := by
      unfold lowFirst; split_ifs with h4 <;> dsimp only at h4 <;> refine Prod.ext (UScalar.eq_of_val_eq ?_) (UScalar.eq_of_val_eq ?_) <;>
        simp only [Prod.fst_swap, Prod.snd_swap] <;> omega
    rw [if_pos (by simpa using a3)]
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, a1])]
    step as ⟨c, hc⟩
    rw [if_pos (by simp [hc, a2])]
    step as ⟨d, hd⟩
    rw [deref_val, e2, hv] at hd
    split_ifs with h5
    · exact (spec_ok _).2 ⟨rfl, v, rfl, by rw [take_snoc hi', joined_snoc, ← hp, if_pos (by simpa [hd] using h5), hv]⟩
    · step as ⟨v1, hv1⟩
      exact ⟨v1, rfl, by rw [take_snoc hi', joined_snoc, ← hp, if_neg (by simpa [hd] using h5), hv1, hv, e2]⟩
  · rintro it _ e ⟨v, rfl, hv⟩
    simp only [select.Selector.pair_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using hv⟩

def Newly (P : select.Selector) (names : List U8) (i : ℕ) (L : List U8) : Prop := (nums L).Pairwise (· < ·) ∧
  ∀ s : U8, s ∈ L ↔ 1 ≤ s.val ∧ s.val < i ∧ (s ∈ names ∨ P.f.val < meet P.pairs.val s) ∧ s ∉ P.named.val
theorem Newly.skip {P names i L} (h : Newly P names i L) {s : U8} (hs : s.val = i)
    (hc : ¬ ((s ∈ names ∨ P.f.val < meet P.pairs.val s) ∧ s ∉ P.named.val)) : Newly P names (i + 1) L := ⟨h.1, fun x => by
  rw [h.2]
  refine and_congr_right fun _ => ⟨fun y => ⟨by omega, y.2⟩, fun y => ⟨?_, y.2⟩⟩
  by_contra z
  obtain rfl : x = s := UScalar.eq_of_val_eq (by omega)
  exact hc y.2⟩
theorem Newly.take {P names i L} (h : Newly P names i L) {s : U8} (hs : s.val = i) (h1 : 1 ≤ i)
    (hc : (s ∈ names ∨ P.f.val < meet P.pairs.val s) ∧ s ∉ P.named.val) : Newly P names (i + 1) (L ++ [s]) := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [nums, List.map_append, List.pairwise_append, List.map_cons, List.map_nil, List.pairwise_singleton, List.mem_singleton,
      List.mem_map, true_and]
    exact ⟨h.1, by rintro _ ⟨x, hx, rfl⟩ _ rfl; have := (h.2 x).1 hx; omega⟩
  · rw [List.mem_append, List.mem_singleton, h.2]
    constructor
    · rintro (y | rfl)
      · exact ⟨y.1, by omega, y.2.2⟩
      · exact ⟨by omega, by omega, hc⟩
    · intro y
      by_cases z : x.val < i
      · exact .inl ⟨y.1, z, y.2.2⟩
      · exact .inr (UScalar.eq_of_val_eq (by omega))
theorem name_spec (P : select.Selector) (names : Slice U8) (hn : P.n.val ≤ 128) (hl : P.named.val.length ≤ 128) :
    select.Selector.name P names ⦃ Q => ∃ v L, Q = { P with named := v } ∧ v.val = P.named.val ++ L ∧ Newly P names.val (P.n.val + 1) L ⦄ := by
  unfold select.Selector.name select.Selector.name_loop
  step as ⟨m, hm⟩
  have key := span_loop (fun (iter1, v2) => select.Selector.name_loop.body P.f P.pairs names iter1 v2)
    (fun i (v : alloc.vec.Vec U8) => ∃ L, v.val = P.named.val ++ L ∧ L.length ≤ i ∧ Newly P names.val i L)
    (fun v => ∃ L, v.val = P.named.val ++ L ∧ Newly P names.val (P.n.val + 1) L) 1#usize m P.named (by simp; omega)
    ⟨[], by simp, by simp, by simp, fun s => by simp; omega⟩ ?_ ?_
  · step with key as ⟨L, v, h1, h2⟩
    exact ⟨v, L, rfl, h1, h2⟩
  · rintro i it it' v h1 hi e ⟨L, hv, hL, hN⟩
    simp only [select.Selector.name_loop.body, e, bind_tc_ok]
    have h1' : 1 ≤ i.val := h1
    step as ⟨s, hs⟩
    have es : s.val = i.val := by rw [hs, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hin : s ∈ v.val ↔ s ∈ P.named.val := by
      rw [hv, List.mem_append, hN.2]; exact ⟨fun x => x.resolve_right (by omega), .inl⟩
    have hlen : v.val.length < Usize.max := by rw [hv, List.length_append]; clear * - hL hl hi hm hn; scalar_tac
    step as ⟨b, hb⟩
    split_ifs with h2
    · step as ⟨c, hc⟩
      rw [deref_val] at hc
      split_ifs with h3
      · exact (spec_ok _).2 ⟨rfl, L, hv, by omega, hN.skip es fun x => x.2 (hin.1 (by simpa [hc] using h3))⟩
      · step as ⟨v2, hv2⟩
        exact ⟨L ++ [s], by rw [hv2, hv, List.append_assoc], by simp; omega,
          hN.take es h1' ⟨.inl (by simpa [hb] using h2), mt hin.2 (by simpa [hc] using h3)⟩⟩
    · step as ⟨k, hk⟩
      rw [deref_val] at hk
      have h2' : s ∉ names.val := by simpa [hb] using h2
      split_ifs with h4
      · step as ⟨c, hc⟩
        rw [deref_val] at hc
        split_ifs with h3
        · exact (spec_ok _).2 ⟨rfl, L, hv, by omega, hN.skip es fun x => x.2 (hin.1 (by simpa [hc] using h3))⟩
        · step as ⟨v2, hv2⟩
          exact ⟨L ++ [s], by rw [hv2, hv, List.append_assoc], by simp; omega,
            hN.take es h1' ⟨.inr (hk ▸ h4), mt hin.2 (by simpa [hc] using h3)⟩⟩
      · exact (spec_ok _).2 ⟨rfl, L, hv, by omega, hN.skip es fun x => h4 (show P.f.val < k.val from hk ▸ x.1.resolve_left h2')⟩
  · rintro it v e ⟨L, hv, -, hN⟩
    simp only [select.Selector.name_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨L, hv, hm ▸ hN⟩
theorem silence_spec (P : select.Selector) (silent : Slice U8) (hl : P.queue.val.length + silent.val.length ≤ 256)
    (hs : Indexed P.n.val silent.val) : select.Selector.silence P silent ⦃ Q => ∃ v, Q = { P with queue := v } ∧
      v.val = P.queue.val.filter (· ∉ silent.val) ++ silent.val ⦄ := by
  unfold select.Selector.silence select.Selector.silence_loop
  step as ⟨q, hq⟩
  rw [deref_val] at hq
  have hql : q.val.length ≤ P.queue.val.length := by rw [hq]; exact List.length_filter_le _ _
  have key := span_loop (fun (iter1, v) => select.Selector.silence_loop.body P.n silent iter1 v)
    (fun i (v : alloc.vec.Vec U8) => v.val = q.val ++ silent.val.take i) (fun v => v.val = q.val ++ silent.val)
    0#usize silent.len q (by simp) (by simp) ?_ ?_
  · step with key as ⟨v, h1⟩
    exact ⟨v, rfl, by rw [h1, hq]⟩
  · intro i it it' v _ hi e hv
    simp only [select.Selector.silence_loop.body, e, bind_tc_ok]
    have hi' : i.val < silent.val.length := by simpa using hi
    have := hs _ (List.getElem_mem hi')
    have hlen : v.val.length < Usize.max := by
      rw [hv, List.length_append, List.length_take]; clear * - hql hl; scalar_tac
    step as ⟨s, h1⟩
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, h1, this])]
    step as ⟨s', h2⟩
    step as ⟨v1, h3⟩
    rw [h3, hv, h2, take_snoc hi', List.append_assoc]
  · intro it v e hv
    simp only [select.Selector.silence_loop.body, e, bind_tc_ok]
    simpa using hv
end Refine.Moulin.Plan
