import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.PackedShowPairs
import Refine.MoulinMajorityFull.Proof.ProgramBase
import Rust.MoulinMajorityFull.Funs.PackedReveal
open MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup}

def sideOf : Kind → ℕ
  | .Nx => 1
  | .Tie | .Good => 2
  | _ => 0
def replyOf (k : ℕ) (κ : Kind) : ℕ := if 0 < sideOf κ then k else if κ = .Square then 2 else 1
def sideSum (k d : ℕ) (l : List (Kind × ℕ)) : ℕ :=
  ((l.filter fun x => sideOf x.1 = d).map fun x => replyOf k x.1).sum

theorem side_spec (κ : Kind) : Kind.side κ ⦃ r => r.val = sideOf κ ⦄ := by
  cases κ <;> simp [Kind.side, sideOf]
theorem len_spec (s : Reveal) : Reveal.len s ⦃ r => r.val = s.covers.val.length ⦄ := by
  simp [Reveal.len]
theorem replies_spec (s : Reveal) (k : Usize) (hk : k.val * s.covers.val.length + 2 * s.covers.val.length < Usize.size) :
    Reveal.replies s k ⦃ r => r.val = replyOf k.val s.kind * s.covers.val.length ⦄ := by
  have hs : Usize.size = Usize.max + 1 := by scalar_tac
  unfold Reveal.replies Kind.Insts.CoreCmpPartialEqKind.eq
  rcases hκ : s.kind <;>
    simp only [Kind.side, Reveal.len, replyOf, sideOf, bind_tc_ok] <;>
    simp [Aeneas.Std.Discriminant.read_discriminant, Kind.read_discriminant] <;> step*
theorem sideSum_append (k d : ℕ) (l : List (Kind × ℕ)) (s : Reveal) :
    sideSum k d (l ++ s.covers.val.map fun x => (s.kind, x.val)) =
      sideSum k d l + if sideOf s.kind = d then replyOf k s.kind * s.covers.val.length else 0 := by
  simp only [sideSum, List.filter_append, List.map_append, List.sum_append]
  congr 1
  split_ifs with h
  · rw [List.filter_eq_self.2 (by simp [h]), List.map_map]
    have e : ((fun x : Kind × ℕ => replyOf k x.1) ∘ fun x : U32 => (s.kind, x.val)) = fun _ => replyOf k s.kind := rfl
    rw [e, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  · rw [List.filter_eq_nil_iff.2 (by simp [h])]
    simp
theorem flat_take_succ (l : List Reveal) {j : ℕ} (hj : j < l.length) :
    flat (l.take (j + 1)) = flat (l.take j) ++ (l[j].covers.val.map fun x => (l[j].kind, x.val)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [flat, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
theorem sideSum_le (k d : ℕ) (l : List (Kind × ℕ)) : sideSum k d l ≤ (k + 2) * l.length := by
  induction l with
  | nil => simp [sideSum]
  | cons x l ih =>
    simp only [sideSum, List.filter_cons] at ih ⊢
    have hr : replyOf k x.1 ≤ k + 2 := by unfold replyOf; split_ifs <;> omega
    split_ifs <;> simp <;> nlinarith
theorem flat_take_le (l : List Reveal) (j : ℕ) : (flat (l.take j)).length ≤ (flat l).length := by
  simp only [flat, List.length_flatMap, List.length_map]
  exact ((List.take_sublist j l).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem counts_spec (shows : Slice Reveal) (k : Usize)
    (hk : (k.val + 2) * (flat shows.val).length < Usize.size) :
    counts shows k ⦃ r => r.1.val.map (·.val) = [sideSum k.val 0 (flat shows.val),
      sideSum k.val 1 (flat shows.val), sideSum k.val 2 (flat shows.val)] ∧ r.2.val = (flat shows.val).length ⦄ := by
  have hs : Usize.size = Usize.max + 1 := by scalar_tac
  unfold counts counts_loop
  refine Loop.range_loop _ shows.val.length
    (fun j s => s.1.val.map (·.val) = [sideSum k.val 0 (flat (shows.val.take j)), sideSum k.val 1 (flat (shows.val.take j)),
      sideSum k.val 2 (flat (shows.val.take j))] ∧ s.2.val = (flat (shows.val.take j)).length) _ _ _ (by simp) (by simp) ?_ ?_ ?_
  · simp [sideSum, flat, Array.repeat]
  · rintro i it it' ⟨sides, shown⟩ hi e ⟨h1, h2⟩
    dsimp only
    simp only [counts_loop.body, e, bind_tc_ok]
    have hft := flat_take_succ shows.val hi
    have hle := flat_take_le shows.val (i.val + 1)
    have hb : (k.val + 2) * (flat (shows.val.take (i.val + 1))).length < Usize.size := by nlinarith
    rw [hft] at hb
    simp only [List.length_append, List.length_map] at hb
    have hsub : ∀ d, sideSum k.val d (flat (shows.val.take i.val)) ≤ (k.val + 2) * (flat (shows.val.take i.val)).length :=
      fun d => sideSum_le _ _ _
    step as ⟨s, s_post⟩
    step with replies_spec s k (by rw [s_post]; nlinarith) as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    step with side_spec as ⟨i2, hi2⟩
    have hi2' : i2.val < 3 := by rw [hi2]; unfold sideOf; split <;> omega
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = sideSum k.val i2.val (flat (shows.val.take i.val)) := by
      have e := congrArg (fun l => l[i2.val]?) h1
      simp only [List.getElem?_map] at e
      rw [List.getElem?_eq_getElem (by simp; omega)] at e
      simp only [Option.map_some] at e
      have eR : [sideSum k.val 0 (flat (shows.val.take i.val)), sideSum k.val 1 (flat (shows.val.take i.val)),
          sideSum k.val 2 (flat (shows.val.take i.val))][i2.val]? = some (sideSum k.val i2.val (flat (shows.val.take i.val))) := by
        rcases (by omega : i2.val = 0 ∨ i2.val = 1 ∨ i2.val = 2) with h | h | h <;> simp [h]
      rw [eR] at e
      rw [hi3]
      exact Option.some.inj e
    step as ⟨i4, hi4⟩
    · have := hsub i2.val
      rw [hi3v, hi1, s_post]
      have : replyOf k.val (shows.val[i.val]).kind ≤ k.val + 2 := by unfold replyOf; split_ifs <;> omega
      nlinarith
    step as ⟨a, ha⟩
    step as ⟨s2, hs2⟩
    step with len_spec as ⟨i5, hi5⟩
    step as ⟨shown1, hsh⟩
    refine ⟨(a, shown1), rfl, ?_, ?_⟩
    · rw [ha, hft]
      simp only [Std.Array.set_val_eq, List.map_set]
      rw [h1]
      subst hs1
      simp only [sideSum_append]
      rw [hi4, hi3v, hi1, s_post, ← hi2]
      rcases (by omega : i2.val = 0 ∨ i2.val = 1 ∨ i2.val = 2) with h | h | h <;> simp [h]
    · rw [hsh, hi5, hs2, h2, hft]
      simp
  · rintro it ⟨sides, shown⟩ e ⟨h1, h2⟩
    dsimp only
    simp only [counts_loop.body, e, bind_tc_ok]
    simp only [List.take_length] at h1 h2
    exact ⟨_, rfl, h1, h2⟩

theorem sideSum_eq (k d : ℕ) (l : List (Kind × ℕ)) :
    sideSum k d l = (l.map fun x => if sideOf x.1 = d then replyOf k x.1 else 0).sum := by
  induction l with
  | nil => simp [sideSum]
  | cons x l ih => simp only [sideSum, List.filter_cons] at ih ⊢; split_ifs with h <;> simp_all
theorem list_sum_range (g : ℕ → ℕ) (N : ℕ) : ((List.range N).map g).sum = ∑ j ∈ Finset.range N, g j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem kindAt_tail {t} (ht : Ok t) (r : Broadcast G) {n j : ℕ} (hn : 4 ≤ n ∧ n ≤ 10) (ha : Packed.ahead t n ≤ j)
    (hj : j < openedIn t n) : kindAt t r n j = .Masked := by
  have hsl := shows_len ht.facts coins_prof r (n := n) (by simp; omega)
  have hA : Packed.ahead t n = (leading t r n).length := (leading_len r n).symm
  have hx : j < (showsAt t r n).length := by omega
  have hne : ((showsAt t r n)[j]).pairs ≠ [] := by
    simp only [showsAt, if_neg (by omega : n ≠ 3), if_pos (by omega : n < 11)] at hx ⊢
    simp only [less] at hx ⊢
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_map, List.getElem_zipIdx]
    exact (claimsAt_pairs ht).1 n (by simp; omega) _ (List.getElem_mem _)
  have hB : n = 5 ∨ n = 6 → polysPerVector t ≤ j := fun h => by simpa [Packed.ahead, h] using ha
  unfold kindAt
  rw [if_neg (by omega), if_neg (fun h => by have := hB (Or.inl h.1); omega),
    if_neg (fun h => by have := hB (Or.inr h.1); omega), if_neg (by omega), List.getElem?_eq_getElem hx]
  simp [hne]
theorem kindAt_eleven {t} (ht : Ok t) (r : Broadcast G) {j : ℕ} (hj : j < openedIn t 11) :
    kindAt t r 11 j = if 2 * attemptGroups t ≤ j then .Tie else .Good := by
  have hsl := shows_len ht.facts coins_prof r (n := 11) (by simp)
  by_cases h : 2 * attemptGroups t ≤ j
  · simp [kindAt, h]
  · have hx : j < (showsAt t r 11).length := by omega
    have he : ((showsAt t r 11)[j]).pairs = [] := by
      simp only [showsAt, if_neg (by omega : (11 : ℕ) ≠ 3), if_neg (by omega : ¬ (11 : ℕ) < 11)] at hx ⊢
      simp only [List.getElem_map]
      exact (claimsAt_pairs ht).2 _ (List.getElem_mem _)
    simp [kindAt, h, List.getElem?_eq_getElem hx, he]
theorem sides_round {t} (ht : Ok t) (r : Broadcast G) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) :
    [sideSum t.slots 0 (opensIn t r n), sideSum t.slots 1 (opensIn t r n), sideSum t.slots 2 (opensIn t r n)] =
      [gives t false n, gives t true n, if n = 11 then t.slots * openedIn t 11 else 0] ∧
    (opensIn t r n).length = openedIn t n := by
  have hlen : (opensIn t r n).length = openedIn t n := by simp [opensIn]
  refine ⟨?_, hlen⟩
  have key : ∀ d, sideSum t.slots d (opensIn t r n) = ∑ j ∈ Finset.range (openedIn t n),
      (if sideOf (kindAt t r n j) = d then replyOf t.slots (kindAt t r n j) else 0) := by
    intro d; rw [sideSum_eq, opensIn, List.map_map, list_sum_range]; rfl
  rw [key 0, key 1, key 2]
  rcases (by omega : n = 3 ∨ (4 ≤ n ∧ n ≤ 10) ∨ n = 11) with rfl | hn | rfl
  · have hk : ∀ j, kindAt t r 3 j = .Square := fun j => by simp [kindAt]
    simp [hk, sideOf, replyOf, gives, openedIn, Packed.ahead, zeroed, mul_comm]
  · obtain ⟨h4, h10⟩ := hn
    have hne11 : n ≠ 11 := by omega
    have hs : openedIn t n = Packed.ahead t n + zeroed t n := by simp [openedIn, hne11]
    set K : Kind := if n = 5 then .Mixed else .Nx with hK
    have hlead : ∀ j ∈ Finset.range (Packed.ahead t n), kindAt t r n j = K := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have h56 : n = 5 ∨ n = 6 := by by_contra h; simp only [Packed.ahead, if_neg h] at hj'; omega
      have hjB : j < polysPerVector t := by simpa [Packed.ahead, h56] using hj'
      rcases h56 with rfl | rfl <;> simp [kindAt, hjB, hK]
    have htail : ∀ j ∈ Finset.Ico (Packed.ahead t n) (openedIn t n), kindAt t r n j = .Masked :=
      fun j hj => kindAt_tail ht r ⟨h4, h10⟩ (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    have hsum : ∀ d, ∑ j ∈ Finset.range (openedIn t n), (if sideOf (kindAt t r n j) = d then replyOf t.slots (kindAt t r n j) else 0) =
        Packed.ahead t n * (if sideOf K = d then replyOf t.slots K else 0) + zeroed t n * (if 0 = d then 1 else 0) := by
      intro d
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : Packed.ahead t n ≤ openedIn t n),
        Finset.sum_const_nat (fun j hj => by rw [hlead j hj]), Finset.sum_const_nat (fun j hj => by rw [htail j hj]),
        Finset.card_range, Nat.card_Ico, show openedIn t n - Packed.ahead t n = zeroed t n by omega]
      simp [sideOf, replyOf]
    rw [hsum 0, hsum 1, hsum 2]
    have hgf : gives t false n = zeroed t n + if n = 5 then polysPerVector t else 0 := by
      simp [gives, show n ≠ 2 by omega, show n ≠ 3 by omega, show 4 ≤ n by omega, h10]
    have hgt : gives t true n = if n = 6 then t.slots * polysPerVector t else 0 := by
      simp [gives, show n ≠ 2 by omega]
    rw [hgf, hgt, if_neg hne11]
    by_cases h5 : n = 5
    · subst h5; simp [hK, sideOf, replyOf, Packed.ahead]; ring
    by_cases h6 : n = 6
    · subst h6; simp [hK, sideOf, replyOf, Packed.ahead]; ring
    · simp [Packed.ahead, h5, h6]
  · have hk : ∀ j ∈ Finset.range (openedIn t 11), (if sideOf (kindAt t r 11 j) = 0 then replyOf t.slots (kindAt t r 11 j) else 0) = 0 ∧
        (if sideOf (kindAt t r 11 j) = 1 then replyOf t.slots (kindAt t r 11 j) else 0) = 0 ∧
        (if sideOf (kindAt t r 11 j) = 2 then replyOf t.slots (kindAt t r 11 j) else 0) = t.slots := by
      intro j hj
      rw [kindAt_eleven ht r (Finset.mem_range.1 hj)]
      split_ifs <;> simp_all [sideOf, replyOf]
    rw [Finset.sum_congr rfl (fun j hj => (hk j hj).1), Finset.sum_congr rfl (fun j hj => (hk j hj).2.1),
      Finset.sum_congr rfl (fun j hj => (hk j hj).2.2)]
    simp [gives, mul_comm]
end Refine.MoulinMajorityFull.Packed
