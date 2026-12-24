import Refine.Frazil.Proof.Honest.Commit.Pads
/-! # The pads of Commit cancel -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.Frazil.Proof.Commit Refine.SeedEngine.Batch.Proof
open frazil.profile (Profile)
open Common (Bytes)

namespace Commit
/-- pr adds modulo 2^n. -/
theorem pr_sum {m n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (s : Finset ℕ) (y : ℕ → GR m n) :
    ((∑ j ∈ s, prG m n (y j) : ℕ) : Zn n) = prG m n (∑ j ∈ s, y j) := by
  have hb := hm.bounds
  have key := coordsOn_get (monic_G hm n) (degree_G hm h1) (fun c => ∑ j ∈ s, (coordsG m n (y j))[c]!) (i := 0) (by omega)
  have e : along (genG m n) m (fun c => ∑ j ∈ s, (coordsG m n (y j))[c]!) = ∑ j ∈ s, y j := by
    simp only [along, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ((galois_holds n h1).2.2.2.2.2.2 m hm).2.1 (y j)
  rw [prG, coordsG, ← e, genG, key, ZMod.natCast_mod]
  rfl
theorem pr_int {m n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (v : ℤ) : ((prG m n (v : GR m n) : ℕ) : Zn n) = v := by
  have hb := hm.bounds
  have key := coordsOn_get (monic_G hm n) (degree_G hm h1) (fun c => if c = 0 then (v : Zn n).val else 0) (i := 0) (by omega)
  have e : along (genG m n) m (fun c => if c = 0 then (v : Zn n).val else 0) = v := by
    rw [along, Finset.sum_eq_single 0 (fun c _ ne => by simp [ne]) (fun c => absurd (Finset.mem_range.2 (by omega)) c), if_pos rfl, pow_zero,
      mul_one, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val, map_intCast]
  rw [prG, coordsG, ← e, genG, key, ZMod.natCast_mod, if_pos rfl, ZMod.natCast_zmod_val]

theorem mapM_range {β : Type} (f : ℕ → Option β) (g : ℕ → β) : ∀ {l : List ℕ}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_range f g fun x hx => h x (by simp [hx])]; rfl
theorem read_parts {p : Profile} (c : ¬ Pulls p 3) {a j : ℕ} {u v : List ℕ} (hu : u.length = (sentPlaces p 0 a j).length) (lu : ∀ y ∈ u, y < q)
    (hv : v.length = (sentPlaces p 1 a j).length) (lv : ∀ y ∈ v, y < q) :
    readParts p a j (pack 23 u ++ pack p.digits.val (v.map fun d => 2 ^ p.digits.val * d / q)) = some (u, v.map fun d => 2 ^ p.digits.val * d / q) := by
  have l1 : (pack 23 u).length = wideBytes p a j := by rw [Codes.pack_length, hu, wideBytes, if_neg c]
  have small : ∀ y ∈ v.map fun d => 2 ^ p.digits.val * d / q, y < 2 ^ p.digits.val := fun y hy => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q]; exact Nat.mul_lt_mul_of_pos_left (lv d hd) (Nat.two_pow_pos _))
  have e := Codes.unpack_pack small
  rw [List.length_map, hv] at e
  rw [readParts, if_pos (by rw [List.length_append, l1, Codes.pack_length, List.length_map, hv, commitBytes]), List.take_left' l1,
    List.drop_left' l1, if_neg c, ← hu, Codes.unpackQ_pack lu, Option.bind_some, e, Option.map_some]
end Commit
open Commit

theorem commits_holds : Commits := by
  intro g sh x p n hp own
  have sz := hp.sizes
  refine ⟨fun layer γ a seed h y H => ?_, fun a ha U i s v => ?_⟩
  · have pe : ∀ j < n, (sh j).group.profile = p := fun j hj => by rw [(own j hj).1]
    have : ∀ j, ∃ u v : List ℕ × Heads, j < n →
        Upto (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) 0 (nats (x j).mask.val) (h j) n u ∧
        Upto (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) 1 (image (sh j) (x j)) u.2 n v ∧
        y j = (pack 23 u.1 ++ pack p.digits.val (v.1.map fun d => 2 ^ p.digits.val * d / q), v.2) := fun j => by
      by_cases hj : j < n
      · obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 (H j hj).2
        obtain ⟨v, ev, e⟩ := Option.map_eq_some_iff.1 e
        have a1 := part_facts _ _ _ _ _ _ _ _ (pe j hj ▸ hp) eu
        have a2 := part_facts _ _ _ _ _ _ _ _ (pe j hj ▸ hp) ev
        rw [pe j hj] at a1 a2 e
        rw [if_neg (hp.bare.pulls 3)] at e
        exact ⟨u, v, fun _ => ⟨a1, a2, e.symm⟩⟩
      · exact ⟨default, default, fun c => absurd c hj⟩
    choose u v huv using this
    have tape : ∀ j < n, ∀ l < n, commitTape (sh j) (layer j) γ l = commitTape (sh l) (layer l) γ j := fun j hj l hl => by
      simp only [commitTape, (own j hj).1, (own j hj).2, (own l hl).1, (own l hl).2, ((H j hj).1 l hl).1, min_comm j l, max_comm j l]
    have first : ∀ j < n, ∀ l < n, (u j).2 l = (u l).2 j := fun j hj l hl => by
      rw [(huv j hj).1.heads, (huv l hl).1.heads, tape j hj l hl, pe j hj, pe l hl, (own j hj).2, (own l hl).2, both_symm, ((H j hj).1 l hl).2]
    refine ⟨fun j hj l hl => ?_, ?_⟩
    · rw [(huv j hj).2.2, (huv l hl).2.2]
      show (v j).2 l = (v l).2 j
      rw [(huv j hj).2.1.heads, (huv l hl).2.1.heads, tape j hj l hl, pe j hj, pe l hl, (own j hj).2, (own l hl).2, both_symm, first j hj l hl]
    have lens : ∀ j < n, (u j).1.length = (sentPlaces p 0 a j).length ∧ (v j).1.length = (sentPlaces p 1 a j).length := fun j hj => by
      have a1 := (huv j hj).1.length; have a2 := (huv j hj).2.1.length
      rw [pe j hj, (own j hj).2] at a1 a2
      exact ⟨a1, a2⟩
    have reads := mapM_range (fun j => readParts p a j ((List.range n).map (y · |>.1))[j]!)
      (fun j => ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q)) (l := List.range n) fun j hj => by
        have hj := List.mem_range.1 hj
        rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, (huv j hj).2.2]
        exact read_parts (hp.bare.pulls 3) (lens j hj).1 (huv j hj).1.low (lens j hj).2 (huv j hj).2.1.low
    refine ⟨_, _, by unfold addParts; simp only [if_neg (show ¬ Pulls g.profile 3 from hp.bare.pulls 3)]; rw [reads]; rfl, fun k hk => ?_⟩
    intro U i M hi hM
    have hU : U < 2 ^ n := panel_lt hp.toLoose ..
    obtain ⟨lo, -, hc⟩ := in_piece hp hi
    let pad (j l : ℕ) : Fq := ((next (commitTape (sh j) (layer j) γ l) (len p 0 k)
      (headAt (commitTape (sh j) (layer j) γ l) (Both p 0 a j l) (len p 0) (h j l) k)).1[i.val - cut p (places 0) k]! : ℕ)
    have sym : ∀ j ∈ members U, ∀ l ∈ members U, pad j l = pad l j := fun j hj l hl => by
      have hj := member_lt hU hj; have hl := member_lt hU hl
      simp only [pad, tape j hj l hl, both_symm p 0 a j l, ((H j hj).1 l hl).2]
    have each : ∀ j ∈ members U, ((sentAt p 0 a j (u j).1 i.val : ℕ) : Fq) =
        (rounding (ringBits p 0) (ringShare (sh j) (x j) 0 U i) (noiseAt p (seed j) 0 ((sentPlaces p 0 a j).idxOf i.val)) : Fq) -
        weight pointQ 0 U j * ((nats (x j).mask.val)[i.val]! : ℕ) + (((rising U).filter (· ≠ j)).map fun l => signed (decide (j < l)) (pad j l)).sum :=
      fun j hj => by
      have jn := member_lt hU hj
      have bit : (panel p 0 a k).testBit j := (mem_members.1 hj).2
      have at' := place_at hp (x := a) (j := j) hi n hk
      rw [if_pos bit] at at'
      have val := (huv j jn).1.values k hk
      rw [pe j jn, (own j jn).2] at val
      have val := val bit _ hc
      rw [sentAt, lookup_idx (l := sentPlaces p 0 a j) (lens j jn).1.ge at'.1, Option.getD_some, sent_eq, at'.2, val, Nat.add_sub_cancel' lo, term, pe j jn, (own j jn).2,
        if_pos rfl, (rising_nodup _).erase_eq_filter, muWeight, if_neg hp.loose]
      rw [show (List.filter (fun l => l != j) (rising (panel p 0 a k))) = (rising U).filter (· ≠ j) from
        List.filter_congr fun l _ => by simp [bne, Bool.beq_eq_decide_eq]]
      ring
    have total : ((∑ j ∈ Finset.range n, sentAt p 0 a j (u j).1 i.val : ℕ) : Fq) = ∑ j ∈ members U, ((sentAt p 0 a j (u j).1 i.val : ℕ) : Fq) := by
      rw [Nat.cast_sum]
      refine (Finset.sum_subset (fun j hj => Finset.mem_range.2 (member_lt hU hj)) fun j hj out => ?_).symm
      have at' := place_at hp (x := a) (j := j) hi n hk
      rw [if_neg fun c => out (mem_members.2 ⟨by have := Finset.mem_range.1 hj; omega, c⟩)] at at'
      rw [sentAt, sent_eq, lookup_none at', Option.getD_none, Nat.cast_zero]
    have card : p.f.val < (members U).card := by
      rw [← rising_length, length_panel hp.toLoose (by omega)]; exact (hp.panels_le 0 (by omega)).1
    have mask := Shares.interp hM (apartQ hp (s := 0) (by omega)) hU card
    refine Eq.trans (?_ : _ = ((∑ j ∈ Finset.range n, sentAt p 0 a j (u j).1 i.val : ℕ) : Fq)) ?_
    · refine congrArg Nat.cast (Finset.sum_congr rfl fun j hj => ?_)
      rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range]
    · rw [total, Finset.sum_congr rfl each, Finset.sum_add_distrib, cancel U pad sym, add_zero, Finset.sum_sub_distrib, mask]
  · intro m r hs hU hc slot hv
    have hm : Degree m := hp.degree.1
    have h1 : 1 ≤ r := by
      have := ringBits_le p
      show 1 ≤ ringBits p a
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
    have sum := Shares.interp hv (apartG hp hs r) hU hc
    have e : ∀ j ∈ members U, ringShare (sh j) (x j) a U i = prG m r (scaleOf p a *
        (weight (pointG m r) (inG m r (slotAt p s)) U j * laneG m r (places a) ((x j).x.val[a]!).val i)) := fun j hj => by
      have jn := member_lt hU hj
      obtain ⟨e1, e2⟩ := own j jn
      have e3 := slot j jn
      simp only [ringShare]
      rw [e1, e2, e3, mul_right_comm, mul_comm _ (scaleOf p a : GR m r)]
    rw [Finset.sum_congr rfl e, pr_sum hm h1, ← Finset.mul_sum, sum,
      show (scaleOf p a : GR m r) * v = ((scaleOf p a * v : ℤ) : GR m r) by push_cast; rfl, pr_int hm h1]
    push_cast; rfl

end Refine.Frazil.Honest
