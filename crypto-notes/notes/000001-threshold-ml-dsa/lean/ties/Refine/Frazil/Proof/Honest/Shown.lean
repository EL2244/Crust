import Refine.Frazil.Statement.Shown
import Refine.Frazil.Proof.Honest.Commit
/-! # The commitment that honest holders show -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.Frazil.Proof.Commit Refine.SeedEngine.Batch.Proof
open frazil.profile (Profile)
open Common (Bytes Vec modq)
open Commit

namespace Shown
variable {p : Profile} (hp : Listed p) {a x j k i : ℕ}
include hp
/-- Each place lies in one piece. -/
theorem piece_of (hi : i < places a) : ∃ k < p.n.val, i ∈ placesOf p a k := by
  obtain ⟨c0, cn, mono⟩ := cut_le hp.toTabled (places a)
  have ex : ∃ m, i < cut p (places a) m := ⟨_, cn.symm ▸ hi⟩
  have top := Nat.find_spec ex
  have le : Nat.find ex ≤ p.n.val := Nat.find_min' ex (cn.symm ▸ hi)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by rw [e, c0] at top; omega
  have low := Nat.find_min ex (m := k) (by omega)
  rw [hk] at top le
  exact ⟨k, le, List.mem_range'_1.2 (by omega)⟩
theorem one_piece {M : Type} [AddCommMonoid M] (hk : k < p.n.val) (hi : i ∈ placesOf p a k) (f : ℕ → M) :
    ∑ m ∈ Finset.range p.n.val with i ∈ placesOf p a m, f m = f k := by
  refine Finset.sum_eq_single k (fun m hm ne => ?_) fun c => absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hi⟩) c
  have h1 := in_piece hp hi
  have h2 := in_piece hp (Finset.mem_filter.1 hm).2
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · have := (cut_le hp.toTabled (places a)).2.2 (m + 1) k c; omega
  · have := (cut_le hp.toTabled (places a)).2.2 (k + 1) m c; omega
/-- What the holders send for a place comes from the panel of its piece. -/
theorem sent_sum (hk : k < p.n.val) (hi : i ∈ placesOf p a k) (u : ℕ → List ℕ) (φ : ℕ → ℕ)
    (hu : ∀ j < p.n.val, (u j).length = (sentPlaces p a x j).length) :
    ∑ j ∈ Finset.range p.n.val, sentAt p a x j ((u j).map φ) i =
      ∑ j ∈ members (panel p a x k), φ ((u j)[(sentPlaces p a x j).idxOf i]!) := by
  have hU : panel p a x k < 2 ^ p.n.val := panel_lt hp.toLoose ..
  have sz := hp.sizes
  rw [← Finset.sum_subset (s₁ := members (panel p a x k)) (fun j hj => Finset.mem_range.2 (member_lt hU hj)) fun j hj out => ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have at' := place_at hp (x := x) (j := j) hi _ hk
    rw [if_pos (mem_members.1 hj).2] at at'
    have e := hu j (member_lt hU hj)
    have lt : (sentPlaces p a x j).idxOf i < (u j).length := e ▸ List.idxOf_lt_length_of_mem at'.1
    rw [sentAt, lookup_idx (l := sentPlaces p a x j) (by rw [List.length_map, e]) at'.1, Option.getD_some,
      getElem!_pos _ _ (by rwa [List.length_map]), List.getElem_map, getElem!_pos (u j) _ lt]
  · have at' := place_at hp (x := x) (j := j) hi _ hk
    rw [if_neg fun c => out (mem_members.2 ⟨by have := Finset.mem_range.1 hj; omega, c⟩)] at at'
    rw [sentAt, sent_eq, lookup_none at', Option.getD_none]
/-- The pads cancel in each part. -/
theorem padded_sum (hk : k < p.n.val) (hi : i ∈ placesOf p a k) (sh : ℕ → key.Share) (n : ℕ → items.Nonce) (t : ℕ → ℕ → Tape)
    (seed : ℕ → Bytes) (v : ℕ → List ℕ) (h : ℕ → Heads) (u : ℕ → List ℕ × Heads)
    (own : ∀ j < p.n.val, (sh j).group.profile = p ∧ (sh j).me.val = j)
    (sym : ∀ j < p.n.val, ∀ l < p.n.val, t j l = t l j ∧ h j l = h l j)
    (up : ∀ j < p.n.val, Upto (sh j) (t j) (n j) x (seed j) a (v j) (h j) p.n.val (u j)) :
    let U := panel p a x k
    ∑ j ∈ members U, ((u j).1[(sentPlaces p a x j).idxOf i]! : Fq) =
      ∑ j ∈ members U, term (sh j) (n j) a U (v j) i (noiseAt p (seed j) a ((sentPlaces p a x j).idxOf i)) := by
  intro U
  have hU : U < 2 ^ p.n.val := panel_lt hp.toLoose ..
  obtain ⟨lo, -, hc⟩ := in_piece hp hi
  let pad (j l : ℕ) : Fq := ((next (t j l) (len p a k) (headAt (t j l) (Both p a x j l) (len p a) (h j l) k)).1[i - cut p (places a) k]! : ℕ)
  have both : ∀ j ∈ members U, ∀ l ∈ members U, pad j l = pad l j := fun j hj l hl => by
    have := sym j (member_lt hU hj) l (member_lt hU hl)
    simp only [pad, this.1, this.2, both_symm p a x j l]
  have each : ∀ j ∈ members U, ((u j).1[(sentPlaces p a x j).idxOf i]! : Fq) =
      term (sh j) (n j) a U (v j) i (noiseAt p (seed j) a ((sentPlaces p a x j).idxOf i)) +
        (((rising U).filter (· ≠ j)).map fun l => signed (decide (j < l)) (pad j l)).sum := fun j hj => by
    have jn := member_lt hU hj
    have bit : (panel p a x k).testBit j := (mem_members.1 hj).2
    have at' := place_at hp (x := x) (j := j) hi _ hk
    rw [if_pos bit] at at'
    have val := (up j jn).values k hk
    rw [(own j jn).1, (own j jn).2] at val
    have val := val bit _ hc
    rw [sent_eq, at'.2, val, Nat.add_sub_cancel' lo, (rising_nodup _).erase_eq_filter]
    rw [show (List.filter (fun l => l != j) (rising (panel p a x k))) = (rising U).filter (· ≠ j) from
      List.filter_congr fun l _ => by simp [bne, Bool.beq_eq_decide_eq]]
  rw [Finset.sum_congr rfl each, Finset.sum_add_distrib, cancel U pad both, add_zero]
omit hp

/-- The top digits give the sum up to a small error. -/
theorem top_digits (s : Finset ℕ) (d : ℕ → ℕ) (r : ℕ) : ∃ ε : ℤ, 2 ^ (r + 1) * |ε| ≤ s.card * q + 2 ^ r ∧
    (((q * (2 * ((∑ j ∈ s, 2 ^ r * d j / q) % 2 ^ r) + s.card) + 2 ^ r) / 2 ^ (r + 1) : ℕ) : Fq) = ∑ j ∈ s, (d j : Fq) + ε := by
  set S := ∑ j ∈ s, 2 ^ r * d j / q
  set ρ := ∑ j ∈ s, 2 ^ r * d j % q
  have split : 2 ^ r * ∑ j ∈ s, d j = q * S + ρ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Nat.div_add_mod _ _).symm
  have small : ρ ≤ s.card * q := by
    simpa using Finset.sum_le_card_nsmul s (fun j => 2 ^ r * d j % q) q fun j _ => (Nat.mod_lt _ q_pos).le
  set c := (q * (2 * (S % 2 ^ r) + s.card) + 2 ^ r) / 2 ^ (r + 1)
  have h1 := Nat.div_add_mod (q * (2 * (S % 2 ^ r) + s.card) + 2 ^ r) (2 ^ (r + 1))
  have h2 := Nat.mod_lt (q * (2 * (S % 2 ^ r) + s.card) + 2 ^ r) (Nat.two_pow_pos (r + 1))
  have h3 := Nat.div_add_mod S (2 ^ r)
  set η := (q * (2 * (S % 2 ^ r) + s.card) + 2 ^ r) % 2 ^ (r + 1)
  set m := S / 2 ^ r
  set J := S % 2 ^ r
  set D := ∑ j ∈ s, d j with hD
  refine ⟨c + q * m - D, ?_, ?_⟩
  · have key : (2 : ℤ) ^ (r + 1) * (c + q * m - D) = s.card * q - 2 * ρ + 2 ^ r - η := by
      have a1 : (2 : ℤ) ^ (r + 1) * c + η = q * (2 * J + s.card) + 2 ^ r := by exact_mod_cast h1
      have a2 : (2 : ℤ) ^ r * m + J = S := by exact_mod_cast h3
      have a3 : (2 : ℤ) ^ r * D = q * S + ρ := by exact_mod_cast split
      rw [pow_succ] at a1 ⊢
      linear_combination a1 + 2 * q * a2 - 2 * a3
    have b1 : (ρ : ℤ) ≤ s.card * q := by exact_mod_cast small
    have b2 : (η : ℤ) < 2 ^ r * 2 := by rw [← pow_succ]; exact_mod_cast h2
    have b3 : (0 : ℤ) ≤ ρ := Int.natCast_nonneg _
    have b4 : (0 : ℤ) ≤ η := Int.natCast_nonneg _
    rw [← abs_of_pos (a := (2 : ℤ) ^ (r + 1)) (by positivity), ← abs_mul, key, abs_le]
    constructor <;> linarith
  · rw [← Nat.cast_sum, ← hD]
    rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self]
    ring

theorem app_sub (A : Common.Mat) (u v : Vec 5 Fq) (i : Fin (6 * 256)) : A.app (u - v) i = A.app u i - A.app v i := by
  simp only [Common.Mat.app, Common.ringMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem app_shares {d S : ℕ} (A : Common.Mat) {u : ℕ → Vec 5 Fq} {v : Vec 5 Fq} (h : ∀ i, Shares pointQ 0 d S (u · i) (v i))
    (i : Fin (6 * 256)) : Shares pointQ 0 d S (fun j => A.app (u j) i) (A.app v i) := by
  simp only [Common.Mat.app, Common.ringMul]
  exact Shares.sum _ fun c _ => Shares.sum _ fun e _ => (h _).mul_left _
end Shown
open Shown

theorem shown_holds : Shown := by
  intro g sh x layer γ a seed h y μ p n r hp H hμ Y₁ Y₂
  have sz := hp.sizes
  have pe : ∀ j < n, (sh j).group.profile = p := fun j hj => by rw [(H j hj).1]
  have own : ∀ j < n, (sh j).group.profile = p ∧ (sh j).me.val = j := fun j hj => ⟨pe j hj, (H j hj).2.1⟩
  have : ∀ j, ∃ u v : List ℕ × Heads, j < n →
      Upto (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) 0 (nats (x j).mask.val) (h j) n u ∧
      Upto (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) 1 (image (sh j) (x j)) u.2 n v ∧
      y j = (pack 23 u.1 ++ pack p.digits.val (v.1.map fun d => 2 ^ p.digits.val * d / q), v.2) := fun j => by
    by_cases hj : j < n
    · obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 (H j hj).2.2.2
      obtain ⟨v, ev, e⟩ := Option.map_eq_some_iff.1 e
      have a1 := part_facts _ _ _ _ _ _ _ _ (pe j hj ▸ hp) eu
      have a2 := part_facts _ _ _ _ _ _ _ _ (pe j hj ▸ hp) ev
      rw [pe j hj] at a1 a2 e
      rw [if_neg (hp.bare.pulls 3)] at e
      exact ⟨u, v, fun _ => ⟨a1, a2, e.symm⟩⟩
    · exact ⟨default, default, fun c => absurd c hj⟩
  choose u v huv using this
  have tape : ∀ j < n, ∀ l < n, commitTape (sh j) (layer j) γ l = commitTape (sh l) (layer l) γ j := fun j hj l hl => by
    simp only [commitTape, (H j hj).1, (H j hj).2.1, (H l hl).1, (H l hl).2.1, ((H j hj).2.2.1 l hl).1, min_comm j l, max_comm j l]
  have first : ∀ j < n, ∀ l < n, (u j).2 l = (u l).2 j := fun j hj l hl => by
    rw [(huv j hj).1.heads, (huv l hl).1.heads, tape j hj l hl, pe j hj, pe l hl, (own j hj).2, (own l hl).2, both_symm,
      ((H j hj).2.2.1 l hl).2]
  have lens : ∀ j < n, (u j).1.length = (sentPlaces p 0 a j).length ∧ (v j).1.length = (sentPlaces p 1 a j).length := fun j hj => by
    have a1 := (huv j hj).1.length; have a2 := (huv j hj).2.1.length
    rw [pe j hj, (own j hj).2] at a1 a2
    exact ⟨a1, a2⟩
  have reads := mapM_range (fun j => readParts p a j ((List.range n).map (y · |>.1))[j]!)
    (fun j => ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q)) (l := List.range n) fun j hj => by
      have hj := List.mem_range.1 hj
      rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, (huv j hj).2.2]
      exact read_parts (hp.bare.pulls 3) (lens j hj).1 (huv j hj).1.low (lens j hj).2 (huv j hj).2.1.low
  have got : ∀ j ∈ Finset.range n, ((List.range n).map fun j => ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q))[j]! =
      ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q) := fun j hj => by
    rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range]
  have panel' : ∀ b < 2, ∀ k, panel p b a k < 2 ^ n ∧ (members (panel p b a k)).card = panelSize p b ∧ p.f.val < panelSize p b ∧
      members (panel p b a k) ⊆ members (everyone p) := fun b hb k => by
    have hU : panel p b a k < 2 ^ n := panel_lt hp.toLoose ..
    refine ⟨hU, by rw [← rising_length, length_panel hp.toLoose hb], (hp.panels_le b hb).1, fun j hj => ?_⟩
    have jn := member_lt hU hj
    exact mem_members.2 ⟨by omega, by simp [everyone, Nat.testBit_two_pow_sub_one, jn, n]⟩
  have part0 : ∀ i : Fin (5 * 256), ((∑ j ∈ Finset.range n, sentAt p 0 a j (u j).1 i.val : ℕ) : Fq) = modq Y₁ i - μ i := fun i => by
    obtain ⟨k, hk, hi⟩ := piece_of hp (a := 0) (i := i.val) i.isLt
    obtain ⟨hU, card, more, sub⟩ := panel' 0 (by omega) k
    have s1 := sent_sum hp (x := a) hk hi (fun j => (u j).1) id fun j hj => (lens j hj).1
    have s2 := padded_sum hp (x := a) hk hi sh x _ seed _ h u own (fun j hj l hl => ⟨tape j hj l hl, ((H j hj).2.2.1 l hl).2⟩)
      fun j hj => (huv j hj).1
    have mask := Shares.interp ((hμ i).subset sub) (apartQ hp (s := 0) (by omega)) hU (card ▸ more)
    simp only [List.map_id, id] at s1
    rw [s1, Nat.cast_sum, s2, ← mask, modq, show Y₁ i = rounded p sh x seed a 0 i from rfl, rounded, one_piece hp hk hi, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [term, (own j (member_lt hU hj)).1, (own j (member_lt hU hj)).2, muWeight, if_neg hp.loose, if_pos rfl]
    ring
  have part1 : ∀ i : Fin (6 * 256), ∃ ε : ℤ, 2 ^ (r + 1) * |ε| ≤ panelSize p 1 * q + 2 ^ r ∧
      (((q * (2 * ((∑ j ∈ Finset.range n, sentAt p 1 a j ((v j).1.map fun d => 2 ^ r * d / q) i.val) % 2 ^ r) + panelSize p 1) + 2 ^ r) /
        2 ^ (r + 1) : ℕ) : Fq) = (Y₂ i : Fq) + (matrix g).app μ i + ε := fun i => by
    obtain ⟨k, hk, hi⟩ := piece_of hp (a := 1) (i := i.val) i.isLt
    obtain ⟨hU, card, more, sub⟩ := panel' 1 (by omega) k
    have s1 := sent_sum hp (x := a) hk hi (fun j => (v j).1) (fun d => 2 ^ r * d / q) fun j hj => (lens j hj).2
    have s2 := padded_sum hp (x := a) hk hi sh x _ seed _ (fun j => (u j).2) v own (fun j hj l hl => ⟨tape j hj l hl, first j hj l hl⟩)
      fun j hj => (huv j hj).2.1
    have mask := Shares.interp ((app_shares (matrix g) (u := fun j k => ((nats (x j).mask.val)[k.val]! : Fq)) hμ i).subset sub)
      (apartQ hp (s := 0) (by omega)) hU (card ▸ more)
    obtain ⟨ε, small, e⟩ := top_digits (members (panel p 1 a k)) (fun j => (v j).1[(sentPlaces p 1 a j).idxOf i.val]!) r
    rw [card] at small e
    refine ⟨ε, small, ?_⟩
    rw [s1, e, s2, ← mask, show Y₂ i = rounded p sh x seed a 1 i from rfl, rounded, one_piece hp hk hi, Int.cast_sum, ← Finset.sum_add_distrib]
    refine congrArg (· + (ε : Fq)) (Finset.sum_congr rfl fun j hj => ?_)
    have jn := member_lt hU hj
    rw [term, (own j jn).1, (own j jn).2, muWeight, if_neg hp.loose, if_neg (by omega), image, (H j jn).1, getElem!_pos _ i.val (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
      ZMod.natCast_zmod_val, one_mul]
  choose ε small near using part1
  refine ⟨ε, small, ?_⟩
  unfold addParts
  simp only [if_neg (show ¬ Pulls g.profile 3 from hp.bare.pulls 3)]
  rw [reads]
  have e0 : (fun i : Fin (5 * 256) => ((∑ j ∈ Finset.range n, sentAt p 0 a j ((List.range n).map fun j =>
      ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q))[j]!.1 i.val : ℕ) : Fq)) = modq Y₁ - μ := funext fun i => by
    rw [Finset.sum_congr rfl fun j hj => by rw [got j hj]]
    exact part0 i
  refine congrArg Except.ok (Prod.ext e0 (congrArg _root_.Moulin.phase (funext fun i => ?_)))
  have e1 := near i
  rw [← show ∑ j ∈ Finset.range n, sentAt p 1 a j ((List.range n).map fun j =>
      ((u j).1, (v j).1.map fun d => 2 ^ p.digits.val * d / q))[j]!.2 i.val = _ from Finset.sum_congr rfl fun j hj => by rw [got j hj]] at e1
  refine (congrArg₂ (· + ·) e1 (congrArg (fun z => (matrix g).app z i) e0)).trans ?_
  simp only [app_sub, Common.image, Pi.add_apply, modq, Int.cast_add]
  ring

end Refine.Frazil.Honest
