import Refine.Freshet.Statement.Prepare.Bridge
import Refine.Freshet.Proof.Base
import Refine.RangeKeys.Proof.Sort
/-! # The layout of lots, and echoes -/
noncomputable section
namespace Refine.Freshet.Prepare.Laying
open Common Rust Classical Spec
open Refine.RangeKeys.Spec (Vals cut shuffled)
open Refine.RangeKeys (shuffled_perm range_map_get)
variable {O : Oracles} {g : Group} {sh : Shape}

/-- One number of each block of e is kept. -/
theorem kept_keys (e : ℕ) (he : 0 < e) (c : ℕ → ℕ) (n : ℕ) :
    (List.range (n * e)).filter (fun a => a % e = c (a / e) % e) = (List.range n).map fun k => k * e + c k % e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : c n % e < e := Nat.mod_lt _ he
    rw [Nat.succ_mul, List.range_add, List.filter_append, ih, List.range_succ, List.map_append, List.filter_map]
    congr 1
    have : (List.range e).filter ((fun a => decide (a % e = c (a / e) % e)) ∘ fun x => n * e + x) =
        (List.range e).filter (· == c n % e) := List.filter_congr fun x hx => by
      have hx := List.mem_range.1 hx
      have e1 : (n * e + x) % e = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      have e2 : (n * e + x) / e = n := by rw [Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt hx, Nat.add_zero]
      simp only [Function.comp, e1, e2, beq_eq_decide]
    rw [this, List.filter_beq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hr)]
    rfl

theorem sort_parts (deal : Bytes) (i : ℕ) : let t := sort O g sh deal i
    (t.keys ++ t.spare ++ t.kept).Perm (List.range (sh.lots g)) ∧ t.keys.length = sh.keys ∧ t.kept.length = sh.kept g ∧
      (∀ k < sh.keys, t.keys[k]! / (1 + sh.spareKeys) = k) ∧ ∀ a ∈ t.kept, sh.keyLots ≤ a := by
  simp only [sort]
  generalize valsG O "freshet/spares" (deal ++ le 1 i) 0 (sh.keys + (sh.kept g + sh.spareNonces)) = d
  have p := (shuffled_perm (List.range (sh.kept g + sh.spareNonces)) (fun j => d[sh.keys + j]!.val)
    (j := sh.kept g + sh.spareNonces) (by simp)).map (sh.keyLots + ·)
  generalize (shuffled (List.range (sh.kept g + sh.spareNonces)) (fun j => d[sh.keys + j]!.val)
    (sh.kept g + sh.spareNonces)).map (sh.keyLots + ·) = S at *
  have hl : S.length = sh.kept g + sh.spareNonces := by simpa using p.length_eq
  have he : 0 < 1 + sh.spareKeys := by omega
  have hk := kept_keys _ he (fun k => d[k]!.val) sh.keys
  refine ⟨?_, ?_, by simp [hl], fun k h => ?_, fun a ha => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_append_drop, ← List.append_assoc, Shape.lots, Nat.add_assoc,
      List.range_add]
    refine List.Perm.append ?_ p
    simpa only [decide_not] using List.filter_append_perm _ _
  · rw [Shape.keyLots, hk]; simp
  · rw [Shape.keyLots, hk, range_map_get _ h, Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt (Nat.mod_lt _ he), Nat.add_zero]
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 (p.subset (List.mem_of_mem_drop ha))
    omega

theorem sortAll_get (deal : Bytes) {S : List ℕ} (hS : S ⊆ g.s.parties) {i : ℕ} (hi : i ∈ S) :
    (sortAll O g sh deal S)[i - 1]! = sort O g sh deal i := by
  obtain ⟨a, b⟩ := mem_parties.1 (hS hi)
  rw [getElem!_pos _ _ (by simp [sortAll, Setting.parties]; omega)]
  simp only [sortAll, Setting.parties, List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [show 1 + (i - 1) = i by omega, if_pos hi]

theorem pick_inj {l : List ℕ} (h : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (e : l[i]! = l[j]!) : i = j := by
  rw [getElem!_pos l i hi, getElem!_pos l j hj] at e
  exact h.getElem_inj_iff.1 e
theorem pick_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i hi]; exact List.getElem_mem _

theorem layout (O : Oracles) : Layout O := by
  intro g sh deal _ _
  refine ⟨sort_parts deal, fun counted P hc hP nd hf => ?_⟩
  have p0 : 0 < P.length := by omega
  have room : ∀ v < sh.nonces g P.length, ∀ j ≤ g.s.f, (v * (g.s.f + 1) + j) / P.length < sh.kept g := fun v hv j hj => by
    have h1 : v + 1 ≤ P.length * sh.kept g / (g.s.f + 1) := (lt_min_iff.1 hv).2
    rw [Nat.le_div_iff_mul_le (by omega), Nat.succ_mul] at h1
    rw [Nat.div_lt_iff_lt_mul p0, Nat.mul_comm (sh.kept g)]
    omega
  have mem : ∀ y, P[y % P.length]! ∈ P := fun y => pick_mem (Nat.mod_lt _ p0)
  have inj : ∀ y y', P[y % P.length]! = P[y' % P.length]! → y % P.length = y' % P.length := fun y y' =>
    pick_inj nd (Nat.mod_lt _ p0) (Nat.mod_lt _ p0)
  intro spot v hv j hj
  simp only [spot, place, fun y => sortAll_get (O := O) (sh := sh) deal hc (hP (mem y))]
  obtain ⟨a1, -, a3, -⟩ := sort_parts (O := O) (g := g) (sh := sh) deal P[(v * (g.s.f + 1) + j) % P.length]!
  refine ⟨mem _, pick_mem (a3 ▸ room v hv j hj), fun j' hj' e => ?_, fun v' hv' j' hj' e => ?_⟩
  · exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ (inj _ _ e)) (by omega) (by omega)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2
    have nk := (List.nodup_append.1 (a1.nodup_iff.2 List.nodup_range)).2.1
    have e3 := pick_inj nk (a3 ▸ room v' hv' j' hj') (a3 ▸ room v hv j hj) e2
    have e4 : v' * (g.s.f + 1) + j' = v * (g.s.f + 1) + j := by
      rw [← Nat.div_add_mod (v' * _ + j') P.length, ← Nat.div_add_mod (v * _ + j) P.length, e3, inj _ _ e1]
    have e5 := congrArg (· / (g.s.f + 1)) e4
    simp only [Nat.mul_comm _ (g.s.f + 1), Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le hj),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hj'), Nat.add_zero] at e5
    subst e5
    exact ⟨rfl, by omega⟩

/-- A party that passes the test has T parties, itself among them, whose honest members echoed its digest. -/
theorem backers {corrupt : List ℕ} {echoed : ℕ → Bytes} {k : Links} {tags : Bytes} (hm : k.me ∈ g.s.parties)
    (h : k.hold O g (echoed k.me) tags = .ok ())
    (hs : ∀ j < g.s.n, j + 1 ∉ corrupt → k.heard[j]! = true → cut tags (32 * j) 32 = echoTag O k.back[j]! (echoed k.me) → echoed (j + 1) = echoed k.me) :
    ∃ A ⊆ Finset.range g.s.n, g.s.t ≤ A.card ∧ ∀ j ∈ A, j + 1 ∉ corrupt → echoed (j + 1) = echoed k.me := by
  obtain ⟨a, b⟩ := mem_parties.1 hm
  unfold Links.hold at h
  split_ifs at h with _ c
  generalize hL : (List.range g.s.n).filter _ = L at c
  have nd : L.Nodup := hL ▸ List.nodup_range.filter _
  have hin : ∀ j ∈ L, j < g.s.n ∧ j + 1 ≠ k.me ∧ k.heard[j]! = true ∧ cut tags (32 * j) 32 = echoTag O k.back[j]! (echoed k.me) := fun j hj => by
    rw [← hL, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    exact hj
  refine ⟨insert (k.me - 1) L.toFinset, fun j hj => Finset.mem_range.2 ?_, ?_, fun j hj hc => ?_⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · omega
    · exact (hin j (List.mem_toFinset.1 hj)).1
  · rw [Finset.card_insert_of_notMem fun c => (hin _ (List.mem_toFinset.1 c)).2.1 (by omega), List.toFinset_card_of_nodup nd]
    omega
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [Nat.sub_add_cancel a]
    · exact hs j (hin j (List.mem_toFinset.1 hj)).1 hc (hin j (List.mem_toFinset.1 hj)).2.2.1 (hin j (List.mem_toFinset.1 hj)).2.2.2

theorem agrees (O : Oracles) : Agrees O := by
  intro g corrupt echoed k k' tags tags' ok hc ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  obtain ⟨A, hA, cA, eA⟩ := backers a1 a2 a3
  obtain ⟨B, hB, cB, eB⟩ := backers b1 b2 b3
  have sz := ok.sizes
  have u : (A ∪ B).card ≤ g.s.n := (Finset.card_le_card (Finset.union_subset hA hB)).trans_eq (Finset.card_range _)
  have i := Finset.card_union_add_card_inter A B
  by_contra ne
  have : (A ∩ B).card ≤ corrupt.toFinset.card := Finset.card_le_card_of_injOn (· + 1) (fun j hj => by
    obtain ⟨x, y⟩ := Finset.mem_inter.1 hj
    by_contra c
    have c : j + 1 ∉ corrupt := by simpa using c
    exact ne ((eA j x c).symm.trans (eB j y c))) fun x _ y _ e => Nat.succ_injective e
  have := List.toFinset_card_le corrupt
  omega

end Refine.Freshet.Prepare.Laying
