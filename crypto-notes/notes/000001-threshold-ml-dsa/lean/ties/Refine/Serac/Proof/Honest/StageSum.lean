import Refine.Serac.Proof.Honest.Stages
import Refine.Serac.Proof.Profile.Facts
/-! # The reply to a stage is the sum of the weighted points -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads block)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others mapM_map many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

theorem flatten_get {α : Type} [Inhabited α] : ∀ (L : List (List α)) (n k : ℕ), n < L.length → k < L[n]!.length →
    L.flatten[((L.take n).map List.length).sum + k]! = (L[n]!)[k]!
  | [], _, _, h, _ => by simp at h
  | a :: L, 0, k, _, hk => by
    have hk : k < a.length := by simpa using hk
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatten_cons, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left hk, List.getElem?_cons_zero, Option.getD_some]
  | a :: L, n + 1, k, hn, hk => by
    have := flatten_get L n k (by simpa using hn) (by simpa using hk)
    simp only [List.getElem!_eq_getElem?_getD] at this ⊢
    rw [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, this]
    simp

theorem filter_split {α : Type} (p : α → Bool) (l : List α) (b : ℕ) :
    l.filter p = (l.take b).filter p ++ (l.drop b).filter p := by rw [← List.filter_append, List.take_append_drop]

/-- In the parts that j opens, a part that it opens stands after those before it. -/
theorem own_at (l : List Part) (q : Part → Bool) (b : ℕ) (hb : b < l.length) (c : q l[b] = true) :
    let n := ((l.take b).filter q).length
    (l.filter q).take n = (l.take b).filter q ∧ n < (l.filter q).length ∧ (l.filter q)[n]! = l[b] := by
  intro n
  have e := filter_split q l b
  have d : l.drop b = l[b] :: l.drop (b + 1) := by simp
  rw [d, List.filter_cons_of_pos c] at e
  refine ⟨by rw [e, List.take_left' rfl], by rw [e]; simp [n], ?_⟩
  rw [e, getElem!_pos _ n (by simp [n]), List.getElem_append_right (by simp [n])]
  simp [n]

theorem filter_filter_comm {α : Type} (p q : α → Bool) (l : List α) : (l.filter p).filter q = (l.filter q).filter p := by
  rw [List.filter_filter, List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _

theorem sum_filter_listed {M : Type} [AddCommMonoid M] (S O : ℕ) (hO : members O ⊆ members S) (f : ℕ → M) :
    (((listed S).filter O.testBit).map f).sum = ∑ j ∈ members O, f j := by
  rw [← List.sum_toFinset f ((Batch.Proof.listed_nodup S).filter _)]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, List.mem_filter, mem_listed]
  constructor
  · rintro ⟨h1, h2⟩; exact mem_members.2 ⟨(mem_members.1 h1).1, h2⟩
  · intro hj; exact ⟨hO hj, (mem_members.1 hj).2⟩

theorem flatMap_zipIdx {α β : Type} (f : α → List β) : ∀ (l : List α) (n : ℕ), (l.zipIdx n).flatMap (fun x => f x.1) = l.flatMap f
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, flatMap_zipIdx f l (n + 1)]
theorem zipIdx_get {α : Type} : ∀ (l : List α) (n : ℕ), ∀ y ∈ l.zipIdx n, n ≤ y.2 ∧ l[y.2 - n]? = some y.1
  | [], _, y, hy => by simp at hy
  | a :: l, n, y, hy => by
    rw [List.zipIdx_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨le_rfl, by simp⟩
    · obtain ⟨h1, h2⟩ := zipIdx_get l (n + 1) y hy
      refine ⟨by omega, ?_⟩
      rw [show y.2 - n = y.2 - (n + 1) + 1 by omega, List.getElem?_cons_succ, h2]

theorem val_sumQ {ι : Type} (l : List ι) (x : ι → Fq) : (l.map fun i => (x i).val).sum % q = (l.map x).sum.val := by
  have : ((((l.map fun i => (x i).val).sum : ℕ)) : Fq) = (l.map x).sum := by
    rw [Nat.cast_list_sum, List.map_map]; exact congrArg List.sum (List.map_congr_left fun i _ => ZMod.natCast_zmod_val _)
  rw [← this, ZMod.val_natCast]

theorem stage_cancels {g S sh layer} (h : Team g S sh layer) (d : Bytes) (s : ℕ) (rest : ℕ → List Fq) (b more : ℕ → Bytes)
    (answers : List Bytes) (hr : ∀ j ∈ members S, (rest j).length = block g.profile.cores)
    (hb : ∀ j ∈ members S, stageMessage (sh j) (layer j) S d s (rest j) = some (b j)) (ha : Rising S b more answers) :
    stageReply g.profile S answers = some (pack 23 ((blocks g.profile S).flatMap fun x => (List.range x.2.1).map fun k =>
      (sumOver x.2.2 fun j => weight pointQ 0 x.2.2 j * (rest j)[x.1 + k]!).val)) := by
  set p := g.profile
  have row := h.row
  have hP := h.paired d
  set P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  have ownj : ∀ j ∈ members S, own (sh j) S = (blocks p S).filter (·.2.2.testBit j) := fun j hj => by
    simp only [own, h.group hj, h.me hj, p]
  have within : ∀ x ∈ blocks p S, x.1 + x.2.1 ≤ block p.cores := Proof.blocks_within row
  have sub : ∀ x ∈ blocks p S, members x.2.2 ⊆ members S := fun x hx => ((Proof.inBounds_holds p S row h.signers).2.2.2.1 x hx).1
  have vals := fun j (hj : j ∈ members S) => stage_values (sh := sh j) (layer := layer j) (S := S) (d := d) (s := s) (rest := rest j)
    (b := b j) (fun x hx => by rw [hr j hj]; exact within x (List.mem_of_mem_filter (ownj j hj ▸ hx))) (hb j hj)
  choose! w hw1 hw2 hw3 hw4 using vals
  have lens : ∀ j ∈ members S, (w j).map List.length = (own (sh j) S).map (·.2.1) := fun j hj =>
    List.ext_getElem (by simp [hw2 j hj]) fun n h1 h2 => by
      have hn : n < (own (sh j) S).length := by simpa using h2
      have := hw3 j hj n hn
      rw [getElem!_pos _ n (by rw [hw2 j hj]; exact hn), getElem!_pos _ n hn] at this
      simp [this]
  have flen : ∀ j ∈ members S, (w j).flatten.length = opened (blocks p S) j := fun j hj => by
    rw [List.length_flatten, lens j hj, ownj j hj, opened]
  have each : ∀ j ∈ listed S, unpackQ (opened (blocks p S) j) ((b j ++ more j).take (stageEnd p S j)) =
      some ((w j).flatten.map ZMod.val) := fun j hj => by
    have hj := mem_listed.1 hj
    have pl : (b j).length = stageEnd p S j := by
      rw [hw1 j hj, qBytes, Batch.Proof.Codes.pack_length, List.length_map, flen j hj, stageEnd]
    rw [List.take_left' pl, hw1 j hj, qBytes, ← flen j hj, ← List.length_map (f := ZMod.val)]
    exact Batch.Proof.Codes.unpackQ_pack fun v hv => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv; exact ZMod.val_lt u
  rw [stageReply, ha, zip_map_self, List.mapM_map, mapM_map _ (fun j => (j, (w j).flatten.map ZMod.val)) fun j hj => by
    simp only [Function.comp, each j hj, Option.map_some], Option.map_some]
  refine congrArg (fun l => some (pack 23 l)) ?_
  rw [← flatMap_zipIdx _ (blocks p S) 0]
  refine List.flatMap_congr fun y hy => ?_
  obtain ⟨-, ey⟩ := zipIdx_get (blocks p S) 0 y hy
  simp only [Nat.sub_zero] at ey
  obtain ⟨hb', ey⟩ := List.getElem?_eq_some_iff.1 ey
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  set x := y.1
  set O := x.2.2
  have xin : x ∈ blocks p S := ey ▸ List.getElem_mem hb'
  have nOf : ∀ j ∈ members O, let n := (((blocks p S).take y.2).filter (·.2.2.testBit j)).length
      (own (sh j) S).take n = ((blocks p S).take y.2).filter (·.2.2.testBit j) ∧ n < (own (sh j) S).length ∧ (own (sh j) S)[n]! = x :=
    fun j hj => by
      have jS := sub x xin hj
      rw [ownj j jS]
      have := own_at (blocks p S) (·.2.2.testBit j) y.2 hb' (by rw [ey]; exact (mem_members.1 hj).2)
      rwa [ey] at this
  set n : ℕ → ℕ := fun j => (((blocks p S).take y.2).filter (·.2.2.testBit j)).length
  set pads : ℕ → Fq := fun j => ((P j).others.map fun l => if O.testBit l then ((P j).sign l : Fq) *
    (padAt ((P j).tape "serac/stage" s l) l (own (sh j) S) (n j) k : Fq) else 0).sum
  have mapVal : ∀ (L : List Fq) (i : ℕ), (L.map ZMod.val)[i]! = (L[i]!).val := fun L i => by
    by_cases hi : i < L.length
    · rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos L i hi]
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg L i hi]; rfl
  have key : ∀ j ∈ members O, ((w j).flatten.map ZMod.val)[offset p S (·.2.1) y.2 j + k]! =
      (weight pointQ 0 O j * (rest j)[x.1 + k]! + pads j).val := fun j hj => by
    have jS := sub x xin hj
    obtain ⟨t1, t2, t3⟩ := nOf j hj
    have hn : n j < (w j).length := by rw [hw2 j jS]; exact t2
    have hk' : k < ((w j)[n j]!).length := by rw [hw3 j jS _ t2, t3]; exact hk
    have off : offset p S (·.2.1) y.2 j = (((w j).take (n j)).map List.length).sum := by
      rw [List.map_take, lens j jS, ← List.map_take, t1]; rfl
    rw [mapVal, off, flatten_get (w j) (n j) k hn hk', hw4 j jS _ t2 k (by rw [t3]; exact hk), t3, h.me jS]
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left fun j hj => key j ((List.mem_filter.1 hj).2 |> fun h2 => mem_members.2 ⟨(mem_members.1 (mem_listed.1
    (List.mem_of_mem_filter hj))).1, h2⟩), val_sumQ, sum_filter_listed S O (sub x xin), Finset.sum_add_distrib]
  have canc : ∑ j ∈ members O, pads j = 0 := by
    set π : ℕ → ℕ → Fq := fun j l => if O.testBit j ∧ O.testBit l then (padAt ((P j).tape "serac/stage" s l) l (own (sh j) S) (n j) k : Fq)
      else 0
    have sym : ∀ j ∈ members S, ∀ l ∈ members S, π j l = π l j := fun j hj l hl => by
      simp only [π]
      by_cases c : O.testBit j = true ∧ O.testBit l = true
      · rw [if_pos c, if_pos ⟨c.2, c.1⟩]
        have jO : j ∈ members O := mem_members.2 ⟨(mem_members.1 hj).1, c.1⟩
        have lO : l ∈ members O := mem_members.2 ⟨(mem_members.1 hl).1, c.2⟩
        congr 1
        unfold padAt countOf' posOf
        rw [hP.tape j hj l hl, (nOf j jO).1, (nOf l lO).1, ownj j hj, ownj l hl, filter_filter_comm, filter_filter_comm _ _ (List.take _ _)]
      · rw [if_neg c, if_neg fun c' => c ⟨c'.2, c'.1⟩]
    have c := cancel hP π sym
    rw [← c, ← Finset.sum_subset (sub x xin) fun j _ hj => ?_]
    · refine Finset.sum_congr rfl fun j hj => congrArg List.sum (List.map_congr_left fun l _ => ?_)
      have jO : O.testBit j = true := (mem_members.1 hj).2
      by_cases cl : O.testBit l = true
      · simp only [π, jO, cl, true_and, if_true]
      · simp [π, cl]
    · refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
      have jO : ¬ O.testBit j = true := fun c => hj (mem_members.2 ⟨(mem_members.1 ‹j ∈ members S›).1, c⟩)
      simp [π, jO]
  rw [canc, add_zero]
  rfl

end Refine.Serac.Proof.Honest
