import Refine.Serac.Proof.Honest.StageSum
import Refine.NunatakCores.Proof.Honest.Top
import Refine.SeedEngine.Proof.Hash
/-! # The top: the pads of a pair are the same bytes, and cancel -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads block deg)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others mapM_map two two_xor two_inj sign_two fold_bits)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

theorem top_le_xor (n a b : ℕ) : xorBytes (le n a) (le n b) = le n (a ^^^ b) := by
  have la : (le n a).length = n := le_length ..
  have lb : (le n b).length = n := le_length ..
  have lx : (xorBytes (le n a) (le n b)).length = n := by simp [xorBytes, la, lb]
  rw [← Batch.Proof.Codes.le_number (xorBytes _ _), lx, Batch.Proof.Codes.number_xor (la.trans lb.symm), number_le, number_le,
    ← le_mod n (a ^^^ b)]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  have pow : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; rfl
  rw [pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases h : i < 8 * n <;> simp [h]

theorem top_fold_le {ι : Type} (n : ℕ) (V : ι → ℕ) : ∀ (L : List ι) (acc : ℕ),
    (L.map fun j => le n (V j)).foldl xorBytes (le n acc) = le n (L.foldl (fun a j => a ^^^ V j) acc)
  | [], _ => rfl
  | j :: L, acc => by simp only [List.map_cons, List.foldl_cons, top_le_xor, top_fold_le n V L]

theorem top_zeros (n : ℕ) : List.replicate n (0 : Fin 256) = le n 0 := by
  simp [le, List.map_const', List.length_range]

/-- A piece of a string of pieces. -/
theorem flatMap_piece {α : Type} [Inhabited α] (f : α → Bytes) (g : α → ℕ) (hf : ∀ y, (f y).length = g y) : ∀ (L : List α) (n : ℕ), n < L.length →
    ((L.flatMap f).drop ((L.take n).map g).sum).take (g L[n]!) = f L[n]!
  | [], _, h => by simp at h
  | y :: L, 0, _ => by simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, List.drop_zero, List.getElem!_cons_zero]; exact List.take_left' (hf y)
  | y :: L, n + 1, h => by
    have := flatMap_piece f g hf L n (by simpa using h)
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem!_cons_succ] at this ⊢
    rw [← List.drop_drop, ← hf y, List.drop_left, this]

theorem zipIdx_fst {α : Type} : ∀ (L : List α) (k : ℕ), (L.zipIdx k).map Prod.fst = L
  | [], _ => rfl
  | a :: L, k => by simp [List.zipIdx_cons, zipIdx_fst L (k + 1)]
theorem foldl_congr_mem {α β : Type} (f g : β → α → β) : ∀ (L : List α) (init : β), (∀ x ∈ L, ∀ acc, f acc x = g acc x) →
    L.foldl f init = L.foldl g init
  | [], _, _ => rfl
  | x :: L, init, h => by rw [List.foldl_cons, List.foldl_cons, h x (by simp), foldl_congr_mem f g L _ fun y hy => h y (by simp [hy])]

theorem top_cancels {g S sh layer} (h : Team g S sh layer) (d : Bytes) (a : ℕ → attempts.Attempt) (answers : List Bytes)
    (ha : Rising S (fun j => topMessage (sh j) (layer j) S d (a j)) (fun _ => []) answers) :
    topReply g.profile S answers = (blocks g.profile S).flatMap fun x =>
      le (topBytes g.profile x) (xorOver S x.2.2 fun j => topBits (sh j) (a j) x) := by
  set p := g.profile
  have row := h.row
  have hP := h.paired d
  set P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  have ownj : ∀ j ∈ members S, own (sh j) S = (blocks p S).filter (·.2.2.testBit j) := fun j hj => by
    simp only [own, h.group hj, h.me hj, p]
  have sub : ∀ x ∈ blocks p S, members x.2.2 ⊆ members S := fun x hx => ((Proof.inBounds_holds p S row h.signers).2.2.2.1 x hx).1
  rw [topReply, ← flatMap_zipIdx _ (blocks p S) 0]
  refine List.flatMap_congr fun y hy => ?_
  obtain ⟨-, ey⟩ := zipIdx_get (blocks p S) 0 y hy
  simp only [Nat.sub_zero] at ey
  obtain ⟨hb', ey⟩ := List.getElem?_eq_some_iff.1 ey
  set x := y.1
  set O := x.2.2
  set c := 4 * stages p * x.2.1
  set tb := topBytes p x
  have xin : x ∈ blocks p S := ey ▸ List.getElem_mem hb'
  set n : ℕ → ℕ := fun j => (((blocks p S).take y.2).filter (·.2.2.testBit j)).length
  have nOf : ∀ j ∈ members O, (own (sh j) S).take (n j) = ((blocks p S).take y.2).filter (·.2.2.testBit j) ∧ n j < (own (sh j) S).length ∧
      (own (sh j) S)[n j]! = x := fun j hj => by
    have jS := sub x xin hj
    rw [ownj j jS]
    have := own_at (blocks p S) (·.2.2.testBit j) y.2 hb' (by rw [ey]; exact (mem_members.1 hj).2)
    rwa [ey] at this
  set pad : ℕ → ℕ → ℕ := fun j l => topPad (sh j) (layer j) S d l (n j)
  set V : ℕ → ℕ := fun j => (P j).others.foldl (fun m l => m ^^^ pad j l) (topBits (sh j) (a j) x) % 2 ^ c
  have slice : ∀ j ∈ members O, ((topMessage (sh j) (layer j) S d (a j)).drop (offset p S (topBytes p) y.2 j)).take tb = le tb (V j) :=
    fun j hj => by
      have jS := sub x xin hj
      obtain ⟨t1, t2, t3⟩ := nOf j hj
      have hz : n j < ((own (sh j) S).zipIdx).length := by simpa using t2
      have off : offset p S (topBytes p) y.2 j = (((own (sh j) S).zipIdx.take (n j)).map fun z => topBytes p z.1).sum := by
        rw [show (fun z : Part × ℕ => topBytes p z.1) = topBytes p ∘ Prod.fst from rfl, ← List.map_map, List.map_take, zipIdx_fst, t1]; rfl
      have el : ((own (sh j) S).zipIdx)[n j]! = (x, n j) := by
        rw [getElem!_pos (own (sh j) S).zipIdx (n j) hz, List.getElem_zipIdx, ← getElem!_pos (own (sh j) S) (n j) t2, t3]; simp
      unfold topMessage
      rw [h.group jS, off]
      have := flatMap_piece (fun z : Part × ℕ => le (topBytes p z.1) ((padsOf (sh j) (layer j) S d).others.foldl
        (fun m l => m ^^^ topPad (sh j) (layer j) S d l z.2) (topBits (sh j) (a j) z.1) % 2 ^ (4 * stages p * z.1.2.1)))
        (fun z => topBytes p z.1) (fun z => le_length ..) _ (n j) hz
      rw [el] at this
      exact this
  have memL : ∀ j ∈ (listed S).filter (fun j => O.testBit j), j ∈ members O := fun j hj => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    exact mem_members.2 ⟨(mem_members.1 (mem_listed.1 h1)).1, by simpa using h2⟩
  have zero : ∀ j ∈ members O, ∀ l, O.testBit l = false → pad j l = 0 := fun j hj l hl => by
    simp only [pad, topPad]
    rw [h.group (sub x xin hj), (nOf j hj).2.2, if_neg (by simpa [O] using hl)]
  have psym : ∀ j ∈ members O, ∀ l ∈ members O, pad j l = pad l j := fun j hj l hl => by
    have jS := sub x xin hj
    have lS := sub x xin hl
    simp only [pad, topPad]
    rw [h.group jS, h.group lS, (nOf j hj).2.2, (nOf l hl).2.2, if_pos (mem_members.1 hl).2, if_pos (mem_members.1 hj).2,
      (nOf j hj).1, (nOf l hl).1, filter_filter_comm]
    exact congrArg₂ (fun t r => number (read t r (topBytes p x))) (hP.tape j jS l lS "serac/top" 0) rfl
  rw [ha, zip_map_self, List.filter_map, List.foldl_map]
  simp only [Function.comp_def, List.append_nil]
  rw [foldl_congr_mem _ (fun s j => xorBytes s (le tb (V j))) _ _ fun j hj acc => by rw [slice j (memL j hj)]]
  rw [← List.foldl_map (f := fun j => le tb (V j)) (g := xorBytes), top_zeros, top_fold_le]
  refine congrArg (le tb) (Nat.eq_of_testBit_eq fun i => two_inj ?_)
  unfold xorOver
  rw [fold_bits V i _ 0, fold_bits (fun j => topBits (sh j) (a j) x) i _ 0, Nat.zero_testBit]
  refine congrArg (two false + ·) ?_
  rw [sum_filter_listed S O (sub x xin) (fun j => two ((V j).testBit i)),
    sum_filter_listed S O (sub x xin) (fun j => two ((topBits (sh j) (a j) x).testBit i))]
  by_cases hi : i < c
  · have e : ∀ j ∈ members O, two ((V j).testBit i) = two ((topBits (sh j) (a j) x).testBit i) +
        ((P j).others.map fun l => two ((pad j l).testBit i)).sum := fun j _ => by
      simp only [V, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
      exact fold_bits (pad j) i _ _
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    refine (add_eq_left.2 ?_)
    set π : ℕ → ℕ → ZMod 2 := fun j l => if O.testBit j then two ((pad j l).testBit i) else 0
    have sym : ∀ j ∈ members S, ∀ l ∈ members S, π j l = π l j := fun j _ l _ => by
      simp only [π]
      by_cases cj : O.testBit j <;> by_cases cl : O.testBit l
      · rw [if_pos cj, if_pos cl, psym j (mem_members.2 ⟨(mem_members.1 ‹j ∈ members S›).1, cj⟩) l
          (mem_members.2 ⟨(mem_members.1 ‹l ∈ members S›).1, cl⟩)]
      · rw [if_pos cj, if_neg cl, zero j (mem_members.2 ⟨(mem_members.1 ‹j ∈ members S›).1, cj⟩) l (by simpa using cl), Nat.zero_testBit]; rfl
      · rw [if_neg cj, if_pos cl, zero l (mem_members.2 ⟨(mem_members.1 ‹l ∈ members S›).1, cl⟩) j (by simpa using cj), Nat.zero_testBit]; rfl
      · rw [if_neg cj, if_neg cl]
    have cz := cancel hP π sym
    rw [← cz, ← Finset.sum_subset (sub x xin) fun j _ hj => ?_]
    · refine Finset.sum_congr rfl fun j hj => congrArg List.sum (List.map_congr_left fun l _ => ?_)
      rw [sign_two, one_mul]
      simp only [π]
      rw [if_pos (mem_members.1 hj).2]
    · refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
      have cj : ¬ O.testBit j = true := fun c' => hj (mem_members.2 ⟨(mem_members.1 ‹j ∈ members S›).1, c'⟩)
      simp [π, cj]
  · have e1 : ∀ j ∈ members O, two ((V j).testBit i) = 0 := fun j _ => by
      simp only [V, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]; rfl
    have e2 : ∀ j ∈ members O, two ((topBits (sh j) (a j) x).testBit i) = 0 := fun j hj => by
      unfold topBits
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.ofBits_lt_two_pow _) (Nat.pow_le_pow_right (by norm_num) ?_))]; rfl
      rw [h.group (sub x xin hj)]; exact Nat.le_of_not_lt hi
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]

end Refine.Serac.Proof.Honest
