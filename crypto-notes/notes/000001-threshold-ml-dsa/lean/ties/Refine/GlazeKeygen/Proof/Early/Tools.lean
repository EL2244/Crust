import Refine.GlazeKeygen.Proof.Setup
import Refine.Pingo.Proof.Reloads
/-! # Tools for an honest run -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take done need orElse ends within xor run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)

namespace Hon
theorem word_ordered {c : Class} (hN : c.N ≤ 25) {H : Finset ℕ} (h : H ∈ c.holders) : word H ∈ c.ordered := by
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 h
  exact (mem_lex_range (by omega)).2 ⟨(members_word h1).2, by rw [pop_word (h1.trans (Finset.range_subset_range.2 (by omega))), h2]⟩
theorem m_pos (c : Class) : 1 ≤ c.m := Nat.le_add_left ..
/-- A party that holds the dealt seeds of its sets draws what the world draws. -/
theorem _root_.Refine.GlazeKeygen.Held.congr {k k' : Held} (hN : k.c.N ≤ 25) (h : k'.c = k.c ∧ k'.sid = k.sid ∧ k'.salt = k.salt ∧ k'.i = k.i) (hs : ∀ H ∈ k.held, k'.seed H = k.seed H) :
    (∀ G, k.i ∈ G → k'.root G = k.root G ∧ k'.draw G = k.draw G) ∧ k'.seeds = k.seeds ∧ k'.drawn = k.drawn ∧ k'.dealt = k.dealt ∧ k'.weighed = k.weighed ∧
    (∀ S, k'.share S = k.share S ∧ k'.rest S = k.rest S) ∧ (∀ j, k'.common j = k.common j) ∧ (k'.Good ↔ k.Good) ∧ (k'.Checked ↔ k.Checked) := by
  obtain ⟨c, sid, salt, i, σ⟩ := k
  obtain ⟨c', sid', salt', i', σ'⟩ := k'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : c' = c ∧ sid' = sid ∧ salt' = salt ∧ i' = i := h
  set k : Held := ⟨c', sid', salt', i', σ⟩
  set k' : Held := ⟨c', sid', salt', i', σ'⟩
  have root (G : Finset ℕ) (hG : i' ∈ G) : k'.root G = k.root G := by
    unfold Held.root
    congr 2
    refine List.flatMap_congr fun H hH => hs H ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hH
    exact List.mem_filter.2 ⟨h1, of_decide_eq_true h2 _ hG⟩
  have draw (G : Finset ℕ) (hG : i' ∈ G) : k'.draw G = k.draw G := by unfold Held.draw; rw [root G hG]
  have value (G : Finset ℕ) (hG : i' ∈ G) : k'.value G = k.value G := by unfold Held.value; rw [draw G hG]
  have mem {G : Finset ℕ} (hG : G ∈ k.groups) : i' ∈ G := (Finset.mem_filter.1 hG).2.1
  have share (S) : k'.share S = k.share S := Finset.sum_congr rfl fun H hH => by rw [value H (Finset.mem_filter.1 hH).2]
  have est (G : Finset ℕ) (hG : i' ∈ G) : k'.estimate G = k.estimate G := by
    unfold Held.estimate
    rw [value G hG]
    exact congrArg _ (Finset.sum_congr rfl fun H hH => value H ((Finset.mem_filter.1 hH).2 hG))
  have acc (S) : k'.acc S = k.acc S := Finset.sum_congr rfl fun G hG => by rw [est G (mem (Finset.mem_filter.1 hG).1)]
  have rest (S) : k'.rest S = k.rest S := by unfold Held.rest; rw [share, acc]
  have common (j) : k'.common j = k.common j := by
    unfold Held.common
    split
    · rename_i e; exact value _ (by rw [e]; exact Finset.mem_singleton_self _)
    · exact Finset.sum_congr rfl fun G hG => value G (mem (Finset.mem_filter.1 hG).1)
  have good : k'.Good ↔ k.Good := forall₂_congr fun G hG => by rw [draw G (mem hG)]
  refine ⟨fun G hG => ⟨root G hG, draw G hG⟩, List.flatMap_congr hs, ?_, ?_, ?_, fun S => ⟨share S, rest S⟩, common, good, ?_⟩
  · unfold Held.drawn; simp only [common]; rfl
  · refine Finset.sum_congr rfl fun H hH => value H ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hH
    have := (dealer_mem hN (m_pos _) (word_ordered hN h1)).2
    rwa [show c'.dealer (word H) = i' from h2, testBit_word] at this
  · exact funext fun e => Finset.sum_congr rfl fun H hH => by rw [value H (Finset.mem_filter.1 hH).2]
  · unfold Held.Checked; simp only [good, rest]; rfl
/-- Both ends of a pair form one sum. -/
theorem common_swap (k : Held) {i j : ℕ} (h : j ≠ i) : Held.common { k with i } j = Held.common { k with i := j } i := by
  unfold Held.common
  rw [if_neg h, if_neg h.symm]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp only [Held.groups, Finset.mem_filter]
  tauto

theorem xor_xor (a b : Bytes) (h : a.length ≤ b.length) : xor (xor a b) b = a := by
  refine List.ext_getElem (by simp [Pingo.xor, h]) fun i h1 h2 => ?_
  simp only [Pingo.xor, List.getElem_zipWith]
  apply Fin.ext
  rw [Fin.xor_val_of_two_pow (w := 8), Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem xor_length (a l x) : (xor a (hashed l x a.length)).length = a.length := by simp [Pingo.xor, Pingo.Rl.hashed_length]
theorem eats_foldlM {σ ι : Type} {f : σ → ι → P σ} (l : List ι) (m : ι → Bytes) (g : σ → ι → σ) (h : ∀ s, ∀ j ∈ l, Eats (f s j) (m j) (g s j)) (s : σ) :
    Eats (l.foldlM f s) (l.flatMap m) (l.foldl g s) := by
  induction l generalizing s with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.foldlM_cons, List.flatMap_cons, List.foldl_cons]
    exact (h s a (by simp)).bind (ih (fun s j hj => h s j (by simp [hj])) _)
theorem run_ends_all {ι β : Type} (l : List ι) (f : ι → Option β) (s : Bytes) :
    (l.mapM (fun j => ends (f j)) s).run = none ∨ ∃ v, (l.mapM (fun j => ends (f j)) s).run = some (.ok (v, s)) := by
  induction l with
  | nil => exact .inr ⟨_, rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons, run_bind, run_ends]
    cases f a with
    | none => exact .inl rfl
    | some x =>
      show ((l.mapM (fun j => ends (f j)) >>= fun y => pure (x :: y)) s).run = none ∨ ∃ v, ((l.mapM (fun j => ends (f j)) >>= fun y => pure (x :: y)) s).run = _
      rw [run_bind]
      rcases ih with e | ⟨v, e⟩ <;> rw [e]
      exacts [.inl rfl, .inr ⟨_, rfl⟩]
/-- The three outcomes of step 8. -/
theorem part_cases (r : Run) : (∃ v, (r.part []).run = some (.ok (v, []))) ∨ ((r.part []).run = some (.error .Own) ∧ r.k.c.Recentred ∧ r.psi = none) ∨
    ((r.part []).run = none ∧ r.k.c.Recentred) := by
  unfold Run.part
  split
  · rename_i c
    rw [run_bind, run_orElse]
    cases r.psi with
    | none => exact .inr (.inl ⟨rfl, c, rfl⟩)
    | some x =>
      simp only [Option.elim, Option.bind_eq_bind, Option.bind_some]
      rw [run_bind]
      rcases run_ends_all r.k.others r.mask [] with e | ⟨v, e⟩ <;> rw [e]
      exacts [.inr (.inr ⟨rfl, c⟩), .inl ⟨_, rfl⟩]
  · exact .inl ⟨_, rfl⟩

def others (N i : ℕ) : List ℕ := (range N).filter (· ≠ i)
theorem mem_others {N i j : ℕ} : j ∈ others N i ↔ j < N ∧ j ≠ i := by simp [others]
theorem flat_filter {ι : Type} (l : List ι) (p : ι → Bool) (f : ι → Bytes) : (l.filter p).flatMap f = l.flatMap fun j => if p j then f j else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons, List.flatMap_cons]; split <;> simp [ih]
theorem zip_flat {ι β : Type} (l : List ι) (g : ι → β) (f : ι × β → Bytes) : (l.zip (l.map g)).flatMap f = l.flatMap fun j => f (j, g j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem slice_range (f : ℕ → Bytes) (n N j : ℕ) (hj : j < N) (h : ∀ i < N, (f i).length = n) : slice ((range N).flatMap f) n j = f j := by
  rw [Pingo.Rl.slice_flat f n _ j (by simpa using hj) fun a ha => h a (by simpa using ha), List.getElem_range]
theorem range_length (f : ℕ → Bytes) (n N : ℕ) (h : ∀ i < N, (f i).length = n) : ((range N).flatMap f).length = n * N := by
  rw [Pingo.Rl.flat_length f n _ fun a ha => h a (by simpa using ha), List.length_range]

theorem range_at {β : Type} [Inhabited β] (f : ℕ → β) (n i : ℕ) (h : i < n) : ((range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h)]; simp
/-- The relay, on messages that have their form. -/
theorem relay_eq (h : Honest) (n : ℕ) (hn : n < 5) (com : ℕ → Bytes) (part : ℕ → ℕ → Bytes)
    (e : ∀ i < h.s.c.N, h.sent n i = com i ++ (others h.s.c.N i).flatMap (part i))
    (l1 : ∀ i < h.s.c.N, (com i).length = h.s.common n) (l2 : ∀ i < h.s.c.N, ∀ j < h.s.c.N, j ≠ i → (part i j).length = h.s.width n i j) :
    (∃ y, h.relay n = some (.ok y)) ∧ (∀ n' > n, (h.seen n')[n]! = (range h.s.c.N).flatMap com) ∧
    ∀ j < h.s.c.N, h.reply n j = (range h.s.c.N).flatMap com ++ (others h.s.c.N j).flatMap (part · j) := by
  have ls : (h.seen n).length = n := by simp [Honest.seen]
  let p (i j : ℕ) : Bytes := if j = i then [] else part i j
  have key : h.relay n = some (.ok (((range h.s.c.N).flatMap com, (range h.s.c.N).map fun j =>
      (range h.s.c.N).flatMap com ++ (range h.s.c.N).flatMap (p · j)), [])) := by
    unfold Honest.relay Setup.relay
    have z : (h.all n).zipIdx = (range h.s.c.N).map fun i => (h.sent n i, i) :=
      List.ext_getElem (by simp [Honest.all]) fun i _ _ => by simp [Honest.all]
    rw [z, List.mapM_map, ls]
    have one (i) (hi : i ∈ range h.s.c.N) : Eats (within (h.sent n i) do
        pure (← take (h.s.common n), ← (range h.s.c.N).mapM fun j => take (h.s.width n i j))) [] (com i, (range h.s.c.N).map (p i)) := by
      have hi : i < h.s.c.N := by simpa using hi
      refine Eats.within ?_
      rw [e i hi, others, flat_filter]
      refine (Eats.take (l1 i hi)).bind (Eats.last ?_)
      have : (fun j => if decide (j ≠ i) = true then part i j else []) = p i := funext fun j => by by_cases c : j = i <;> simp [p, c]
      rw [this]
      refine Eats.mapM _ _ _ fun j hj => .take ?_
      by_cases c : j = i
      · simp [p, c, Setup.width]
      · simp only [p, if_neg c]; exact l2 i hi j (by simpa using hj) c
    have := ((Eats.need (e := .Refused) (show (h.all n).length = h.s.c.N ∧ n < 5 from ⟨by simp [Honest.all], hn⟩)).bind0 (f := fun _ => _)
      (Eats.last (f := fun y : List (Bytes × List Bytes) => (y.flatMap (·.1), (range h.s.c.N).map fun j => y.flatMap (·.1) ++ y.flatMap (·.2[j]!)))
        (Eats.mapM0 _ _ one))) []
    refine this.trans ?_
    simp only [List.flatMap_map]
    congr 4
    refine List.map_congr_left fun j hj => congrArg _ (List.flatMap_congr fun i _ => ?_)
    exact range_at _ _ _ (by simpa using hj)
  refine ⟨⟨_, key⟩, fun n' hn' => ?_, fun j hj => ?_⟩
  · rw [Honest.seen, range_at _ _ _ hn', Honest.all, List.flatMap_map]
    exact List.flatMap_congr fun i hi => by
      have hi : i < h.s.c.N := by simpa using hi
      rw [e i hi, List.take_left' (l1 i hi)]
  · rw [Honest.reply, key]
    show ((range h.s.c.N).map _)[j]! = _
    rw [range_at _ _ _ hj, others, flat_filter]
    exact congrArg _ (List.flatMap_congr fun i _ => by by_cases c : j = i <;> simp [p, c, eq_comm])
end Hon

end Refine.GlazeKeygen
