import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Proof.Coordinator.ReplayMet
open Common MoulinHelped MoulinHelped.ByteBlame
/-! # Disclosures and commitments as blocks of bytes -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G}
  {l : Link G} {w : Words G}

theorem pieces_blocks (n : ℕ) : ∀ (N : ℕ) (d : Bytes), pieces (.replicate N n) d = (List.range N).map (blockAt n · d)
  | 0, _ => rfl
  | N + 1, d => by
    rw [List.replicate_succ, pieces, pieces_blocks n N, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg₂ _ (by simp [blockAt]) (List.map_congr_left fun k _ => by simp [blockAt, Nat.mul_succ, Nat.add_comm])
theorem blocks_flatten (n : ℕ) (d : Bytes) : ∀ N, ((List.range N).map (blockAt n · d)).flatten = d.take (n * N)
  | 0 => by simp
  | N + 1 => by rw [List.range_succ, List.map_append, List.flatten_append, blocks_flatten n d N, Nat.mul_succ, List.take_add]; simp [blockAt]
theorem block_flatten {n : ℕ} : ∀ {L : List Bytes}, (∀ x ∈ L, x.length = n) → ∀ q, blockAt n q L.flatten = L.getD q []
  | [], _, q => by simp [blockAt]
  | x :: L, u, 0 => by simp [blockAt, u x (by simp)]
  | x :: L, u, q + 1 => by
    rw [List.getD_cons_succ, ← block_flatten (fun y m => u y (by simp [m])) q, ← u x (by simp)]
    simp [blockAt, Nat.mul_succ, Nat.add_comm, List.drop_append]
theorem flatten_inj {n : ℕ} {A B : List Bytes} (u : ∀ x ∈ A, x.length = n) (v : ∀ x ∈ B, x.length = n) (e : A.length = B.length)
    (f : A.flatten = B.flatten) : A = B := List.ext_getElem e fun q a b => by
  rw [← List.getD_eq_getElem _ [] a, ← List.getD_eq_getElem _ [] b, ← block_flatten u, ← block_flatten v, f]
theorem map_idxOf {α β : Type} [DecidableEq α] {L : List α} (hn : L.Nodup) (g : ℕ → β) : (L.map fun a => g (L.idxOf a)) = (List.range L.length).map g :=
  List.ext_getElem (by simp) fun q a _ => by simp [hn.idxOf_getElem]
theorem seedsOf_eq : seedsOf l w j = (List.range (many l j)).map (blockAt 64 · ((w j).getD [])) := by
  rw [seedsOf, shownBy, pieces_blocks, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_add_right ..)]
theorem keyOf_eq {a : Party G} (ha : a ∈ l.task.partners j) : keyOf l w j a = blockAt 64 (many l j + (l.task.partners j).idxOf a) ((w j).getD []) := by
  have := List.idxOf_lt_length_of_mem ha
  rw [keyOf, shownBy, pieces_blocks, List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_range]
theorem block_drop (n a k : ℕ) (d : Bytes) : blockAt n k (d.drop (n * a)) = blockAt n (a + k) d := by simp [blockAt, Nat.mul_add]
theorem block_length {n k : ℕ} {d : Bytes} (e : n * (k + 1) ≤ d.length) : (blockAt n k d).length = n := by
  rw [blockAt, List.length_take, List.length_drop]; rw [Nat.mul_succ] at e; omega
/-- The disclosure of party j has the due length. -/
def Sized' (l : Link G) (w : Words G) (j : Party G) : Prop := ((w j).getD []).length = 64 * (many l j + (l.task.partners j).length)
theorem Sized'.split (s : Sound l.task) (e : Sized' l w j) : ((w j).getD []).take (64 * many l j) = (seedsOf l w j).flatten ∧
    (seedsOf l w j).length = many l j ∧ (∀ y ∈ seedsOf l w j, y.length = 64) ∧
    ((w j).getD []).drop (64 * many l j) = (l.task.partners j).flatMap (keyOf l w j) ∧ ∀ a ∈ l.task.partners j, (keyOf l w j a).length = 64 := by
  unfold Sized' at e
  refine ⟨by rw [seedsOf_eq, blocks_flatten], by simp [seedsOf_eq], fun y hy => ?_, ?_, fun a ha => ?_⟩
  · rw [seedsOf_eq] at hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact block_length (by have := List.mem_range.1 hk; omega)
  · rw [List.flatMap_def, List.map_congr_left fun a ha => (keyOf_eq ha).trans (block_drop ..).symm,
      map_idxOf s.partners_nodup.1 (blockAt 64 · (((w j).getD []).drop (64 * many l j))), blocks_flatten, List.take_of_length_le (by simp; omega)]
  · rw [keyOf_eq ha]; exact block_length (by have := List.idxOf_lt_length_of_mem ha; omega)
theorem commitments_eq (s : Sound l.task) (sid : Bytes) : commitmentsAt X l.task sid j (((w j).getD []).drop (64 * many l j)) = ((l.task.partners j).map fun a =>
    (X.gOf "key" (keyOf l w j a :: sid :: ({ l with party := j }.ends a).map (le 2 ∘ l.task.number))).read 0 192).flatten := by
  simp only [commitmentsAt, block_drop, List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp) fun q a _ => ?_)
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, keyOf_eq (List.getElem_mem _), s.partners_nodup.1.idxOf_getElem]
  rfl
theorem fits_octets {n N : ℕ} {x : List Bytes} (f : List.Forall₂ FitsPiece (.replicate N ([], n)) x) : x.length = N ∧ ∀ y ∈ x, y.length = n := by
  induction N generalizing x with
  | zero => cases f; simp
  | succ N ih => cases f with | cons a f => exact ⟨by simp [(ih f).1], List.forall_mem_cons.2 ⟨by simpa [Form.size] using a.length, (ih f).2⟩⟩
/-- What the coordinator keeps of the first two rounds. -/
theorem Told.columns (c : Told X key z l.task i parts h) (two : 2 ≤ h.length) :
    column l.task h 0 (fun _ => 0) = l.task.partyList.map (nonceOf h) ∧ column l.task h 0 (fun _ => 1) = l.task.partyList.map (fun j => (h.octets 0 j).flatten) ∧
    column l.task h 1 (fun l => l.fields.length - 2) = l.task.partyList.map (fun j => (h.octets 1 j).flatten) ∧ ∀ j ∈ l.task.partyList, (nonceOf h j).length = 64 ∧
      ((h.octets 0 j).length = many l j ∧ ∀ y ∈ h.octets 0 j, y.length = 192) ∧
      (h.octets 1 j).length = (l.task.partners j).length ∧ ∀ y ∈ h.octets 1 j, y.length = 192 := by
  obtain ⟨e, u⟩ : ∃ e, h[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨e', u'⟩ : ∃ e, h[1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have F := c.chron.each 0 e u; have F' := c.chron.each 1 e' u'
  have most := c.most
  have f0 : e.1.fields = [.nonces, .octets (l.task.rounders.sort (· ≤ ·))] := by
    rw [F.toLinked.fields]; obtain ⟨S, key, K, T, a⟩ | ⟨S, key, K, k, w, T, a⟩ := kinds c.batch <;> rw [a] <;> rfl
  have f1 : e'.1.fields[e'.1.fields.length - 2]? = some (.octets l.task.partyList) := by
    rw [F'.toLinked.fields]; obtain ⟨S, key, K, T, a⟩ | ⟨S, key, K, k, w, T, a⟩ := kinds c.batch <;> rw [a] <;> rfl
  have oct {n e k s} (u : h[n]? = some e) (F : Flew X key z l.task i parts h n e) (f : e.1.fields[k]? = some (.octets s)) {j} (hj : j ∈ l.task.partyList) :
      entryOf (e.2.1 j) k = (h.octets n j).flatten ∧ List.Forall₂ FitsPiece (formH e.1 j (.octets s)) (h.octets n j) := by
    obtain ⟨y, a, b⟩ := (F.parted j hj).at f
    have one := (before c.batch ((List.getElem?_eq_some_iff.1 u).1.le.trans most)).2
    have : h.octets n j = y := by
      rw [RoundLog.octets, u, Option.elim_some,
        octets_eq (by rwa [(F.parted j hj).fields.1, F.toLinked.fields]) (List.mem_of_getElem? a) rfl]
    exact ⟨by rw [entryOf, a, this]; rfl, this ▸ b⟩
  have non {j} (hj : j ∈ l.task.partyList) : entryOf (e.2.1 j) 0 = nonceOf h j ∧ (nonceOf h j).length = 64 := by
    obtain ⟨y, a, b⟩ := (F.parted j hj).at (n := 0) (f := .nonces) (by rw [f0]; rfl)
    simp only [formH, sentForm, Field.senders, F.task, List.mem_append, hj, true_or, not_true, if_false] at b
    cases b with | cons b r =>
    cases r
    rw [entryOf, nonceOf, u, Option.elim_some, a]
    exact ⟨by simp [entryPart, isTagged], by simpa [Form.size] using b.length⟩
  simp only [column, u, u', Option.elim_some]
  refine ⟨List.map_congr_left fun j hj => (non hj).1, List.map_congr_left fun j hj => (oct u F (k := 1) (by rw [f0]; rfl) hj).1,
    List.map_congr_left fun j hj => (oct u' F' f1 hj).1, fun j hj => ⟨(non hj).2, ?_, ?_⟩⟩
  · have b := (oct u F (k := 1) (by rw [f0]; rfl) hj).2
    simp only [formH, sentForm, Field.senders, F.task, F.count, mem_sort, if_true] at b
    unfold many
    split_ifs at b ⊢
    · exact fits_octets b
    · generalize h.octets 0 j = x at b; cases b; simp
  · have b := (oct u' F' f1 hj).2
    simp only [formH, sentForm, Field.senders, F'.task, F'.count, hj, not_true, if_false, one_ne_zero, if_true, List.map_const'] at b
    exact fits_octets b
theorem partners_symm (hb : Road.Batch t) (s : Sound t) (hi : i ∈ t.partyList) (m : j ∈ t.partners i) : i ∈ t.partners j := by
  have n : t.partyList ++ t.receiverList = t.partyList := batch_parties hb
  have ne : i ≠ j := fun e => s.partners_nodup.2 (e ▸ m)
  rw [Task.partners, n] at m ⊢
  by_cases b : j ∈ t.dealers ∨ t.slots ≠ 0
  · rw [if_pos b]; exact (good_olds.1.mem_erase_iff).2 ⟨ne, hi⟩
  · rw [if_neg b]
    refine ((dealers_nodup t).mem_erase_iff).2 ⟨ne, by_contra fun a => b (.inl ?_)⟩
    rw [if_neg fun c => c.elim a fun k => b (.inr k)] at m
    exact List.mem_of_mem_erase m
/-- The parties that differ first are those that the game names. -/
theorem first_named {α : Type} {L : List α} {d : α → ℕ} {M : α → ℕ → Prop} {N n : ℕ} (hd : ∀ a ∈ L, ∀ m < N + 1, (m ≤ d a ↔ ∀ q < m, M a (q + 1)))
    (before : ∀ a ∈ L, ∀ q < n, M a (q + 1)) (hn : n = N ∨ n < N ∧ ∃ a ∈ L, ¬ M a (n + 1)) :
    (L.filter fun a => d a + 1 < N + 1 ∧ ∀ b ∈ L, d a ≤ d b) = L.filter fun a => n < N ∧ ¬ M a (n + 1) := by
  have ge (a) (ha : a ∈ L) : n ≤ d a := (hd a ha n (by omega)).2 (before a ha)
  refine List.filter_congr fun a ha => decide_eq_decide.2 ?_
  rcases hn with rfl | ⟨lt, b, hb, nb⟩
  · exact iff_of_false (fun p => by have := ge a ha; omega) (by omega)
  have at' (a) (ha : a ∈ L) : ¬ M a (n + 1) ↔ d a = n := by
    have iff := hd a ha (n + 1) (by omega); have := ge a ha
    refine ⟨fun p => by_contra fun c => p (iff.1 (by omega) n (by omega)), fun e p => ?_⟩
    have := iff.2 fun q hq => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with c | rfl
      exacts [before a ha q c, p]
    omega
  rw [at' a ha]
  exact ⟨fun p => ⟨lt, by have := p.2 b hb; have := (at' b hb).1 nb; have := ge a ha; omega⟩,
    fun p => ⟨by omega, fun b hb => by have := ge b hb; omega⟩⟩
end Refine.Helped.Coordinator
