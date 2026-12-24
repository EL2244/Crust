import Refine.OutsideTables.Statement.Desk
import Refine.OutsideTables.Proof.Calls.Profile
/-! # The books of items -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)

def Pool.items (x : Pool) : List Item := x.attempts ++ x.kits ++ x.coins
def freeIn (l : List Pool) (k : ℕ := 0) : List (ℕ × Item) := (l.zipIdx k).flatMap fun x => (Pool.items x.1).map (x.2, ·)
def Live.items (f : Live) : List Item := f.coin :: f.positions.flatMap fun x => [x.1, x.2]
theorem unspent_eq (b : Board) : b.unspent = freeIn b.pools ++ b.run.elim [] fun f => (Live.items f).map (f.pool, ·) := rfl
theorem freeIn_lt {l : List Pool} {k y} (h : y ∈ freeIn l k) : k ≤ y.1 ∧ y.1 < k + l.length := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 h
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
  have := List.mem_zipIdx hx
  exact ⟨this.1, this.2.1⟩
theorem freeIn_append (a c : List Pool) (k) : freeIn (a ++ c) k = freeIn a k ++ freeIn c (k + a.length) := by
  simp [freeIn, List.zipIdx_append]
theorem freeIn_cons (x : Pool) (c : List Pool) (k) : freeIn (x :: c) k = (Pool.items x).map (k, ·) ++ freeIn c (k + 1) := by
  simp [freeIn, List.zipIdx_cons]
/-- The free items apart from those of pool i. -/
theorem free_split {l : List Pool} {i x} (h : l[i]? = some x) : ∃ rest : List (ℕ × Item), (∀ y ∈ rest, y.1 ≠ i) ∧
    ∀ f : Pool → Pool, (freeIn (l.modify i f)).Perm (rest ++ (Pool.items (f x)).map (i, ·)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨freeIn (l.take i) ++ freeIn (l.drop (i + 1)) (i + 1), fun y hy => ?_, fun f => ?_⟩
  · rcases List.mem_append.1 hy with c | c <;> have := freeIn_lt c <;> simp at this <;> omega
  · rw [List.modify_eq_take_cons_drop hi, freeIn_append, freeIn_cons, List.length_take, min_eq_left hi.le, zero_add, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- The books on the items U, for the sets S of the pools. -/
structure Ledger (p : Profile) (S : List ℕ) (B : List Stored) (U : List (ℕ × Item)) : Prop where
  batches : (B.map (·.rid)).Nodup ∧ ∀ s ∈ B, Fits p s.order ∧ 0 < s.left ∧ s.left = U.countP (·.2.rid = s.rid) ∧
    s.handed.attempts.length = count s.order 0 ∧ s.handed.kits.length = count s.order 1 ∧ s.handed.coins.length = count s.order 2
  items : (U.map (·.2)).Nodup ∧ ∀ x ∈ U, ∃ s ∈ B, s.rid = x.2.rid ∧ x.2.index < count s.order x.2.kind ∧ S[x.1]? = some s.order.signers.val
variable {p : Profile} {S : List ℕ} {B : List Stored} {U V : List (ℕ × Item)}
theorem Ledger.perm (h : Ledger p S B U) (e : U.Perm V) : Ledger p S B V :=
  ⟨⟨h.batches.1, fun s hs => by rw [← e.countP_eq]; exact h.batches.2 s hs⟩, (e.map _).nodup_iff.1 h.items.1, fun x hx => h.items.2 x (e.mem_iff.2 hx)⟩
theorem Ledger.more (h : Ledger p S B U) (s : ℕ) : Ledger p (S ++ [s]) B U :=
  ⟨h.batches, h.items.1, fun x hx => let ⟨y, a, b, c, d⟩ := h.items.2 x hx
    ⟨y, a, b, c, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 d).1, d]⟩⟩
theorem same_batch (n : (B.map (·.rid)).Nodup) {s t} (hs : s ∈ B) (ht : t ∈ B) (e : s.rid = t.rid) : s = t := List.inj_on_of_nodup_map n hs ht e
/-- Items leave, and each batch that is left counts the others. -/
theorem Ledger.spend (h : Ledger p S B (U ++ V)) (g : Stored → ℕ) (hg : ∀ s ∈ B, g s = U.countP (·.2.rid = s.rid)) :
    Ledger p S ((B.map fun s => { s with left := g s }).filter (·.left ≠ 0)) U := by
  refine ⟨⟨?_, fun s hs => ?_⟩, ?_, fun x hx => ?_⟩
  · refine (List.filter_sublist.map _).nodup ?_
    rw [List.map_map]; exact h.batches.1
  · obtain ⟨hs, nz⟩ := List.mem_filter.1 hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, -, -, c⟩ := h.batches.2 t ht
    exact ⟨a, Nat.pos_of_ne_zero (by simpa using nz), hg t ht, c⟩
  · have := h.items.1
    rw [List.map_append] at this
    exact this.of_append_left
  · obtain ⟨s, a, b, c, d⟩ := h.items.2 x (List.mem_append_left _ hx)
    refine ⟨{ s with left := g s }, List.mem_filter.2 ⟨List.mem_map_of_mem a, ?_⟩, b, c, d⟩
    have : 0 < U.countP (·.2.rid = s.rid) := List.countP_pos_iff.2 ⟨x, hx, by simp [b]⟩
    simp only [hg s a, decide_eq_true_eq]; omega
theorem Ledger.left_ge (h : Ledger p S B (U ++ V)) {s} (hs : s ∈ B) : s.left = U.countP (·.2.rid = s.rid) + V.countP (·.2.rid = s.rid) := by
  rw [(h.batches.2 s hs).2.2.1, List.countP_append]
theorem mem_itemsOf {rid kind n x} : x ∈ itemsOf rid kind n ↔ x.rid = rid ∧ x.kind = kind ∧ x.index < n := by
  simp only [itemsOf, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨rfl, rfl, hi⟩, fun ⟨a, b, c⟩ => ⟨x.index, c, by cases x; simp_all⟩⟩
theorem itemsOf_nodup (rid kind n) : (itemsOf rid kind n).Nodup := List.nodup_range.map fun _ _ e => by simpa using e
/-- A new batch comes with all its items. -/
theorem Ledger.add (h : Ledger p S B U) {rid o H i} (new : ∀ s ∈ B, s.rid ≠ rid) (f : Fits p o) (e : S[i]? = some o.signers.val)
    (l : H.attempts.length = count o 0 ∧ H.kits.length = count o 1 ∧ H.coins.length = count o 2) :
    Ledger p S (B ++ [⟨rid, o, H, count o 0 + count o 1 + count o 2⟩])
      (U ++ (itemsOf rid 0 (count o 0) ++ itemsOf rid 1 (count o 1) ++ itemsOf rid 2 (count o 2)).map (i, ·)) := by
  set N := itemsOf rid 0 (count o 0) ++ itemsOf rid 1 (count o 1) ++ itemsOf rid 2 (count o 2) with hN
  have mem : ∀ x ∈ N, x.rid = rid ∧ x.index < count o x.kind := fun x hx => by
    simp only [hN, List.mem_append, mem_itemsOf] at hx
    rcases hx with (⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩ <;> exact ⟨a, b ▸ c⟩
  have old : ∀ x ∈ U, x.2.rid ≠ rid := fun x hx c => let ⟨s, a, b, _⟩ := h.items.2 x hx; new s a (b.trans c)
  refine ⟨⟨?_, fun s hs => ?_⟩, ?_, fun x hx => ?_⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.batches.1, by simp, fun a ha b hb => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha; simp at hb; subst hb; exact new s hs⟩
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨a, b, c, d⟩ := h.batches.2 s hs
      refine ⟨a, b, ?_, d⟩
      rw [List.countP_append, ← c, List.countP_eq_zero.2, add_zero]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simpa [(mem y hy).1] using (new s hs).symm
    · obtain rfl := List.mem_singleton.1 hs
      refine ⟨f, by have := f.2.2.2.1; dsimp only; omega, ?_, l⟩
      rw [List.countP_append, List.countP_eq_zero.2 (fun x hx => by simpa using old x hx), List.countP_eq_length.2]
      · simp [hN, itemsOf, add_assoc]
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        simpa using (mem y hy).1
  · rw [List.map_append, List.map_map, List.nodup_append]
    refine ⟨h.items.1, ?_, fun a ha b hb c => ?_⟩
    · simp only [Function.comp_def, List.map_id', hN, List.nodup_append, itemsOf_nodup, true_and, List.mem_append, mem_itemsOf]
      refine ⟨fun a ha b hb c => ?_, fun a ha b hb c => ?_⟩ <;> subst c <;> omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact old x hx (c ▸ (mem y hy).1)
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨s, a, b⟩ := h.items.2 x hx
      exact ⟨s, List.mem_append_left _ a, b⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (mem y hy).1.symm, (mem y hy).2, e⟩

/-! ## The board in parts -/
def sets (b : Board) : List ℕ := b.pools.map (·.S)
/-- A pool is in shape. -/
def Shaped (p : Profile) (x : Pool) : Prop := Admitted p x.S ∧ (∀ e ∈ x.owed, Owed p e) ∧
  (∀ y ∈ x.attempts, y.kind = 0) ∧ (∀ y ∈ x.kits, y.kind = 1) ∧ ∀ y ∈ x.coins, y.kind = 2
/-- The board is in shape for the items U. -/
structure Frame (p : Profile) (b : Board) (U : List (ℕ × Item)) : Prop where
  plain : Suits b.schedule ∧ b.turn < p.m.val ∧ b.counts.spent.length = 3 ∧ ∀ w ∈ b.work, Fits p w.1
  pools : (sets b).Nodup ∧ ∀ x ∈ b.pools, Shaped p x
  ledger : Ledger p (sets b) b.batches U
  message : ∀ x ∈ b.message, x.1 < b.pools.length
theorem sets_get {b : Board} {i s : ℕ} : (sets b)[i]? = some s ↔ ∃ y ∈ b.pools[i]?, y.S = s := by simp [sets]
theorem fit_iff {b : Board} : FitBoard p b ↔ Frame p b b.unspent ∧
    ∀ f ∈ b.run, FitLive p f ∧ (∃ μ, b.message = some (f.pool, μ)) ∧ f.coin.kind = 2 ∧ ∀ x ∈ f.positions, x.1.kind = 0 ∧ x.2.kind = 1 :=
  ⟨fun h => ⟨⟨h.plain, h.pools, ⟨h.batches, h.items.1, fun x hx => let ⟨s, a, b, c, d⟩ := h.items.2 x hx; ⟨s, a, b, c, sets_get.2 d⟩⟩, h.message⟩, h.run⟩,
    fun ⟨h, r⟩ => ⟨h.plain, h.pools, h.ledger.batches, ⟨h.ledger.items.1, fun x hx =>
      let ⟨s, a, b, c, d⟩ := h.ledger.items.2 x hx; ⟨s, a, b, c, sets_get.1 d⟩⟩, h.message, r⟩⟩
theorem sets_inPool (b : Board) (i) (f : Pool → Pool) (hf : ∀ x, (f x).S = x.S) : sets (b.inPool i f) = sets b := by
  refine List.ext_getElem? fun j => ?_
  simp only [sets, Board.inPool, List.getElem?_map, List.getElem?_modify]
  cases b.pools[j]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
  split <;> simp [hf]
theorem mem_modify {α : Type} {l : List α} {i f y} (h : y ∈ l.modify i f) : y ∈ l ∨ ∃ x ∈ l[i]?, y = f x := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  rw [List.getElem?_modify] at hj
  rcases e : l[j]? with _ | x <;> simp only [e, Option.map_none, Option.map_some, Functor.map, reduceCtorEq, Option.some.injEq] at hj
  split at hj
  · subst_vars; exact .inr ⟨x, e, rfl⟩
  · subst_vars; exact .inl (List.mem_of_getElem? e)

end Refine.OutsideTables.Desk.Proof
