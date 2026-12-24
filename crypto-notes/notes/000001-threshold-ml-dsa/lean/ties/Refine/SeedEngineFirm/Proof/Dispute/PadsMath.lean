import Refine.SeedEngineFirm.Proof.Dispute.Base
import Refine.SeedEngine.Proof.Keys.Sort
/-! # Pieces of an answer, sets with keys, and claims on keys -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-! ## Pieces -/
/-- Pieces one after another from place a on, each with its length and its reading, and the place after them. -/
def readAll (x : Bytes) : List (ℕ × (Bytes → Option R)) → Option ℕ → Option (List (Bytes × R) × ℕ)
  | [], a => a.map ([], ·)
  | t :: l, a => (nextBytes x a t.1).bind fun z => (t.2 z).bind fun y => (readAll x l (a.map (· + t.1))).map fun q => ((z, y) :: q.1, q.2)
theorem readAll_none (x : Bytes) (l : List (ℕ × (Bytes → Option R))) : readAll x l none = none := by cases l <;> rfl
theorem readAll_snoc (x : Bytes) (l : List (ℕ × (Bytes → Option R))) (t) (a : Option ℕ) : readAll x (l ++ [t]) a = (readAll x l a).bind fun q =>
    (nextBytes x (some q.2) t.1).bind fun z => (t.2 z).map fun y => (q.1 ++ [(z, y)], q.2 + t.1) := by
  induction l generalizing a with
  | nil => cases a <;> simp [readAll, nextBytes, Option.map_eq_bind, Function.comp_def]
  | cons u l ih => simp [readAll, ih, Option.bind_assoc, Option.bind_map, Option.map_bind, Function.comp_def]
theorem readAll_facts {x : Bytes} : ∀ {l : List (ℕ × (Bytes → Option R))} {a q}, readAll x l (some a) = some q →
    q.1.length = l.length ∧ q.2 = a + (l.map (·.1)).sum
  | [], a, q, e => by obtain rfl := Option.some.inj e; simp
  | t :: l, a, q, e => by
    obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, e', rfl⟩ := Option.map_eq_some_iff.1 e
    have := readAll_facts e'
    simp [this.1, this.2, add_assoc]
/-- The place after one more piece. -/
theorem readAll_next (x : Bytes) (l : List (ℕ × (Bytes → Option R))) (t) : (readAll x (l ++ [t]) (some 0)).map (·.2) =
    ((nextBytes x ((readAll x l (some 0)).map (·.2)) t.1).bind t.2).bind fun _ => ((readAll x l (some 0)).map (·.2)).map (· + t.1) := by
  rw [readAll_snoc]
  cases readAll x l (some 0) <;> simp [nextBytes, Option.map_eq_bind, Option.bind_assoc]
theorem pieces_eq (x : Bytes) : ∀ (l : List (ℕ × (Bytes → Option R))) (a : ℕ), a ≤ x.length →
    ((pieces (l.map (·.1)) (x.drop a)).bind fun b => ((l.zip b).mapM fun t : (ℕ × (Bytes → Option R)) × Bytes => t.1.2 t.2).map (b.zip ·)) =
      (readAll x l (some a)).bind fun q => if q.2 = x.length then some q.1 else none
  | [], a, h => by
    simp only [List.map_nil, pieces, readAll, List.drop_eq_nil_iff, Option.map_some, Option.bind_some]
    by_cases c : a = x.length
    · simp [c]
    · simp [c, show ¬ x.length ≤ a by omega]
  | t :: l, a, h => by
    have ih := pieces_eq x l (a + t.1)
    rw [List.map_cons, pieces, readAll, nextBytes, Option.bind_some, List.length_drop]
    by_cases k : a + t.1 ≤ x.length
    · rw [if_pos k, if_pos (by omega), List.drop_drop]
      simp only [Option.bind_some, Option.map_some, Option.bind_map, Function.comp_def, List.zip_cons_cons, List.mapM_cons, Option.bind_assoc]
      cases t.2 ((x.drop a).take t.1) with
      | none => simp
      | some y =>
        have := congrArg (Option.map fun q => ((x.drop a).take t.1, y) :: q) (ih k)
        simp only [Option.map_bind, Function.comp_def, Option.map_map, apply_ite (Option.map _), Option.map_some, Option.map_none] at this
        simpa [Option.map_eq_bind, Option.bind_assoc, Function.comp_def] using this
    · rw [if_neg k, if_neg (by omega)]; rfl
theorem pieces_length : ∀ {l : List ℕ} {x b}, pieces l x = some b → b.length = l.length
  | [], x, b, e => by rw [pieces] at e; split at e <;> simp_all
  | n :: l, x, b, e => by
    rw [pieces] at e
    split at e
    · obtain ⟨u, e', rfl⟩ := Option.map_eq_some_iff.1 e
      simp [pieces_length e']
    · cases e
theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → m.length = l.length
  | [], m, e => by simp_all
  | a :: l, m, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, u, e, rfl⟩ := e
    simp [mapM_length e]
theorem mapM_tag {α β γ : Type} (f : α → Option β) (g : α → β → γ) (l : List α) :
    l.mapM (fun a => (f a).map (g a)) = (l.mapM f).map (List.zipWith g l) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; cases f a <;> cases l.mapM f <;> rfl
/-- An answer on pads: n parts, then a piece for each key. -/
def itemsOf (C : Dead R T) (n : ℕ) (len : ℕ → ℕ) (value : ℕ → Bytes → Option R) (own : List ℕ) : List (ℕ × (Bytes → Option R)) :=
  List.replicate n (C.size False, C.take False) ++ own.map fun B => (len B, value B)
def saidOf (n : ℕ) (own : List ℕ) (q : List (Bytes × R)) : List R × List (ℕ × Bytes × R) := ((q.take n).map (·.2), own.zip (q.drop n))
theorem said_eq {α : Type} (all : List α) (len : ℕ → ℕ) (value : ℕ → Bytes → Option R) (own : List ℕ) (x : Bytes) :
    ((pieces (all.map (fun _ => C.size False) ++ own.map len) x).bind fun b => ((b.take all.length).mapM (C.take False)).bind fun parts =>
      ((own.zip (b.drop all.length)).mapM fun a => (value a.1 a.2).map fun y => (a.1, a.2, y)).map (parts, ·)) =
    ((readAll x (itemsOf C all.length len value own) (some 0)).bind fun q => if q.2 = x.length then some q.1 else none).map (saidOf all.length own) := by
  rw [← pieces_eq x _ 0 (by simp), List.drop_zero]
  have e : (itemsOf C all.length len value own).map (·.1) = all.map (fun _ => C.size False) ++ own.map len := by
    simp [itemsOf, Function.comp_def]
  rw [e, Option.map_bind]
  refine Option.bind_congr fun b hb => ?_
  have lb : b.length = all.length + own.length := by simpa using pieces_length hb
  have l1 : (b.take all.length).length = all.length := by simp; omega
  have z : (itemsOf C all.length len value own).zip b = (b.take all.length).map ((C.size False, C.take False), ·) ++
      (own.zip (b.drop all.length)).map fun a => ((len a.1, value a.1), a.2) := by
    conv_lhs => rw [← List.take_append_drop all.length b, itemsOf, List.zip_append (by simp [l1])]
    congr 1
    · exact List.ext_getElem (by simp) fun i _ _ => by simp
    · rw [List.zip_map_left]; rfl
  rw [Function.comp_apply, z, List.mapM_append, List.mapM_map, List.mapM_map, mapM_tag (fun a : ℕ × Bytes => value a.1 a.2) fun a y => (a.1, a.2, y)]
  simp only [Function.comp_def, Option.bind_eq_bind, Option.pure_def, Option.map_bind, Option.map_map]
  refine Option.bind_congr fun ps hp => ?_
  have lp := (mapM_length hp).trans l1
  cases hv : (own.zip (b.drop all.length)).mapM fun a => value a.1 a.2 with
  | none => rfl
  | some vs =>
    have lv := mapM_length hv
    simp only [Option.map_some, Option.bind_some, saidOf, Option.some.injEq, Prod.mk.injEq]
    have l2 : ((b.take all.length).zip ps).length = all.length := by simp [lp]; omega
    have zz : b.zip (ps ++ vs) = (b.take all.length).zip ps ++ (b.drop all.length).zip vs := by
      rw [← List.zip_append (l1.trans lp.symm), List.take_append_drop]
    rw [zz, List.take_left' l2, List.drop_left' l2, List.map_snd_zip (by omega)]
    refine ⟨rfl, List.ext_getElem (by simp only [List.length_zipWith, List.length_zip, lv]; omega) fun i _ _ => by simp⟩

/-! ## Sets -/
/-- The holders at the ranks in B. -/
def spread : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, B => B % 2 * 2 ^ a + spread l (B / 2)
theorem spread_dvd {k : ℕ} : ∀ {l : List ℕ}, (∀ a ∈ l, k ≤ a) → ∀ B, 2 ^ k ∣ spread l B
  | [], _, _ => dvd_zero _
  | a :: l, h, B => dvd_add (Dvd.dvd.mul_left (pow_dvd_pow 2 (h a (by simp))) _) (spread_dvd (fun b m => h b (by simp [m])) _)
theorem spread_lt : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {B B'}, B < B' → B' < 2 ^ l.length → spread l B < spread l B'
  | [], _, B, B', h, h' => by simp at h'; omega
  | a :: l, s, B, B', h, h' => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 s
    have p := Nat.pow_pos (n := a) (show 0 < 2 by omega)
    rw [spread, spread]
    rcases Nat.lt_or_ge (B / 2) (B' / 2) with c | c
    · have lt := spread_lt s2 c (by rw [List.length_cons, pow_succ] at h'; omega)
      obtain ⟨u, eu⟩ := spread_dvd (k := a + 1) s1 (B / 2)
      obtain ⟨w, ew⟩ := spread_dvd (k := a + 1) s1 (B' / 2)
      rw [eu, ew] at lt ⊢
      have := Nat.mul_le_mul_left (2 ^ (a + 1)) (show u + 1 ≤ w from Nat.lt_of_mul_lt_mul_left lt)
      have : B % 2 * 2 ^ a ≤ 2 ^ a := by rcases Nat.mod_two_eq_zero_or_one B with e | e <;> simp [e]
      rw [Nat.mul_succ, pow_succ] at *
      omega
    · rw [show B' / 2 = B / 2 by omega, show B % 2 = 0 by omega, show B' % 2 = 1 by omega]; omega
theorem spread_eq : ∀ (l : List ℕ) (B : ℕ), spread l B = ∑ r ∈ range l.length, if B.testBit r then 2 ^ l[r]! else 0
  | [], B => rfl
  | a :: l, B => by
    rw [spread, spread_eq l, List.length_cons, sum_range_succ', add_comm]
    simp only [Nat.testBit_succ, List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one B with e | e <;> simp [e]
theorem crewSets_sorted (t : keys.Terms) (P : ℕ) : (crewSets t P).Pairwise (· < ·) := by
  unfold crewSets
  dsimp only
  split
  swap; · exact .nil
  have l32 := listed_le P
  have ll := listed_length P
  have en : (⟨.ofNat _ (members P).card⟩ : Usize).val = (listed P).length := by
    show (members P).card % 2 ^ System.Platform.numBits = _
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  have e : ∀ B < 2 ^ (listed P).length, ∑ r ∈ members B, 2 ^ (listed P)[r]! = spread (listed P) B := fun B hB => by
    rw [spread_eq, SeedEngine.members, sum_filter]
    refine (sum_subset (range_subset_range.2 l32) fun r _ hr => if_neg ?_).symm
    rw [Nat.testBit_lt_two_pow (hB.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using hr)))]; simp
  rw [List.pairwise_map, covers, en]
  refine ((List.Pairwise.and_mem.1 List.pairwise_lt_range).filter _).imp fun ⟨m, m', h⟩ => ?_
  rw [e _ (List.mem_range.1 m), e _ (List.mem_range.1 m')]
  exact spread_lt (listed_sorted P) h (List.mem_range.1 m')
/-- Sorting a list without repeats. -/
theorem sort_to (s : Slice U32) {l : List ℕ} (hl : l.Pairwise (· < ·)) (hs : (nats s.val).Nodup) (e : ∀ y, y ∈ nats s.val ↔ y ∈ l) :
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s ⦃ r => nats r.val = l ⦄ := by
  refine spec_bind (Covers.sorted_spec s.val) fun m hm => (spec_ok _).2 ?_
  rw [Slice.from_val]
  have sub : (nats s.val).Subperm (nats m.val) := List.subperm_of_subset hs fun y h => (hm.2 y).2 h
  have p := sub.perm_of_length_le (by simp [m.property])
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) hm.1 (hl.imp le_of_lt) (p.symm.trans ?_)
  exact (List.perm_ext_iff_of_nodup hs (hl.imp ne_of_lt)).2 e
theorem sorted_length {l : List ℕ} {n : ℕ} (h : l.Pairwise (· < ·)) (b : ∀ a ∈ l, a < n) : l.length ≤ n := by
  simpa using List.Nodup.length_le_of_subset (h.imp ne_of_lt) (l₂ := List.range n) fun a m => List.mem_range.2 (b a m)

/-! ## Claims on keys -/
/-- The first claim on the key of B, and the last claim that differs from the first on its key. -/
def firstClaim (l : List (ℕ × ℕ × Bytes)) (B : ℕ) : Option (ℕ × Bytes) := (l.find? (·.1 = B)).map (·.2)
def otherClaim (l : List (ℕ × ℕ × Bytes)) : Option (ℕ × ℕ × Bytes) := (l.filter fun a => a.2.2 ≠ ((firstClaim l a.1).getD (0, [])).2).getLast?
theorem firstClaim_snoc (l : List (ℕ × ℕ × Bytes)) (a) (B : ℕ) :
    firstClaim (l ++ [a]) B = (firstClaim l B).or (if a.1 = B then some a.2 else none) := by
  unfold firstClaim
  rw [List.find?_append]
  cases l.find? (·.1 = B) <;> by_cases c : a.1 = B <;> simp [c]
theorem otherClaim_snoc (l : List (ℕ × ℕ × Bytes)) (a) :
    otherClaim (l ++ [a]) = if ∃ f ∈ firstClaim l a.1, f.2 ≠ a.2.2 then some a else otherClaim l := by
  unfold otherClaim
  rw [List.filter_append, List.filter_congr (l := l) (q := fun b => b.2.2 ≠ ((firstClaim l b.1).getD (0, [])).2) fun b m => by
    have : (firstClaim l b.1).isSome := by simp only [firstClaim, Option.isSome_map, List.find?_isSome]; exact ⟨b, m, by simp⟩
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 this
    rw [firstClaim_snoc, e]; rfl, List.filter_singleton, firstClaim_snoc]
  cases firstClaim l a.1 with
  | none => simp
  | some f => by_cases c : f.2 = a.2.2 <;> simp [c, eq_comm]

end Refine.SeedEngineFirm.Dispute
