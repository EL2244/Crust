import Refine.PingoHelped.Proof.Plans.First
/-! # The sets for the key check serve all active sets -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem size_of_bits {B : ℕ} (l : List ℕ) (nd : l.Nodup) (h : ∀ q, B.testBit q ↔ q ∈ l) (s : ∀ q ∈ l, q < 64) : size B = l.length :=
  ((List.perm_ext_iff_of_nodup (members_nodup B) nd).2 fun q => by
    rw [mem_members, h]; exact ⟨And.right, fun m => ⟨s q m, m⟩⟩).length_eq
theorem pick_own {i G : ℕ} (h : G.testBit i) : pick i G = i := if_pos h
namespace Plan
variable {x : Plan} (h : x.Valid) (i : ℕ)
include h
theorem Valid.bit_lt {G q} (hG : G ∈ x.lists) (t : G.testBit q) : q < x.row.N ∧ q < 64 := by
  have := lt_of_bit (h.parted.lt hG) t; have := h.rowed; omega
theorem picks_nodup : (x.lists.map (pick i)).Nodup :=
  h.parted.nodup.map_on fun _ hG _ hH e => h.same hG hH (pick_bit (h.pos hG)) (e ▸ pick_bit (h.pos hH))
theorem first_own (k : x.line.kind ≠ 0) (hi : i < x.row.N) : (x.first i).testBit i := by
  obtain ⟨G, hG, t⟩ := h.parted.cover (h.ne k) hi
  exact (first_bit h i hG t).2 (pick_own t).symm
theorem first_meets {G} (hG : G ∈ x.lists) (q) : (x.first i &&& G).testBit q ↔ q = pick i G := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨fun a => (first_bit h i hG a.2).1 a.1, fun e => have t := e ▸ pick_bit (h.pos hG); ⟨(first_bit h i hG t).2 e, t⟩⟩
theorem first_teams (k : x.line.kind = 1) : x.CanBeActive (x.first i) := by
  refine ⟨within_lt.2 (first_lt h i), ?_, fun m hm => ?_⟩
  · rw [first, size_of_bits _ (picks_nodup h i) (setOf_bit _) fun q hq => ?_, List.length_map, h.parted.1, Line.count, if_neg (by omega), if_pos k]
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hq
    exact (h.bit_lt hG (pick_bit (h.pos hG))).2
  · have hG : x.lists[m]! ∈ x.lists := Sto.bang_mem hm
    rw [if_neg (by omega), size_of_bits [pick i x.lists[m]!] (by simp) (by simpa using first_meets h i hG)
      (by simpa using (h.bit_lt hG (pick_bit (h.pos hG))).2)]; rfl
omit h in
/-- The tests on the lists of pairs and a triangle, by member. -/
theorem by_member {l t} (k : x.line.kind = 2) (e : x.lists = l ++ [t]) (A : ℕ) : (∀ m < x.lists.length,
    size (A &&& x.lists[m]!) = if x.line.kind = 2 ∧ m + 1 = x.lists.length then 2 else 1) ↔ (∀ G ∈ l, size (A &&& G) = 1) ∧ size (A &&& t) = 2 := by
  simp only [e, k, true_and, List.length_append, List.length_singleton, Nat.forall_lt_succ_right, if_true]
  refine and_congr ⟨fun q G hG => ?_, fun q m hm => ?_⟩ (by simp)
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG
    simpa [hm, hm.ne, List.getElem?_append_left hm] using q m hm
  · simpa [hm, hm.ne, List.getElem?_append_left hm] using q _ (List.getElem_mem hm)
theorem first_corner {l t u} (k : x.line.kind = 2) (e : x.lists = l ++ [t]) (hl : ∀ G ∈ l, G &&& t = 0) (tu : t.testBit u) (ne : u ≠ pick i t) :
    x.CanBeActive (x.first i ||| 2 ^ u) := by
  have ht : t ∈ x.lists := by simp [e]
  have ul := h.bit_lt ht tu
  have bit (q) : (x.first i ||| 2 ^ u).testBit q ↔ q = u ∨ (x.first i).testBit q := by
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]; tauto
  refine ⟨within_lt.2 (Nat.or_lt_two_pow (first_lt h i) (Nat.pow_lt_pow_right (by norm_num) ul.1)), ?_, (by_member k e _).2 ⟨fun G hG => ?_, ?_⟩⟩
  · rw [size_of_bits (u :: x.lists.map (pick i)) (List.nodup_cons.2 ⟨fun m => ne ((first_bit h i ht tu).1 ((setOf_bit ..).2 m)), picks_nodup h i⟩)
      (fun q => by rw [bit, first, setOf_bit, List.mem_cons]) fun q hq => ?_, List.length_cons, List.length_map, h.parted.1, Line.count,
      if_neg (by omega), if_neg (by omega), (h.fine.2.2.1 k).2]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ul.2
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hq
      exact (h.bit_lt hG (pick_bit (h.pos hG))).2
  · have hG' : G ∈ x.lists := by simp [e, hG]
    refine size_of_bits [pick i G] (by simp) (fun q => ?_) (by simpa using (h.bit_lt hG' (pick_bit (h.pos hG'))).2)
    rw [List.mem_singleton, ← first_meets h i hG', Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, bit]
    refine and_congr_left fun g => or_iff_right ?_
    rintro rfl
    rw [apart (hl G hG) g] at tu; cases tu
  · refine size_of_bits [u, pick i t] (by simpa using ne) (fun q => ?_) (by simpa using ⟨ul.2, (h.bit_lt ht (pick_bit (h.pos ht))).2⟩)
    rw [List.mem_cons, List.mem_singleton, ← first_meets h i ht, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, bit]
    exact ⟨by tauto, fun z => z.elim (fun z => ⟨.inl z, z ▸ tu⟩) fun z => ⟨.inr z.1, z.2⟩⟩
end Plan

theorem rest_congr (k : Keyed) (e : k.x.line.estimates = []) {A B} (h : ∀ G ∈ k.mine, size (G &&& A) = size (G &&& B)) : k.rest A = k.rest B := by
  have : k.share A = k.share B := congrArg List.sum (List.map_congr_left fun G hG => by rw [h G hG])
  funext j t
  simp only [Keyed.rest, Keyed.known, e, List.flatMap_nil, this]
theorem covers : Covers := by
  intro k h hi
  have r := h.rowed
  have plain : ∀ l ∈ allLines, l.kind ≠ 0 → l.estimates = [] := by decide +kernel
  rcases (by have := h.fine.2.1; omega : k.x.line.kind = 0 ∨ k.x.line.kind = 1 ∨ k.x.line.kind = 2) with c | c | c
  · have e : k.x.lists = [] := List.length_eq_zero_iff.1 (by rw [h.parted.1, Line.count, if_pos c])
    have m (A) : A ∈ k.x.rests k.i ↔ k.x.CanBeActive A ∧ A.testBit k.i := by
      rw [Plan.CanBeActive, Plan.all, within_lt]
      simp [Plan.rests, c, mem_lex_iff (show k.x.row.N ≤ 64 by omega), e]
    exact ⟨fun A => (m A).1, fun A a b => ⟨A, (m A).2 ⟨a, b⟩, rfl⟩⟩
  · have e : k.x.rests k.i = [k.x.first k.i] := by rw [Plan.rests, if_neg (by omega)]; exact if_pos c
    have f := Plan.first_teams h k.i c
    rw [e]
    refine ⟨fun A a => List.mem_singleton.1 a ▸ ⟨f, Plan.first_own h _ (by omega) hi⟩, fun A a _ => ⟨_, List.mem_singleton_self _,
      rest_congr k (plain _ h.line (by omega)) fun G hG => ?_⟩⟩
    have hG : G ∈ k.x.lists := by simpa [Plan.holders, c] using (List.mem_filter.1 hG).1
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG
    rw [Nat.and_comm, Nat.and_comm _ (k.x.first k.i), ← getElem!_pos k.x.lists m hm, a.2.2 m hm, f.2.2 m hm]
  · obtain ⟨l, t, a, b, d, el, m, ab, bc, cN, hl⟩ := h.triangle c
    obtain ⟨u, w, two, uw, up, wp, bits⟩ := Plan.corners h k.i el m ab bc
    have e : k.x.rests k.i = ([u, w].take (if t.testBit k.i then 2 else 1)).map (k.x.first k.i ||| 2 ^ ·) := by
      rw [← two, Plan.rests, if_neg (by omega), show k.x.lists.getLast! = t by rw [el]; simp]; exact if_neg (by omega)
    have good (v) (hv : v = u ∨ v = w) : k.x.CanBeActive (k.x.first k.i ||| 2 ^ v) :=
      Plan.first_corner h k.i c el (fun G hG => (hl G hG).2) ((bits v).2 (.inr hv)) (by rcases hv with rfl | rfl <;> assumption)
    have own := Plan.first_own h k.i (by omega) hi
    rw [e]
    refine ⟨fun A hA => ?_, fun A act ai => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hA
      exact ⟨good v (by simpa using List.mem_of_mem_take hv), by simp [own]⟩
    have hA := (Plan.by_member c el A).1 act.2.2
    have side {G} (hG : G ∈ k.mine) : G ∈ l ∨ ∀ q, G.testBit q → t.testBit q := by
      have := (List.mem_filter.1 hG).1
      rw [Plan.holders_triangle c el m, List.mem_append] at this
      refine this.imp_right fun z q g => (mem_members.1 (m ▸ ?_ : q ∈ members t)).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at z ⊢
      rcases z with rfl | rfl | rfl
      · have := (pair_bit ab.ne q).1 g; omega
      · have := (pair_bit (ab.trans bc).ne q).1 g; omega
      · have := (pair_bit bc.ne q).1 g; omega
    have done (v) (hv : v = u ∨ v = w) (same : t.testBit k.i → ∀ q, t.testBit q → (A.testBit q ↔ q = k.i ∨ q = v)) :
        k.rest A = k.rest (k.x.first k.i ||| 2 ^ v) := rest_congr k (plain _ h.line (by omega)) fun G hG => by
      rcases side hG with z | z
      · rw [Nat.and_comm, hA.1 G z, Nat.and_comm, ((Plan.by_member c el _).1 (good v hv).2.2).1 G z]
      · have ti := z _ (List.mem_filter.1 hG).2
        congr 1
        refine Nat.eq_of_testBit_eq fun q => ?_
        rw [Nat.testBit_and, Nat.testBit_and]
        cases g : G.testBit q
        · rfl
        · rw [Bool.true_and, Bool.true_and, Bool.eq_iff_iff, same ti q (z q g), Nat.testBit_or, Bool.or_eq_true,
            Plan.first_bit h k.i (by simp [el]) (z q g), pick_own ti, Nat.testBit_two_pow, decide_eq_true_iff, @eq_comm _ v]
    by_cases ti : t.testBit k.i
    swap
    · exact ⟨_, by simp [ti], done u (.inl rfl) fun z => (ti z).elim⟩
    rw [pick_own ti] at up wp bits
    have s (q) (g : t.testBit q) : q < 64 := (h.bit_lt (G := t) (by simp [el]) g).2
    have su := s u ((bits u).2 (by simp)); have sw := s w ((bits w).2 (by simp)); have si := s _ ti
    have count (L : List ℕ) (nd : L.Nodup) (hs : ∀ q ∈ L, q < 64) (q : ∀ q, A.testBit q ∧ (q = k.i ∨ q = u ∨ q = w) ↔ q ∈ L) : L.length = 2 := by
      rw [← hA.2, size_of_bits L nd (fun p => by rw [← q, ← bits, Nat.testBit_and, Bool.and_eq_true]) hs]
    by_cases au : A.testBit u <;> by_cases aw : A.testBit w
    · have := count [k.i, u, w] (by simp; omega) (by simp; omega) fun q => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨And.right, fun z => ⟨by rcases z with rfl | rfl | rfl <;> assumption, z⟩⟩
      cases this
    · refine ⟨_, by simp [ti], done u (.inl rfl) fun _ q g => ?_⟩
      rcases (bits q).1 g with rfl | rfl | rfl <;> simp [*, uw.symm]
    · refine ⟨_, by simp [ti], done w (.inr rfl) fun _ q g => ?_⟩
      rcases (bits q).1 g with rfl | rfl | rfl <;> simp [*]
    · have := count [k.i] (by simp) (by simpa) fun q => by
        simp only [List.mem_singleton]
        exact ⟨fun z => by rcases z.2 with e | rfl | rfl; exacts [e, (au z.1).elim, (aw z.1).elim], fun z => ⟨z ▸ ai, .inl z⟩⟩
      cases this

end Refine.PingoHelped
