import Refine.FrazilRobust.Proof.Coordinator.Settle
/-! # The queue of the coordinator and that of the model -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)
open _root_.RobustTables (Line Fault)

theorem trim_length_eq (s : List ℕ) (room : ℕ) (l : List ℕ) : (Office.trim s room l).length = min l.length room := by
  generalize e : l.length - room = n
  induction n generalizing l with
  | zero => rw [trim_done _ (by omega)]; omega
  | succ n ih =>
    have := leave_length s (List.ne_nil_of_length_pos (show 0 < l.length by omega))
    rw [trim_step _ (by omega), ih _ (by omega)]; omega
theorem trim_trim (s : List ℕ) {room room' : ℕ} (h : room' ≤ room) (l : List ℕ) : Office.trim s room' (Office.trim s room l) = Office.trim s room' l := by
  rw [Office.trim, trim_length_eq, Office.trim, Office.trim, ← Function.iterate_add_apply]
  congr 1; omega
/-- The stays as a function. -/
abbrev stayOf (s : List ℕ) : ℕ → ℕ := fun j => s.getD j 0
/-- One step of the model trims a queue that has at most one entry too many. -/
theorem line_trim {f : ℕ} {N : Finset ℕ} (s : List ℕ) {q : List ℕ} (hN : N.card ≤ f) (h : q.length ≤ f - N.card + 1) :
    Line.trim f ⟨N, q, stayOf s⟩ = ⟨N, Office.trim s (f - N.card) q, stayOf s⟩ := by
  unfold Line.trim
  split
  · rw [trim_step _ (by dsimp only at *; omega), trim_done _ (by rw [leave_length _ (List.ne_nil_of_length_pos (by dsimp only at *; omega))]; omega)]
    congr 2; funext i
    simp [List.getElem!_eq_getElem?_getD]
  · rw [trim_done _ (by dsimp only at *; omega)]
theorem step_named (f : ℕ) (N : Finset ℕ) (q : List ℕ) (σ j) : Line.step f ⟨N, q, σ⟩ (.named j) = Line.trim f ⟨insert j N, q.erase j, σ⟩ := by
  simp only [Line.step]
  congr!
theorem step_late (f : ℕ) {N : Finset ℕ} {q : List ℕ} (σ) {j} (h : ¬ (j ∈ N ∨ j ∈ q)) :
    Line.step f ⟨N, q, σ⟩ (.late j) = Line.trim f ⟨N, q ++ [j], Function.update σ j (σ j + 1)⟩ := by
  simp only [Line.step, h, if_false]
  congr!
theorem events_cons (f : ℕ) (L : Line ℕ) (x l) :
    Line.events f L (x :: l) = (if x.party ∈ L.named ∨ x.party ∈ L.queue then 0 else 1) + Line.events f (L.step f x) l := by
  rw [Line.events]
  congr!
theorem queued_named (f : ℕ) (σ : ℕ → ℕ) (A : List ℕ) (N : Finset ℕ) (q : List ℕ) (hA : A.Nodup) (m : ∀ j ∈ A, j ∈ q) (nd : q.Nodup) (d : ∀ j ∈ q, j ∉ N)
    (h : N.card + q.length ≤ f) : (A.map Fault.named).foldl (Line.step f) ⟨N, q, σ⟩ = ⟨N ∪ A.toFinset, q.filter (· ∉ A), σ⟩ ∧
      (N ∪ A.toFinset).card + (q.filter (· ∉ A)).length ≤ f ∧ ∀ l, Line.events f ⟨N, q, σ⟩ (A.map Fault.named ++ l) =
        Line.events f ⟨N ∪ A.toFinset, q.filter (· ∉ A), σ⟩ l := by
  induction A generalizing N q with
  | nil => simpa using h
  | cons j A ih =>
    have mj := m j (by simp)
    have := List.length_erase_of_mem mj; have := List.length_pos_of_mem mj; have := Finset.card_insert_le j N
    have e : Line.step f ⟨N, q, σ⟩ (.named j) = ⟨insert j N, q.erase j, σ⟩ := by
      rw [step_named, Line.trim, if_neg (by dsimp only; omega)]
    obtain ⟨a, b, c⟩ := ih (insert j N) (q.erase j) hA.of_cons 
      (fun i k => (List.mem_erase_of_ne (show i ≠ j from fun c => (List.nodup_cons.1 hA).1 (c ▸ k))).2 (m i (by simp [k])))
      (nd.erase _) (fun i k => by simpa [(nd.mem_erase_iff.1 k).1] using d i (List.mem_of_mem_erase k)) (by omega)
    have e1 : insert j N ∪ A.toFinset = N ∪ (j :: A).toFinset := by ext; simp
    have e2 : (q.erase j).filter (· ∉ A) = q.filter (· ∉ j :: A) := by
      rw [nd.erase_eq_filter, List.filter_filter]; exact List.filter_congr fun x _ => by by_cases c : x = j <;> simp [c]
    rw [e1, e2] at a b c
    exact ⟨by rw [List.map_cons, List.foldl_cons, e, a], b, fun l => by
      rw [List.map_cons, List.cons_append, events_cons, e, c, if_pos (.inr mj), Nat.zero_add]⟩
theorem other_named (f : ℕ) (s B : List ℕ) (N : Finset ℕ) (q : List ℕ) (hB : B.Nodup) (m : ∀ j ∈ B, j ∉ q) (h : N.card + q.length ≤ f)
    (k : (N ∪ B.toFinset).card ≤ f) : (B.map Fault.named).foldl (Line.step f) ⟨N, q, stayOf s⟩ =
      ⟨N ∪ B.toFinset, Office.trim s (f - (N ∪ B.toFinset).card) q, stayOf s⟩ ∧ ∀ l, Line.events f ⟨N, q, stayOf s⟩ (B.map Fault.named ++ l) =
        B.countP (· ∉ N) + Line.events f ⟨N ∪ B.toFinset, Office.trim s (f - (N ∪ B.toFinset).card) q, stayOf s⟩ l := by
  induction B generalizing N q with
  | nil => simp [trim_done s (show q.length ≤ f - N.card by omega)]
  | cons j B ih =>
    have e1 : insert j N ∪ B.toFinset = N ∪ (j :: B).toFinset := by ext; simp
    have le : (insert j N).card ≤ (N ∪ (j :: B).toFinset).card := e1 ▸ Finset.card_le_card Finset.subset_union_left
    have := Finset.card_insert_le j N
    have e : Line.step f ⟨N, q, stayOf s⟩ (.named j) = ⟨insert j N, Office.trim s (f - (insert j N).card) q, stayOf s⟩ := by
      rw [← line_trim s (by omega) (by omega), step_named, List.erase_of_not_mem (m j (by simp))]
    obtain ⟨a, c⟩ := ih (insert j N) (Office.trim s (f - (insert j N).card) q) hB.of_cons
      (fun i k c => m i (by simp [k]) ((trim_sublist ..).subset c)) (by have := trim_length s (f - (insert j N).card) q; omega) (e1 ▸ k)
    rw [e1, trim_trim _ (by omega)] at a c
    refine ⟨by rw [List.map_cons, List.foldl_cons, e, a], fun l => ?_⟩
    rw [List.map_cons, List.cons_append, events_cons, e, c, List.countP_cons,
      List.countP_congr (p := (· ∉ insert j N)) (q := (· ∉ N)) fun i k => by simp [show i ≠ j from fun c => (List.nodup_cons.1 hB).1 (c ▸ k)]]
    by_cases c : j ∈ N <;> simp [Fault.party, c, m j (by simp)]
    omega
theorem new_late (f : ℕ) (N : Finset ℕ) (hN : N.card ≤ f) (D q s : List ℕ) (nd : D.Nodup) (m : ∀ j ∈ D, j ∉ N ∧ j ∉ q ∧ j < s.length) :
    let x := joinAll (f - N.card) (q, s) D
    (D.map Fault.late).foldl (Line.step f) ⟨N, Office.trim s (f - N.card) q, stayOf s⟩ = ⟨N, Office.trim x.2 (f - N.card) x.1, stayOf x.2⟩ ∧
      Line.events f ⟨N, Office.trim s (f - N.card) q, stayOf s⟩ (D.map Fault.late) = D.length := by
  induction D generalizing q s with
  | nil => exact ⟨rfl, rfl⟩
  | cons j D ih =>
    obtain ⟨m1, m2, m3⟩ := m j (by simp)
    have out : ¬ (j ∈ N ∨ j ∈ Office.trim s (f - N.card) q) := not_or.2 ⟨m1, fun c => m2 ((trim_sublist ..).subset c)⟩
    have e : Line.step f ⟨N, Office.trim s (f - N.card) q, stayOf s⟩ (.late j) =
        ⟨N, Office.trim (s.modify j (· + 1)) (f - N.card) (Office.trim s (f - N.card) q ++ [j]), stayOf (s.modify j (· + 1))⟩ := by
      rw [← line_trim (s.modify j (· + 1)) hN (by have := trim_length s (f - N.card) q; simp; omega)]
      refine (step_late f _ out).trans (congrArg (fun x => Line.trim f ⟨_, _, x⟩) (funext fun i => ?_))
      by_cases c : i = j
      · subst c; simp [stayOf, m3]
      · simp [stayOf, c, Ne.symm c, List.getElem?_modify]
    obtain ⟨a, c⟩ := ih (Office.trim s (f - N.card) q ++ [j]) (s.modify j (· + 1)) nd.of_cons fun i k => by
      obtain ⟨k1, k2, k3⟩ := m i (by simp [k])
      refine ⟨k1, fun c => (List.mem_append.1 c).elim (fun c => k2 ((trim_sublist ..).subset c)) fun c => ?_, by simpa⟩
      exact (List.nodup_cons.1 nd).1 (List.mem_singleton.1 c ▸ k)
    exact ⟨by rw [List.map_cons, List.foldl_cons, e, a]; rfl, by rw [List.map_cons, events_cons, e, c, List.length_cons, Nat.add_comm]; exact congrArg _ (if_neg out)⟩
theorem spend_events (O : Office) (k x) : (O.spend k x).score.events = O.score.events := by
  unfold Office.spend
  cases Option.bind _ _
  · rfl
  · simp only [Option.elim_some]; split <;> rfl
theorem sift_events (g : Group) (O : Office) (k) : (O.sift g k).score.events = O.score.events :=
  List.foldlRecOn (motive := fun N : Office => N.score.events = O.score.events) _ _ rfl fun N h x _ => by
    split
    exacts [h, (spend_events ..).trans h]
theorem queue_joined : QueueJoined := by
  intro g O b n f hn hs h1 h2 nd late le1 le2 line faults
  have lt : ∀ {U j : ℕ}, U < 2 ^ n → U.testBit j → j < 32 := fun k c => (bit_lt k c).trans_le hn
  have act : ∀ j, (O.active g).testBit j ↔ j < n ∧ ¬ O.named.testBit j ∧ j ∉ O.late := fun j => by
    simp [Office.active, Office.unnamed, testBit_everyone, testBit_setOf, n, and_assoc]
  have mem : ∀ U j, j ∈ members U ↔ j < 32 ∧ U.testBit j := fun _ _ => SeedEngineFirm.Proof.mem_members
  set A := (rising b.named).filter (· ∈ O.late) with hA
  set B := (rising b.named).filter (· ∉ O.late) with hB
  set D := rising ((b.late &&& O.active g).ldiff b.named) with hD
  have eN : members O.named ∪ A.toFinset ∪ B.toFinset = members (O.named ||| b.named) := by
    ext j; simp only [Finset.mem_union, List.mem_toFinset, hA, hB, List.mem_filter, mem, mem_rising, Nat.testBit_or, Bool.or_eq_true, decide_eq_true_eq]; tauto
  have eq : O.late.filter (· ∉ A) = O.late.filter (¬ (O.named ||| b.named).testBit ·) := List.filter_congr fun j m => by
    have := late j m
    simp [hA, mem_rising, m, this.2, show j < 32 by omega]
  have eD : ((b.any &&& O.active g).ldiff (O.named ||| b.named)) = (b.late &&& O.active g).ldiff b.named := bits_ext fun j => by
    simp only [Blamed.any, Nat.testBit_ldiff, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, act,
      Bool.not_eq_true]
    grind
  have cN : (members (O.named ||| b.named)).card = card (O.named ||| b.named) := (rising_length _).symm
  obtain ⟨a1, a2, a3⟩ := queued_named f (stayOf O.stays) A (members O.named) O.late ((rising_nodup _).filter _) (fun j m => by simpa using (List.mem_filter.1 m).2)
    nd (fun j m c => (late j m).2 ((mem ..).1 c).2) (by rw [← rising_length]; exact le1)
  obtain ⟨b1, b2⟩ := other_named f O.stays B _ _ ((rising_nodup _).filter _)
    (fun j m c => by simpa [List.mem_of_mem_filter c] using (List.mem_filter.1 m).2) a2 (by rw [eN, cN]; exact le2)
  rw [eN, eq] at b1 b2
  obtain ⟨c1, c2⟩ := new_late f _ (cN ▸ le2) D (O.late.filter (¬ (O.named ||| b.named).testBit ·)) O.stays (rising_nodup _) fun j m => by
    have := (mem_rising.1 m).2
    simp only [Nat.testBit_ldiff, Nat.testBit_and, Bool.and_eq_true, act, Bool.not_eq_true'] at this
    exact ⟨by simp [mem, this.2, this.1.2.2.1], fun c => this.1.2.2.2 (List.mem_of_mem_filter c), by omega⟩
  have fr := fun N : Office => ((sift_framed g N 0).trans (sift_framed g _ 1)).trans (sift_framed g _ 2)
  unfold Office.settle
  dsimp only [line, faults]
  rw [if_neg (not_lt.2 le2), eD]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.foldl_append, List.foldl_append, a1, eq, b1, c1, cN, congrArg Office.named (fr _), congrArg Office.late (fr _),
      congrArg Office.stays (fr _)]
    rfl
  · rw [List.map_append, List.append_assoc, a3, eq, b2, c2, sift_events, sift_events, sift_events]
    refine congrArg (O.score.events + ·) ?_
    rw [card, List.length_eq_countP_add_countP b.named.testBit, List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 2
    · refine sorted_ext ((rising_sorted _).filter _) (((rising_sorted _).filter _).filter _) fun j => ?_
      have := @bit_lt _ j _ (any_lt.1 h2).1
      simp only [hA, hB, List.mem_filter, mem_rising, Blamed.any, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, act, Finset.mem_union, mem,
        List.mem_toFinset, decide_eq_true_eq]
      grind
    · refine sorted_ext ((rising_sorted _).filter _) (rising_sorted _) fun j => ?_
      simp only [hD, List.mem_filter, mem_rising, Blamed.any, Nat.testBit_and, Nat.testBit_or, Nat.testBit_ldiff, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true]
      grind

end Refine.FrazilRobust.Proof.Bureau
