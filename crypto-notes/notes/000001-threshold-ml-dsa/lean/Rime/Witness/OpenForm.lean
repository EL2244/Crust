import Rime.Witness.OpenForm.Tests
open Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ok tw : Bool}
theorem honest3 (off : Option Rule) (v ks) (hg : Holds off .gid (v = 0)) : Ending (ok := ok) (tw := tw) off id (to3 v ks []) 3 fun f =>
    Holds off .cm ((0 : Seed) 0 = 0) ∧ Holds off .range (∀ k, (unwrap ((0 : Index two → Wrap 2) k)).isSome) ∧
    Holds off .sig ((((if off = some .load then ks else 0), ctxOpen, msg ok v 0) : Key × Bytes × Bytes) =
      (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit 0)))) ∧ Holds off .seed (byte tw f = byte tw f) ∧
    Holds off .nonce (∀ k ∈ audited 9 0, (0 : Index two → Wrap 2) k = 0) :=
  end3 (c := id) hg (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl
theorem at_echo (off : Option Rule) (t : St true false) :
    Path off id (to1 0 0 [.ask 0 (.commit 0 S0), .bring 0 0]) .empty t ↔ ∃ f, t = st (wire 0 0 ⟨some (f, uOf false f), none⟩
      [r1, r2 f] [(tag 7 0 0, .offer (uOf false f))] (some (r2 f)) none (some ⟨uOf false f, 0, S0, none, none, none⟩) [f])
      (decide (off = some .echo)) := by
  rw [at1 _ _ (.inr rfl) fun _ => rfl, ite_self]
  refine exists_congr fun f => ?_
  rw [path_ask _ _ (r := r2 f) rfl, path_bring _ _ (P := False) rfl rfl, if_neg id]
  by_cases h : off = some .echo
  · rw [if_pos (show Holds off .echo _ from .inl h), decide_eq_true h]; rfl
  · rw [if_neg fun x : Holds off .echo _ => x.elim h fun e => (by cases congrFun e 1), decide_eq_false h]; rfl
theorem needs : Needs := by
  simp only [Needs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨some_true (tw := false) (fun _ => script (to1 0 0 [.ask 0 (.commit 0 S0), .bring 0 0])) ⟨⟨_, (ends_iff ..).2
      ((at_echo _ _).2 ⟨f0, rfl⟩), rfl, clean (by simp only [List.forall_mem_singleton]; exact ⟨_, rfl⟩) (List.nodup_singleton _)
      (apart f0 2)⟩, fun s e => ?_⟩,
    some_true (tw := false) (fun _ => script (to3 1 0 [])) ⟨(honest3 _ 1 0 (.inl rfl)).named fun x => x.2.2.1.elim nofun fun e => ?_,
      fun s e => ?_⟩,
    some_true (tw := false) (fun _ => script (to3 0 1 [])) ⟨(honest3 _ 0 1 (.inr rfl)).named fun x => x.2.2.1.elim nofun fun e => ?_,
      (honest3 _ 0 1 (.inr rfl)).free fun _ => ⟨.inr rfl, .inr range_zero, .inr rfl, .inr rfl, .inr fun _ _ => rfl⟩⟩⟩
  · obtain ⟨f, rfl⟩ := (at_echo _ _).1 ((ends_iff ..).1 e); rfl
  · cases congrArg (·.2.2[2]?) e
  · have a (x l t) : Path (ok := true) (tw := false) none id (.ask 0 x :: l) base t ↔ Path none id l base t := path_pure (r := ()) rfl l t
    have c (k l t) : Path (ok := true) (tw := false) none id (.carry 0 k yes :: l) base t ↔ Path none id l base t :=
      path_pure (r := none) rfl l t
    have b (k l t) : Path (ok := true) (tw := false) none id (.bring 0 k :: l) base t ↔ Path none id l base t := path_pure (r := ()) rfl l t
    rw [ends_iff, path_start, path_link, if_neg (not_holds (by decide))] at e
    simp only [a, b, c] at e
    obtain rfl : s = base := e
    rfl
  · cases congrFun (congrArg Prod.fst e) 0
theorem faulty : Faulty := by
  refine ⟨two, two_mem, world false false, iff_false_intro fun h => ?_, ⟨0, [], [], (1, [], []), refuses⟩, _,
    fun _ => script (to3 0 0 []), (honest3 none 0 0 (.inr rfl)).named fun x =>
      not_holds (fun e => signed_ne _ _ _ (congrArg (·.2.2) e).symm) x.2.2.1⟩
  cases congrArg (·.2.2) (of_decide_eq_true (h 0 [] [0] 0 _ rfl))
theorem bit_one : bit 1 = 1 := if_neg fun e => absurd (show (1 : ZMod (2 ^ bits 2)) = 0 from congrFun (congrFun e 0) 0) (by decide)
abbrev again : List (C true true) := to3 0 0 [.ask 0 (.commit 0 S0), .carry 0 3 yes, .bring 0 3, .ask 0 (.reveal (asked 1)),
  .carry 0 4 yes, .bring 0 4, .carry 0 1 yes, .carry 0 2 yes, .ask 0 (.sign (fun _ => 0) sigs), .carry 0 5 yes, .bring 0 7]
theorem twinned : Twinned := by
  have p (sealed) : Holds none .cm ((0 : Seed) 0 = 0) ∧ Holds none .range (∀ k, (unwrap ((0 : Index two → Wrap 2) k)).isSome) ∧
      Holds none .sig (((0, ctxOpen, msg true 0 sealed) : Key × Bytes × Bytes) =
        (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit sealed)))) ∧ Holds none .seed (byte true f0 = byte true f0) ∧
      Holds none .nonce (∀ k ∈ audited 9 0, (0 : Index two → Wrap 2) k = 0) :=
    ⟨.inr rfl, .inr range_zero, .inr rfl, .inr rfl, .inr fun _ _ => rfl⟩
  have n : ¬ ((∀ m, Per none (byte true f1) (bit 1) m (outs (byte true fun _ => 2) m)) ∧
      Holds none .sum (sumTest P0 (answers (outs (byte true fun _ => 2))))) := fun x => not_holds (by
    rw [bit_one, flo, if_neg (by decide), upOf, if_neg fun e => absurd ((live_j0 1).1 e) (by decide),
      show xor (ones : B 8) ones = 0 by decide]
    exact phi_pos) (x.1 1).2
  have e : ∃ s back o u b, Path none id again .empty (st (wire 0 0 s [r1, r2 f0, r3 f0 0, r2 f1, r3 f1 1, r4 f1] back o u b
      [fun _ => 3, fun _ => 2, f1, f0]) true) := by
    iterate 5 apply Exists.intro
    rw [at2 (sw := 0) _ _ (.inr rfl) (fun _ => rfl) fun _ _ => rfl]
    refine ⟨f0, f1, ?_⟩
    rw [ite_self, phase_reveal _ _ (k := 2) (n := 2) rfl rfl rfl, if_pos (p 0),
      phase_commit _ _ (k := 3) (n := 3) rfl rfl fun _ => rfl]
    refine ⟨fun _ => 2, ?_⟩
    rw [if_pos (show Holds none .handle ((listOf (byte true f1) 0).1 2 = byte true f1) from .inr rfl),
      phase_reveal _ _ (k := 4) (n := 4) rfl rfl rfl, if_pos (by exact p 1),
      carry_commit _ _ rfl]
    refine ⟨fun _ => 3, ?_⟩
    rw [carry_reveal _ _ (sealed := 0) rfl,
      phase_sign (lie := id) _ _ (k := 5) (n := 7) (f := f1) (f₀ := fun _ => 2) rfl rfl rfl rfl, if_neg n]
    exact rfl
  obtain ⟨s, back, o, u, b, e⟩ := e
  refine some_true (fun _ => script again) ⟨_, (ends_iff ..).2 e, rfl, not_clash ?_ fun r h r' h' => ?_, fun ⟨x, hx, h⟩ => ?_,
    _, List.mem_singleton.2 rfl, f1, by simp [wire], f0, by simp [wire], fun e => (by cases congrFun e 2), rfl⟩
  · simp only [List.forall_mem_cons]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
    have z : bit 0 = 0 := if_pos rfl
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl | rfl | rfl <;> intro e <;>
      first | rfl | (simp only [echoOf, tag_inj, z, bit_one] at e; exact absurd e (by decide))
  · obtain rfl := List.mem_singleton.1 hx
    exact h (List.Nodup.of_map (fun f : Seed => f 0) (show ([3, 2, 1, 0] : List (Fin 256)).Nodup by decide))
theorem witnesses : Lives ∧ Tests ∧ Needs ∧ Faulty ∧ Twinned := ⟨lives, tests, needs, faulty, twinned⟩
end Rime.Witness.OpenForm
