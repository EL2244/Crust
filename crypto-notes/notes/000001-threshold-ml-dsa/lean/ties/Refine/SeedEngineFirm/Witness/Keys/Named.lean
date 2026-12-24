import Refine.SeedEngineFirm.Witness.Keys.Board
import Refine.SeedEngineFirm.Proof.Honest.Blame.Keys
/-! # A judge names holder 0 on a certificate of each form -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Keys
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest Refine.SeedEngineFirm.Honest.Fit Refine.SeedEngineFirm.Honest.Blame
open Common (Bytes)
set_option maxRecDepth 100000

/-- A reader gives back the entries of these bytes. -/
theorem entries_of {len : ℕ} {l : List Entry} (h : ∀ e ∈ l, e.by' < 256 ∧ e.values.length = len ∧ e.sig.length = 4627) :
    entriesOf len (l.flatMap Entry.bytes) = some l := by
  induction l with
  | nil => simp [entriesOf]
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := h e (by simp)
    have ih := ih fun a m => h a (by simp [m])
    have el : e.bytes.length = 1 + len + 4627 := by simp [Entry.bytes, h2, h3]; omega
    simp only [entriesOf, Option.ite_none_right_eq_some, Option.some.injEq] at ih ⊢
    rw [List.flatMap_cons, List.length_append, el, Nat.add_div_left _ (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨(Nat.dvd_add_right dvd_rfl).2 ih.1, List.cons_eq_cons.2 ⟨?_, (List.map_congr_left fun i _ => ?_).trans ih.2⟩⟩
    · obtain ⟨j, v, s⟩ := e
      subst h2
      simp [Entry.bytes, le, Nat.mod_eq_of_lt h1, Nat.add_comm 1, ← h3]
    · have d (a : ℕ) : (e.bytes ++ l.flatMap Entry.bytes).drop ((1 + len + 4627) * (i + 1) + a) = (l.flatMap Entry.bytes).drop ((1 + len + 4627) * i + a) := by
        rw [show (1 + len + 4627) * (i + 1) + a = e.bytes.length + ((1 + len + 4627) * i + a) by rw [el]; ring, List.drop_length_add_append]
      simp only [Function.comp, Nat.succ_eq_add_one, d, Nat.add_assoc (_ * _), List.getD_eq_getElem?_getD, ← List.head?_drop]
      rw [← Nat.add_zero (_ * (i + 1)), d, Nat.add_zero]
theorem some_bind {α β : Type} (e : Abort) (a : α) (f : α → Except Abort β) : orElse e (some a) >>= f = f a := rfl
theorem three (v a b c : Bytes) : signerSet [⟨1, v, a⟩, ⟨2, v, b⟩, ⟨3, v, c⟩] = 14 := by simp only [signerSet, List.foldl]; decide
theorem four_among : Among four 14 := ⟨four_staffed.1, le_rfl, by decide, by unfold Most; decide⟩
/-- Three equal points and no other fit. -/
theorem fit_three {H : ℕ} (hH : H = 14 ∨ H = 15) {y : ℕ → Vec} {c : K} (h : ∀ l ∈ [1, 2, 3], y l = .k [c]) (h0 : H = 15 → y 0 = .k [c + 1]) :
    agreed four .K 1 H y = some 14 := by
  have m : members 14 = {1, 2, 3} := by decide
  have lie : Lie four .K 1 14 y := fun i hi => ⟨C c, by simp, fun l hl => by
    simp only [h l (by simpa [m] using hl), eval_C, show i = 0 by omega]; rfl⟩
  refine agreed_eq ⟨by rcases hH with rfl | rfl <;> rfl, by decide, lie⟩ fun S q => ?_
  rcases hH with rfl | rfl
  · exact q.1
  obtain ⟨s, k⟩ := quorum_meets four_among.1 (by decide) (most_of four_among (by decide)) q
  refine (inside_iff (small_set four_among.1 (by decide) q.1).2).2 fun l hl => by_contra fun out => ?_
  obtain rfl : l = 0 := by
    have := s hl
    revert out this
    rw [m, show members 15 = {0, 1, 2, 3} by decide]
    simp only [mem_insert, mem_singleton]
    omega
  obtain ⟨g, -, g1, g2⟩ := (viewK four_among.1 (.inl rfl)).common (S' := 15) (y' := fun _ => .k [c])
    (inter_subset_right.trans (members_range four_among.2.2.1)) q.2.2 (fun i hi => ⟨C c, by simp, fun l _ => by rw [eval_C, show i = 0 by omega]; rfl⟩)
    (fun l a => mem_inter.2 ⟨(mem_inter.1 a).1, s (mem_inter.1 a).1⟩) k (fun l a => h l (by simpa [m] using (mem_inter.1 a).2)) 0 one_pos
  have e := (g1 0 hl).symm.trans (g2 0 (by decide))
  rw [h0 rfl] at e
  exact (unit_K.1 isUnit_one) (add_eq_left.1 e)
theorem kOf_le (n : ℕ) (h : n < 2) : kOf (le 32 n) = n := by
  rw [kOf, number_le, Nat.mod_eq_of_lt (h.trans (by norm_num))]
  interval_cases n <;> simp [digits, filter_singleton]

theorem certificatesMet : CertificatesMet := by
  obtain ⟨b, h, -, -, ⟨σ, s0, l0⟩, ⟨τ, c0, m0⟩, all⟩ := board
  obtain ⟨⟨σ1, s1, l1⟩, τ1, c1, m1⟩ := all 1 (by simp)
  obtain ⟨⟨σ2, s2, l2⟩, τ2, c2, m2⟩ := all 2 (by simp)
  obtain ⟨⟨σ3, s3, l3⟩, τ3, c3, m3⟩ := all 3 (by simp)
  have ln : nil.length = 64 := by simp [nil]
  have rise (v a b c : Bytes) : Rising four [⟨1, v, a⟩, ⟨2, v, b⟩, ⟨3, v, c⟩] := by simp [Rising, SeedEngine.Witness.terms]
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩
  · let l : List Entry := [⟨1, le 32 1, σ1⟩, ⟨2, le 32 1, σ2⟩, ⟨3, le 32 1, σ3⟩]
    let x := 0 :: (nil ++ (σ ++ 1 :: l.flatMap Entry.bytes))
    have e1 : (x.drop 1).take 64 = nil := List.take_left' ln
    have e2 : x.drop 65 = σ ++ 1 :: l.flatMap Entry.bytes := List.drop_left' ln
    have e3 : x.drop 4692 = 1 :: l.flatMap Entry.bytes := by rw [show 4692 = 65 + 4627 from rfl, ← List.drop_drop, e2, List.drop_left' l0]
    have e4 : x.getD 4692 0 = 1 := by rw [List.getD_eq_getElem?_getD, ← List.head?_drop, e3]; rfl
    have e5 : x.drop 4693 = l.flatMap Entry.bytes := by rw [show 4693 = 4692 + 1 from rfl, ← List.drop_drop, e3]; rfl
    have e6 : entriesOf 32 (l.flatMap Entry.bytes) = some l := entries_of (by simp [l, l1, l2, l3])
    have e7 : 4693 ≤ x.length := by simp [x, ln, l0]; omega
    have off : offIn four .K l 0 0 = .ok 1 := by
      have d : decode .K 1 (le 32 1) = some (.k [1]) := by simp [decode, List.take_of_length_le, kOf_le]
      simp only [offIn, l, ringBytes, List.drop_zero, List.take_of_length_le (le_length 32 1).le, List.mapM_cons, List.mapM_nil, d]
      rw [three, show 14 ||| 2 ^ 0 = 15 by decide]
      show (orElse .Test _ >>= _) = _
      rw [fit_three (.inr rfl) (c := 1) (by simp) fun _ => by simp [Vec.zero, CharTwo.add_self_eq_zero]]
      rfl
    refine ⟨four, nil, b, x, 0, h, ?_⟩
    have names : accountNames four b x = .ok 1 := by
      simp only [accountNames, e1, e2, e4, e5, List.take_left' l0, show x.getD 0 0 = 0 from rfl, show markedBy (1 : Fin 256).val = [.K] from rfl,
        show eachBytes [program.Ring.K] = 32 from rfl, e6]
      rw [Option.filter_some, if_pos (by simpa [e7] using rise ..), some_bind, if_pos ⟨s0, by simpa [l] using ⟨s1, s2, s3⟩, by simp [l]⟩]
      show ((0 ||| ·) <$> offIn four .K l 0 0 >>= pure) = _
      rw [off]
      rfl
    simp only [judged, if_true, names]
    rfl
  · let l : List Entry := [⟨1, le 32 0, τ1⟩, ⟨2, le 32 0, τ2⟩, ⟨3, le 32 0, τ3⟩]
    let x := spotBytes site ++ 0 :: 2 :: (τ ++ l.flatMap Entry.bytes)
    have ls : (spotBytes site).length = 147 := by simp [spotBytes, site, ln]
    have e1 : spotOf four (x.take 147) = some site := by
      rw [List.take_left' ls, spotOf]
      have n (a w v : ℕ) (e : number (((spotBytes site).drop a).take w) = v := by decide +kernel) := e
      simp only [n 68 1 0, n 64 4 3, n 69 2 0, n 135 4 0, n 139 4 1, n 143 4 0]
      rw [if_pos ⟨ls, by simp [Bounded], by decide, by decide, by decide⟩]
      exact congrArg some (by rw [site]; congr 1 <;> decide +kernel)
    have e2 : x.drop 147 = 0 :: 2 :: (τ ++ l.flatMap Entry.bytes) := List.drop_left' ls
    have e3 : x.getD 147 0 = 0 := by rw [List.getD_eq_getElem?_getD, ← List.head?_drop, e2]; rfl
    have e4 : x.drop 148 = 2 :: (τ ++ l.flatMap Entry.bytes) := by rw [show 148 = 147 + 1 from rfl, ← List.drop_drop, e2]; rfl
    have e5 : x.drop (148 + 1) = τ ++ l.flatMap Entry.bytes := by rw [← List.drop_drop, e4]; rfl
    have e6 : x.drop (148 + 1 + 4627) = l.flatMap Entry.bytes := by rw [← List.drop_drop, e5, List.drop_left' m0]
    have e7 : entriesOf 32 (l.flatMap Entry.bytes) = some l := entries_of (by simp [l, m1, m2, m3])
    have e8 : 148 + 1 + 4627 ≤ x.length := by simp [x, ls, m0]; omega
    have no (key : Bytes) : [2] ≠ spotValue nil key site := by
      simp only [spotValue, site, List.range_one, List.map_cons, List.map_nil, if_true]
      generalize Nat.testBit _ _ = c
      cases c <;> decide
    have named : namedBy four nil site [⟨0, [2], τ⟩] 14 [le 32 0, le 32 0, le 32 0] = some 1 := by
      rw [namedBy, openedKey, if_pos (by simp), fit_three (.inl rfl) (c := kOf (le 32 0)) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, keyPoints, show listed 14 = [1, 2, 3] by decide]
        exact ⟨rfl, rfl, rfl⟩) nofun]
      simp [no, signerSet]
    refine ⟨four, nil, b, x, 0, h, ?_⟩
    have names : keyNames four nil b x = .ok 1 := by
      simp only [keyNames, e1, some_bind, show valueBytes site = 1 from rfl, e3, e4, e5, e6, e7, List.take_left' m0]
      rw [Option.filter_some, if_pos (by simpa [e8] using rise ..), some_bind, if_pos ⟨⟨show 0 ∈ members 3 by decide, by simp [valueBytes, valueBits, site, classNo], c0⟩,
         by simpa [l] using ⟨c1, c2, c3⟩⟩]
      exact congrArg (orElse .Test) (three .. ▸ named)
    simp only [judged, names]
    rfl

end Refine.SeedEngineFirm.Met.Keys
