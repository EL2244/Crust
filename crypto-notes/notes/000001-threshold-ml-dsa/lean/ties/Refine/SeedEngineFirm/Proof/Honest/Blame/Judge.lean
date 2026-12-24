import Refine.SeedEngineFirm.Proof.Honest.Blame.Keys
import Refine.SeedEngineFirm.Proof.Spot.Forms
/-! # Certificates -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Blame
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest.Fit
open Common (Bytes)
variable {t : keys.Terms} {setup x : Bytes} {b : Board} {U : ℕ}

theorem fold_ok {n : ℕ} {f : ℕ → Except Abort ℕ} (h : (List.range n).foldlM (init := 0) (fun U i => (U ||| ·) <$> f i) = .ok U) :
    ∃ v : ℕ → ℕ, (∀ i < n, f i = .ok (v i)) ∧ ∀ l, U.testBit l ↔ ∃ i < n, (v i).testBit l := by
  induction n generalizing U with
  | zero => cases h; exact ⟨id, nofun, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨V, hV, h⟩ := bind_ok h
    obtain ⟨v, a, c⟩ := ih hV
    cases e : f n with
    | error _ => simp [e] at h
    | ok w =>
      obtain rfl : V ||| w = U := by simpa [e] using h
      refine ⟨Function.update v n w, fun i hi => ?_, fun l => ?_⟩
      · by_cases k : i = n
        · rw [k, e, Function.update_self]
        · rw [a i (by omega), Function.update_of_ne k]
      · rw [Nat.testBit_or, Bool.or_eq_true, c, Nat.exists_lt_succ_right, Function.update_self]
        exact or_congr_left (exists_congr fun i => and_congr_right fun hi => by rw [Function.update_of_ne hi.ne])
theorem signers_lt {l : List Entry} (r : Rising t l) : signerSet l < 2 ^ t.n.val := lt_of_bits fun i c => by
  obtain ⟨e, m, rfl⟩ := (testBit_signers ..).1 c
  exact r.2 e m
theorem cut (x : Bytes) (a n : ℕ) : x.drop a = (x.drop a).take n ++ x.drop (a + n) := by rw [← List.drop_drop, List.take_append_drop]
theorem cut_byte {x : Bytes} {a : ℕ} (h : a < x.length) : x.drop a = le 1 (x.getD a 0).val ++ x.drop (a + 1) := by
  rw [le_byte, List.getD_eq_getElem _ _ h, List.drop_eq_getElem_cons h]; rfl

theorem on_account (hb : b.keys.length = t.n.val) (h : accountNames t b x = .ok U) : ∃ j sm mark l, OnAccount b (0 :: x) j sm mark l ∧
    ∀ A y, Among t A → (∀ e ∈ l, e.by' ∈ members A → eachOf (markedBy mark) e.values = some (y e.by')) →
    FitWith t j (markedBy mark) A y → Disjoint (members U) (members A) ∧ (U.testBit j ↔ ¬ FitWith t j (markedBy mark) (A ||| 2 ^ j) y) := by
  obtain ⟨l, hl, h⟩ := bind_ok h
  obtain ⟨⟨s1, s2, s3⟩, h⟩ := test_ok h
  obtain ⟨hl, p⟩ := Option.filter_eq_some_iff.1 (orElse_ok hl)
  obtain ⟨len, -, -, rise⟩ := of_decide_eq_true p
  refine ⟨_, _, _, l, ⟨_, ?_, s1, fun e m => ⟨fun c => s3 (c ▸ List.mem_map_of_mem m), s2 e m⟩⟩, fun A y hA hy fit => ?_⟩
  · rw [entries_bytes hl]
    simp only [List.append_assoc]
    rw [← cut_byte (a := 4692) (by omega), ← cut x 65 4627, ← cut x 1 64, ← cut_byte (a := 0) (by omega)]
    rfl
  generalize (x.getD 0 0).val = j at *
  generalize (x.getD 4692 0).val = mark at *
  have hj : j < t.n.val := hb ▸ s1.1
  obtain ⟨v, hv, bits⟩ := fold_ok h
  have hH := with_lt (signers_lt rise) hj
  have each {i} (hi : i < (markedBy mark).length) : Disjoint (members (v i)) (members A) ∧ ((v i).testBit j ↔
      ¬ Lie t (markedBy mark)[i]! 1 (A ||| 2 ^ j) fun l => if l = j then .zero (markedBy mark)[i]! 1 else (y l)[i]!) := by
    obtain ⟨u, hu, k⟩ := bind_ok (hv i hi)
    obtain ⟨S, hS, k⟩ := bind_ok k
    obtain e : _ = v i := Except.ok.inj k
    have ok := account_ring (marked_ring hi)
    refine e ▸ spares hA (viewed_ok ok.1 ok.2) hH ((mem_with hA.1 hj).2 (.inr rfl)) (fit i hi) (fun a m o => ?_) (orElse_ok hS)
    by_cases c : a = j
    · simp only [if_pos c]
    obtain ⟨e, me, rfl⟩ := (testBit_signers ..).1 (mem_members.1 (((mem_with hA.1 hj).1 m).resolve_right c)).2
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem me
    have nd : (l.map (·.by')).Nodup := rise.1.imp ne_of_lt
    have d := (mapM_at (orElse_ok hu)).2 p hp
    rw [getElem!_pos l p hp, eachOf_at (hy _ me (o.resolve_right c)) hi] at d
    rw [if_neg c, if_neg c, Option.some.inj d, ← List.getElem_map (h := by simpa using hp) Entry.by', nd.idxOf_getElem]
  refine ⟨disjoint_left.2 fun a c m => ?_, ?_⟩
  · obtain ⟨i, hi, k⟩ := (bits a).1 (mem_members.1 c).2
    exact disjoint_left.1 (each hi).1 (mem_members.2 ⟨(mem_members.1 c).1, k⟩) m
  · rw [bits, FitWith, not_forall]
    exact exists_congr fun i => by rw [Classical.not_imp]; exact and_congr_right fun hi => (each hi).2

theorem on_key (h : keyNames t setup b x = .ok U) : ∃ s c l, OnKey t setup b (1 :: x) s c l ∧ ∀ seed A k, Among t A → OneSetup t setup seed A k →
    (∀ e ∈ l, e.by' ∈ members A → e.values = kBytes (keyPoint (k e.by') b.kid s.set)) →
    (c.values ≠ trueValue t setup b.kid seed s → U.testBit c.by') ∧
      ∀ l ∈ members A, U.testBit l → l = c.by' ∧ c.values ≠ trueValue t setup b.kid seed s := by
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨l, hl, h⟩ := bind_ok h
  obtain ⟨⟨s1, s2⟩, h⟩ := test_ok h
  obtain ⟨hl, p⟩ := Option.filter_eq_some_iff.1 (orElse_ok hl)
  obtain ⟨len, rise⟩ := of_decide_eq_true p
  have hs := orElse_ok hs
  have e := Proof.Spots.bytes_of (Option.mem_def.2 hs)
  refine ⟨s, _, l, ⟨?_, e ▸ hs, s1, s2⟩, fun seed A k hA O hp => ?_⟩
  · rw [entries_bytes hl, e, Entry.bytes]
    simp only [List.append_assoc]
    rw [← cut x (148 + valueBytes s) 4627, ← cut x 148, ← cut_byte (a := 147) (by omega), List.take_append_drop]
    rfl
  have lt : s.set < 2 ^ t.n.val := by
    simp only [spotOf, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    exact hs.2 ▸ hs.1.2.2.2.2
  have eH : listed (signerSet l) = l.map (·.by') := listed_eq rise.1 fun j => by
    rw [mem_members, testBit_signers, List.mem_map, iff_and_self]
    rintro ⟨e, m, rfl⟩
    exact (rise.2 e m).trans_le ((sizes hA.1).1.trans (by decide))
  have key := (keySpares t setup seed A k b.kid s [_] _ (l.map (·.values)) hA O lt (signers_lt rise)
    (List.forall_mem_singleton.2 (members_lt lt s1.1)) fun j m => ?_).2.1 U (orElse_ok h)
  · simp only [List.mem_singleton, exists_eq_left] at key
    exact ⟨fun c => (key _ (members_lt lt s1.1)).1 ⟨rfl, c⟩, fun j m c => ((key j (members_lt hA.2.2.1 m)).2 m c).imp_left Eq.symm⟩
  · obtain ⟨e, me, rfl⟩ := (testBit_signers ..).1 (mem_members.1 (mem_inter.1 m).1).2
    rw [eH, value_at Entry.by' Entry.values (rise.1.imp ne_of_lt) me, hp e me (mem_inter.1 m).2]

theorem judgeSpares : JudgeSpares := fun t setup b x U _ _ hb h => by
  rcases x with _ | ⟨c, x⟩
  · cases h
  have last {x : Except Abort ℕ} (h : (x >>= fun U => if U = 0 then throw .Test else pure U) = .ok U) : x = .ok U := by
    obtain ⟨V, rfl, k⟩ := bind_ok h
    split at k <;> cases k
    rfl
  simp only [judged] at h
  split at h
  · subst c
    exact .inl (on_account hb (last h))
  split at h
  · subst c
    exact .inr (on_key (last h))
  · cases h

end Refine.SeedEngineFirm.Honest.Blame
