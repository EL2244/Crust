import Refine.Frazil.Statement.Fit
import Refine.Frazil.Proof.Party.Rules
/-! # Entries as a holder reads them -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf Holder Desk
open frazil.profile (Profile)
open frazil.stock (Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

theorem le_one' (n : ℕ) : le 1 n = [Fin.ofNat 256 n] := by simp [le, List.range_succ]
theorem byteAt_cons (a : Fin 256) (b : Bytes) : byteAt (a :: b) 0 = a.val := rfl
theorem byteAt_succ (a : Fin 256) (b : Bytes) (i : ℕ) : byteAt (a :: b) (i + 1) = byteAt b i := rfl
theorem byteAt_app (a b : Bytes) (i : ℕ) : byteAt (a ++ b) (a.length + i) = byteAt b i := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem name_length {x : Ident} (h : Whole x) : (nameBytes 8 x).length = 10 := by simp [nameBytes, h.1]
theorem short_name {x : Ident} (h : Whole x) (r : Bytes) : shortName (nameBytes 8 x ++ r) = brief x := by
  have l : (x.1.take 8).length = 8 := by simp [h.1]
  unfold shortName nameBytes brief
  rw [List.append_assoc, List.take_left' l, List.drop_left' l, List.take_left' (by simp), number_le, Nat.mod_eq_of_lt (by have := h.2; omega)]
/-- The kind, the name, the byte after it, the rest and the length of an entry. -/
theorem entry_reads {x : Ident} (h : Whole x) {k : ℕ} (hk : k < 256) (rest more : Bytes) : let b := entry k x rest ++ more
    byteAt b 0 = k ∧ shortName (b.drop 1) = brief x ∧ byteAt b 11 = byteAt (rest ++ more) 0 ∧ b.drop 11 = rest ++ more ∧
    b.length = 11 + rest.length + more.length ∧ (entry k x rest).length = 11 + rest.length ∧ b = Fin.ofNat 256 k :: (nameBytes 8 x ++ (rest ++ more)) := by
  have n := name_length h
  have e : entry k x rest ++ more = Fin.ofNat 256 k :: (nameBytes 8 x ++ (rest ++ more)) := by simp [entry, le_one']
  refine ⟨by rw [e]; exact Nat.mod_eq_of_lt hk, by rw [e]; exact short_name h _, ?_, ?_, by simp [e, n]; omega, by simp [entry, n]; omega, e⟩
  · rw [e, byteAt_succ, ← n]; exact byteAt_app _ _ 0
  · rw [e, List.drop_succ_cons, List.drop_left' n]

theorem entries_holds : Entries := by
  intro p m x more h
  refine ⟨fun kind hk => ?_, ?_, fun i hi o ho n hn => ⟨fun key hkey => ?_, fun aes s A w key hp pulls index hkey => ?_, fun aes s A w back => ?_⟩⟩
  · intro e
    obtain ⟨a1, a2, a3, -, a5, a6, -⟩ := entry_reads h (k := 4) (by omega) (le 1 kind) more
    have a3 : byteAt (e ++ more) 11 = kind := by rw [a3, le_one']; exact Nat.mod_eq_of_lt (by omega)
    unfold Memory.entry
    simp only [e] at a3 ⊢
    simp only [a1, a2, a3, a5, a6, le_length]
    rw [if_neg (by simp; omega)]; simp
  · intro e
    obtain ⟨a1, a2, -, -, a5, a6, -⟩ := entry_reads h (k := 3) (by omega) [] more
    have ns : ¬ m.Shows p (entry 3 x [] ++ more) := fun c => by have := c.1; omega
    unfold Memory.entry
    simp only [e, a1, a2, a5, a6, ns]
    rw [if_neg (by simp)]
    cases m.find (brief x) <;> simp
  · intro e
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := entry_reads h (k := 2) (by omega) (le 1 n ++ key) more
    have a3 : byteAt (e ++ more) 11 = n := by rw [a3, le_one']; exact Nat.mod_eq_of_lt hn
    have a4 : ((e ++ more).drop 12).take (keyBytes p) = key := by
      rw [show 12 = 11 + 1 from rfl, ← List.drop_drop, a4, le_one']
      exact List.take_left' hkey
    have hi : m.find (brief x) = some i := hi
    have ho : m.lists[i]? = some o := ho
    have ns : m.Shows p (e ++ more) ↔ Accepts o n key := by
      unfold Memory.Shows
      rw [a3, a4]
      simp only [e, a1, a2, a5, hi, Option.mem_def, Option.some.injEq, exists_eq_left', ho, List.length_append, le_length, hkey]
      exact ⟨fun c => c.2.2, fun c => ⟨trivial, by omega, c⟩⟩
    unfold Memory.entry
    simp only [ns, a3]
    simp only [e, a1, a2, a5, a6, hi, List.length_append, le_length, hkey]
    rw [if_neg (by simp; omega)]
    by_cases c : Accepts o n key <;> simp [c]; omega
  · obtain ⟨a1, -, -, -, -, -, a7⟩ := entry_reads h (k := 6) (by omega) (le 1 n ++ key) []
    simp only [List.append_nil] at a1 a7
    have hi : m.find (brief x) = some i := hi
    have ho : m.lists[i]? = some o := ho
    have nl := name_length h
    subst hp
    unfold Memory.sign
    rw [show 1024 = 1023 + 1 from rfl, Memory.settle, if_pos (.inr (.inr a1)), a7]
    simp only []
    rw [if_neg (by decide), if_neg fun c => c.2 pulls, if_pos (by decide)]
    unfold Memory.rest
    have b1 : byteAt (nameBytes 8 x ++ (le 1 n ++ key)) 10 = n := by
      rw [← nl]; refine (byteAt_app _ _ 0).trans ?_; rw [le_one']; exact Nat.mod_eq_of_lt hn
    have b2 : (nameBytes 8 x ++ (le 1 n ++ key)).drop 11 = key := by
      rw [← List.append_assoc]; exact List.drop_left' (by simp [nl])
    simp only [short_name h, hi, ho, b1, b2, List.length_append, nl, le_length, Option.bind_some, Option.map_some, hkey]
    rw [if_neg (by omega), if_neg (by simp [index]; omega)]
  · obtain ⟨a1, -, -, -, -, -, a7⟩ := entry_reads h (k := 1) (by omega) (le 1 n ++ more) []
    simp only [List.append_nil] at a1 a7
    have hi : m.find (brief x) = some i := hi
    have ho : m.lists[i]? = some o := ho
    have nl := name_length h
    unfold Memory.sign
    rw [show 1024 = 1023 + 1 from rfl, Memory.settle, if_pos (.inl (by omega)), a7]
    simp only []
    rw [if_pos (by decide)]
    unfold Memory.advance
    have b1 : byteAt (nameBytes 8 x ++ (le 1 n ++ more)) 10 = n := by
      rw [← nl]; refine (byteAt_app _ _ 0).trans ?_; rw [le_one']; exact Nat.mod_eq_of_lt hn
    have b2 : (nameBytes 8 x ++ (le 1 n ++ more)).drop 11 = more := by
      rw [← List.append_assoc]; exact List.drop_left' (by simp [nl])
    simp only [short_name h, hi, ho, b1, b2, List.length_append, nl, le_length, Option.bind_some, Option.map_some]
    rw [if_neg (by omega), if_neg (by omega), if_neg fun c => back c.1]
    rfl

end Refine.Frazil.Fit
