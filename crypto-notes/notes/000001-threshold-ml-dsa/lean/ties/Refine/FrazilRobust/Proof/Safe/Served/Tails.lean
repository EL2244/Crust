import Refine.SeedEngineFirm.Proof.Honest.Account.Prover
import Refine.SeedEngineFirm.Proof.Account
import Refine.FrazilRobust.Proof.Safe.Served.Base
/-! # What a summary gives -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm Refine.SeedEngineFirm.Honest.Account Refine.SeedEngineFirm.Proof.Account

theorem at_mapM {α β : Type} [Inhabited α] [Inhabited β] {f : α → Option β} : ∀ {l : List α} {v}, l.mapM f = some v → ∀ i < l.length, f l[i]! = some v[i]!
  | [], _, _, _, h => by cases h
  | a :: l, _, e, i, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, e1, v, e2, rfl⟩ := e
    cases i
    exacts [e1, at_mapM e2 _ (Nat.lt_of_succ_lt_succ h)]
theorem HasAll.at {l v} (h : HasAll l v) {i} (hi : i < l.length) : v[i]!.Has l[i].1 l[i].2 := by
  have := (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)
  rw [getElem!_pos v i (h.length_eq ▸ hi)]
  exact this.2
/-- A tail has the length of its form. -/
theorem tail_lt (W : Words64) {a p s kid case m tail} (ha : IsSheet a p) (room : p.Room 0) (e : shapeOf p.book = some s)
    (h : (tailOf kid case p s m).run = some (.ok tail)) : tail.length < 2 ^ 20 := by
  obtain ⟨o, -, ho⟩ := spec_imp_exists (of_spec W SeedEngineFirm.Proof.books_holds ha.book.1 ha.book.2.1 (by have := room.2.1; omega))
  rw [e] at ho
  obtain ⟨v, rfl, S⟩ := matches_ok' ho
  obtain ⟨_, -, -, small⟩ := spec_imp_exists (tail_spec W S)
  obtain ⟨all, e1, ends, e2, rfl⟩ := tailOf_ok.1 h
  have hs := shaped e
  obtain ⟨lp, seven⟩ := parts_small S
  have lc := (cut_get s.parts m).1
  have part (l) (hl : l < s.levels + 2) : HasAll (inputRings.zip s.parts[l]!) all[l]! := by
    have := at_mapM e1 l (by simp [lc, lp, hl])
    rw [getElem!_pos _ l (by simp [lc, lp, hl]), List.getElem_zip, ← getElem!_pos s.parts l] at this
    exact hasAll_of (fun a m => (List.of_mem_zip m).1) this
  have long (l) (hl : l < s.levels + 2) : (inputRings.zip s.parts[l]!).length = 7 := by
    rw [List.length_zip, (seven _ (get_mem (lp ▸ hl))).1]; rfl
  have first := HasAll.at (part 0 (by omega)) (i := 0) (by rw [long 0 (by omega)]; omega)
  have same := same_enter ha.book.2.1 (s := ((all[0]!)[0]!).ss) (by
    simp only [show s.parts[0]! = s.inputs from rfl, hs.2.1] at first; exact first.2) (sixOf fun i => (all[0]!)[1 + i]!)
  obtain ⟨κ, -, e3⟩ := (core_ok (hs.same same) (same.ok ha.book.2.1) (same.closed ha.book.2.2.1)).1 e2
  clear e2 h
  generalize gaps .. = G at e3
  subst e3
  have := (hs.ends_back (x := fun i => (all[s.levels + 1]!)[1 + i]!) (fun i hi => by
    have lt : 1 + i < _ := long (1 + s.levels) (by omega) ▸ (by omega : 1 + i < 7)
    have := HasAll.at (part (1 + s.levels) (by omega)) lt
    rw [(get_eq lt).symm.trans (part_at S le_rfl hi), if_neg (by have := (S.block hi).2.2; omega), Nat.add_comm 1 s.levels] at this
    convert this using 1
    by_cases c : s.blocks[i]! = [] <;> simp [c]) (fun i hi => vec_has G hi) []).1
  have d := Batch.Proof.Codes.flatten_length fun x (k : x ∈ ((cutParts s.parts m).scanl nextDigest (statementOf kid case p)).tail) =>
    scan_length _ (digest_length ..) x (List.mem_of_mem_tail k)
  simp only [List.length_append, d, List.length_tail, List.length_scanl, lc, lp]
  simp only [Shape.head, rowsName, statementOf, digest_length, le_length, List.length_append]
  omega
/-- An account names its prover and rings, and has a short tail. A fault names the prover at most. -/
theorem summarized_facts (W : Words64) {a p b kid case m y} (ha : IsSheet a p) (room : p.Room 0) (h : summarized b kid case p m = some y) :
    match (generalizing := false) y with
    | .ok v => v.1 = p.j ∧ 4627 ≤ v.2.2.2.length ∧ v.2.2.2.length < 2 ^ 24 ∧ v.2.1 ≠ [] ∧ v.2.1.Sublist accountRings
    | .error e => e = .Order ∨ e = .Named (Build.set (2 ^ p.j)) ∨ e = .Late (Build.set (2 ^ p.j)) := by
  unfold summarized at h
  rcases e : (shapeOf p.book).filter _ with _ | s <;> rw [e] at h
  · cases h; exact .inl rfl
  have e := (Option.filter_eq_some_iff.1 e).1
  simp only [Option.elim] at h
  split at h
  swap; · cases h; exact .inr (.inl rfl)
  obtain ⟨z | tail, k, rfl⟩ := Option.map_eq_some_iff.1 h
  · by_cases c : z = .Malformed <;> simp [c]
  by_cases c : Signs b .Summary p.j (summaryOf kid case tail) [] (m.drop (s.parts.map partBytes).sum)
  swap; · simp [c]
  simp only [if_pos c]
  have := tail_lt W ha room e k
  refine ⟨trivial, by simp; omega, by simp; omega, ?_, ((shaped e).sub.map _).trans (by rfl)⟩
  unfold shapeOf at e
  dsimp only at e
  split_ifs at e with q
  cases e
  simpa using q.1
/-- A decision names holders alone. -/
theorem decided_lt {t : Terms} {j rings answers} (hj : j < t.n.val) : (decided t j rings answers).2 < 2 ^ t.n.val := by
  have sum {s : Finset ℕ} (h : ∀ l ∈ s, l < t.n.val) : ∑ l ∈ s, 2 ^ l < 2 ^ t.n.val := Nat.geomSum_lt le_rfl h
  have bad (p : ℕ → Prop) {_ : DecidablePred p} := sum (s := (Finset.range t.n.val).filter p) fun l m => Finset.mem_range.1 (Finset.mem_filter.1 m).1
  unfold decided
  extract_lets said set H other fits
  have hH : H < 2 ^ t.n.val := by
    refine lt_of_eq_of_lt ?_ (sum (s := insert j ((Finset.range t.n.val).filter fun l => l ≠ j ∧ ∃ v ∈ said l, v.isSome)) fun l m => ?_)
    · rw [Finset.sum_insert (by simp), Nat.add_comm]
      exact congrArg (· + _) (Finset.sum_congr (by congr) fun _ _ => rfl)
    · exact (Finset.mem_insert.1 m).elim (· ▸ hj) fun m => Finset.mem_range.1 (Finset.mem_filter.1 m).1
  cases fits with
  | none => exact bad _
  | some l =>
    refine Nat.or_lt_two_pow (bad _) ?_
    suffices ∀ U < 2 ^ t.n.val, l.foldl (fun U S => U ||| (H - S)) U < 2 ^ t.n.val from this 0 (Nat.two_pow_pos _)
    induction l with
    | nil => exact fun _ k => k
    | cons a l ih => exact fun U k => ih _ (Nat.or_lt_two_pow k ((Nat.sub_le ..).trans_lt hH))

end Refine.FrazilRobust.Proof.Served
