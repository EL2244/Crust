import Sylvanite.Proof.Math.Tokens.Lib
import Sylvanite.Proof.Math.Tokens.JsonRound
import Sylvanite.Proof.Impl.Tokens.Sha256
/-! Bounds on plans, and what of the cells a step uses. -/
namespace Sylvanite.Tok.Client

theorem current_na {d : Dir.Consistent} (hd : Rec.Entries 1024 d.listed.keys) {k now e}
    (h : Dir.current d k now = some e) : e.na < 2 ^ 64 := 
  (hd.2 e (List.mem_filter.1 (List.mem_of_mem_head? (Option.filter_eq_some_iff.1 h).1)).1).2.2.2

theorem list_dated {pd t w n x} (a : x < 2 ^ 64) (b : n ≤ min (x + w) top) : (lib pd).list (be 8 x ++ t) w n =
    (readDirectory t).elim (.error .malformed) fun d => orElse .directory (Dir.shipped d w) := by
  simp only [lib]
  rw [if_neg (by simp), List.take_left' (by simp), List.drop_left' (by simp), beVal_be _ _ (by omega), if_neg (by omega)]

theorem list_entries {pd t w n} {d : Dir.Consistent} (h : (lib pd).list t w n = .ok d) : Rec.Entries 1024 d.listed.keys := by
  simp only [lib] at h
  split_ifs at h
  cases e : readDirectory (t.drop 8) with
  | none => simp [e] at h
  | some x =>
    simp only [e, Option.elim, orElse, Dir.shipped, Dir.accept] at h
    split_ifs at h
    cases h; exact (readDirectory_wf e).1.2

theorem lasting_na {pd} {c : Config (lib pd)} {p t w n d e} (hd : (lib pd).list t w n = .ok d) (h : lasting c p d = some e) :
    e.na < 2 ^ 64 ∧ p.till < 2 ^ 64 := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  have := current_na (list_entries hd) a
  exact ⟨this, (of_decide_eq_true b).trans_lt this⟩

theorem plan_till {L} (c : Config L) (op i now) : (plan c op i now).till < 2 ^ 64 :=
  (min_le_right ..).trans_lt (by decide)

theorem plan_ok {pd} {c : Config (lib pd)} (hc : ConfigOk c) (op i now) :
    (plan c op i now).digest.length = 32 ∧ (plan c op i now).ext.length ≤ 256 := by
  refine ⟨Impl.Tok.length_sha256 _, ?_⟩
  simp only [plan, List.getD_eq_getElem?_getD]
  cases e : c.cells[i]? with
  | none => simp
  | some x =>
    have := (hc.cells.2 x (List.mem_of_getElem? e)).2
    split_ifs at this
    · exact this.length.2
    · simp [this]

/-- A step uses the number of cells only. -/
theorem step_cells {L : Lib} {N A W} (c : Config L) {l : List Cell} (h : l.length = c.cells.length) (m) (p : At L N A)
    (ev : Event N A W) : step { c with cells := l } m p ev = step c m p ev := by
  cases p <;> first | rfl | (simp only [step, h]; rfl)

theorem add_ne {N A} {a b : List (Cred N A)} (h : b ≠ []) : add a b ≠ [] := by
  have := List.length_pos_iff.2 h
  rw [← List.length_pos_iff]; simp only [add, maxHeld, List.length_drop, List.length_append]; omega

end Sylvanite.Tok.Client
