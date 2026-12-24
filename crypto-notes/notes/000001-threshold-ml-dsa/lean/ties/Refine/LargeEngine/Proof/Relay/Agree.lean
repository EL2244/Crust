import Refine.LargeEngine.Proof.Relay
import Refine.LargeEngine.Proof.Run.Take
/-! Party and coordinator chain on the same bytes. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.program (Plan)
open large_engine.places (Stage)
open seed_engine (Abort)
open Common (Bytes)
open Proof Reply

namespace Agreed
/-- The part of a reply on which the party chains. -/
def seen (P : Plan) (σ : Stage) (b : Bytes) : Bytes := match σ with
  | .Deal | .Places | .Echo => []
  | .Form => b.take (listLen P .Form - 32) ++ b.drop (listLen P .Form)
  | _ => b

theorem sure_run {α β : Type} {a : Except Abort α} {f : α → Try β} {y : β} (h : (sure a >>= f).run = some (.ok y)) :
    ∃ v, (f v).run = some (.ok y) := by
  cases a
  · cases h
  · exact ⟨_, h⟩
theorem sure_end {α : Type} {c : Prop} [Decidable c] {a y : α} {e : Abort}
    (h : (sure (if c then .ok a else .error e)).run = some (.ok y)) : y = a := by
  split at h <;> cases h
  rfl

theorem take_view {s x : Party} {k b} (h : (s.take k b).run = some (.ok x)) : stage s.plan s.round ≠ .Over ∧
    x.view = if stage s.plan s.round = .Last then s.view else chained s.round s.view (seen s.plan (stage s.plan s.round) b) := by
  rw [take_eq] at h
  obtain ⟨-, h⟩ := sure_run h
  generalize stage s.plan s.round = σ at h ⊢
  cases σ <;> rw [after] at h <;> simp only [reduceCtorEq, if_false, if_true, ne_eq, not_false_eq_true, true_and]
  · obtain ⟨_, h⟩ := sure_run h; cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; obtain ⟨_, -, h⟩ := drawn_run h; cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; obtain ⟨_, -, h⟩ := drawn_run h; rw [sure_end h]; rfl
  · cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; cases h; rfl
  · obtain ⟨_, h⟩ := sure_run h; rw [sure_end h]
  · cases h

theorem answer_ok [Fact Words64] {d : Desk} {m y} (h : d.answer m = .ok y) : ∃ x z, d.heads (stage d.plan d.round) m = .ok x ∧
    d.read (stage d.plan d.round) ⟨m.map fun b => textOf (b.drop x.2), List.replicate d.plan.terms.n.val [], d.held⟩ = .ok z ∧
    y = answered d m x z := by
  rw [answer_eq] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h
  exact ⟨_, _, ‹_›, ‹_›, rfl⟩

theorem map_ok {α β : Type} {f : α → β} {a : Except Abort α} {y : β} (h : f <$> a = .ok y) : ∃ v, a = .ok v ∧ y = f v := by
  cases a <;> cases h
  exact ⟨_, rfl, rfl⟩

/-- Rounds with slices and Echo show nothing, and the rounds of the check hand out no slices. -/
theorem read_ok {d : Desk} {σ z y} (h : d.read σ z = .ok y) :
    (σ = .Deal ∨ σ = .Places ∨ σ = .Echo → y.2 = []) ∧ (σ ≠ .Deal → σ ≠ .Places → y.1.replies = z.replies) := by
  unfold Desk.read at h
  split at h
  · rename_i c
    cases e : (List.range d.plan.pools.val.length).foldlM d.pool z <;> rw [e] at h
    · cases h
    · obtain ⟨_, -, rfl⟩ := map_ok h
      exact ⟨fun _ => rfl, fun a => absurd c a⟩
  split at h
  · rename_i c
    obtain ⟨_, -, rfl⟩ := map_ok h
    exact ⟨fun _ => rfl, fun _ a => absurd c a⟩
  obtain ⟨v, e, rfl⟩ := map_ok h
  refine ⟨fun c => ?_, fun _ _ => rfl⟩
  obtain rfl : σ = .Echo := by tauto
  rw [Desk.shownBy, show shown d.plan .Echo = [] by simp [shown]] at e
  cases e
  rfl

theorem handed_full {n : ℕ} {l : List list.Part} {m : List Bytes} (hd : ∀ p ∈ l, p.degree.val < n) (hn : m.length = n)
    (hm : ∀ x ∈ m, ownBytes l ≤ x.length) : (handed n l m).length = handedBytes l := by
  rw [handed, handedBytes, List.length_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨i, e⟩ := List.mem_zipIdx' (x := p.1) (i := p.2) hp
  have lt := hd p.1 (e ▸ List.getElem_mem i)
  have a := Pairs.sum_take partBytes l i
  have b := Pairs.take_le partBytes l (p.2 + 1)
  rw [List.length_flatMap, min_eq_right lt, List.map_congr_left (g := fun _ => partBytes p.1) fun j hj => ?_]
  · simp
  · have hj : j < m.length := by have := List.mem_range.1 hj; omega
    have := hm _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj, List.length_take, List.length_drop, e]
    unfold ownBytes at *
    omega

theorem degree_lt {P : Plan} (h : Formed P) : ∀ p ∈ partsAt P .Form, p.degree.val < P.terms.n.val := fun p m => by
  have := h.terms.small; have := h.terms.majority
  obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 mx
  dsimp only
  rw [if_pos rfl, Build.word_small (by omega)]
  omega

/-- In the test of form each reply starts with the points that are handed out and a sum of 32 bytes. -/
theorem heads_form [Fact Words64] {d : Desk} {m x} (hP : Formed d.plan) (hr : 2 < d.round) (h : d.heads .Form m = .ok x) :
    ∃ a : Bytes, a.length = handedBytes (partsAt d.plan .Form) ∧ x.1.length = d.plan.terms.n.val ∧
      ∀ b ∈ x.1, ∃ c : Bytes, c.length = 32 ∧ b = a ++ c := by
  rw [Desk.heads, if_neg (by simp; omega), if_pos (.inl rfl)] at h
  obtain ⟨y, e, rfl⟩ := map_ok h
  generalize m.map _ = M at e
  unfold listRelayed at e
  split at e
  · rename_i c
    obtain ⟨_, -, rfl⟩ := map_ok e
    refine ⟨_, handed_full (degree_lt hP) c.1 fun x hx => by rw [c.2 x hx]; omega, by simp, fun b hb => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    exact ⟨_, sumToward_length (by simpa [c.1] using hv) fun x hx => by rw [c.2 x hx, c.1], rfl⟩
  · cases e
end Agreed
open Agreed

theorem agree_holds : Agree := fun W s x d k m y hs hd eP er ev _ ha ht => by
  have := Fact.mk W
  obtain ⟨stop, hx⟩ := take_view ht
  obtain ⟨a, z, ea, ez, rfl⟩ := answer_ok ha
  have hP := hd.plan.1
  have me := hs.plan.2.1
  have last := hP.last
  have st := stage_cases d.plan (d.round + 1)
  obtain ⟨none, blank⟩ := read_ok ez
  rw [hx]
  simp only [answered, eP, er, ev] at *
  generalize stage d.plan (d.round + 1) = σ at *
  split
  · rfl
  congr 1
  have nil : textBytes [] = [] := List.eq_nil_of_length_eq_zero (by simp)
  have plain : σ ≠ .Deal → σ ≠ .Places → σ ≠ .Echo → σ ≠ .Form → ∀ tail : Bytes,
      (List.zipWith (fun a l => a ++ textBytes l ++ tail) a.1 z.1.replies).getD s.me [] = tail := fun c1 c2 c3 c4 tail => by
    rw [Desk.heads, if_neg (by grind), if_neg (by grind)] at ea
    cases ea
    simp [blank c1 c2, me, nil]
  cases σ
  case Form =>
    obtain ⟨u, lu, la, hu⟩ := heads_form (d := { d with round := d.round + 1 }) hP (show 2 < d.round + 1 by grind) ea
    dsimp only at lu la
    obtain ⟨c, lc, ec⟩ := hu _ (List.getElem_mem (show s.me < a.1.length by omega))
    obtain ⟨c', lc', ec'⟩ := hu _ (List.getElem_mem (show 0 < a.1.length by omega))
    have e0 : a.1.headD [] = u ++ c' := by
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), ec']; rfl
    have e1 : ∀ tail : Bytes, (List.zipWith (fun a l => a ++ textBytes l ++ tail) a.1 z.1.replies).getD s.me [] = u ++ (c ++ tail) :=
      fun tail => by rw [List.getD_eq_getElem _ _ (by simp [blank, la, me])]; simp [blank, nil, ec]
    rw [e0, e1]
    simp [seen, listLen, ← lu, lc, lc', List.drop_append]
  case Last => contradiction
  case Over => contradiction
  all_goals first
    | simp [seen, none, nil]; done
    | rw [plain (by simp) (by simp) (by simp) (by simp)]; simp [seen]

end Refine.LargeEngine
