import Refine.Serac.Proof.Armed.Stock
import Refine.Serac.Proof.Armed.Keys
/-! # The rules on items at the coordinator -/
namespace Refine.Serac.Proof
open Armed

theorem staysArmed_holds : StaysArmed := fun c row =>
  have hn := row.stages.1
  ⟨⟨by simp [empty, Board.ids, Board.kits, Board.keys, Board.pending, Board.flights], by simp [empty, Board.pending, Board.flights],
      fun _ => ⟨by simp [empty], by simp [empty], by simp [empty, Board.flights]⟩, by simp [empty]⟩,
    fun _ _ => ⟨fresh_of, fun _ => fresh_on⟩, fun b T => have U := Under.self b
      ⟨fun k x m s => have h := (T.sums k).flights x (mem_flights.2 (.inl m))
        ⟨h.1 s.le, fun _ => ⟨h.2 s, fun y my => ((T.sums k).pools y my).1⟩⟩,
      fun ctx M => (begin_spec hn T ctx M).follows (U.begin ..), (resume_spec hn T).follows U.resume,
      fun m s e => (round_spec hn T m s e).follows (U.round m s e), fun a n => (lacks_spec T a n).follows (U.lacks ..),
      (unread T).follows { U with }, fun e => (fail_spec T e).follows { U with }, discard_spec.follows ⟨by simp [Board.discard],
        by simp [Board.discard], by simp [Board.discard]⟩,
      fun hw want n => have R := request_spec T hw want n; have L := U.locked (c := c) want n
        ⟨R.1.follows L, R.2.1.follows { L with }, fun τ w s t => (R.2.2 τ w s t).follows { L with }⟩,
      fun w hw => ⟨fun _ => Goes.follows (fewer T rfl rfl (List.Subperm.refl _) (loaded T :) fun _ e => by cases e; exact ⟨w, hw, rfl⟩)
        ⟨U.ready, U.current, U.ahead⟩,
        pass_spec T hw⟩⟩⟩

theorem servesOnce_holds : ServesOnce := by
  refine ⟨fun c b M x T => ?_, carry_spec⟩
  obtain ⟨b', x', m, e, -, -, -, -, kit, item⟩ := advance_parts T M
  obtain ⟨items, pools, spent, current⟩ := looked (c := c) (b := b') M m x'
  rw [e]
  refine ⟨fun s => ?_, fun s h => ?_⟩
  · rw [if_pos s] at item
    obtain ⟨k, mk, i, p, -, -, sp, -, w⟩ := item
    refine ⟨i ▸ List.mem_map_of_mem mk, fun u => ?_, ?_⟩
    · obtain ⟨h, mh, j⟩ := List.mem_map.1 u
      exact ((w h).1 (items ▸ mh)).2 (j.trans i.symm)
    · rw [spent, sp, i, p]
      rcases Nat.eq_or_lt_of_le s with z | z
      · simp [z]
      · rw [Nat.mod_eq_of_lt (by omega)]; simp [z]
  · rw [if_pos ⟨s, h⟩] at kit
    obtain ⟨t, mt, κ, mκ, gone, named, d, pool, -⟩ := kit
    exact ⟨(t.id, κ.1), List.mem_flatMap.2 ⟨t, mt, List.mem_map_of_mem mκ⟩, by simpa only [Board.kits, pools] using gone, named, x', current, d, pool⟩

end Refine.Serac.Proof
