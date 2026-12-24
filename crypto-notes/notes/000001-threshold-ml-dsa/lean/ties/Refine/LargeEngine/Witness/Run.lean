import Refine.LargeEngine.Witness.Rounds
import Refine.LargeEngine.Witness.Late
import Refine.LargeEngine.Witness.Plans
import Refine.LargeEngine.Witness.Agree
/-! # The premises of the claims on a run can be met -/
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine

theorem runCanHold_holds : RunCanHold := fun W => by
  have := Fact.mk W
  obtain ⟨k, P, q, salt, given, chosen, G, C, fresh, r, s, m, hk, hP, ⟨bits, low, n, op⟩, hb, hq, hG, hC, nG, nC, e, -, h, hs, hp, own, rfl, hr, keys, full⟩ :=
    Reached.started
  have := Fact.mk full
  obtain ⟨o, eo, ho⟩ := spec_imp_exists ((relays_holds W).1 _ q hP hb)
  rw [if_pos hq] at ho
  rcases o with a | _
  swap
  · exact ho.elim
  have := hP.last
  have := levels_ok hP
  have all : rounds s.plan = s.plan.last.val + 1 + levels s.plan + 4 := rfl
  obtain ⟨x, run, hx, x1, x2⟩ := Reached.goes_on ⟨⟨r, h⟩, hs, hp, own, keys⟩ bits fresh (s.plan.last.val + 1) (by omega)
  obtain ⟨d, run', hd, hd', d1, d2⟩ := Reached.answers_on ho.1 ho.2 bits low rfl _ le_rfl
  have late : ∀ R, rounds s.plan ≤ R + 3 → R < rounds s.plan → ∃ y z : Party, y.plan = s.plan ∧ z.plan = s.plan ∧ y.round = R ∧ z.round = R + 1 ∧
      y.Goes k (bytes fresh.val) z ∧ z.Held k := fun R h1 h2 => by
    obtain ⟨y, hy, y1, y2, y3⟩ := Reached.late hx (x1 ▸ bits) (by rw [x1]; omega) (R := R) (by rw [x1]; omega)
    obtain ⟨z, a, b, c, d⟩ := if c : R + 2 = rounds s.plan then Reached.goes_form hy (y1 ▸ x1 ▸ bits) fresh (by rw [y1, x1, y2, c]) y3
      else Reached.goes hy (y1 ▸ x1 ▸ bits) fresh (.inr (by rw [y1, x1, y2]; omega))
    exact ⟨y, z, y1.trans x1, c.trans (y1.trans x1), y2, y2 ▸ d, a, b⟩
  refine ⟨⟨k, _, q, fresh, hk, hP, n, op, hb, ⟨salt, _, _, G, C, s, _, x, hG, hC, nG, nC, e, run, hx, x1, ?_,
      hx.2.1.prover.2 ⟨by rw [x1]; omega, hx.2.2.1⟩⟩, ⟨a, _, d, eo, ho.1, run', hd, hd', by rw [Desk.Ended, d1, d2]⟩, ?_, ?_⟩, Reached.ended.2,
    ⟨{ a with stopped := true }, rfl, ho.1.names.1 ▸ hP, List.forall₂_nil_right_iff.1 ho.1.held⟩, Reached.agree_met W,
    fun t v => ⟨Reached.lift_plan v, by simpa using ⟨Reached.values_plan v (.inl ⟨rfl, rfl⟩), Reached.values_plan v (.inr ⟨rfl, rfl⟩)⟩⟩⟩
  · rw [stage, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show x.round - _ - 2 = 0 by omega]; rfl
  · obtain ⟨y, z, a, b, c, d, f⟩ := late (rounds s.plan - 3) (by omega) (by omega)
    obtain ⟨y', z', a', b', c', d', f'⟩ := late (rounds s.plan - 2) (by omega) (by omega)
    obtain ⟨y'', z'', a'', b'', c'', d'', f''⟩ := late (rounds s.plan - 1) (by omega) (by omega)
    exact List.forall_mem_cons.2 ⟨⟨y, z, a, b, Reached.stage_echo.2 (by omega), Reached.stage_form.2 (by omega), f⟩,
      List.forall_mem_cons.2 ⟨⟨y', z', a', b', Reached.stage_form.2 (by omega), stage_blind.2 (by omega), f'⟩,
        List.forall_mem_singleton.2 ⟨y'', z'', a'', b'', stage_blind.2 (by omega), stage_last.2 (by omega), f''⟩⟩⟩
  · obtain ⟨y, hy, y1, y2, y3⟩ := Reached.late hx (x1 ▸ bits) (by rw [x1]; omega) (R := rounds s.plan) (by rw [x1]; omega)
    obtain ⟨b, z, h⟩ := Reached.passes hy (y1 ▸ x1 ▸ bits) fresh (by rw [y1, x1, y2]) y3
    exact ⟨y, z, b, y1.trans x1, stage_last.2 y2, hy, h⟩

end Refine.LargeEngine
