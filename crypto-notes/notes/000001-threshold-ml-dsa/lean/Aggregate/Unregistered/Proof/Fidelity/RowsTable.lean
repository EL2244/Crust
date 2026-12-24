import Aggregate.Circuit.Proof.Fidelity.RowsTable

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Rows.Table
open Aggregate.Iop.Inner hiding Rm LinkOut Machine Parts

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Inner.Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem table_ok (hK : M.KB ≤ 40) (hk : 1 ≤ M.KB) : TableOk X φ σ M kw0 kw1 := by
  intro eta o
  have hlt : M.hb + 1 ≤ M.cut := by
    have := cut_le M
    by_contra h
    have : 2 ^ M.cut ≤ 2 ^ (M.hb + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine (bindM (spec_scope (bindM (spec_laneSums φ hK hk eta o.rb o.tp o.rt) fun l =>
    spec_groupSums φ (Rows.shapeOf M kw0 kw1) hlt o.tp o.rt l.1 l.2.1 l.2.2.1 l.2.2.2)) fun tv =>
    V.assertEq φ tv o.dv).mono ?_
  rintro - - ⟨c, ⟨l, ⟨hp, he, hl⟩, hg⟩, hv⟩ η b hη hne hrb htp hrt hdv
  have := V.charP φ X
  obtain ⟨hB, h0, h1⟩ := hl η hη hne
  have g := hg hp _ _ (lowWeight M (zOf φ σ o.tp o.rt) (oOf φ σ o.tp o.rt)) rfl rfl rfl
  rw [he, h0, h1, tv φ hB 0 (by norm_num), sum_congr rfl fun v hv => by
    rw [tv φ hB (v + 1) (by have := mem_range.1 hv; omega)]] at g
  rw [Trees.BotOut.TableHolds, hdv, ← hv, g.trans (table_sum M η _ _ _ hK).symm]
  refine sum_congr rfl fun x _ => ?_
  rw [V.eqv_congr (p := b.tp) (q := pv φ σ o.tp) htp, V.eqv_congr (p := b.rt) (q := pv φ σ o.rt) hrt,
    eqv_mul_eqv, prod_congr rfl fun i hi => by rw [hrb i (mem_range.1 hi)]]
  rfl

end Aggregate.Iop.Fidelity.Rows.Any
