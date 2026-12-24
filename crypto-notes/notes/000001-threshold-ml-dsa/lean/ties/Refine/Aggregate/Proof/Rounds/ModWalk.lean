import Aggregate.Outer.Proof.Compiled.Top
import Aggregate.Outer.Statement.Scheme
open Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Scheme

namespace Aggregate.Reader.Mod
open Aggregate.Iop Aggregate.Iop.Compile
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

theorem _root_.Refine.Aggregate.sysOf_ok {N : ℕ} (F : Fixed N) {b : Cls} {kd : Kind} (hk : kindOf own b = some kd)
    (st : List Word) (hst : st.length ≤ 2 ^ kd.sl) :
    (Mod.Scheme.sysOf F b st).Ok ∧ (Mod.Scheme.sysOf F b st).ly.mu = kd.mu ∧ (Mod.Scheme.sysOf F b st).gm = kd.gm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ : PinOk Levels.target (pinOf own b) kd :=
    all_pin _ (pin_mem (fun _ h => List.mem_append_left _ h) hk)
  have hgm : (Mod.Scheme.sysOf F b st).gm = kd.gm := by
    show (kindOf own b).elim 0 Kind.gm = _
    rw [hk]
    rfl
  refine ⟨⟨Fields.partsL_eq_zero, h3, h4, h5, h6, h7, h8, ?_, Nat.two_pow_pos _, by rw [hgm]; exact h9, h10⟩, h1, hgm⟩
  show (st.map _).length ≤ 2 ^ (pinOf own b).ly.sl
  rw [List.length_map, h2]
  exact hst

end Aggregate.Reader.Mod
