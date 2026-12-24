import Refine.Pingo.Witness.Plays
import Refine.Pingo.Proof.Programs
/-! # The premises on the model's programs can be met -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Witness.Plays
open List (ofFn)

/-- The family of Witness.Plays with the model's programs as its draws. -/
abbrev coded : Family := { fam with draws := Scores.programs fam.row 1024 fam.tw fun w => Scores.vectors w.2 }
def still (c : Core) (ρ : Rest) : World coded := let W := world c ρ fun _ => []
  ⟨⟨W.K.S, W.K.j, W.K.kid, W.K.tr, W.K.seed, W.K.pair, W.K.part, 1, 1⟩, ρ.on (apart c), ⟨W.L.S, 1, 1⟩, W.key, W.part, W.toW,
    fun _ _ => False, fun _ _ => False, W.live⟩

/-- The premises of AtPrograms hold together, so Agree holds in a world whose draws are the model's programs, on its printed rotation
and under the rules of the specification. -/
theorem programmed (hw : Words64) : ∃ (_ : Ext) (Γ : Family) (W : World Γ) (D : ℤ) (vec : _) (S : ℕ → Shaped),
    Γ.draws = Scores.programs Γ.row D Γ.tw vec ∧ Γ.tw = Scores.printed ∧ Γ.rules = .spec Γ.row.active Γ.row.dev2 ∧ W.resting.Agree ∧
    (∀ tr b k p, ∀ w ∈ W.O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (vec (W.toW w))) ∧
    (∀ n, let x := W.part (W.L.team n)
      S n = ⟨D, Scores.scaledRest D x, Scores.inv x.kappa, Scores.phi Γ.row D (Scores.scaledRest D x) x.kappa⟩) ∧ (W.onPrograms vec S).Agree := by
  obtain ⟨key', σ, h', -⟩ := signer_key hw
  obtain ⟨y, T, ρ, -, hρ⟩ := exists_fit hw key' h'.row.1 key'.group.val.public.tr
  obtain ⟨c, hc⟩ := exists_core hw (key_fit h' y T)
  have a := agrees hc hρ fun _ => []
  have r : (still c ρ).resting.Agree := ⟨a.row, a.layout, a.tr, a.part, a.twist, a.steer, a.room, a.start, a.goes, a.coins, nofun,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim⟩
  let x : Part := ⟨0, 0, 0⟩
  have t : ∀ tr b k p, ∀ w ∈ (still c ρ).O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (ρ.vec w) :=
    fun _ _ _ _ w h => ⟨(hρ.2.1 _ _ _ _ w h).1, (hρ.2.1 _ _ _ _ w h).2.1⟩
  exact ⟨Witness.world, coded, still c ρ, 1024, _, fun _ => ⟨1024, Scores.scaledRest 1024 x, Scores.inv x.kappa,
    Scores.phi fam.row 1024 (Scores.scaledRest 1024 x) x.kappa⟩, rfl, rfl, rfl, r, t, fun _ => rfl,
    @at_programs Witness.world hw coded (still c ρ) 1024 _ _ rfl r t fun _ _ => rfl⟩
end Witness.Plays

end Refine.Pingo
