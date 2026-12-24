import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Prepared
import Freshet.Dealing.Witness.Layout
import Common.Tools.Encoding
/-! # The setting of the model meets the premises of its claims -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Fit
open Refine.Nilas (drawnVec first)

omit [Lock] in
/-- On uniform bytes the sampler has the law of the weights. -/
theorem sampler {w₁ w₂ : Fin 6 → ℤ} {ws ws' : List ℕ} (h₁ : Uses w₁ ws) (h₂ : Uses w₂ ws') {n : ℕ} (hn : n = 4096 * ws.length * 5) :
    (unif (Fin 270336 → Fin 256)).map (fun D => ((drawnVec 5 w₁ (.ofFn D) 0, drawnVec 6 w₂ (.ofFn D) n) : Pair)) =
      ShortLived.Draw.pair ws ws' := by
  have l1 := h₁.2.1
  have l2 := h₂.2.1
  have e := congrArg (PMF.map Prod.fst) (Refine.Nilas.Code.blocks_law (N := 270336) (a := 0) 5 6 ws ws' l1 l2 (by omega))
  rw [PMF.map_comp] at e
  refine Eq.trans (congrArg (PMF.map · _) (funext fun D => ?_)) (e.trans ?_)
  · have s : List.ofFn D = first (Refine.Nilas.Code.stream D) 270336 :=
      congrArg List.ofFn (funext fun i => (Refine.Nilas.Code.stream_of_lt D i.isLt).symm)
    rw [s, h₁.drawnVec _ (by omega), h₂.drawnVec _ (by omega), hn]
    simp only [Function.comp_def, zero_add]
  · rw [← PMF.bind_pure (ShortLived.Draw.pair ws ws'), Refine.Nilas.Code.pair_bind]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun s => congrArg _ (funext fun s' => PMF.map_const ..))

theorem drawn_law (ok : Y.Ok) (a : Fin Y.G.Λ) :
    (PMF.uniformOfFintype Y.G.Bits).map (Y.G.shape a) = if a.val < Y.G.ks then Y.G.share else Y.G.nonce := by
  obtain ⟨-, h1, h2, h3, h4⟩ := ok.row
  show (unif (Fin 270336 → Fin 256)).map (Y.drawn a) = if a.val < Y.shape.keyLots then ShortLived.Draw.pair Y.row.s1 Y.row.s2
    else ShortLived.Draw.pair Y.row.y1 Y.row.y2
  unfold Setting.drawn
  rw [h1, h2, h3, h4]
  split
  · exact sampler (by unfold Uses; decide) (by unfold Uses; decide) rfl
  · exact sampler (by unfold Uses; decide) (uses_last Y.s) rfl

theorem coords_injective (ok : Y.Ok) : Injective Y.coords := fun y y' e => by rw [← ok.coords y, ← ok.coords y', e]
theorem x_eq (i : Fin Y.s.n) : Y.G.x i = ((i.val + 1 : ℕ) : F) := map_natCast (algebraMap Fq F) _
end Fit

theorem fit (ok : Y.Ok) : Y.G.Fit := by
  obtain ⟨h4, h128⟩ := ok.size
  have cast {a b : ℕ} (ha : a < 8380417) (hb : b < 8380417) (e : (a : F) = b) : a = b :=
    ((CharP.natCast_eq_natCast F 8380417).1 e).eq_of_lt_of_lt ha hb
  have hf : Y.s.f = (Y.s.n - 1) / 3 := rfl
  have lt (i : Fin Y.s.n) : i.val + 1 < 8380417 := by omega
  have hs : Y.s.slots = if 4 ≤ Y.s.f then 5 else if Y.s.f = 1 then 2 else 3 := rfl
  have s1 : 1 ≤ Y.s.slots ∧ Y.s.slots ≤ 5 ∧ Y.s.slots ≤ Y.s.n - 2 * Y.s.f := by split_ifs at hs <;> omega
  refine ⟨⟨show 1 ≤ Y.s.n by omega, h128, ok.corrupt, ok.keys.1, s1.1, s1.2.1, ?_, ok.keys.2, Fit.coords_injective ok, Fit.drawn_law ok,
    Dealing.Witness.layOf_rows _ _ _⟩, ⟨show 3 * Y.s.f + 1 ≤ Y.s.n by omega, ok.corrupt, fun i j e => Fin.ext ?_, fun i e => ?_, s1.1, s1.2.1,
    s1.2.2, ?_, ok.keys.2⟩, fun pk τ pk' τ' e => List.append_inj e (by rw [PK.length_encode, PK.length_encode]), fun κ c tab v e => ?_⟩
  · show Y.s.n + Y.s.slots + Y.s.f + 1 < 8380417
    omega
  · have := cast (lt i) (lt j) ((Fit.x_eq i).symm.trans (e.trans (Fit.x_eq j))); omega
  · have := cast (b := 0) (lt i) (by omega) ((Fit.x_eq i).symm.trans (e.trans Nat.cast_zero.symm)); omega
  · show Y.s.n + Y.s.slots < 8380417
    omega
  · change v / Y.row.L = ((List.ofFn tab ++ zeros c).drop 64).length at e
    rw [List.drop_left' List.length_ofFn] at e
    exact e.trans (by simp [zeros])

end Refine.Freshet.Whole
