import LargeTables.Proof.Join.Bad.MassEarly

/-! # The chances of lucky weights, of a false sum and of an early name -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

theorem lucky_mass (f : F.setting.Func) (g : F.Dg) : mean (unif Frame.Weights) (fun c => ind (Lucky key f g c)) ≤ (2 / Common.q) ^ 12 := lucky_mass' f g
theorem sizes : ((2 : ℝ≥0∞) / Common.q) ^ 12 + 1 / 2 ^ 297 ≤ .ofReal (MoulinCores.bits 263) := sizes'
/-- A sum that holds a value which nobody has read. -/
theorem tags_mass {T : Tb F} {l : F.Label} {j i : p.Party} {y : p.Party → F.Entries} (hi : i ∈ Cᶜ.erase j) (fresh : macAt T l i j (y i) = none) (sum : F.Mac) :
    mean (lawWith (ro law) (tagsO C l j y) T) (fun r => ind (sum = ∑ i, r.1 i)) ≤ 1 / Fintype.card F.Mac := tags_mass' hi fresh sum
/-- The slots of list 1 after the first pass hold hidden masks. -/
theorem early_mass (ok : Setup F X C C') {f : F.setting.Func} {i n rid g} {B : F.setting.Record} {x} (hB : f.records rid = some B) (hx : B.x = .inl (.first, x))
    (hp : X.program .first = some B.prog) (fresh : B.first = none) (all : ∀ j ∉ C, (B.priv j).isSome) (hC : C ⊆ C') {shift} (_hs : B.prog.Within shift) (y) (o : F.Opened) :
    mean (unif (Cells F)) (fun c => let f' := fillF C' c f; let B' := (f'.records rid).getD B
      mean B.prog.pieces fun piece => ind (trueOpened (setKey C' key (firstAt f' i n rid g B' (B.prog.outs C' (valuesOf C' f' B' piece shift) y)) g) g = o)) ≤
      1 / 2 ^ 297 := early_mass' ok hB hx hp fresh all hC y o

end LargeTables.Run.Over.Bad
