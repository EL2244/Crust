import ExactSeeds.SlotBatch.Statement.KeyEngine
import ExactSeeds.Prep.Proof.KeyRealTop
import ExactSeeds.SlotBatch.Proof.Prep.KeyRules
import ExactSeeds.SlotBatch.Proof.Prep.KeyComputed
import SeedEngine.Main
import SeedEngine.Plain.Main
/-! # The engine on the programs of a design realizes key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep
open Classical Common Key.Design

namespace Key.Top
variable {D : Design} {π : D.Picker} {X : D.setting.Profile}
/-- Each request names the program of a picked order. -/
theorem order (h : π.Serves X) {x z} (e : X.parse x = some z) : ∃ y, π.get z.prog = some y ∧ program y = z.prog :=
  let ⟨y, get⟩ := Option.ne_none_iff_exists'.1 (h.each x z e).2.1
  ⟨y, get, (π.ok _ _ get).1⟩
theorem profile_ok (hD : D.Ok) (h : π.Serves X) : X.Ok π.matching := ⟨fun x z e => by
  obtain ⟨y, get, p⟩ := order h e
  obtain ⟨a, -, s, t⟩ := h.each x z e
  refine ⟨?_, a⟩
  rw [Picker.matching, get, ← p]
  exact Proof.keyMatched D hD X y (p ▸ s) (p ▸ t), h.two, h.used, h.rowed⟩
theorem generates (hD : D.Ok) (h : π.Serves X) (x z) (e : X.parse x = some z) : Generates π.link D.reading D.expandA z.prog :=
  Proof.keyComputed D π hD X _ (h.each x z e).2.1 (h.each x z e).2.2.1
theorem tools_fit (y : D.Order) : (D.tools (program y)).Fit (program y) (Rules.layout y) := by
  have m := (Rules.relaid y).masked
  refine ⟨fun a k => Prod.ext rfl (funext fun p => ?_), fun a k p hp => if_pos hp,
    fun a k => ⟨Prod.ext rfl (funext fun p => ?_), fun p hp _ => if_pos hp⟩⟩
  all_goals
    by_cases hp : (flat y).Masked p
    · exact (if_pos hp).trans (if_pos hp).symm
  · exact (if_neg hp).trans ((if_neg (m ▸ hp)).trans (if_neg hp).symm)
  · exact (if_neg hp).trans ((if_neg (m ▸ hp)).trans ((if_neg hp).trans (if_neg hp).symm))
end Key.Top

namespace Proof
open Key.Top
theorem keyExact : Key.Design.Exact := fun D _ X hD h => ExactSeeds.Prep.Proof.keyRealizes _ X _ _ _ _ _ D.expandA hD.setting (profile_ok hD h) (generates hD h)
theorem keyRealized : Key.Design.Realized := fun D π X hD h k one small α E c bound => by
  rw [Picker.world, ← Env.law_serve, ← keyExact D π X hD h, Env.law_serve]
  refine SeedEngine.realizesSampled _ hD.setting X _ (profile_ok hD h) D.tools (fun x z e _ => ?_) k 1 one small (.inl rfl) α E c bound
  obtain ⟨y, get, p⟩ := order h e
  refine ⟨Key.Rules.layout y, y.matching.gap, p ▸ Key.Rules.plain_laid y hD.times, p ▸ tools_fit y, ?_⟩
  rw [Picker.matching, get, ← p]
  exact Key.Rules.matching_eq y
theorem keyAtSize : Key.Design.AtSize := fun D π X hD h _ s r α E c bound cap =>
  (keyRealized D π X hD h (SeedEngine.q ^ 11) (Nat.one_le_pow _ _ (by decide)) (SeedEngine.Proof.least_paired s r) α E c bound).trans_lt
    (SeedEngine.Proof.whole_paired s (SeedEngine.Proof.rings_mono h.rowed r) cap)
end Proof
end ExactSeeds.SlotBatch.Prep
