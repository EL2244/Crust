import ExactSeeds.Specified.Statement.Moves
import SeedEngine.Specified.Statement.Layer
import ExactSeeds.Joined.Proof.MovedReads
import ExactSeeds.Joined.Statement.WholeCalls
/-! # Moved streams are read as well, and at no greater price -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Shift
open Classical Finset Function Common Move
open SeedEngine (Setting)
open SeedEngine.Setting (Has perKey)
open SeedEngine.Specified (Hashing Streaming Sizes Suffices leak price layerCost)
open Joined.Proof.Moved (near_move alike_move value_bijective perStep_move readCost_move)
open Joined.Proof.Deploy (program_back residues_move)
open scoped BigOperators

theorem leak_of_bijective {T V V' W : Type} [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V']
    {f : T → V} {h : T → W} {g : V → V'} (hg : Bijective g) : leak (fun t => g (f t)) h ≤ leak f h := by
  unfold leak
  refine le_of_eq_of_le ?_ (statDist_map _ _ (Prod.map g id))
  rw [← unif_map_equiv (Equiv.ofBijective g hg), PMF.bind_map, PMF.map_bind, PMF.map_comp]
  simp only [PMF.map_comp]
  rfl

variable {E : Setting} (C : Finset E.H) {Y : Hashing E} {K : Streaming Y} {X : E.Profile}
theorem coins_zero : coins C (0 : E.Coins) = 0 := by funext c; cases c <;> rfl
theorem long_move {δ apart} (h : K.long.Reads X δ apart) : (streaming C K).long.Reads (profile C X) δ apart := by
  refine ⟨h.pos, fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program C P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact near_move C K.long z.prog u (h.near x z e' _)
  · exact alike_move C K.long (a x z e')
theorem timed_move {δ apart} (h : K.Timed X δ apart) : (streaming C K).Timed (profile C X) δ apart := by
  refine ⟨fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program C P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · refine le_trans ?_ (h.near x z e' (label C u))
    refine le_of_eq_of_le ?_ (leak_of_bijective (value_bijective C u))
    simp only [program_back]
    rfl
  · funext u y
    simp only [program_back]
    exact congrFun (congrFun (a x z e') _) _
theorem suffices_move {η} (h : Suffices X η) : Suffices (profile C X) η := by
  obtain ⟨short, few, ok⟩ := h
  refine ⟨short, few, fun x z e t ht => ?_⟩
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a, b⟩ := ok x z e' t ht
  refine ⟨fun r u => ?_, b⟩
  have := coins_zero (E := setting E C) E.corrupt
  simp only [program]
  erw [a r, this]
theorem most_move {n} (h : ∀ l, (K.reach l).keys ≤ n) (l) : ((streaming C K).reach l).keys ≤ n := h _
theorem layerCost_move [E.Chosen] (U : E.Sets) (z N p m) : @layerCost (setting E C) (hashing C Y) z N p m = layerCost Y z N p m := rfl
theorem bound_move (N k link) : SeedEngine.Setting.bound (profile C X) N k link = SeedEngine.Setting.bound X N k link := by
  have e : (profile C X).perCall = X.perCall :=
    congrArg (14 * ·) (sum_congr rfl fun c _ => congrArg (fun m : ℕ => 1 / (m : ℝ)) (residues_move (E := E) _ c))
  unfold SeedEngine.Setting.bound
  rw [e]; rfl
theorem price_move [E.Chosen] (none : E.corrupt = ∅) (U : E.Sets) {z : Sizes} (pos : 0 ≤ z.δ) (N p m) :
    @price (setting E C) ⟨U⟩ (hashing C Y) (profile C X) z N p m ≤ price Y X z N p m := by
  have a := readCost_move C none U pos { N with hashes := N.hashes + p + N.steps } m z.apart
  have b := bound_move C (X := X) { N with hashes := N.hashes + p + N.steps } z.k z.link
  unfold price
  dsimp only at *
  rw [b]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl a) le_rfl) le_rfl) le_rfl
theorem steps_move : ∑ a : (setting E C).KeyName with ∃ j, Has j a, perKey a = ∑ a : E.KeyName with ∃ j, Has j a, perKey a := by
  refine sum_congr (filter_congr fun a _ => ?_) fun a _ => ?_
  · rcases a with _ | _ | _ <;> rfl
  · rcases a with _ | _ | _ <;> rfl
end ExactSeeds.Joined.Specified.Proof.Shift
