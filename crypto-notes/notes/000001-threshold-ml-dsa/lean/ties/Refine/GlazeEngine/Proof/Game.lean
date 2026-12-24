import Refine.GlazeEngine.Statement.Model
import Refine.Glaze.Proof.Game.Across
/-! # Requests and coins of the games -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin
open _root_.Glaze.Game (rows Row units)
open _root_.Glaze.Game.OnEngine (Request)
open Refine.Glaze.Play (across across_sum str keyFor)

theorem units_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ units x := by
  have : 0 ≤ x / Glaze.unit := div_nonneg h (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  rw [units, round_eq]
  exact Int.floor_nonneg.2 (by linarith)
theorem sizes : ∀ ρ ∈ rows, 2 ≤ ρ.T ∧ ρ.N ≤ 128 ∧ ρ.K ≤ 1024 := by decide
theorem attempts_eq {Y : Glaze.Play.Setup} (hρ : Y.ρ ∈ rows) {B} (hB : B < 2 ^ 32) (X k H set) :
    (Ask.of H (Y.numbers X k) set B).attempts = B * Y.ρ.K := by
  have := Nat.mul_le_mul hB.le (sizes _ hρ).2.2
  exact min_eq_left (by show B * Y.ρ.K ≤ _; omega)
theorem inGame : InGame := fun Y X k H set B hρ hB => by
  intro a
  have far : (((Y.numbers X k).far : ℕ) : ℤ) = Y.ρ.far := by
    have : 0 ≤ Y.ρ.start + Row.window / 2 := add_nonneg (units_nonneg (by positivity)) (Int.ediv_nonneg (units_nonneg (by norm_num)) (by norm_num))
    rw [Glaze.Setting.far, Int.natCast_mod, Nat.cast_add]
    erw [Int.toNat_of_nonneg this]
    rfl
  have model : a.model = Glaze.Game.OnEngine.Row.request Y.ρ (B * Y.ρ.K) := by
    rw [Ask.model, attempts_eq hρ hB, Glaze.Game.OnEngine.Row.request, ← far, Int.cast_natCast]
    rfl
  have accepted (p : a.Placed) : a.model.Accepted := ⟨p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  obtain ⟨two, few, -⟩ := sizes _ hρ
  refine ⟨model, fun len up low => ⟨accepted, fun h => ⟨len ▸ two, len, up, fun i hi => ⟨(low i hi).trans_le few, low i hi⟩, h.2.2.1,
    h.1, h.2.1, h.2.2.2⟩⟩, fun C R t p card blocks => ?_⟩
  rw [Glaze.Game.OnEngine.layout, blocks, ← model, eq_true (And.intro card (accepted p))]

theorem mapM_known {α β γ : Type} {f : β → Option γ} {g : α → β} {h : α → γ} : ∀ {l : List α}, (∀ x ∈ l, f (g x) = some (h x)) →
    (l.map g).mapM f = some (l.map h)
  | [], _ => rfl
  | x :: l, e => by rw [List.map_cons, List.mapM_cons, e x (.head _), mapM_known fun y hy => e y (.tail _ hy)]; rfl
theorem delivers : Delivers := fun Y g dealt X i S id B u sid dg hρ hB => by
  intro κ n named pads
  choose! y hy same using pads
  have set : κ.set.erase i = across (G := Y.G) (S.erase i) (·.val) := by
    have nd : κ.set.Nodup := ((List.nodup_finRange _).filter _).map Fin.val_injective
    rw [nd.erase_eq_filter]
    simp only [κ, keyFor, across, List.filter_map, List.filter_filter]
    exact congrArg _ (List.filter_congr fun j _ => by by_cases e : j = i <;> simp [e, Fin.val_inj])
  have pair (l : Glaze.Game.Party Y.ρ) : κ.pairs[l.val]! = str ((dealt i).2.2.pair l) := by
    simp [κ, keyFor]
  have drawn := mapM_known (f := fun j => (fun y => if i.val < j then y else -y) <$> padOf X.H κ.pairs[j]! (str id) sid i j n) (g := (·.val))
    (h := fun l => if i < l then y l else -y l) (l := (List.finRange _).filter (· ∈ S.erase i)) fun l hl => by
      rw [pair, Option.mem_def.1 (hy l (by simpa using hl))]; rfl
  unfold padded
  rw [attempts_eq hρ hB, ← named]
  dsimp only
  rw [show (Ask.of X.H (Y.numbers X (dealt i).1) κ.set B).set = κ.set from rfl, set, across, drawn]
  refine congrArg some (congrArg _ (List.map_congr_left fun k hk => congrArg _ (congrArg (u k + ·) ?_)))
  show _ = Glaze.Game.signed (Γ := Y.G) S i _
  erw [across_sum (G := Y.G) (S := S.erase i) fun l => if i < l then y l else -y l, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := (same l hl k (List.mem_range.1 hk)).symm
  split_ifs
  exacts [this, congrArg (- ·) this]
end Refine.GlazeEngine
