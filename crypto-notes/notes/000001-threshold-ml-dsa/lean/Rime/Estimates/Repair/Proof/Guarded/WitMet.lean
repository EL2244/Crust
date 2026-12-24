import Rime.Estimates.Repair.Proof.Bound.Wit
import Rime.Estimates.Repair.Proof.Guarded.Wit
noncomputable section
namespace Rime.Estimates.Repair.Strict.Wit
open Rime.Estimates.Strict Rime.Estimates.Strict.Wit
variable [Caps]
open Classical Finset Shared.Games Shared.GamesRime Common Quantum Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Live
open Rime.Estimates.Live (rowW Good row row_mem row_good sess0 sess_support)
attribute [local irreducible] keyCheck gaussianSample in
theorem met_at : ∀ z ∈ Live.sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧
    MetBy (Strict.Masked.signer ρ W) := fun z hz => by
  obtain ⟨t, n, few⟩ : z.1 = 5 ∧ z.2.1 = 7 ∧ z.2.2 ≤ 4 := by revert z; decide
  have hl : z.2.2 < row.n := by rw [Live.row_sizes.2.1]; omega
  obtain ⟨t0, tn, -⟩ := row_sizes row row_mem
  let W := rowW row (Iio ⟨_, hl⟩) ⟨_, hl⟩ fun _ => 0
  have c : #W.C = z.2.2 := Fin.card_Iio _
  obtain ⟨D, sub, -, d⟩ := exists_subsuperset_card_eq (n := row.t - 1) (subset_univ W.C)
    (by rw [c, Live.row_sizes.1]; omega) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting row W) t0 tn.le ⟨D, d⟩
  refine ⟨row, row_mem, Live.row_sizes.1.trans t.symm, Live.row_sizes.2.1.trans n.symm, W, c, by show 1 ≤ 99; decide,
    by show 1 ≤ 99; decide, ⟨D, d⟩, ld, ⟨notMem_Iio_self, sub, e, by show 99 ≤ _; norm_num, fun x c m rnd s e => ?_⟩, fun cl => ?_⟩
  · cases e; exact decide_eq_true rfl
  obtain ⟨l, f, w⟩ : ∃ (l : Play (Call.Reply (T := Strict.Masked.signer row W))) (f : Forgery (Masked.setting row W)),
      0 < (game (Strict.Masked.signer row W) cl).chance fun _ => (fun _ => f) <$> script (⟨.ora (.f []), (0 : Out)⟩ :: l) :=
    ⟨_, _, game_wins (y := rowToy row _ _ (rowF row fun _ => 0)) (row_good.fit _ _ _) (Strict.Masked.signer row W)
      (masked_given row _) (sess_support sess0) (fun i _ => passes row_good sess0 rfl i) cl⟩
  let p : Prog (Call (Strict.Masked.signer row W)) Call.Reply (Forgery (Masked.setting row W)) := (fun _ => f) <$> script l
  have e (i) : (layered (.ora (.f [])) p : Foe (Strict.Masked.signer row W)).shadow i =
      (fun _ => f) <$> script (⟨.ora (.f []), (0 : Out)⟩ :: l) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (Bound.map_map _ (fun _ => f) _).symm))
  refine ⟨layered (.ora (.f [])) p, l.length, l.length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ f _)⟩⟩,
    fun i => e i ▸ script_calls _ f _, fun i => e i ▸ script_calls _ f _, ?_⟩
  rwa [show (layered (.ora (.f [])) p : Foe (Strict.Masked.signer row W)).shadow = _ from funext e]
omit [Caps] in
theorem met : Met := fun M _ _ _ _ _ => @met_at M
omit [Caps] in
theorem claims : Claims := ⟨lives, controls, met⟩
end Rime.Estimates.Repair.Strict.Wit
