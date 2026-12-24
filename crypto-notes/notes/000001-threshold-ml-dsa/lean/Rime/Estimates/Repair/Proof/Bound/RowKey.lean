import Rime.Estimates.Proof.Bound.RowKey
import Rime.Estimates.Repair.Proof.OverSpec
import Rime.Estimates.Repair.Proof.Statement.Rows
import Rime.Estimates.Repair.Proof.ToolLastShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen
section
export Rime.Estimates.Bound (spends_mark calls_mark steps_mark)
end
variable {ok : Clause}
export Rime.Estimates.Bound (made_signer made_pair made_prf)
theorem toLast_side {K : Kem} {L D : Type} {a b : ℕ} (v j : ℕ) (x : Lasting K L D) (s : Lasting.Book K L D × (K.EK × K.CT × Key) × Bool × Bool) :
    Law.Calls (Sum.elim (fun _ => false) fun _ => true) ((toLast K L D a b v j).host x s) 2 := by
  obtain ⟨s, y, c, f⟩ := s
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [toLast, Lasting.serve]
  · split_ifs <;> simp [Law.Calls, Lasting.pairOf, call, Last.pure_ret', Last.map_ret', Last.map_ask', Last.ret_bind', Last.ask_bind']
  · rcases s.again l d with _ | z
    · split_ifs <;> simp [Law.Calls, Lasting.pairOf, Lasting.coins, call, Last.pure_ret', Last.map_ret', Last.map_ask', Last.ret_bind', Last.ask_bind']
    · simp [Law.Calls, Last.pure_ret']
  · by_cases g : l ∈ s.keys
    · rw [if_pos g]
      rcases s.given l ct with _ | z
      · by_cases h : s.keys.idxOf l = v
        · simp [h, Law.Calls, call, Last.pure_ret', Last.map_ret', Last.map_ask']
        · simp [h, Law.Calls, Lasting.pairOf, call, Last.pure_ret', Last.map_ret', Last.map_ask']
      · simp [Law.Calls, Last.pure_ret', Last.map_ret']
    · rw [if_neg g]; simp [Law.Calls, Last.pure_ret']
theorem made_last (K : Kem) (L D : Type) (a b v j' j : ℕ) : Made (toLast K L D a b v j') (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 2 j False ok :=
  ⟨fun _ => fun | .key _ => .ret none | .enc .. => .ret none | .dec .. => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ => trivial, fun x s _ _ => spends_of (toLast_side v j' x s) (leaves_true _), fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
theorem rowsKey (tl : Tools) (ls : Lasts) (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape)
    {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c i j => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := euf G T C' ld w h
    exact ((Made.comp tl ls le_rfl (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩
      (made_signer G.W.identity i 1)).mono (by simp) fun _ _ => trivial).solver tl (fun A => by rw [tl.composes])
      rfl False.elim
  · have b := (last G T c C' ld w (fun _ => true) h).2.1
    refine ((Made.comp tl ls le_rfl (fits := fun _ => True) ⟨_, _, (last G T c C' ld w _ h).1, steps_mark _ b, steps_mark _ b,
      fun _ _ => trivial, False.elim⟩ (made_last G.W.kem _ _ Caps.keys Caps.perKey i j 1)).mono (w' := work G w * (work G w + 2)) ?_
      fun _ _ => trivial).solver tl (fun A => by rw [tl.composes]) rfl False.elim
    have h3 : 3 ≤ work G w := by
      unfold Keygen.work Still.Keygen.work; have := Nat.one_le_pow 2 (G.width + 1) (by omega); omega
    have := Nat.mul_le_mul h3 (le_refl (work G w + 2))
    simp only [max_self]; omega
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls le_rfl (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      fun _ _ => trivial, False.elim⟩ (made_pair G.W.kem _ j i 1)).mono (by simp) fun _ _ => trivial).solver tl (fun A => ?_)
      rfl False.elim
    rw [Keygen.upper]; repeat rw [tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls le_rfl (fits := (·.Fits ld)) ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      f, False.elim⟩ (made_prf G.W.prf i 1)).mono (w' := 2 * (work G w * (work G w + 2)) + 1) (by simp only [max_self]; omega)
      fun _ d => d.1).solver tl (fun A => ?_)
      rfl False.elim
    rw [Keygen.upper]; repeat rw [tl.composes]
end Rime.Estimates.Repair.Bound
