import Refine.Glaze.Crate
import Refine.Glaze.Witness.Crate
/-! # The joined claim at the written form, and at SHAKE256 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function glaze
open Common (Bytes)
open _root_.Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
set_option maxRecDepth 8000

theorem closedWritten : ClosedWritten := by
  refine ⟨fun Y K K' A e => ?_, ?_⟩
  · funext x; simp only [Funs.thin, toModel, e]
  intro a b st ρ h listed L C Qa Qs Qr q M h1 h2 h3 Y tot
  obtain ⟨K, e1, e2⟩ := written Y h
  exact ⟨K, e1, e2, fun A U j c n => (Carried.closedCrate a b st ρ h listed L C Qa Qs Qr q M h1 h2 (tot.trans (by norm_num)) K A U j c n).2.1 tot h3⟩

def shakeUp {Y : Setup} (X : Outer) (g : Y.Tables) : Outer :=
  { X with shake := fun x n => if h : n < 256 then (g (.inl (.inl x)) : Common.Out) ⟨n, h⟩ else Fips204.real.H x n }
theorem shakeUp_reads {Y : Setup} {X : Outer} {g : Y.Tables} {φ B} (h : ReadsAll X g φ B) : ReadsAll (shakeUp X g) g φ B := by
  refine ⟨fun z => ?_, h.steers, h.commits, h.opens, fun k r s seed seed' m a f radius o => ?_, fun H k r s d x π hx => ?_⟩
  · have := h.gives z
    rcases z with (x | (z | z) | z) | z
    · show str _ = read _ 0 256
      exact congrArg List.ofFn (funext fun j => by simp [shakeUp])
    · cases z <;> exact this
    · cases z <;> exact this
    · cases z <;> exact this
    · cases z <;> exact this
  · intro b x z a1 a2 a3 a4 a5 a6 a7
    rw [Reader.statement_numbers _ X k k]
    exact h.proves k r s seed seed' m a f radius o a1 a2 a3 a4 a5 a6 a7
  · rw [Reader.statement_numbers _ X k k]
    exact h.verifies H k r s d x π hx
theorem shakeMet : ShakeMet := by
  intro Y row
  obtain ⟨K, e1, e2⟩ := written Y row
  have ne (z : Y.Point) : ∃ v, v ∈ (Streams.oracles Y.N z).support := (Streams.oracles Y.N z).support_nonempty
  choose g₀ hg using ne
  let T : Y.Tables := fun | .inl (.inl x) => (fun n => Fips204.real.H x n : Common.Out) | z => g₀ z
  have hd : Y.Drawn T := fun z => by
    rcases z with (x | z) | z
    · exact (show (fun n => Fips204.real.H x n : Common.Out) ∈ (Common.unif Common.Out).support from by simp [Common.unif])
    · exact hg _
    · exact hg _
  refine ⟨⟨⟨K.φ, fun g B => shakeUp (K.X g B) g⟩, fun g B h => shakeUp_reads (K.reads g B h)⟩, T, e1, e2, hd, fun B => ?_⟩
  funext x n
  show (if h : n < 256 then (fun n : Fin 256 => Fips204.real.H x n) ⟨n, h⟩ else Fips204.real.H x n) = _
  split <;> rfl

end Refine.Glaze.Play
