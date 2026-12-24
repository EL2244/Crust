import Refine.SeedEngineFirm.Statement.Sheet
/-! # The rule on rows follows from the rules on runs -/
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members

theorem rowed_of {P : Plan} (F : FirmOk P) (run : P.run = true) : Rowed P := by
  have h : OnlineOk P := by simpa [run] using F.mode
  have k := h.rowed
  refine fun s hs => ⟨?_, fun d hd e he => ⟨(k s hs).2 (Option.isSome_iff_exists.2 ⟨e, he⟩), ?_⟩⟩
  · cases e : s.form
    · exact .inl (((k s hs).1 e).imp_left fun c => by rcases c with c | c | c <;> simp [c])
    · exact .inr rfl
  · obtain ⟨one, L, a, e1, -⟩ := h.early s hs e he
    obtain rfl : d = _ := Option.some.inj (hd.symm.trans e1)
    simp [Full.outerDot, one]

end Refine.SeedEngineFirm.Proof.Sheet.Run
