import Refine.SeedEngine.Statement.OnBuilt
import Refine.SeedEngine.Proof.Program.Spread
import Refine.SeedEngine.Proof.Run.SafeBase
/-! # The plans of the builder keep the rules of the machine on parts and slots -/
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Refine.SeedEngine.Batch.Proof

theorem built_holds : Built := fun W c n h t u P hP => by
  obtain ⟨a, d, b, -, ⟨q, cut⟩, by', rest⟩ := (Spread.rules_holds W c n h).1 P hP
  obtain ⟨l, ti, re, fl, one⟩ := rest t
  refine ⟨⟨a, d, re, ⟨b, l, ti⟩, ⟨q, fun p hp => ?_⟩, fun f hf => ?_,
    Build.plain_of_kind (Spread.finish_kind hP) u⟩, fl, fun s hs u => ?_, fun f hf s => ((by' f hf).2 s).2.2.2.2.2.2.2⟩
  · by_cases u : (step P p).unseen.val = 0
    · rw [u]; exact Nat.two_pow_pos _
    · rw [← (cut p hp u).2.2.1]
      exact Nat.and_le_right.trans_lt a.preparers_lt
  · split <;> rename_i s
    · exact ⟨((by' f hf).2 s).2.2.1, ((by' f hf).2 s).2.2.2.1⟩
    · exact one f hf (not_not.1 s)
  · obtain ⟨p, hp, rfl⟩ := Safe.exists_step hs
    exact ⟨(cut p hp u).2.1.2.2.1, (cut p hp u).2.1.2.2.2.1⟩

end Refine.SeedEngine.Batch.OnSlots.Proof
