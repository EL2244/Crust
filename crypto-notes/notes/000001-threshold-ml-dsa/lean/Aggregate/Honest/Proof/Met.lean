import Aggregate.Honest.Proof.Test

/-! # What a test on a table shows, for the compiled test and for the tests in the kernel -/

namespace Aggregate.Honest.Run
open Aggregate.Iop Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields

/-- The table `w` is a witness of each system with the numbers `ly`, the matrices of `L` and the statement `st`, and the accumulated claim in
`st` is true of these matrices and the messages `tab`. -/
structure Met (ly : Lay) (L : Terms) (st : List UInt64) (ln k : ℕ) (tab : ℕ → ℕ → ℕ → BitVec 64) (w : ℕ → K) : Prop where
  witness : ∀ (E : Type) [Field E] [Algebra E E4] (S : Sys K E E4), S.β = β → S.Ms = mats L → S.stmt = st.map (fun x => Fields.word x.toNat) →
    numbers S = ly → S.ty = 0 → S.Witness w
  claim : ∀ S : Sys K E2 E4, S.Ms = mats L → layOf S = ly →
    let nv := S.MU + S.M + 6
    let el (i : ℕ) := of4 (st.getD (32 + 4 * i) 0).toNat (st.getD (32 + 4 * i + 1) 0).toNat
      (st.getD (32 + 4 * i + 2) 0).toNat (st.getD (32 + 4 * i + 3) 0).toNat
    S.tab (fun k => el (nv - 1 - k)) + entrySum S.MU S.M (mtEntries ln k tab) (fun k => el (nv - 1 - k)) = el nv

theorem Met.of_test {ly L st ln k tab bytes W} (hL : Fidelity.Tie.read bytes = some L) (hk : k ≤ 4) (hc : ln + 2 ≤ ly.MU) (hr : 11 ≤ ly.M)
    (h1 : Run.witness ly W L 0 st = true) (h2 : Run.claim ly L ln k tab st = true) : Met ly L st ln k tab (tableOf W) :=
  ⟨fun E _ _ S hβ hM hs e ty => sound E S L W st hβ hM hs (by rw [e, ty]; exact h1),
    fun _ hM e => by subst e; exact claim_sound hL hM hk hc hr h2⟩

end Aggregate.Honest.Run
