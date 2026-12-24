import Sylvanite.Witness.Quantum.Premises
import Sylvanite.Witness.PrfTools
import Sylvanite.Solution.Time
/-! What `time` gives for the programs in the first bound of `qomu`, and that a revealed point is no hit. -/
namespace Sylvanite.Witness.QLists
open Final Final.Model Quantum Claim Cost Seeding Impl.Code
set_option maxRecDepth 8000
variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (s : SuiteId) (M : Reg Bytes) (pk : s.row.cl.Picks)
  (π : s.row.Z.pk.Proof) (κ₁ : (carve (s.q.thin pk).β (s.q.thin pk).E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

include π in
/-- The program against the PRF asks for the slots of each request, once for each test and once more; each program runs the `a`
instruments of the adversary and at most `5 · 2^32 T` other operations. -/
theorem forger_counts (t : OnLists (s.q.thin pk) s.q.T M K₁ K₂) {A} {n : Count} {T a} (h : AtServers A n) (hk : 0 < n.key) (hv : n.value = 0) (hs : n.session = 0)
    (hc : n.close = 0) (hT : n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T)
    (ha : A.Cost (fun | .inl (.inl (.act _)) => 1 | _ => 0) a) :
    let U := s.q.thin pk; let B := s.row.D.forger noAttempt n.key A
    (redPrf (U.play κ₁ κ₂ T B)).QBound ((2 * s.row.P.nMain + s.row.P.nChk) * n.eval + n.check + 1) ∧
    ∀ k L, ((carve U.β U.E).algo (Carve.dom_dom _ M) κ₁ κ₂ (2 * T + 1) (2 * T + 1) (U.body B k) L).Cost
      (Sum.elim (fun _ => 1) fun _ => 0) (a + 5 * (2 ^ 32 * T)) := by
  intro U B
  obtain ⟨-, u, p⟩ := (qomu s false Hashing.oracle M pk π κ₁ κ₂).1 A n T h hk hv hs hc hT
  have r := t.uses κ₁ κ₂ _ _ _ _ _ _ u T
  refine ⟨r.1, fun k L => (t.runs κ₁ κ₂ _ _ _ _ _ (r.2.2 k) _ L).2.2 a ?_⟩
  refine (p (fun | .act _ => 1 | _ => 0) (fun _ => 0) a (ha.mono_weight fun x => ?_) k).mono_weight fun x => ?_
  · rcases x with ((_ | _) | _) | _ <;> simp
  · rcases x with (((_ | _) | _ | _) | _) | _ <;> simp

/-- The premise is a part of `time`. -/
theorem on_lists : OnLists (s.q.thin pk) s.q.T M K₁ K₂ := ((time s).2.2 M pk).1 K₁ K₂

open Suite.QPrf in
theorem revealed_no_hit {S : Suite} {u QR} (K : Keys S u) (η : Eta S u) (i) (st : St S u) (kid t x v)
    (h : st.rev.lookup ((i, t), S.H.toX (η.2 (i, t, x))) = some v) :
    testHit (QR := QR) K η i st (.inl (.h2 kid t x v)) = pure false := by
  simp [testHit, h]

end Sylvanite.Witness.QLists
