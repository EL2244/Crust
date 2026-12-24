import ExactSeeds.Proof.ReduceSimRel
import ExactSeeds.Proof.ReduceRecord
/-! # A call on one attempt leaves the records of the others as they are -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx} {L L' : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o : Online.State Online.Truth}

/-- The stage of an attempt reads only its own entries. -/
theorem stage_congr {a : Name} (h1 : L'.spoils = L.spoils) (h2 : L'.owner = L.owner) (h3 : L'.response a = L.response a)
    (h4 : L'.low a = L.low a) (h5 : L'.mark a = L.mark a) (h6 : L'.shift a = L.shift a) (h7 : L'.settled a = L.settled a) :
    L'.stage a = L.stage a := by
  have e1 : L'.Clean a = L.Clean a := by funext side; simp only [Ledger.Clean, h5, h6, h7]
  have e2 : L'.Owns a = L.Owns a := by simp only [Ledger.Owns, h2]
  unfold Ledger.stage
  rw [e1, e2, h1, h3, h4, h5, h7]
theorem clean_congr {a : Name} (h5 : L'.mark a = L.mark a) (h6 : L'.shift a = L.shift a) (h7 : L'.settled a = L.settled a)
    (side : Bool) : L'.Clean a side ↔ L.Clean a side := by
  simp only [Ledger.Clean, h5, h6, h7]
/-- The records after one of them is set anew. -/
theorem SimRel.entry_put (R : SimRel L y m x o) {a : Name} (ha : L.Att a) (hatt : L'.Att = L.Att)
    (hst : ∀ a', a' ≠ a → L'.stage a' = L.stage a' ∧ L'.settled a' = L.settled a') {ct : Bytes} {c : Chal} {msg : Bytes}
    {s : Online.Stage} (hs : s = L'.stage a)
    (hn : ∀ msg' w, L'.settled a = some (msg', w) → msg = msg' ∧ ct = (X.chal msg' w).1 ∧ c = (X.chal msg' w).2)
    (more : Online.Log) : ∀ a', L'.Att a' → ∃ ct' c' msg',
      (o.put (x.index a) ⟨⟨y a, ct, c⟩, s, msg⟩ more).attempts[x.index a']? = some ⟨⟨y a', ct', c'⟩, L'.stage a', msg'⟩ ∧
      ∀ msg'' w, L'.settled a' = some (msg'', w) → msg' = msg'' ∧ ct' = (X.chal msg'' w).1 ∧ c' = (X.chal msg'' w).2 := by
  intro a' h'
  rw [hatt] at h'
  by_cases e : a' = a
  · subst e
    obtain ⟨_, _, _, q, -⟩ := R.entry a' ha
    refine ⟨ct, c, msg, ?_, hn⟩
    rw [← hs]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 q).1
  · obtain ⟨ct', c', msg', q, q'⟩ := R.entry a' h'
    refine ⟨ct', c', msg', ?_, ?_⟩
    · rw [(hst a' e).1, ← q]
      exact List.getElem?_set_ne fun i => e (R.inj a a' ha h' i).symm
    · rw [(hst a' e).2]; exact q'
theorem put_length (o : Online.State Online.Truth) (i : ℕ) (r : Online.Rec Online.Truth) (more : Online.Log) :
    (o.put i r more).attempts.length = o.attempts.length := List.length_set
theorem put_log (o : Online.State Online.Truth) (i : ℕ) (r : Online.Rec Online.Truth) (more : Online.Log) :
    (o.put i r more).log = more ++ o.log := rfl
/-- The log stays covered as the ledger grows. -/
theorem covers_le (h : L.Le L') {log : Online.Log} (c : L.Covers log) : L'.Covers log :=
  ⟨fun m hm => let ⟨a, w, e⟩ := c.1 m hm; ⟨a, w, h.settled e⟩,
    fun m σ hm => let ⟨a, w, z, e1, e2, e3⟩ := c.2 m σ hm; ⟨a, w, z, h.settled e1, h.response e2, e3⟩⟩
/-- One ask to the online game, inside a program of the simulator. -/
theorem lawWith_ask (e : Rho → Mat) {β : Type} (q : Online.Ask) (f : q.Reply → Asker (LowerBounds.Exact.plainWorld X.H e) β)
    (o : Online.State Online.Truth) : lawWith X.online (ask (LowerBounds.Exact.plainWorld X.H e) q >>= f) o =
      (X.online (.inr q) o).bind fun r => lawWith X.online (f r.1) r.2 := rfl
end ExactSeeds.Proof.Reduce
