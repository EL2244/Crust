import Faest.Proof.CtxOK
import Faest.Proof.ProbWP
/-! Events shared by the game hops. -/
namespace Faest
namespace Ctx
variable (C : Ctx)

abbrev SimOut := (Bits × Signature C.P × Bool) × St C

/-- The output bit of `treeAdv`, as a predicate on the simulated run. -/
def simEvent (k : C.Key) (r : C.SimOut) : Bool :=
  (r.1.2.2 && !r.2.signed.contains r.1.1) || r.2.bad
    || (C.candidates r.2.log (r.2.recs.map (·.masks))).contains k

/-- Two distinct points of `H₂⁰` with the same (truncated) answer. -/
def Coll (c : Cache C.P.M) : Prop :=
  ∃ e ∈ c, ∃ e' ∈ c, e.1.tag = .H20 ∧ e'.1.tag = .H20 ∧ e.1 ≠ e'.1 ∧
    e.2.setWidth (2 * C.P.lam) = e'.2.setWidth (2 * C.P.lam)

/-- A genuine answer equals a simulated challenge. -/
def Chain (st : St C) (c : Cache C.P.M) : Prop :=
  ∃ e ∈ c, ∃ r ∈ st.recs, (e.1.tag = .H21 ∧ e.2.setWidth _ = r.ch1) ∨ (e.1.tag = .H22 ∧ e.2.setWidth _ = r.ch2)

/-- Some leaf opened by `σ` has a second preimage with a different seed. -/
def Amb (c : Cache C.P.M) (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prop :=
  ∃ mu iv uh, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu ∧
    evalIn c (C.hash .H4 (C.zH4 σ.ivpre mu) 128) = some iv ∧ evalIn c (C.uhash iv) = some uh ∧
    ∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ j ≠ C.idx (σ.ch3.setWidth _) i ∧ ∃ r' : C.Key,
      let r := (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList).getD (C.P.pos i j) 0
      (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
        (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1

/-- The extractor of the paper's `sec:tight` finds a valid key in the `H₅` entries of the cache. -/
def Extracts (c : Cache C.P.M) (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prop :=
  C.validKey pk (σ.d.setWidth _) = true ∨
  ∃ mu iv lv, evalIn c (C.reopen pk msg σ) = some (mu, iv, lv) ∧
    ∃ e X a, e < C.P.nmult ∧ (⟨.H5, C.h5Input iv e X⟩, a) ∈ c ∧
      C.validKey pk (X ^^^ ((C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))).getD e 0
        ^^^ σ.d.setWidth _)) = true

/-- An accepting transcript in the cache that is unambiguous and from which nothing is extracted. -/
def Unsound (pk : PK C.P) (c : Cache C.P.M) : Prop :=
  ∃ msg σ, evalIn c (C.verify pk msg σ) = some true ∧ ¬ C.Amb c pk msg σ ∧ ¬ C.Extracts c pk msg σ

/-- Some `H₀` entry makes a leaf commitment ambiguous (FAEST, not EM). -/
def AmbH0 (c : Cache C.P.M) : Prop :=
  ∃ iv a, (⟨.H0, toBits iv⟩, a) ∈ c ∧ ∃ i, i < C.P.tau ∧ ∃ r r' : C.Key,
    (C.leafCommit (a.setWidth _) iv i r').2 = (C.leafCommit (a.setWidth _) iv i r).2 ∧
      (C.leafCommit (a.setWidth _) iv i r').1 ≠ (C.leafCommit (a.setWidth _) iv i r).1

/-- Per-tag query bounds for an oracle program. -/
def QB {α : Type} (p : Prog C.O α) (h : Tag → Nat) : Prop :=
  ∀ t, p.AtMost (fun q : Query => q.tag = t) (h t)

end Ctx
end Faest
