import Sylvanite.Spec.Leak.RedKey
import Sylvanite.Proof.Math.Final.OmuByte
import Sylvanite.Proof.Math.Leak.KeyMix
/-! What the key reduction asks of a model and of the provers. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Final Privacy
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The tapes of KeyGen are as good as uniform for a game that asks at most `T` strings, seeded
queries and queries of the adversary's own kind. -/
def KeyTapes (M : Model (TQ C N) (TR C N)) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (K : (Fin P.keyTries → (C.seeding N).KT) → M.Prog Bool) (T : ℕ),
    (∀ ts, (K ts).Cost (Sum.elim M.cost (Sum.elim (fun _ => 1) (C.seeding N).wSeed)) T) →
    Close (ε T)
      (M.run (Comp.coin (PMF.uniformOfFintype Digest) >>= fun s =>
        Model.hon (liftR ((C.seeding N).keyTapes s)) >>= K))
      (M.run (Comp.coin (piPMF fun _ => PMF.uniformOfFintype (C.seeding N).KT) >>= K))

/-- Whether `m` attempts on fresh tapes all fail. -/
noncomputable def allFail (M : Model (TQ C N) (TR C N)) (m : ℕ) : M.Prog Bool :=
  Model.hon (liftR ((C.seeding N).lift (Option.isNone <$>
    (Comp.coin (piPMF fun _ : Fin m => PMF.uniformOfFintype (C.seeding N).KT) >>= fun ts =>
      firstSome (C.seeding N).keyAttempt (List.ofFn ts)))))

variable (L : N.Shows)

/-- An attempt that holds back what it shows if it succeeds, and returns its pattern. -/
noncomputable def held (t : (C.seeding N).KT) :
    (C.suite N).M (Words × Option ((C.suite N).ServerKey × Words)) :=
  (fun o => o.2.elim (o.1, none) fun k => ([], some (k, pattern L t))) <$> keyAttempt L t

noncomputable def heldLaw (H : ∀ q, (C.suite N).R q) :=
  (PMF.uniformOfFintype (C.seeding N).KT).bind fun t => (held L t).eval H

/-- The provers return what the plain ones return, `kept` recomputes what a kept attempt shows (without coins,
in at most `n` queries, none for a key id), and under every hash function the pattern of a success is
independent of its key. -/
structure KeyShows (kept : Kept C N) (n : ℕ) : Prop where
  ok : L.Ok
  det : ∀ st A w m r, (N.provePk st A w m r).Det
  replay : ∀ H t l sk, (keyAttempt L t).val H = some (l, some sk) →
    (kept sk.pk sk.π (pattern L t)).val H = some l
  detKept : ∀ pk π p, (kept pk π p).Det
  cost : ∀ pk π p, (kept pk π p).QBound n
  noKid : ∀ pk π p, (kept pk π p).Cost wKid 0
  apart : ∀ H, Apart (heldLaw L H)

end Sylvanite.Leak
