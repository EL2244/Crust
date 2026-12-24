import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Math.Quantum.AlgDefs
/-!
The two search experiments that bound the step from R1' to R2 (PrfDefs.lean). They play R2 with the symbols of key `i`
from classical calls, stop at a random call, measure, and test whether a hidden input was hit. The check hash under the
keys' ids is compressed.
-/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}

/-- The calls of the adversary, with the server's state, and those of the server. -/
inductive WX (S : Suite) (u : ℕ) (RR : QR → Type) (M : Reg (Q S QR))
  | act (I : Instr M.W)
  | qry (s : St S u) (q : Query (R S RR) M)
  | ask (s : St S u) (q : Q S QR)
  | srv (q : IQ S u)

abbrev WXR {M : Reg (Q S QR)} : WX S u RR M → Type
  | .act I => Fin I.n
  | .qry .. => Unit
  | .ask _ q => R S RR q
  | .srv q => IR S u q

variable {M : Reg (Q S QR)} {α : Type} (K : Keys S u)

def wcall (x : WX S u RR M) : Comp (WX S u RR M) WXR (WXR x) := ask (R := WXR) x

noncomputable def wire : ∀ x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u), St S u →
    Comp (WX S u RR M) WXR (SumR OpR (SumR (R S RR) (PR S u)) x × St S u)
  | .inl (.act I), s => (·, s) <$> wcall (.act I)
  | .inl (.query q), s => (·, s) <$> wcall (.qry s q)
  | .inr (.inl q), s => (·, s) <$> wcall (.ask s q)
  | .inr (.inr q), s => (server K q s).subst fun y => wcall (.srv y)

/-- The adversary joined with the server. -/
noncomputable def wired (B : Adv S u RR M α) : Comp (WX S u RR M) WXR (α × St S u) :=
  B.sim (wire K) {}

/-- The adversary up to its first corruption of key `i`. -/
def cut (i : Fin u) : Adv S u RR M α → Adv S u RR M Unit
  | .pure _ => .pure ()
  | .sample p k => .sample p fun b => cut i (k b)
  | .query (.inr (.inr (.corrupt j))) k =>
    if j = i then .pure () else .query (.inr (.inr (.corrupt j))) fun r => cut i (k r)
  | .query x k => .query x fun r => cut i (k r)

def w1 : WX S u RR M → ℕ
  | .qry .. | .ask _ (.inl (.h2 ..)) | .ask _ (.inl (.hc ..)) | .srv (.hc ..) => 1
  | _ => 0

def w2 : WX S u RR M → ℕ
  | .srv (.hide ..) => 1
  | _ => 0

variable (S u) in
/-- Check inputs under the keys' ids, and one spare input. -/
abbrev HC := Option ((Grp S u × S.P.Ct) × (Fin S.P.nMain → S.P.F) × (Fin S.P.nGrp → S.P.F))
noncomputable instance : DecidableEq (HC S u) := Classical.decEq _
variable (S u) in
abbrev RC : HC S u → Type := fun _ => S.H.Dig
def Sess.pt (x : Sess S u) (c : Fin S.P.nGrp → S.P.F) : HC S u := some (((x.i, x.tag), x.ct), x.y, c)

def split : Q S QR → HC S u ⊕ Q S QR
  | .inl (.hc kid t ct y c) =>
    (K.idx kid).elim (.inr (.inl (.hc kid t ct y c))) fun i => .inl (some (((i, t), ct), y, c))
  | q => .inr q

/-- The check hash of the keys comes from `C`. -/
def joinC (C : HC S u → S.H.Dig) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.hc kid t ct y c) =>
    (K.idx kid).elim (H (.inl (.hc kid t ct y c))) fun i => C (some (((i, t), ct), y, c))
  | q => H q

variable (S u) in
abbrev Eta := (Grp S u → S.H.RT) × (Tri S u → S.H.R1)

variable (Z : Outs S u) (η : Eta S u)

open Classical in
/-- The answers that `η` and `Z` fix. -/
noncomputable def fixd (sh : Grp S u → S.H.RT → S.H.R1 → S.P.F → Prop) : Part (R S RR)
  | .inl (.ht kid t) => (K.idx kid).map fun i => η.1 (i, t)
  | .inl (.h1 kid t x) => (K.idx kid).map fun i => η.2 (i, t, x)
  | .inl (.h2 kid t x v) => (K.idx kid).bind fun i =>
    if sh (i, t) (η.1 (i, t)) (η.2 (i, t, x)) v then some (Z (i, t, x)) else none
  | _ => none

variable [DecidableEq QR]

/-- The register does not depend on the keys. -/
@[reducible] noncomputable def reg (_ : Keys S u) (M : Reg (Q S QR)) : Reg (HC S u ⊕ Q S QR) where
  W := M.W
  D := (Finset.univ : Finset (HC S u)).disjSum M.D
  init := M.init

omit [DecidableEq QR] in
theorem joinC_congr {H H' : ∀ q, SumR (RC S u) (R S RR) q} {c : Q S QR}
    (h : H (split K c) = H' (split K c)) :
    joinC K (fun p => H (.inl p)) (fun q => H (.inr q)) c =
      joinC K (fun p => H' (.inl p)) (fun q => H' (.inr q)) c := by
  rcases c with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | _) | _ <;> try exact h
  revert h
  simp only [split, joinC]
  cases K.idx kid <;> exact id

/-- The query, with the answers `fx` laid over the two oracles. -/
noncomputable def laid (fx : Part (R S RR)) (q : Query (R S RR) M) :
    Query (SumR (RC S u) (R S RR)) (reg K M) where
  at' w := ((q.at' w).filter fun c => (fx c).isNone).map (split K)
  σ H := q.σ fun c => (fx c).getD (joinC K (fun p => H (.inl p)) (fun q => H (.inr q)) c)
  dom w x h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have := q.dom w c (Option.filter_eq_some_iff.1 hc).1
    rcases c with (_ | _ | _ | _ | ⟨kid, _⟩ | _) | _ <;> simp only [split] <;>
      first | (simpa using this) | (cases K.idx kid <;> simp [this])
  reads H H' w h := q.reads _ _ w fun c e => by
    cases f : fx c with
    | some r => rfl
    | none => exact joinC_congr K (h _ (by rw [e, Option.filter_some, f]; rfl))
  keeps H w := by rw [q.keeps]

variable (S u) in
abbrev Chunks := Finset (Fin S.P.nGrp → S.P.F)
abbrev EQ (RR : QR → Type) (M : Reg (Q S QR)) :=
  ((Op (SumR (RC S u) (R S RR)) (reg K M) ⊕ AP (RC S u)) ⊕ (Part (RC S u) → Chunks S)) ⊕
    (Q S QR ⊕ S.SymQ)
abbrev ER : EQ K RR M → Type :=
  SumR (SumR (SumR OpR APR) fun _ => Chunks S) (SumR (R S RR) fun _ => S.P.F)
/-- Programs on the compressed check hash, the other oracles and the symbols of one key. -/
abbrev EProg (RR : QR → Type) (M : Reg (Q S QR)) := Comp (EQ K RR M) (ER K)
def ecall (x : EQ K RR M) : EProg K RR M (ER K x) := ask (R := ER K) x

/-- A classical query. At an input of H2 it also reads the spare input. -/
noncomputable def eask (fx : Part (R S RR)) : ∀ q : Q S QR, EProg K RR M (R S RR q)
  | .inl (.hc kid t ct y c) => (K.idx kid).elim (ecall K (.inr (.inl (.inl (.hc kid t ct y c)))))
      fun i => ecall K (.inl (.inl (.inr (.ask (some (((i, t), ct), y, c))))))
  | .inl (.h2 kid t x v) => do
    let r : S.H.Out ← ecall K (.inr (.inl (.inl (.h2 kid t x v))))
    let _ ← ecall K (.inl (.inl (.inr (.ask none))))
    pure ((fx (.inl (.h2 kid t x v))).getD r)
  | q => (fx q).elim (ecall K (.inr (.inl q))) pure

variable (G : Syms S u) (i : Fin u)

/-- R2, with the symbols of key `i` from calls. The state lists the veiled values. -/
noncomputable def exec : ∀ x : WX S u RR M, List (Sess S u × S.H.Dig) →
    EProg K RR M (WXR x × List (Sess S u × S.H.Dig))
  | .act I, T => (·, T) <$> ecall K (.inl (.inl (.inl (.act I))))
  | .qry s q, T => (·, T) <$>
      ecall K (.inl (.inl (.inl (.query (laid K (fixd K Z η (Shown G s)) q)))))
  | .ask s q, T => (·, T) <$> eask K (fixd K Z η (Shown G s)) q
  | .srv (.ht g), T => pure (η.1 g, T)
  | .srv (.sym j q), T => if j = i then (·, T) <$> ecall K (.inr (.inr q)) else pure (G j q, T)
  | .srv (.reveal ..), T => pure ((), T)
  | .srv (.out p), T => pure (Z p, T)
  | .srv (.hc _ x c), T => (·, T) <$> ecall K (.inl (.inl (.inr (.ask (x.pt c)))))
  | .srv (.hide _ x), T => (fun d => (d, (x, d) :: T)) <$> coin (PMF.uniformOfFintype S.H.Dig)
  | .srv (.unveil x c), T => match T.lookup x with
    | some d => (·, T.filter (·.1 ≠ x)) <$> ecall K (.inl (.inl (.inr (.prog (x.pt c) d))))
    | none => pure ((), T)

/-- The chunks of the check input of a session. -/
def trueChunks (g : S.SymQ → S.P.F) (x : Sess S u) : Fin S.P.nGrp → S.P.F :=
  S.P.fold fun j => symOf (fun a => g (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j))

noncomputable def chunksS (x : Sess S u) : S.Sym (Fin S.P.nGrp → S.P.F) :=
  S.P.fold <$> forFin fun j => S.symbol x.h (x.μ (S.P.chk j)) (x.γ (S.P.chk j))

/-- The state at a call and the input that it reads in basis state `w`. -/
def WX.point : WX S u RR M → M.W → Option (St S u × Q S QR)
  | .qry s q, w => (q.at' w).map (s, ·)
  | .ask s q, _ => some (s, q)
  | .srv (.hc s x c), _ => some (s, hcIn K x c)
  | _, _ => none

open Classical in
/-- The hidden session with this key, tag and ciphertext. -/
noncomputable def St.sess (s : St S u) (t : S.H.Tag) (ct : S.P.Ct) : Option (Sess S u) :=
  s.hid.find? fun x => x.i = i ∧ x.tag = t ∧ x.ct = ct

/-- The input is a hidden input of key `i`, whose symbols are `g`. -/
def Hit (g : S.SymQ → S.P.F) (s : St S u) : Q S QR → Prop
  | .inl (.h2 kid t x v) => kid = K.kid i ∧ i ∉ s.cor ∧
    Correct (fun _ => g) i (η.1 (i, t)) (η.2 (i, t, x)) v ∧
    s.rev.lookup ((i, t), S.H.toX (η.2 (i, t, x))) ≠ some v
  | .inl (.hc kid t ct y c) => kid = K.kid i ∧
    ∃ x, s.sess i t ct = some x ∧ s.Pending x ∧ x.y = y ∧ trueChunks g x = c
  | _ => False

open Classical in
noncomputable def testHit (s : St S u) : Q S QR → S.Sym Bool
  | .inl (.h2 kid t x v) =>
    let a := S.H.toX (η.2 (i, t, x))
    if kid = K.kid i ∧ i ∉ s.cor ∧ a ≠ 0 ∧ v ≠ 0 ∧ s.rev.lookup ((i, t), a) ≠ some v then
      (S.H.toH (η.1 (i, t))).elim (pure false) fun h => (fun y => decide (v = y)) <$> ask (h, a)
    else pure false
  | .inl (.hc kid t ct y c) => (s.sess i t ct).elim (pure false) fun x =>
    if kid = K.kid i ∧ s.Pending x ∧ x.y = y then (fun c' => decide (c' = c)) <$> chunksS x
    else pure false
  | _ => pure false

noncomputable def test1 (x : Option (WX S u RR M)) (w : M.W) : S.Sym Bool :=
  (x.bind (·.point K w)).elim (pure false) fun p => testHit K η i p.1 p.2

open Classical in
noncomputable def test2 : Option (WX S u RR M) → Chunks S → S.Sym Bool
  | some (.srv (.hide s y)), l =>
    if y.i = i ∧ s.Pending y then (fun c => decide (c ∈ l)) <$> chunksS y else pure false
  | _, _ => pure false

open Classical in
/-- The known check inputs under the prefix of the session that the call hides. -/
noncomputable def knownChunks : Option (WX S u RR M) → Part (RC S u) → Chunks S
  | some (.srv (.hide _ y)), v => Finset.univ.filter fun c => v (y.pt c) ≠ none
  | _, _ => ∅

/-- R2 up to call `n` among those that `w` counts, or up to the corruption of key `i`. -/
noncomputable def upTo (w : WX S u RR M → ℕ) (B : Adv S u RR M α) (n : ℕ) :
    EProg K RR M (Option (WX S u RR M)) :=
  Prod.fst <$> (stopAt w (wired K (cut i B)) n).sim (exec K Z η (Function.update G i 0) i) []

noncomputable def pre1 (B : Adv S u RR M α) (n : ℕ) : EProg K RR M (Option (WX S u RR M) × M.W) := do
  let x ← upTo K Z η G i w1 B n
  let j : Fin (Fintype.card M.W) ← ecall K (.inl (.inl (.inl (.act (Instr.readOut M.W)))))
  pure (x, (Fintype.equivFin M.W).symm j)

noncomputable def pre2 (B : Adv S u RR M α) (n : ℕ) :
    EProg K RR M (Option (WX S u RR M) × Chunks S) := do
  let x ← upTo K Z η G i w2 B n
  (x, ·) <$> ecall K (.inl (.inr (knownChunks x)))

def syms {β : Type} (c : S.Sym β) : EProg K RR M β := c.subst fun q => ecall K (.inr (.inr q))

instance : Nonempty (Outs S u) := ⟨fun _ => Classical.arbitrary _⟩
instance : Nonempty (Eta S u) := ⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩

noncomputable def exp1 (B : Adv S u RR M α) (n : ℕ) [NeZero n] : EProg K RR M Bool := do
  let Z ← coin (PMF.uniformOfFintype (Outs S u))
  let η ← coin (PMF.uniformOfFintype (Eta S u))
  let k ← coin (PMF.uniformOfFintype (Fin n))
  let o ← pre1 K Z η G i B k
  syms K (test1 K η i o.1 o.2)

noncomputable def exp2 (B : Adv S u RR M α) (n : ℕ) [NeZero n] : EProg K RR M Bool := do
  let Z ← coin (PMF.uniformOfFintype (Outs S u))
  let η ← coin (PMF.uniformOfFintype (Eta S u))
  let k ← coin (PMF.uniformOfFintype (Fin n))
  let o ← pre2 K Z η G i B k
  syms K (test2 i o.1 o.2)

variable [∀ q, Nonempty (RR q)]

/-- The experiment as a quantum program; an aborted read is a loss. -/
noncomputable def EProg.alg (c : EProg K RR M Bool) :
    Prog (R S RR) ((reg K M).left.withDb (RC S u) (reg K M).D.toRight) (Q S QR ⊕ S.SymQ)
      (SumR (R S RR) fun _ => S.P.F) Bool :=
  (fun o => o.any (·.1)) <$> CProg.run (c.simE compile₁ [])

end Sylvanite.Suite.QPrf
