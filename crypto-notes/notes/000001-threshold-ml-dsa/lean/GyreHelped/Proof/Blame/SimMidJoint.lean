import GyreHelped.Proof.Blame.SimMidOver
import GyreHelped.Proof.Round
/-! # Public blame, simulation: the reduction's engine with each attempt's rows kept

`mEngine` is `simEngine` served by the wrapped game's parties. `jEngine` is the same engine with a record beside it: the
attempts whose wrapped attempt has not started, and the rows that each started one drew. Forgetting the record gives
`mEngine`'s run. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Send
variable {σ τ : Type} (Γ : Setting N)

/-- The last honest message of a row, from the opened sum `X`. -/
def lastMsg (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (X : Vec 6 Fq) :
    Vec 6 Fq × (Fin N → Tag r) :=
  let other (i : Fin N) : Msg N r := if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0
  (X - t.pub.handed row - ∑ i ∈ B.S.erase j, (other i).1,
    fun v => sumTag B t v row c X - ∑ i ∈ B.S.erase j, (other i).2.1 v)

/-- A message from its share and tag shares, with the tag that the coordinator expects. -/
def finishMsg (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ)
    (p : Vec 6 Fq × (Fin N → Tag r)) : Msg N r :=
  (p.1, fun v => if v ∈ B.S then p.2 v else 0, shareTag B t j row c p.1 fun v => if v ∈ B.S then p.2 v else 0)

/-- An honest message as the reduction sends it: uniform, or, if it is the last of its row, made from the sum that `opens`
gives. -/
def sendWith (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (opens : Plain (Vec 6 Fq × σ))
    (z : σ) : Plain (Msg N r × σ) :=
  if IsLast Γ B t j row then (fun v => (finishMsg B t j row c (lastMsg Γ B t j row c v.1), v.2)) <$> opens
  else (fun p => (finishMsg B t j row c p, z)) <$> sample (unif (Vec 6 Fq × (Fin N → Tag r)))

theorem kcall_sendWith {κ : τ → PMF σ} {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} {c : Fin 256 → ℤ}
    {opens : σ → Plain (Vec 6 Fq × σ)} {opens' : Plain (Vec 6 Fq × τ)} {e' : τ}
    (h : IsLast Γ B t j row → KCall κ opens opens' e') :
    KCall κ (fun e => sendWith Γ B t j row c (opens e) e) (sendWith Γ B t j row c opens' e') e' := by
  unfold KCall at h ⊢
  unfold sendWith
  by_cases hl : IsLast Γ B t j row
  · simp only [if_pos hl, LowerBounds.Exact.law_map]
    rw [← PMF.map_bind, h hl, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    rw [PMF.map_comp]; rfl
  · simp only [if_neg hl, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.bind_map]
    exact PMF.bind_comm _ _ fun e p => PMF.pure (finishMsg B t j row c p, e)

theorem hEngine_send (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r)
    (j : Fin N) (row : Row) (msg : Bytes) (c : Fin 256 → ℤ) (z : Hidden × Opened) :
    (hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id B t j row msg c z = sendWith Γ B t j row c
      (pure ((openRow Γ s₁ id t.d c (z.1 id) z.2 row id row).getD 0, z.1, openRow Γ s₁ id t.d c (z.1 id) z.2 row)) z := by
  unfold sendWith
  by_cases hl : IsLast Γ B t j row
  · simp only [hEngine, if_pos hl]; rfl
  · simp only [hEngine, if_neg hl]; rfl
end Send

section Engines
variable (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair)

/-- The wrapped game's parties, with the true answer under the key `s`. -/
def wHost : (x : (W H expandA).Q ⊕ prep.Ask) → prep.State → Plain (Below H expandA x × prep.State) :=
  prep.parties (Q := Empty) (R := fun _ => Unit) (fun y => call (R := (W H expandA).R) y) (LowerBounds.Exact.fixedHash H)
    (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s)

variable (Γ : Setting N) (held : Fin N → Vec 5 Fq)

/-- `simEngine` served by the wrapped game. -/
def mEngine : Engine Empty (fun _ => Unit) N r (Kept × prep.State) :=
  (simEngine H expandA Γ held).over (wHost H expandA a s) (hEngine Γ a.2 held 0).load

theorem simLoad_serve (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (w : prep.State) :
    ((simEngine H expandA Γ held).load S sg co).serve (wHost H expandA a s) w =
      (·, w) <$> (hEngine (Q := Empty) (R := fun _ => Unit) Γ a.2 held 0).load S sg co := rfl

/-- What the reduction learns of a row from the wrapped game, with the sum that it opens. -/
def mOpens (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (row : Row) (z : Kept × prep.State) :
    Plain (Vec 6 Fq × (Kept × prep.State)) :=
  (fun v => ((v.1.opened id row).getD 0, v)) <$> (learn H expandA Γ id d msg c z.1 row).serve (wHost H expandA a s) z.2

theorem mEngine_send (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (z : Kept × prep.State) :
    (mEngine H expandA a s Γ held).send id B t j row msg c z =
      sendWith Γ B t j row c (mOpens H expandA a s Γ id t.d msg c row z) z := by
  unfold sendWith mOpens mEngine
  rw [over_send]
  by_cases hl : IsLast Γ B t j row
  · have hl' : ∀ i ∈ B.S.erase j \ Γ.C, (t.sent i row).isSome := hl
    simp only [simEngine, if_pos hl, if_pos hl', serve_seq, serve_pure, pure_bind, bind_assoc,
      ← bind_pure_comp]
    rfl
  · have hl' : ¬ ∀ i ∈ B.S.erase j \ Γ.C, (t.sent i row).isSome := hl
    simp only [simEngine, if_neg hl, if_neg hl']
    rfl
end Engines


section Joint
variable (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair) (Γ : Setting N) (held : Fin N → Vec 5 Fq)

/-- The attempts whose wrapped attempt has not started, each with its opened value `D`. -/
abbrev Pending := List ((ℕ × ℕ) × Vec 6 Fq)
/-- The joint engine's state: the pending attempts and the rows drawn so far, beside the reduction's. -/
abbrev JState := (Pending × Hidden) × (Kept × prep.State)

/-- `μ` of a message, as the wrapped game computes it. -/
def wMu (msg : Bytes) : Bytes := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg

/-- What the reduction keeps after it prepares an attempt. -/
def kPrep (k : Kept) (id : ℕ × ℕ) : Kept := { k with nonces := k.nonces + 1, nonceOf := update k.nonceOf id k.nonces }
/-- The wrapped game's state after a new nonce. -/
def wPrep (w : prep.State) (d : Vec 6 Fq) : prep.State := { w with nonces := w.nonces ++ [⟨d, (), false, none⟩] }
/-- What the reduction keeps after it starts the wrapped attempt and reads `w₁`. -/
def kStart (k : Kept) (id : ℕ × ℕ) (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : Kept :=
  { k with
    attempts := k.attempts + 1, attemptOf := update k.attemptOf id k.attempts,
    opened := update k.opened id (update (k.opened id) .digits (some (digits d w1))) }
/-- The wrapped game's state after it starts an attempt on nonce `n` with the outcome `o`. -/
def wStart (w : prep.State) (n : ℕ) (rec : prep.NonceRec) (msg : Bytes) (o : Gyre.Online.Shown × Option Sig) : prep.State :=
  { w with
    nonces := w.nonces.set n { rec with last := some w.attempts.length },
    attempts := w.attempts ++ [⟨n, msg, o.1.1, o.1.2, o.2, false⟩],
    log := (msg, none) :: w.log }

/-- The public values of a new attempt, as the reduction draws them. -/
def simPub (B : Batch N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) : PMF (AttPub N r) :=
  (unif (Row → Vec 6 Fq)).bind fun Δ => (unif (Fin N → Row → Tag r)).bind fun g => (unif (Fin N → Row → Tag r)).map fun g₀ =>
    ⟨Δ, fun i => if i ∈ B.S then g i else 0, fun j => if j ∈ B.S \ Γ.C then g₀ j else (attPub B sg co 0).corr0 j⟩

theorem law_mPrepare (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (z : Kept × prep.State) : law ((mEngine H expandA a s Γ held).prepare id B d sg co z) =
      (simPub Γ B sg co).map (·, kPrep z.1 id, wPrep z.2 d) := by
  unfold mEngine
  rw [over_prepare]
  simp only [simEngine, serve_seq, serve_call, serve_sample, serve_pure, wHost, Wrapped.Prep.parties, bind_map_left,
    LowerBounds.Exact.law_map, LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, LowerBounds.Exact.law_pure, PMF.pure_bind,
    PMF.map_bind, PMF.pure_map, simPub, PMF.map_comp]
  rfl

/-- The first wrapped call of an attempt, with its draws kept: the attempt's rows are recorded and it leaves the pending
ones. -/
def jStart (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (z : JState) : Plain (Vec 6 Fq × JState) :=
  match z.2.2.nonces[z.2.1.nonceOf id]? with
  | some rec => if rec.spent then pure ((z.2.1.opened id .digits).getD 0, z) else do
      let e ← sample maskKey; let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16)))
      let o := tryOut H a.2 s rec.k (wMu H a s msg) e xi u
      pure (digits d o.1.1.1, (z.1.1.filter fun p => p.1 ≠ id, update z.1.2 id (drawnRows a.2 rec.k xi u e)),
        kStart z.2.1 id d o.1.1.1, wStart z.2.2 (z.2.1.nonceOf id) rec msg o)
  | none => pure ((z.2.1.opened id .digits).getD 0, z)

/-- What the joint engine learns of a row. -/
def jOpens (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (row : Row) (z : JState) :
    Plain (Vec 6 Fq × JState) :=
  if row = .digits then jStart H a s id d msg z
  else (fun v => (v.1, z.1, v.2)) <$> mOpens H expandA a s Γ id d msg c row z.2

/-- **The reduction's engine with the rows kept.** -/
def jEngine : Engine Empty (fun _ => Unit) N r JState where
  load := (hEngine Γ a.2 held 0).load
  prepare id B d sg co z :=
    (·, ((id, d) :: z.1.1, z.1.2), kPrep z.2.1 id, wPrep z.2.2 d) <$> sample (simPub Γ B sg co)
  send id B t j row msg c z := sendWith Γ B t j row c (jOpens H expandA a s Γ id t.d msg c row z) z
  accepts id row M z := z.2.1.opened id row = some M

theorem law_jStart (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (z : JState) :
    law (mOpens H expandA a s Γ id d msg c .digits z.2) = (law (jStart H a s id d msg z)).map fun v => (v.1, v.2.2) := by
  unfold mOpens jStart
  simp only [learn, serve_seq, serve_call, wHost, Wrapped.Prep.parties]
  split
  · rename_i rec hrec
    simp only [hrec]
    split
    · simp only [pure_bind, serve_pure, map_pure, LowerBounds.Exact.law_pure, PMF.pure_map]
    · have hd : digest (LowerBounds.Exact.fixedHash H) (PK.of a (image a.2 s)) msg = pure (wMu H a s msg) := rfl
      rw [hd]
      simp only [pure_bind, Wrapped.Prep.trueAnswer, law_attempt, bind_assoc, serve_pure, map_bind, map_pure,
        LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, LowerBounds.Exact.law_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind, PMF.pure_map, update_self, Option.getD_some]
      rfl
  · rename_i hrec
    simp only [hrec, pure_bind, serve_pure, map_pure, LowerBounds.Exact.law_pure, PMF.pure_map]

/-- **Forgetting the record of rows gives the reduction's calls.** -/
theorem callsOK_forget (st : State N r) (z : JState) :
    CallsOK Γ (mEngine H expandA a s Γ held) (jEngine H expandA a s Γ held) (fun z => PMF.pure z.2) st z := by
  have hsend : ∀ id (B : Batch N r) t j row msg c (z : JState), KCall (fun z : JState => PMF.pure z.2)
      (fun e => (mEngine H expandA a s Γ held).send id B t j row msg c e)
      ((jEngine H expandA a s Γ held).send id B t j row msg c z) z := fun id B t j row msg c z => by
    simp only [mEngine_send]
    refine kcall_sendWith Γ fun _ => ?_
    unfold KCall jOpens
    rw [PMF.pure_bind]
    split
    · rename_i h; subst h
      rw [law_jStart]; simp only [PMF.pure_map]; rfl
    · simp only [LowerBounds.Exact.law_map, PMF.bind_map, PMF.pure_map]
      exact (PMF.bind_pure _).symm
  refine ⟨fun _ _ _ => rfl, fun id row M e he => ?_, fun b B d sg co _ => ?_, fun _ _ _ _ _ _ _ _ _ => hsend ..,
    fun _ _ _ _ _ _ _ _ _ _ _ => hsend .., fun _ _ _ _ _ _ _ => hsend .., fun _ _ _ _ _ _ => hsend ..⟩
  · rw [PMF.mem_support_pure_iff] at he; subst he; exact Iff.rfl
  · unfold KCall
    rw [PMF.pure_bind, law_mPrepare]
    simp only [jEngine, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.bind_map, PMF.pure_map]
    rfl
end Joint

end GyreHelped.Blame
