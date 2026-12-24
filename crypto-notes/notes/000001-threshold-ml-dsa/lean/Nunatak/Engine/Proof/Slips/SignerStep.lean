import Nunatak.Engine.Proof.Slips.SignerShift
/-! # The engine's steps over fixed tables

The steps that read seeds, in closed form, when the seeds and the weights are fixed tables. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {α : Type}

/-- The name at which a read for a request finds the seed of the name `s'`: itself if it is an old name, else the request's. -/
def pick (rq : Request) (sd s' : Sid) : Sid := if s' ∈ rq.plan.old.map (·.1) then s' else sd
theorem pick_self (rq : Request) (sd : Sid) : pick rq sd sd = sd := ite_self _
/-- The seeds of each piece that a read for a request gives. -/
def fam (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) : Family F M :=
  fun K s' => v (rq.plan.roles (lacking K)) (pick rq sd s')
theorem fam_self (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) (K : Piece) :
    fam v rq sd K sd = v (rq.plan.roles (lacking K)) sd := by rw [fam, pick_self]
variable (c : Corruption)
/-- The notes of a read for a request. -/
def notes (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) (st : RandState F M) : RandState F M :=
  let n (K : Piece) := note c (rq.plan.roles (lacking K)) (some rq) sd (v (rq.plan.roles (lacking K)) sd)
  n 2 (n 1 (n 0 st))
/-- The engine's state after a read for a request. -/
def readZ (v : Party → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) : RState F M :=
  (z.known c rq sd (fam v rq sd)).keyCheck (notes c v rq sd st).hiddenKeys
/-- A program of the engine's oracles as a program of the world and those oracles. -/
def lift (W : World) (p : Ask F M α) : HostProg (F := F) (M := M) W α := p.via fun y => call (Sum.inr y)

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (v : Party → Sid → Seed F M) (Wt : Wts F)
theorem run_eager (p : Ask F M α) (st : RandState F M) :
    (eagerHook c W a s piece v Wt).run p st = (·, st) <$> lift W (p.via (subW Wt)) := by
  refine (serve_still (fun y => oraW W Wt (.inr y)) p st).trans (congrArg _ ?_)
  rw [lift, via_via]
  refine congrArg p.via (funext fun y => ?_)
  cases y <;> rfl
theorem fetch_eager (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    (eagerHook c W a s piece v Wt).fetch p rq sd st = pure (fun s' => v p (pick rq sd s'), note c p (some rq) sd (v p sd) st) := by
  have key : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (st : RandState F M),
      l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) (x : Sid × Fin cap) => do
        let (w, s) ← (eagerHook c W a s piece v Wt).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, w)], s)) (acc, st) = pure (acc ++ l.map fun x => (x.1, v p x.1), st) := fun l => by
    induction l with
    | nil => intro acc st; simp
    | cons x l ih =>
      intro acc st
      have e : note c p none x.1 (v p x.1) st = st := ite_self _
      rw [List.foldlM_cons]
      refine (ih _ _).trans ?_
      rw [e, List.append_assoc]; rfl
  unfold Hook.fetch
  refine (seq_congr (key _ _ _) fun _ => rfl).trans ?_
  rw [pure_bind]
  dsimp only
  refine congrArg (fun f => pure (f, _)) (funext fun s' => ?_)
  by_cases e : s' = sd
  · rw [if_pos e, e, pick_self]
  rw [if_neg e, List.nil_append, pick]
  generalize rq.plan.old = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases k : x.1 = s'
    · simp [k]
    · simpa [k, Ne.symm k] using ih
theorem seedsZ_eager (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    (eagerHook c W a s piece v Wt).seedsZ c rq sd z st = pure (fam v rq sd, readZ c v rq sd z st, notes c v rq sd st) := by
  have e : ![fun s' => v (rq.plan.roles (lacking 0)) (pick rq sd s'), fun s' => v (rq.plan.roles (lacking 1)) (pick rq sd s'),
      fun s' => v (rq.plan.roles (lacking 2)) (pick rq sd s')] = fam v rq sd := by
    funext K; fin_cases K <;> rfl
  unfold Hook.seedsZ Hook.seeds
  simp only [fetch_eager, pure_bind, e]
  rfl

/-! ## A body -/
/-- The slips that the taking of a body notes. -/
def noted (A : Mat) (seed : Family F M) (rq : Request) (sd : Sid) (z : RState F M) (r : Run F M) (P : Part F M) (b : Body F)
    (x : Option (Option (Body F) × Bool) × RunState F M) : RState F M :=
  let I := Run.inputs F M A r rq sd seed
  ((z.slip .coin (x.1.isSome ∧ ¬ ∀ y ∈ b.coin,
      y.1 = shown ((seed (pieceOf I.other) sd).coins I.me) ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩)).slip
    .dealerRel (x.2.delivered ∧ falseDealerAt c A z seed rq sd { r with st := x.2 } P)).slip
    .signerRel (x.2.delivered ∧ falseSignerAt c A seed rq sd { r with st := x.2 })
/-- The run after it took a body or refused it. -/
def ran (r : Run F M) (st : RunState F M) : Run F M := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }
/-- What the engine answers and keeps once the run has taken the body or refused it. -/
def afterTake (seed : Family F M) (rq : Request) (sd : Sid) (z : RState F M) (es : RandState F M) (i : ℕ) (r : Run F M)
    (P : Part F M) (b : Body F) (x : Option (Option (Body F) × Bool) × RunState F M) :
    Option (Option (Body F) × Bool) × RState F M × RandState F M :=
  let I := Run.inputs F M a.2 r rq sd seed
  let z' := (noted c a.2 seed rq sd z r P b x).setRun i (ran r x.2)
  match x.1 with
  | none => (none, (if r.st.mine = [] then z' else z'.drop r.party r.plan, es))
  | some o =>
    let o := (o.1.map (z.seen c rq I), o.2)
    if x.2.delivered then
      let z' := z'.keep (ran r x.2) I
      if z'.ready c rq sd then
        (some o, (z'.join rq sd (records c a piece seed rq sd z' es.proto).2,
          { es with proto := (records c a piece seed rq sd z' es.proto).1 }))
      else (some o, (z', es))
    else (some o, (z', es))
theorem takeBody_eager {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} (hq : r.request F M = some rq) (hs : r.sid = some sd)
    (hp : r.st.part = some P) (hl : ¬ r.st.failed ∧ ¬ r.done) (z : RState F M) (i : ℕ) (b : Body F) (st : RandState F M) :
    z.takeBody (eagerHook c W a s piece v Wt) a.2 c piece i r b st =
      afterTake c a piece (fam v rq sd) rq sd (readZ c v rq sd z st) (notes c v rq sd st) i r P b <$>
        lift W (((Run.inputs F M a.2 r rq sd (fam v rq sd)).take P r.st b).via (subW Wt)) := by
  unfold RState.takeBody
  split
  swap
  · rename_i h; exact absurd hp (h rq sd P hq hs)
  rename_i rq' sd' P' hq' hs' hp'
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  rw [if_pos hl, seedsZ_eager, pure_bind]
  dsimp only
  rw [run_eager, bind_map_left, ← bind_pure_comp]
  refine seq_congr rfl fun ⟨out, st'⟩ => ?_
  unfold afterTake
  rcases out with _ | o
  · rfl
  · exact ite_pure (ite_pure rfl rfl) rfl
theorem takeBody_idle {r : Run F M} (h : ¬ ∃ rq sd P, r.request F M = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧
    ¬ r.st.failed ∧ ¬ r.done) (z : RState F M) (i : ℕ) (b : Body F) (st : RandState F M) :
    z.takeBody (eagerHook c W a s piece v Wt) a.2 c piece i r b st = pure (none, (z, st)) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hq hs hp
    exact if_neg fun k => h ⟨rq, sd, P, hq, hs, hp, k⟩
  · rfl

/-! ## The dealer's answer -/
/-- The dealer's answer once the request has its name. -/
def dealRest (rq : Request) (t₁ t₂ : B32) (sd : Sid) (z : RState F M) (st : RandState F M) :
    HostProg (F := F) (M := M) W (Option ((PartOne F M × B32) × (PartTwo F M × B32)) × RState F M × RandState F M) :=
  let z := readZ c v rq sd (z.named rq sd) st
  if t₁ = (fam v rq sd 0 sd).requestTag 0 ∧ t₂ = (fam v rq sd 1 sd).requestTag 1 then
    (fun out => (some out, ({ z with dealt := z.dealt ++ [(rq, sd, out)] }, notes c v rq sd st))) <$>
      lift W ((dealer a.2 rq sd (fam v rq sd 0) (fam v rq sd 1) (keyPieceAt piece rq.plan.roles 0)
        (keyPieceAt piece rq.plan.roles 1)).via (subW Wt))
  else pure (none, (z, notes c v rq sd st))
/-- The name of a request. -/
def nameOf (rq : Request) : HostProg (F := F) (M := M) W Sid := call (R := Two W.R (Call.Reply F M)) (Sum.inr (.sid rq))
theorem ora_sid (rq : Request) (st : RandState F M) :
    (eagerHook c W a s piece v Wt).ora (.inr (.sid rq)) st = (·, st) <$> nameOf (F := F) (M := M) W rq := rfl
theorem deal_eager (rq : Request) (t₁ t₂ : B32) (z : RState F M) (st : RandState F M) :
    engine (eagerHook c W a s piece v Wt) a.2 c piece (.inr (.deal rq t₁ t₂)) (z, st) =
      if ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok then nameOf W rq >>= fun sd => dealRest c W a piece v Wt rq t₁ t₂ sd z st
      else pure (none, (z, st)) := by
  refine ite_same Iff.rfl ?_ rfl
  refine (bind_map_left _ _ _).trans (seq_congr rfl fun sd => ?_)
  dsimp only
  rw [seedsZ_eager, pure_bind]
  refine ite_same Iff.rfl ?_ rfl
  rw [run_eager, bind_map_left, ← bind_pure_comp]

/-! ## A part -/
/-- A part as the signer reads it: just what the plan has. -/
def cutPart (rq : Request) : Part F M → Part F M | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
/-- What the MAC on a part reads. -/
def macIn : Part F M → MacIn F M | .inl p => .one p | .inr p => .two p
/-- The part with its pad taken off. -/
def unpad (rq : Request) (u : Seed F M) : Part F M → Part F M
  | .inl p => .inl ((p - u.padOne).restrict rq)
  | .inr p => .inr ((p - u.padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
/-- The honest dealer gave the part. -/
def Given (z : RState F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) : Prop :=
  ¬ c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧
    (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
/-- A run takes its part, once the seeds are read. -/
def partRest (seed : Family F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M)
    (st : RandState F M) : HostProg (F := F) (M := M) W (Option (Option (Body F) × Bool) × RState F M × RandState F M) := do
  let I := Run.inputs F M a.2 r rq sd seed
  let mac' ← lift W (ask' (.mac (I.seedD sd).linkMac (macIn x)))
  let z := z.slip .part (mac = mac' ∧ ¬ Given c z rq sd x mac)
  let P := unpad rq (I.seedD sd) x
  if mac = mac' ∧ (Part.tags F M P).isSome then do
    let gs ← lift W (I.digests P)
    if r.me = 0 then
      (fun y => (some (some (z.seen c rq I y.1), false), (z.setRun i { r with st := y.2, gs := some gs }, st))) <$>
        lift W ((I.send P { r.st with part := some P }).via (subW Wt))
    else pure (some (none, false), (z.setRun i { r with st := { r.st with part := some P }, gs := some gs }, st))
  else pure (none, (z.setRun i { r with st := { r.st with failed := true } }, st))
/-- The part has the form of the run's role. -/
def Fitting (r : Run F M) : Part F M → Prop | .inl _ => r.me = 0 | .inr _ => r.me = 1
theorem part_eager {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} (hr : z.runs[i]? = some r)
    (hq : r.request F M = some rq) (hs : r.sid = some sd) (x : Part F M) (mac : B32) (st : RandState F M) :
    engine (eagerHook c W a s piece v Wt) a.2 c piece (.inr (.part i x mac)) (z, st) =
      if r.st.part = none ∧ ¬ r.st.failed ∧ Fitting r x then
        partRest c W a Wt (fam v rq sd) i r rq sd (cutPart rq x) mac (readZ c v rq sd z st) (notes c v rq sd st)
      else pure (none, (z, st)) := by
  simp only [engine, hr]
  split
  swap
  · rename_i h; exact absurd hs (h rq sd hq)
  rename_i rq' sd' hq' hs'
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  cases x
  all_goals
    refine ite_same Iff.rfl ?_ rfl
    rw [seedsZ_eager, pure_bind]
    dsimp only
    rw [run_eager, bind_map_left]
    refine seq_congr rfl fun mac' => ite_same Iff.rfl ?_ rfl
    rw [run_eager, bind_map_left, via_digests]
    refine seq_congr rfl fun gs => ite_same (by simp) ?_ rfl
    rw [run_eager, bind_map_left, ← bind_pure_comp]
    rfl
theorem part_idle {z : RState F M} {i : ℕ} (h : ¬ ∃ r rq sd, z.runs[i]? = some r ∧ r.request F M = some rq ∧ r.sid = some sd)
    (x : Part F M) (mac : B32) (st : RandState F M) :
    engine (eagerHook c W a s piece v Wt) a.2 c piece (.inr (.part i x mac)) (z, st) = pure (none, (z, st)) := by
  simp only [engine]
  split
  · split
    · rename_i r hr _ _ rq sd hq hs
      exact absurd ⟨r, rq, sd, hr, hq, hs⟩ h
    · rfl
  · rfl
end Nunatak.Engine.Slips.Signer
