import Gyre.Party.Statement.Progress
import Refine.Gyre.Statement.Coordinator
import Refine.Gyre.Statement.Game
/-! # An honest run of the code

The run of `Gyre.Party.Statement.Progress`, played with the translated calls. A call that fails ends the run with no result. The
claims on progress then hold of the code.

The host is written here and is not the crate's. It asks for a new share after each delivery, as a caller that holds none, and it
starts under a new book for the task's record, which it does not read. Approvals are local and name the record of the member's task, and a run signs one message. Parties that are absent send no
hello, and all others answer on time. A newcomer holds no share under its link seed. The counts 27 and 23 are caps, and the four
rounds of a resharing are exact. No claim gives the chance of an outcome, and none says
what a caller takes in a key generation that fails. -/
noncomputable section
namespace Refine.Gyre.Run
open Aeneas Aeneas.Std Classical Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit

/-- The coordinator, the members, and the share that each caller has taken. -/
structure Net where (c : coordinator.Coordinator) (xs : ℕ → member.Member) (disk : ℕ → Option task.Share)
/-- Identities and seeds as the specification reads them. -/
def ids (me : ℕ → task.Identity) (i : ℕ) : Party.Identity := identity (me i) []
def seeds (s : ℕ → Array U8 64#usize) (i : ℕ) : Bytes := bytes (s i).val
variable [Ext] (me : ℕ → task.Identity)
/-- A delivery: the caller takes a new share, and then replies with its certificate. -/
def deliver (id : task.Identity) (x : member.Member) (b : Slice U8) : Result (Option (alloc.vec.Vec U8) × member.Member × Option task.Share) := do
  let (r, x) ← member.Member.step x (some id) b
  let (s, x) ← online.Member.take_share x .Nothing
  .ok (s.elim (match r with | .Ok v => some v | .Err _ => none) (some ·.2), x, s.map (·.1))
/-- One round: all deliveries, and the coordinator's call on the replies. -/
def round (s : Net) : Option (coordinator.Event × Net) := do
  let out ← got (coordinator.Coordinator.outgoing s.c)
  let go (i : ℕ) := (out.val.find? (·.1.val = i)).bind fun a => got (deliver (me i) (s.xs i) a.2.deref)
  guard (∀ a ∈ out.val, (go a.1.val).isSome)
  let replies ← pick fun v : alloc.vec.Vec _ => v.val = out.val.map fun a => (a.1, (go a.1.val).bind (·.1))
  let (e, c) ← got (coordinator.Coordinator.incoming s.c replies)
  some (e, ⟨c, fun i => ((go i).map (·.2.1)).getD (s.xs i), fun i => (go i).bind (·.2.2) <|> s.disk i⟩)
/-- Rounds up to an event other than `Continue`, or up to `n` rounds. -/
def drive : ℕ → Net → Option (coordinator.Event × Net)
  | 0, s => some (.Continue, s)
  | n + 1, s => (round me s).bind fun | (.Continue, s) => drive n s | r => some r
/-- The parties `here` join, and the coordinator lists them under a new book. -/
def start (task : task.Task) (link fresh : ℕ → Array U8 64#usize) (held : ℕ → Option gyre.task.Share) (here : List ℕ) : Option Net := do
  let all := Party.upTo task.committee.keys.val.length
  let y (i : ℕ) := if i ∉ here then none else
    (pick fun u : U32 => u.val = i).bind fun u => (got (member.Member.join (me i) task u (link i) (heldAs (held i)) (fresh i))).join
  let record ← got (gyre.task.Committee.name task.committee)
  let book ← got (coordinator.Book.new record task.committee.keys.len task.committee.f)
  let hellos ← pick fun h : Slice _ => h.val = all.map fun i => (y i).map (·.2)
  let c ← (got (coordinator.Coordinator.new task book hellos)).join
  match ← here.mapM y with
  | [] => none
  | a :: _ => some ⟨c, fun i => ((y i).getD a).1, fun _ => none⟩
/-- All callers approve a message, and the coordinator is asked to sign it. -/
def ask (s : Net) (ctx m : Slice U8) : Option (Bool × Net) := do
  let M ← (got (online.request ctx m)).join
  let (ok, c) ← got (conduct.Coordinator.sign s.c M.deref (.new _) (.new _))
  guard (∀ i, (got (approveOwn (s.xs i) ctx m)).isSome)
  some (ok, ⟨c, fun i => ((got (approveOwn (s.xs i) ctx m)).map (·.2)).getD (s.xs i), s.disk⟩)

variable (O : Party.Oracles) (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq)))
/-- Each run of the specification that ends is the run of the code, event by event, if each share holds its party's link seed and
the identities stay those of the start. -/
structure Follows (Tied : (ℕ → task.Identity) → Net → Party.Lead → (ℕ → Party.Member) → Prop) : Prop where
  start : ∀ me task x link fresh held h here c xs, TaskIs task x → (∀ i ∈ here, Option.Rel ShareIs (held i) (h i)) →
    (∀ i ∈ here, ∀ s ∈ h i, s.link = seeds link i) → Party.start O x (ids me) (seeds link) (seeds fresh) h here = some (c, xs) →
    ∃ s ∈ start me task link fresh held here, Tied me s c xs
  drive : ∀ me n s c xs, Tied me s c xs → let r := Party.drive O H E Ends dec assemble (ids me) n c xs
    r.1 ≠ .next → ∃ y ∈ drive me n s, EventIs y.1 r.1 ∧ Tied me y.2 r.2.1 r.2.2
  ask : ∀ me s c xs (ctx m : Slice U8), Tied me s c xs → c.Roomy → ctx.val.length ≤ 255 → m.val.length < 2 ^ 31 →
    let r := c.sign O (Party.formatted (bytes ctx.val) (bytes m.val)) [] []
    ∃ y ∈ ask s ctx m, y.1 = r.1 ∧ Tied me y.2 r.2 fun i => (xs i).approve O (bytes ctx.val) (bytes m.val)
  shares : ∀ me s c xs i, Tied me s c xs → ∀ h ∈ (xs i).stored, ∃ a ∈ s.disk i, ShareIs a h.1
  gifts : ∀ me s c xs, Tied me s c xs → 2 * c.batch.f < c.gifts.length →
    (∃ g ∈ got (conduct.Coordinator.gifts s.c), deliveries g = c.parcels) ∧
    ∀ receipts : Slice (alloc.vec.Vec U8), (receipts.val.map (·.val.length)).sum < 2 ^ 40 →
      ∃ p ∈ (got (conduct.Coordinator.erasure_proof s.c receipts)).join, bytes p.val = c.erasure (receipts.val.map (bytes ·.val))
/-- **Runs.** The code follows the specification, at a decoder of the claim on the coordinator, which keeps lists with no error. -/
def Runs : Prop := ∃ dec, Party.Keeps dec ∧ (∃ R, Leads O dec R) ∧ ∃ Tied, Follows O dec Tied
/-- **Key generation** by the code, as `Gyre.Party.Generates` says, for `T` or more parties that join. The specification names the batch
and its first view, which does not depend on the decoder. -/
def Generates : Prop := ∃ dec, ∀ me task x link fresh here, let id := ids me; let l := seeds link; let f := seeds fresh
  TaskIs task x → Party.Sound O → x.kind = .keygen → Party.Committed O x id l f here →
  ∃ c xs, Party.start O x id l f (fun _ => none) here = some (c, xs) ∧ c.batch.listed = here.take (x.who.T + x.who.f) ∧
    ∃ s ∈ start me task link fresh (fun _ => none) here, Party.Headed O x id l f c.batch → let τ := Party.clear O x l f c.batch
    Party.Zero O (Party.round O H E Ends dec assemble id c xs).2.1.view (Engine.keygen E τ) ∨ ∃ n ≤ 27, ∃ y ∈ drive me n s,
      match (keyPrepare fun t => τ (2944 + t)).run.2 with
      | none => EventIs y.1 .failed
      | some k => let (rho, t) := (keyFinish E k).run.2
        if Ends rho then ¬ EventIs y.1 .next ∧ ∃ g : Party.Sharing, g.rho = rho ∧ g.t = t ∧
          (∃ P : Fin 1280 → Polynomial Fq, (∀ j, (P j).natDegree ≤ x.who.f ∧ (P j).eval 0 = k.s1 j) ∧ ∀ i ∈ c.batch.listed,
            ∃ a ∈ y.2.disk i, ShareIs a ⟨g, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), l i⟩) ∧
          ((∀ i ∈ c.batch.listed, Party.Works O x id l f i "gyre/certificate"
            (O.digest 6 (x.name O ++ (PK.of (rho, E rho) t).encode ++ g.name))) → ∃ rs, EventIs y.1 (.key g c.batch.listed rs))
        else EventIs y.1 .failed
/-- **Signing** by the code, as `Gyre.Party.Signs` says, for `T` or more parties that join with their shares. Assemble gives a signature
that Verify_internal of FIPS 204 accepts on the formatted message, if SampleInBall ends on its `c~` within the code's 256 bytes. -/
def Signs : Prop := ∃ dec, ∀ me task x link fresh held here (g : Party.Sharing) κ k (P : Fin 1280 → Polynomial Fq) (ctx m : Slice U8),
  let id := ids me; let l := seeds link; let f := seeds fresh
  let h (i : ℕ) : Option Party.Share := some ⟨g, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), l i⟩
  TaskIs task x → Party.Sound O → x.kind = .sign → x.sharing = some g → Party.Committed O x id l f here →
  (∀ i ∈ here, Option.Rel ShareIs (held i) (h i)) → ctx.val.length ≤ 255 → m.val.length < 2 ^ 31 →
  (keyPrepare κ).run.2 = some k → (keyFinish E k).run.2 = (g.rho, g.t) → (∀ j, (P j).natDegree ≤ x.who.f ∧ (P j).eval 0 = k.s1 j) →
  ∃ c xs, Party.start O x id l f h here = some (c, xs) ∧ c.batch.listed = here.take (x.who.T + x.who.f) ∧
    ∃ s ∈ start me task link fresh held here, Party.Headed O x id l f c.batch →
    let τ := Party.clear O x l f c.batch; let M := Party.formatted (bytes ctx.val) (bytes m.val); let pk := PK.of (g.rho, E g.rho) g.t
    let rs := (List.range x.attempts).filterMap fun b => (x.suite.prepare (E g.rho) fun i => τ (2944 + x.suite.len * b + i)).run.2
    Party.Zero O (Party.round O H E Ends dec assemble id c xs).2.1.view
      (Engine.sign x.suite H (g.rho, E g.rho) g.t k.s1 (x.atOnce - 1) x.attempts τ) ∨ ∃ n ≤ 23, ∃ y ∈ drive me n s,
      EventIs y.1 .ready ∧ ∃ z ∈ ask y.2 ctx m, (z.1 = true ↔ rs ≠ []) ∧ (rs ≠ [] → ∃ n' ≤ 3 * rs.length + 2, ∃ e ∈ drive me n' z.2,
        match rs.findSome? (Party.signed H E x.suite g k.s1 M) with
        | none => EventIs e.1 (.exhausted rs.length)
        | some (σ, w1) => Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk M σ) = 1 ∧
            (∃ t ≤ rs.length, EventIs e.1 ((assemble pk.encode σ.ct σ.z w1).elim .failed (.signature · t))) ∧
            ((Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∃ b ∈ assemble pk.encode σ.ct σ.z w1,
              Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk.encode M b = some true))
/-- **Resharing** by the code, as `Gyre.Party.Reshares` says. The specification names the batch, its views and the texts that are signed. -/
def Reshares : Prop := ∃ dec, ∀ me task x link fresh held here (g : Party.Sharing) next (P : Fin 1280 → Polynomial Fq),
  let id := ids me; let l := seeds link; let f := seeds fresh
  let old (i : ℕ) : Option Party.Share := some ⟨g, x.who.name O, i, x.wide, fun t => (P t).eval (i : Fq), l i⟩
  TaskIs task x → Party.Sound O → x.kind = .reshare → x.sharing = some g → x.target = some next → Party.Committed O x id l f here →
  (∀ i ∈ here, Option.Rel ShareIs (held i) (old i)) → (∀ t, (P t).natDegree ≤ x.who.f) →
  (∀ i ∈ here, ∀ j ∈ next.all, ∃ a ∈ Party.linkTo O (l i) (next.linkKey j), a.1.length = Party.kemBytes) →
  ∃ c xs, Party.start O x id l f old here = some (c, xs) ∧ c.batch.listed = here.take (x.who.T + x.who.f) ∧
    ∃ s ∈ start me task link fresh held here, Party.Headed O x id l f c.batch → let y := Party.drive O H E Ends dec assemble id 3 c xs
    (∀ i ∈ c.batch.listed, Party.Works O x id l f i "gyre/given" (O.digest 22 (x.name O ++ c.batch.sid ++ y.2.1.view ++
      Party.cut (Party.said O H E Ends id y.2.1 y.2.2 i) 1 (64 * next.keys.length)))) →
    let new := Party.made O c.batch.sid (Party.drive O H E Ends dec assemble id 4 c xs).2.1.view g.rho g.t
    let what := O.digest 25 (new.name ++ next.name O)
    ∃ e ∈ drive me 4 s, EventIs e.1 .gifts ∧ ∃ out ∈ got (conduct.Coordinator.gifts e.2.c), out.val.map (·.1.val) = next.all ∧
      (∃ Q : Fin 1280 → Polynomial Fq, (∀ t, Q t = Party.handed P next.f (Party.clear O x l f c.batch) t ∧ (Q t).natDegree ≤ next.f ∧ (Q t).eval 0 = (P t).eval 0) ∧
        ∀ a ∈ out.val, ∀ you key hedge, let j := a.1.val; let id' := identity you (bytes hedge.val); let l' := bytes key.val
          next.keys.getD (j - 1) [] = id'.vk → O.kemKey (O.linkKemSeed l') = next.linkKey j →
          (∀ i ∈ c.batch.listed, ∀ k ∈ Party.linkTo O (l i) (next.linkKey j), O.decapsulate (O.linkKemSeed l') k.1 = some k.2) →
          ∃ b, got (newcomer.receive you task a.1 key .Nothing a.2.deref hedge) = some (.Ok b) ∧
            ShareIs b.1 ⟨new, next.name O, j, x.wide, fun t => (Q t).eval (j : Fq), l'⟩ ∧ bytes b.2.val = id'.sign O "gyre/stored" what) ∧
      ∀ receipts : Slice (alloc.vec.Vec U8),
        List.Forall₂ (fun j σ => next.signed O j "gyre/stored" what (bytes σ.val) ∧ σ.val.length = Party.sigBytes) next.all receipts.val →
        ∃ p ∈ (got (conduct.Coordinator.erasure_proof e.2.c receipts)).join, ∀ i a, (∃ h ∈ old i, ShareIs a h) →
          got (newcomer.may_erase a task p.deref) = some true
end Refine.Gyre.Run
