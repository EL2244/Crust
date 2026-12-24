import Refine.RimeEarned.Statement.Signer
import Rust.RimeEarnedSession.Funs
/-! # The claims on the calls of a session

Each claim says that the call returns on all incoming bytes, so it neither panics nor overflows, and it fixes the whole result: the
bytes of the reply, the next state, the process with its credits, and the kind of a refusal. Requests of Reveal and Respond and
the message have under 2^31 bytes, since a word may have 32 bits. Files, processes and states have
private fields, so a caller knows them by their calls alone, and the claims say that relations exist which the first calls set up
and each step keeps. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped
open Fips204 (Bytes)
namespace Refine.RimeEarned
open RimeCappedLevers (Rate)
variable [rime_earned.Ext] (φ : Fns)

/-! ## Rows, groups, heads and files -/
structure RowClaims : Prop where
  find : ∀ n, params.Row.find n ⦃ (Option.Rel IsRow · (Row.find n.val)) ⦄
  row : ∀ x ρ, IsRow x ρ → params.Row.impl.number x ⦃ (·.val = ρ.number) ⦄ ∧ params.Row.impl.kind x ⦃ (kind · = ρ.kind) ⦄ ∧
    params.Row.format x ⦃ (Mldsa.par · = ρ.P) ⦄ ∧ params.Row.parties x ⦃ (·.val = ρ.N) ⦄ ∧ params.Row.threshold x ⦃ (·.val = ρ.T) ⦄ ∧
    params.Row.attempts x ⦃ (·.val = ρ.K) ⦄ ∧ params.Row.impl.price x ⦃ (·.val = ρ.D) ⦄ ∧ params.Row.impl.ceiling x ⦃ (·.val = ρ.C) ⦄ ∧
    params.Row.samples x ⦃ (·.val = ρ.nc) ⦄ ∧ params.Row.first_party x ⦃ (·.val = ρ.base) ⦄ ∧
    params.Row.everyone x ⦃ (·.val = 2 ^ ρ.N - 1) ⦄ ∧ params.Row.digest x ⦃ (bytes ·.val = ρ.digest φ) ⦄
  clone : ∀ x, params.Row.Insts.CoreCloneClone.clone x ⦃ (· = x) ⦄
  group : ∀ x g, IsGroup x g → group.Group.public_key x ⦃ (bytes ·.val = g.pk) ⦄ ∧ group.Group.impl.gid x ⦃ (bytes ·.val = g.gid) ⦄ ∧
    group.Group.description_id x ⦃ (bytes ·.val = g.did) ⦄ ∧ group.Group.impl.row x ⦃ (IsRow · g.ρ) ⦄
  signer : ∀ x a, IsSigner x a → signer.Signer.group x ⦃ (IsGroup · a.g) ⦄ ∧ signer.Signer.party x ⦃ (·.val = a.i) ⦄
/-- A file with the name of a key was installed under a key of its format. -/
def File.Fits (F : File) (gid : Bytes) (ρ : Row) : Prop := F.gid = gid → F.k = ρ.k
structure FileClaims (B : file.File → File → Prop) : Prop where
  head : ∀ b : Slice U8, wire.head b ⦃ r => r.map (fun x => (x.1.val, bytes x.2.val)) = head (bytes b.val) ⦄
  handle : ∀ b : Slice U8, wire.handle_named b ⦃ r => r.map (bytes ·.val) = handleNamed (bytes b.val) ⦄
  named : ∀ b : Slice U8, wire.file_named b ⦃ r => r.map (bytes ·.val) = fileNamed (bytes b.val) ⦄
  set : ∀ x ρ (b : Slice U8), IsRow x ρ → wire.set_named x b ⦃ r => r.map (·.val) = setNamed ρ (bytes b.val) ⦄
  message : ∀ x ρ (b : Slice U8), IsRow x ρ →
    wire.message_named x b ⦃ r => r.map (fun y => (bytes y.1.val, bytes y.2.val)) = messageNamed ρ (bytes b.val) ⦄
  install : ∀ x g (b : Slice U8), IsGroup x g → file.File.install x b ⦃ (Gives B · (install φ g (bytes b.val))) ⦄
  names : ∀ f F, B f F → file.File.name f ⦃ (bytes ·.val = F.fd) ⦄ ∧ file.File.impl.gid f ⦃ (bytes ·.val = F.gid) ⦄
  rate : ∀ x g f F seed, IsGroup x g → B f F → F.Fits g.gid g.ρ →
    file.File.rate f x seed ⦃ (Gives (fun r z => z = ⟨r.hints.val, r.squares.val, r.largest.val, r.most.val, r.turns⟩) · (F.rate φ g (bytes seed.val))) ⦄
  passes : file.FILE_BYTES.val = 619072 ∧
    ∀ r, file.Rate.passes r ⦃ b => b = true ↔ Rate.Passes ⟨r.hints.val, r.squares.val, r.largest.val, r.most.val, r.turns⟩ ⦄

/-! ## The process -/
/-- Admit and TakeUp find fewer than 2^30 accounts and keys. -/
structure ProcessClaims (M : process.Process → Process → Prop) : Prop where
  new : ∀ machine label, process.Process.new machine label ⦃ (M · (.new (bytes machine.val) (bytes label.val))) ⦄
  «admit» : ∀ y p account, M y p → p.accounts.length < 2 ^ 30 → process.Process.admit y account ⦃ (M · (p.admit (bytes account.val))) ⦄
  takeUp : ∀ y p x a (date : U64), M y p → IsSigner x a → p.keys.length < 2 ^ 30 →
    process.Process.take_up y x date ⦃ b y' => b = (p.takeUp a date.val).1 ∧ M y' (p.takeUp a date.val).2 ⦄
  shows : ∀ y p gid, M y p → process.Process.signer y gid ⦃ (Option.Rel IsSigner · ((p.key (bytes gid.val)).map (·.a))) ⦄ ∧
    process.Process.group y gid ⦃ (Option.Rel IsGroup · ((p.key (bytes gid.val)).map (·.a.g))) ⦄ ∧
    ∀ account, process.Process.credit y gid account ⦃ (·.val = p.credit (bytes gid.val) (bytes account.val)) ⦄

/-! ## A party in a session -/
structure States where
  (file : file.File → File → Prop) (proc : process.Process → Process → Prop)
  (committed : session.Committed → Committed → Prop) (opened : session.Opened → Opened → Prop)
  (refined : session.Refined → Refined → Prop) (revealed : session.Revealed → Revealed → Prop)
  (flagged : session.Flagged → Flagged → Prop)
/-- The call on the state u ends as the step says. A state that stays is u itself. -/
def Ends {σ α β : Type} (P : α → β → Prop) (u : σ) : core.result.Result (α × alloc.vec.Vec U8) (session.Stop σ) → Step β → Prop
  | .Ok x, .next y b => P x.1 y ∧ Same x.2 b
  | .Err (.Stranger u'), .stranger => u' = u
  | .Err (.Wait u' v), .wait b => u' = u ∧ Same v b
  | .Err (.Ended e), .ended w => why e = w
  | _, _ => False
/-- A state with the name and the seat of a key that the process holds was made under the row of this key. -/
def Fit (p : Process) (n : Name) : Prop := ∀ x ∈ p.key n.gid, n.seat = p.seat x → x.a.g.ρ = n.ρ
/-- Refine, Reveal and Sign read the process and cannot change it. -/
structure PartyClaims (S : States) (y : process.Process) (p : Process) (account : Array U8 32#usize) : Prop where
  commit : ∀ fresh (b : Slice U8), session.Process.commit y account fresh b ⦃ r y' =>
    let s := commit φ p (bytes account.val) (bytes fresh.val) (bytes b.val); Gives (Sends S.committed) r s.1 ∧ S.proc y' s.2 ⦄
  «open» : ∀ u d f F (set : U64) (b : Slice U8), S.committed u d → S.file f F → Fit p d.owner →
    session.Committed.open u y account f set b ⦃ r y' =>
      let s := d.open φ p (bytes account.val) F set.val (bytes b.val); Ends S.opened u r s.1 ∧ S.proc y' s.2 ⦄
  refine : ∀ u d f F (b : Slice U8), S.opened u d → S.file f F → Fit p d.owner → F.Fits d.owner.gid d.owner.ρ →
    session.Opened.refine u y account f b ⦃ (Ends S.refined u · (d.refine φ p (bytes account.val) F (bytes b.val)).1) ⦄
  reveal : ∀ u d gid (ctx msg b : Slice U8), S.refined u d → Fit p d.owner → b.length < 2 ^ 31 →
    session.Refined.reveal u y account gid ctx msg b ⦃ (Ends S.revealed u ·
      (d.reveal φ p (bytes account.val) (bytes gid.val) (bytes ctx.val) (bytes msg.val) (bytes b.val)).1) ⦄
  sign : ∀ u d (b : Slice U8), S.revealed u d → Fit p d.owner →
    session.Revealed.sign u y account b ⦃ (Ends S.flagged u · (d.sign φ p (bytes account.val) (bytes b.val)).1) ⦄
  respond : ∀ u d (b : Slice U8), S.flagged u d → Fit p d.owner → b.length < 2 ^ 31 → session.Flagged.respond u y account b ⦃ r y' =>
    let s := d.respond φ p (bytes account.val) (bytes b.val); Ends S.flagged u r s.1 ∧ S.proc y' s.2 ⦄
/-- The handle is cm, the account is that of the state, and Expire gives the state back to a stranger alone. -/
def Shows {σ : Type} (u : σ) (n : Name) (handle : Result (Array U8 64#usize)) (account : Result (Array U8 32#usize))
    (expire : Array U8 32#usize → Result (Option σ)) : Prop := handle ⦃ (bytes ·.val = n.cm) ⦄ ∧ account ⦃ (bytes ·.val = n.account) ⦄ ∧
  ∀ c, expire c ⦃ (· = if bytes c.val = n.account then none else some u) ⦄
structure EndClaims (S : States) : Prop where
  committed : ∀ u d, S.committed u d → Shows u d.owner u.handle u.account u.expire
  opened : ∀ u d, S.opened u d → Shows u d.owner u.handle u.account u.expire ∧ session.Opened.file u ⦃ (bytes ·.val = d.fd) ⦄
  refined : ∀ u d, S.refined u d → Shows u d.owner u.handle u.account u.expire ∧ session.Refined.signers u ⦃ (·.val = d.set) ⦄
  revealed : ∀ u d, S.revealed u d → Shows u d.owner u.handle u.account u.expire
  flagged : ∀ u d, S.flagged u d → Shows u d.owner u.handle u.account u.expire

/-! ## The coordinator -/
/-- A session and the request to each signer. -/
def Asks (D : coordinator.Session → Desk → Prop) (x : coordinator.Session × alloc.vec.Vec (alloc.vec.Vec U8))
    (y : Desk × List Bytes) : Prop := D x.1 y.1 ∧ owned x.2.val = y.2
def answer : coordinator.Answer → Answer | .Signed sig => .signed (bytes sig.val) | .Failed => .failed | .Waiting l => .waiting (nats l.val)
structure DeskClaims (y : coordinator.Coordinator) (g : Group) (F : File) (D : coordinator.Session → Desk → Prop) : Prop where
  refill : coordinator.Coordinator.refill y ⦃ (·.val = g.refill) ⦄
  begin : ∀ (set : U64) fresh,
    coordinator.Coordinator.begin y set fresh ⦃ (Gives (Asks D) · (Desk.begin φ g F set.val (bytes fresh.val))) ⦄
  shows : ∀ x t, D x t → coordinator.Session.in_play x ⦃ (·.val = (t.playing g).count true) ⦄ ∧
    coordinator.Session.impl.signers x ⦃ (nats ·.val = g.ρ.members t.set) ⦄ ∧
    (∀ a, coordinator.Session.handle x a ⦃ r => r.map (bytes ·.val) = t.handle a.val ⦄) ∧
    ∀ a (b : Slice U8), coordinator.Session.answers x a b ⦃ r => r = true ↔ t.Answers a.val (bytes b.val) ⦄
  committed : ∀ x t v, D x t → coordinator.Session.committed x y v ⦃ (Gives (Asks D) · (t.committed φ g (owned v.val))) ⦄
  opened : ∀ x t v, D x t → coordinator.Session.opened x y v ⦃ (Gives (Asks D) · (t.opened φ g F (owned v.val))) ⦄
  refined : ∀ x t v, D x t → coordinator.Session.refined x y v ⦃ (Gives D · (t.refined g (owned v.val))) ⦄
  reveal : ∀ x t (ctx msg : Slice U8), D x t → msg.length < 2 ^ 31 →
    coordinator.Session.reveal x y ctx msg ⦃ (Gives (Asks D) · (t.reveal φ g (bytes ctx.val) (bytes msg.val))) ⦄
  revealed : ∀ x t v, D x t → coordinator.Session.revealed x y v ⦃ (Gives (Asks D) · (t.revealed φ g (owned v.val))) ⦄
  flagged : ∀ x t v, D x t → coordinator.Session.flagged x y v ⦃ (Gives D · (t.flagged g (owned v.val))) ⦄
  ask : ∀ x t, D x t → coordinator.Session.ask x y ⦃ (Option.Rel (Asks D) · (t.ask φ g)) ⦄
  responded : ∀ x t v, D x t → coordinator.Session.responded x y v
    ⦃ (Gives (fun r z => D r.1 z.1 ∧ answer r.2 = z.2) · (t.responded φ g (owned v.val))) ⦄
  again : ∀ x t, D x t → coordinator.Session.again x y ⦃ (Gives (Asks D) · t.again) ⦄
  /-- A session bears the name of its file, and one with another name is refused. -/
  named : ∀ x t, D x t → bytes x.fd.val = F.fd
  foreign : ∀ (x : coordinator.Session) v ctx msg, bytes x.fd.val ≠ F.fd → x.committed y v = ok (.Err .Refused) ∧
    x.opened y v = ok (.Err .Refused) ∧ x.refined y v = ok (.Err .Refused) ∧ x.reveal y ctx msg = ok (.Err .Refused) ∧
    x.revealed y v = ok (.Err .Refused) ∧ x.flagged y v = ok (.Err .Refused) ∧ x.ask y = ok none ∧
    x.responded y v = ok (.Err .Refused) ∧ x.again y = ok (.Err .Refused)
/-- The coordinator takes a file of its key alone, and shows its group and its file. A session can go on under each coordinator
of the same group and file. -/
def NewClaims (B : file.File → File → Prop) (D : Group → File → coordinator.Session → Desk → Prop) : Prop :=
  ∀ x g f F, IsGroup x g → B f F → F.Fits g.gid g.ρ → coordinator.Coordinator.new x f ⦃ (Gives (fun y _ =>
    coordinator.Coordinator.group y ⦃ (IsGroup · g) ⦄ ∧ coordinator.Coordinator.impl.file y ⦃ (B · F) ⦄ ∧ DeskClaims φ y g F (D g F)) ·
      (need (F.gid = g.gid) .refused)) ⦄
end Refine.RimeEarned
