import Refine.RimeSeeded.Statement.Keys
/-! # Sessions with keys from seeds

A signer's calls give the replies and states of the model's step on a link that holds the state, where the caps allow the
step. This is the step of the proof's inner game. The forgery game keeps states under handles, and Carries joins the two.
The accept test reads the share less its estimates, and the responses read the whole share. The model has no
coordinator, which the tie defines as for the masked form. -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link)
open Rime.Tie (Res Refuses Gives Matches Stops Each entry why key seed dig first Room listOf flagBytes responsesBytes firstFour sigBytes xof)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α : Type}

/-! ## Requests and reasons -/
def revealBytes (hd : Dig) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Bytes :=
  hd.bytes ++ le16 (setNo S.1) ++ members S.1 (cms ·) ++ wraps sum ++ .ofNat 256 ctx.length :: ctx ++ msg
def signBytes (hd : Dig) (S : SignerSet (G φ κ)) (sd : Fin ρ.n → Seed) : Bytes := hd.bytes ++ (listOf S.1).flatMap fun j => (sd j).bytes
def commitBytes (x : Dig × Wraps ρ × Dig) : Bytes := x.1.bytes ++ wraps x.2.1 ++ x.2.2.bytes
/-- The bytes are a Reveal request to party i. -/
def IsReveal (i : Fin ρ.n) (b : Bytes) : Req ρ (world φ κ) → Prop
  | .reveal hd S cms sum ctx msg => i ∈ S.1 ∧ ctx.length < 256 ∧ b = revealBytes hd S cms sum ctx msg
  | _ => False
/-- The state names another key or another party. -/
def Foreign (w : session.Owner) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop := dig w.gid ≠ g.gid ∨ w.i.val ≠ number a.i
/-- The application approved this signer set, context and message. -/
def Approves (s : U16) (c m : Slice U8) (S : SignerSet (G φ κ)) (ctx msg : Bytes) : Prop :=
  s.val = setNo S.1 ∧ bytes c.val = ctx ∧ bytes m.val = msg
variable (O : Oracles (ρ := ρ.toRow) φ κ)
/-- Why Sign refuses a request that decodes and names its handle: a seed that does not open, which the coordinator tests first, or else
the lack of any attempt with a pick. -/
def signBlame (gid : Dig) (c : Session ρ (world φ κ)) (sd : Fin ρ.n → Seed) : Why :=
  ((listOf c.S.1).find? fun j => decide ((hs O (.commit gid j (sd j))).1 ≠ c.commits j)).elim .refused
    fun _ => .coordinator

/-! ## The coordinator's values -/
section
/-- What the coordinator keeps of a session: the step that it took last, the signers with their handles, commitments and
padded cells, the context and message, the pads, two counts, and the attempts that it wants. -/
structure Desk (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  (stage : ℕ) (S : SignerSet (G φ κ)) (hd cm : Fin ρ.n → Dig) (sw : Fin ρ.n → Wraps ρ) (ctx msg : Bytes)
  (pad : Wraps ρ) (made passed : ℕ) (want : Fin ρ.K → Bool)
variable (g : Group (G φ κ)) (d : Desk φ κ)
def Desk.sum : Wraps ρ := ∑ j ∈ d.S.1, d.sw j
/-- FIPS 204's hash as the model reads it. -/
def hf (y : Bytes) : X (T φ κ) Out := call (Estimates.Repair.Ora.f y)
def Desk.mu : Bytes := value (oracle O) () (digest hf g.pk (format d.ctx d.msg))
/-- The opened sum of attempt k, and its pick. -/
def Desk.opened (k : Fin ρ.K) : Vec 6 Fq := Estimates.dec ρ.t (d.sum k - d.pad k)
def Desk.pick (k : Fin ρ.K) : Option Pick := value (oracle O) () (steer hf g.A g.key ρ.hidden (d.mu O g) (d.opened k))
/-- Combine on the pick x of attempt k and the sum z of the responses, moved by the attempt's offset. -/
def Desk.combined (k : Fin ρ.K) (x : Pick) (z : Vec 5 Fq) : Option Sig :=
  let C := cells g.A ρ.hidden (d.opened k)
  ((List.finRange 8).find? fun j => decide (x.point = d.mu O g ++ w1Encode (C.w1 j))).bind fun j =>
    combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)
/-- Its encoding, if FIPS 204's Verify accepts it within the bounds of the crate mldsa. -/
def Desk.signature (k : Fin ρ.K) (x : Pick) (z : Vec 5 Fq) : Option Bytes := ((d.combined O g k x z).map sigBytes).filter fun s =>
  Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode d.msg s d.ctx = some (some true)
/-- All signers answered attempt k. -/
def Desk.Every (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) (k : Fin ρ.K) : Prop := ∀ j ∈ d.S.1, (z j k).isSome
/-- The signature of the first attempt that all signers answered and that combines. -/
def Desk.first (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) : Option Bytes :=
  (List.finRange ρ.K).findSome? fun k => if d.Every z k then
    (d.pick O g k).bind fun x => d.signature O g k x (∑ j ∈ d.S.1, (z j k).getD 0) else none
/-- The model's verifier accepts what Combine gives on a pick, and hashes the point of this pick. FIPS 204's accepts it too, unless ExpandA exceeds the bound of mldsa.
No clause says that honest responses combine. -/
def Assembles : Prop := ∀ (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (O : Oracles (ρ := ρ.toRow) φ κ) (g : Group (G φ κ)) (d : Desk φ κ) k x z,
  g.A = O.matrix g.rho → d.ctx.length < 256 → d.pick O g k = some x →
    (∀ s ∈ d.combined O g k x z, value (oracle O) () (accepts hf 55 g.pk (format d.ctx d.msg) s) ∧
      let r := value (oracle O) () (recompute hf g.pk (format d.ctx d.msg) s); r.1 ++ w1Encode r.2.1 = x.point) ∧
    ((Fips204.expandA Fips204.ml65 (xof O) Refine.Mldsa.used g.rho.bytes).isSome →
      d.signature O g k x z = (d.combined O g k x z).map sigBytes)
end

/-- Relations between the states of the code and those of the model. A state after Commit is known by its handle and salt. -/
structure Links (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  offer : Group (G φ κ) → Held (G φ κ) → session.Offer → Dig → Prop
  committed : Group (G φ κ) → Held (G φ κ) → session.Committed → Dig × Key → Prop
  pending : Group (G φ κ) → Held (G φ κ) → session.Pending → Key → Req ρ (world φ κ) → Prop
  revealed : Group (G φ κ) → Held (G φ κ) → session.Revealed → Dig × Key → Session ρ (world φ κ) → Prop
  flagged : Group (G φ κ) → Held (G φ κ) → session.Flagged → Dig × Key → Flagged ρ (world φ κ) → Prop
  desk : Group (G φ κ) → coordinator.Session → Desk φ κ → Prop
variable [X : rime.Ext] (R : Links φ κ)

/-! ## A party in a session -/
/-- Sign on the state z under the handle and salt u, with the seeds sd: the accept bits after the bytes head, and the state
that waits for Respond. -/
def OnSeeds (g : Group (G φ κ)) (a : Held (G φ κ)) (u : Dig × Key) (z : Session ρ (world φ κ)) (sd : Fin ρ.n → Seed) (head : Bytes)
    (r : Res (session.Flagged × alloc.vec.Vec U8)) : Prop :=
  let y := step O g a () (.sign u.1 sd) ⟨none, some (u, .revealed z)⟩
  Matches r y.1 (signBlame O g.gid z sd) fun o f => bytes o.2.val = head ++ flagBytes f ∧
    ∃ e, y.2.1.other = some (u, .flagged e) ∧ R.flagged g a o.1 u e
structure Signs (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  offer : ∀ fresh, session.Signer.offer x fresh ⦃ o m =>
    ∃ hd ∈ (step O g a (seed fresh) .offer ⟨none, none⟩).1, bytes m.val = hd.bytes ∧ R.offer g a o hd ⦄
  commit : ∀ o hd b fresh, R.offer g a o hd → session.Signer.commit x o b fresh ⦃ r =>
    (b.length ≠ 96 → Refuses r (if b.length = 98 + 64 * ρ.t then .refused else .malformed)) ∧
    ∀ (hd' : Dig) (salt : Key), bytes b.val = hd'.bytes ++ salt.bytes → if hd' ≠ hd then Refuses r .refused else
      Matches r (step O g a (seed fresh) (.commit hd salt) ⟨hd, none⟩).1 .nobody fun z rep =>
        bytes z.2.2.val = commitBytes rep ∧ R.offer g a z.2.1 rep.2.2 ∧ R.committed g a z.1 (hd, salt) ⦄
  read : ∀ c u b, R.committed g a c u → session.Signer.read_reveal x c b ⦃ r =>
    ((∀ y : Req ρ (world φ κ), ¬ IsReveal a.i (bytes b.val) y) → Refuses r .malformed) ∧
    ∀ hd S cms sum ctx msg, IsReveal a.i (bytes b.val) (.reveal hd S cms sum ctx msg) → if hd ≠ u.1 then Refuses r .refused else
      Matches r (step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some (u, .committed)⟩).1 .coordinator fun q _ =>
        R.pending g a q u.2 (.reveal hd S cms sum ctx msg) ⦄
  asks : ∀ q salt hd S cms sum ctx msg, R.pending g a q salt (.reveal hd S cms sum ctx msg) →
    session.Pending.impl.signers q ⦃ s => s.val = setNo S.1 ⦄ ∧ session.Pending.impl.ctx q ⦃ y => bytes y.val = ctx ⦄ ∧
      session.Pending.impl.msg q ⦃ y => bytes y.val = msg ⦄
  /-- The approval names the key k, which must be the signer's. -/
  reveal : ∀ q salt hd S cms sum ctx msg k s c m, R.pending g a q salt (.reveal hd S cms sum ctx msg) →
    session.Signer.reveal x q k s c m ⦃ r => if dig k ≠ g.gid ∨ ¬ Approves s c m S ctx msg then Refuses r .refused else
      let y := step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some ((hd, salt), .committed)⟩
      ∃ sd ∈ y.1, ∃ z, y.2.1.other = some ((hd, salt), .revealed z) ∧
        Gives r fun w => bytes w.2.val = sd.bytes ∧ R.revealed g a w.1 (hd, salt) z ⦄
  flag : ∀ c u z b, R.revealed g a c u z → session.Signer.flag x c b ⦃ r =>
    (b.length ≠ 64 + 48 * ρ.t → Refuses r .malformed) ∧ ∀ hd sd, bytes b.val = signBytes hd z.S sd →
      if hd ≠ u.1 then Refuses r .refused else OnSeeds O R g a u z sd [] r ⦄
  respond : ∀ c u e b, R.flagged g a c u e → session.Signer.respond_to x c b ⦃ r =>
    ((∀ (hd : Dig) (want : Fin ρ.K → Bool), bytes b.val ≠ hd.bytes ++ flagBytes want) → Refuses r .malformed) ∧
    ∀ (hd : Dig) want, bytes b.val = hd.bytes ++ flagBytes want →
      Matches r (step O g a () (.answer hd want) ⟨none, some (u, .flagged e)⟩).1 .refused fun m z => bytes m.val = responsesBytes z ⦄
  /-- The Sign calls of the masked form and of wanted attempts are refused. -/
  masked : (∀ c b, session.Signer.sign x c b ⦃ r => Refuses r .refused ⦄ ∧ wanted.Signer.sign_wanted x c b ⦃ r => Refuses r .refused ⦄) ∧
    ∀ q salt y k s c m other, R.pending g a q salt y → pair.Signer.reveal_and_sign x q k s c m other ⦃ Stops ⦄
  /-- A state of another key or party is refused, and so is an approval that names another key. -/
  foreign : (∀ o b fresh, Foreign o.owner g a → session.Signer.commit x o b fresh ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → session.Signer.read_reveal x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m, dig k ≠ g.gid ∨ Foreign q.c.owner g a → session.Signer.reveal x q k s c m ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → session.Signer.sign x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → session.Signer.respond_to x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → session.Signer.flag x c b ⦃ Stops ⦄ ∧ wanted.Signer.sign_wanted x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m other, dig k ≠ g.gid ∨ Foreign q.c.owner g a → pair.Signer.reveal_and_flag x q k s c m other ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → pair.Signer.read_pair x c b ⦃ Stops ⦄) ∧
    ∀ q k s c m b, dig k ≠ g.gid ∨ Foreign q.c.owner g a → pair.Signer.reveal_and_sign x q k s c m b ⦃ Stops ⦄
  /-- The open and one-round forms give no state under this key, and their later steps refuse a state of another key
  or party and an approval under another key. -/
  forms : (∀ fresh, rime.open.Signer.open_offer x fresh ⦃ r => Refuses r .refused ⦄) ∧
    (∀ o b fresh, rime.open.Signer.open_commit x o b fresh ⦃ Stops ⦄) ∧ (∀ o b fresh, once.Signer.commit_once x o b fresh ⦃ Stops ⦄) ∧
    (∀ c b, once.Signer.bind x c b ⦃ Stops ⦄ ∧ once.Signer.ask_plain x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.owner g a → rime.open.Signer.read_open_reveal x c b ⦃ Stops ⦄ ∧ rime.open.Signer.read_open_pair x c b ⦃ Stops ⦄) ∧
    (∀ q k s c m b, dig k ≠ g.gid ∨ Foreign q.c.owner g a →
      rime.open.Signer.open_reveal x q k s c m ⦃ Stops ⦄ ∧ rime.open.Signer.open_reveal_and_sign x q k s c m b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.c.owner g a → rime.open.Signer.open_sign x c b ⦃ Stops ⦄) ∧
    (∀ c b, Foreign c.x.owner g a → once.Signer.ask x c b ⦃ Stops ⦄) ∧
    ∀ q k s c m, dig k ≠ g.gid ∨ Foreign q.b.x.owner g a → once.Signer.sign_once x q k s c m ⦃ Stops ⦄
  /-- A hedged request has a hash of the seed, the salt and the fresh bytes in place of the salt. The request must begin with the handle of an offer
  of this key and party. -/
  hedged : ∀ o b fresh, stuck.Signer.hedged x o b fresh ⦃ r => if b.length < 96 then Refuses r .malformed else
    if Foreign o.owner g a ∨ b.val.take 64 ≠ o.hd.val then Refuses r .refused else Gives r fun m =>
    bytes m.val = (bytes b.val).take 64 ++ first (O.shake256 (frame "rime/keygen/hedge"
      [(key x.seed).bytes, ((bytes b.val).drop 64).take 32, (key fresh).bytes])) 32 ++ (bytes b.val).drop 96 ⦄
  /-- An offer of the model's handle is one of this key and party, and holds this handle. -/
  mine : ∀ o hd, R.offer g a o hd → ¬ Foreign o.owner g a ∧ bytes o.hd.val = hd.bytes
  /-- Two signers: the request is a Reveal request and the other signer's seed, and the answer is Reveal and then Sign. -/
  readPair : ∀ c u b, R.committed g a c u → pair.Signer.read_pair x c b ⦃ r =>
    if ρ.t ≠ 2 ∨ b.length < 48 then Refuses r .malformed else
    let b' := (bytes b.val).take (b.length - 48)
    ((∀ y : Req ρ (world φ κ), ¬ IsReveal a.i b' y) → Refuses r .malformed) ∧
    ∀ hd S cms sum ctx msg, IsReveal a.i b' (.reveal hd S cms sum ctx msg) → if hd ≠ u.1 then Refuses r .refused else
      Matches r (step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some (u, .committed)⟩).1 .coordinator fun q _ =>
        R.pending g a q.1 u.2 (.reveal hd S cms sum ctx msg) ∧ bytes q.2.val = (bytes b.val).drop (b.length - 48) ⦄
  flagPair : ∀ q salt hd S cms sum ctx msg k s c m (other : Slice U8), R.pending g a q salt (.reveal hd S cms sum ctx msg) →
    pair.Signer.reveal_and_flag x q k s c m other ⦃ r =>
      if ρ.t ≠ 2 ∨ other.length ≠ 48 then Refuses r .malformed else
      if dig k ≠ g.gid ∨ ¬ Approves s c m S ctx msg then Refuses r .refused else
      let y := step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some ((hd, salt), .committed)⟩
      ∃ own ∈ y.1, ∃ z, y.2.1.other = some ((hd, salt), .revealed z) ∧
        OnSeeds O R g a (hd, salt) z (fun j => if j = a.i then own else fixed 48 other.val) own.bytes r ⦄

/-! ## The coordinator -/
/-- At a coordinator of sessions an empty value stands for silence. If one of the values v is empty, a failure names nobody. -/
def judging (l : List (Party (G φ κ))) (v : List (alloc.vec.Vec U8)) (fails : Party (G φ κ) → Prop) : Option Why :=
  (naming l fails).map fun w => if ∃ b ∈ v, b.val = [] then .nobody else w
/-- A call on a session at the stage k with one value for each signer: it refuses at another stage or count, names the first
signer whose value fails ok unless a value is empty, and changes nothing when it refuses. -/
def AtStage (g : Group (G φ κ)) (t : Desk φ κ) (k : ℕ) (v : Slice (alloc.vec.Vec U8)) (r : Res α) (x' : coordinator.Session)
    (ok : Fin ρ.n → Bytes → Prop) (next : Prop) : Prop :=
  if t.stage ≠ k ∨ v.length ≠ ρ.t then Refuses r .refused ∧ R.desk g x' t else
    (judging (listOf t.S.1) v.val fun j => ¬ ok j (entry v.val (listOf t.S.1) j)).elim next fun w => Refuses r w ∧ R.desk g x' t
structure Coordinates (y : group.Group) (g : Group (G φ κ)) : Prop where
  begin : ∀ (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)), coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val) hds.val salts.val ∧
          R.desk g z.1 ⟨0, S, fun j => fix 64 (entry hds.val (listOf S.1) j), 0, 0, [], [], 0, 0, 0, fun _ => true⟩) (Refuses r) ⦄
  committed : ∀ x t v, R.desk g x t → coordinator.Session.committed x y v ⦃ r x' =>
    AtStage R g t 0 v r x' (fun _ b => ∃ c : Dig × Wraps ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Wraps ρ × Dig, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = commitBytes (c j)) →
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.bytes) ∧
          R.desk g x' { t with stage := 1, cm := fun j => (c j).1, sw := fun j => (c j).2.1 }) ⦄
  reveal : ∀ x t ctx msg, R.desk g x t → Room msg.length → coordinator.Session.reveal x ctx msg ⦃ r x' =>
    if 255 < ctx.length ∨ t.stage ≠ 1 then Refuses r .refused ∧ R.desk g x' t else
      Gives r (fun out => Each out.val (listOf t.S.1) fun j => revealBytes (t.hd j) t.S t.cm t.sum (bytes ctx.val) (bytes msg.val)) ∧
        R.desk g x' { t with stage := 2, ctx := bytes ctx.val, msg := bytes msg.val } ⦄
  revealed : ∀ x t v, R.desk g x t → coordinator.Session.revealed x y v ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (if ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd) ∧
          R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄
  /-- The coordinator asks for the first four attempts that all signers accept. -/
  flagged : ∀ x t v, R.desk g x t → coordinator.Session.flagged x y v ⦃ r x' =>
    AtStage R g t 3 v r x' (fun _ b => ∃ f, b = flagBytes f ∧ ∀ k : Fin ρ.K, f k → (t.pick O g k).isSome)
      (∀ f : Fin ρ.n → Fin ρ.K → Bool, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = flagBytes (f j)) →
        let all k := ∀ j ∈ t.S.1, f j k
        Gives r (fun out => out.map (owned ·.val) = if ∀ k, ¬ all k then none else
          some ((listOf t.S.1).map fun j => (t.hd j).bytes ++ flagBytes (firstFour all))) ∧
          R.desk g x' { t with stage := 4, want := firstFour all, passed := (Finset.univ.filter all).card }) ⦄
  responded : ∀ x t v, R.desk g x t → coordinator.Session.responded x y v ⦃ r x' =>
    AtStage R g t 4 v r x' (fun _ b => ∃ z, b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq),
        (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = responsesBytes (z j) ∧ ∀ k, (z j k).isSome = t.want k) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ R.desk g x' { t with stage := 5 }) ⦄
  /-- The steps of the other forms and options are refused. -/
  others : ∀ x t v, R.desk g x t → coordinator.Session.signed x y v ⦃ r x' => Refuses r .refused ∧ R.desk g x' t ⦄ ∧
    (∀ i, coordinator.Session.revealed_first x y v i ⦃ r x' => Refuses r .refused ∧ R.desk g x' t ⦄) ∧
    ∀ b c, coordinator.Session.follow x y b c ⦃ r x' => Refuses r .refused ∧ R.desk g x' t ⦄
  /-- Two signers: the Reveal value c of the signer i passes the tests of Reveal before it goes to the peer. -/
  pair : ∀ x t (i : U16) (b c : Slice U8), R.desk g x t → Room b.length → pair.Session.pair_request x y i b c ⦃ r =>
    if ρ.t ≠ 2 ∨ t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then Refuses r .refused else ∀ j : Fin ρ.n, j.val + 1 = i.val →
      if c.length = 48 ∧ (hs O (.commit g.gid j (fixed 48 c.val))).1 = t.cm j then Gives r fun out => out.val = b.val ++ c.val
      else Refuses r (sender i.val c) ⦄
  split : ∀ x t j (b : Slice U8), R.desk g x t → rime.pair.Session.split_reply x j b ⦃ r =>
    if b.length < 48 then Refuses r (sender j.val b) else Gives r fun z => z.1.val = b.val.take 48 ∧ z.2.val = b.val.drop 48 ⦄
  counts : ∀ x t, R.desk g x t → coordinator.Session.attempts x ⦃ a b => a.val = t.made ∧ b.val = t.passed ⦄ ∧
    coordinator.Session.impl.members x ⦃ l => nats l.val = (listOf t.S.1).map (·.val + 1) ⦄ ∧
    coordinator.Session.is_bound x ⦃ b => b = false ⦄
  /-- A session holds the name of its group, and each call that takes a group refuses one of another name and changes nothing.
  The coordinator of the open form refuses this key. -/
  strange : (∀ x t, R.desk g x t → dig x.gid = g.gid) ∧ (∀ x : coordinator.Session, dig x.gid ≠ g.gid → ∀ v i b c picks,
    coordinator.Session.committed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed_first x y v i ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.follow x y b picks ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.signed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.flagged x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.responded x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    rime.pair.Session.pair_request x y i b c ⦃ r => Refuses r .refused ⦄) ∧
    ∀ s hds salts, judge.OpenSession.begin y s hds salts ⦃ r => Refuses r .refused ⦄

/-- The calls above, for each row, each instance of the outside calls and each description that the game accepts. -/
def Refines : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ Estimates.rows, ∀ (κ : Tie.Caps ρ.n) (O : Oracles (ρ := ρ.toRow) φ κ), Computes φ O →
  (∀ s, describe.identity_key s ⦃ r => let xi := hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄) ∧
  (∀ s (gid : Slice U8) fresh (c : Slice U8), gid.length = 64 → bytes c.val = ascii "ack" → describe.identity_sign s c gid fresh ⦃ r =>
    Matches r (run O () (Estimates.Repair.Plain.sign (key s) "ack" (fixed 64 gid.val) (key fresh))) .nobody
      fun m y => bytes m.val = B.bytes (n := 4627) y ⦄) ∧
  Refused ∧ ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    describe.description_id d ⦃ a => dig a = pid O p ⦄ ∧
    (∀ (t : U8) (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), t.val = ρ.t → bytes label.val = p.name →
      Each keys.val (parties _) (fun j => B.bytes (n := 2592) (p.keys j)) →
      let s : params.Suite := if ρ.dist = .uniform then .Seeded65 else .Estimates65
      describe.describe_with s ⟨false, false, 0#u16⟩ t label keys ⦃ x => x.val = d.val ⦄ ∧ describe.describe s false t label keys ⦃ x => x.val = d.val ⦄) ∧
    ∃ (K : KeyLinks φ κ) (R : Links φ κ), Keys O p d K ∧ Relays O p d K ∧
      (∀ x g a, K.signer x g a → Signs O R x g a) ∧ ∀ y g, K.group y g → Coordinates O R y g
end Rime.Tie.Seeded
