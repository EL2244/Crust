import Refine.Rime.Statement.Calls
import Refine.Rime.Statement.Gated.World
/-! # Bound sessions: the claims on calls

The claims of Statement/Calls for the suites 1 and 5 and, up to five parties, suite 2, with the option 128 and with or without
fewer attempts (the bytes 129, 133, 130, 161, 165 and 162). The code also serves this option beside wanted attempts and in
other suites, which have no claim here. The calls that the option does not change keep their claims (Records, Guards, Ends
and Desks). -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- The relations run, committed, pending and revealed of the plain claims are not read here. -/
structure Links (φ : Fns) {ρ : Row} (κ : Caps ρ.n) extends Tie.Links φ κ where
  locked : Party (G φ κ) → Key → keygen.KeyGen → Run φ κ → Prop
  stamped : Group (G φ κ) → Held (G φ κ) → session.Committed → Dig → Stamped φ κ → Prop
  asked : Group (G φ κ) → Held (G φ κ) → session.Pending → Stamped φ κ → Req φ κ → Prop
  opened : Group (G φ κ) → Held (G φ κ) → session.Revealed → Dig → Masked.Values ρ × Session φ κ → Prop
variable [X : rime.Ext] (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8) (R : Links φ κ)

structure Keys : Prop extends Records O p d R.toLinks where
  start : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (BoundSessions.Model.round1 p (key s) i)) .nobody fun x y =>
      bytes x.2.val = messageBytes y.1 ∧ R.locked i (key s) x.1 y.2 ⦄
  reply : ∀ i s a a' b, R.locked i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (BoundSessions.Model.round tests p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.locked i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄

/-- The bytes are a Reveal request to party i. -/
def IsReveal (i : Fin ρ.n) (b : Bytes) : Req φ κ → Prop
  | .reveal hd S cms sum ctx msg => i ∈ S.1 ∧ ctx.length < 256 ∧ b = revealBytes hd S cms sum ctx msg
  | _ => False
/-- A call on the Reveal request b for the state z under the handle hd. The request must name the set of the Commit. -/
def OnReveal (a : Held (G φ κ)) (hd : Dig) (z : Stamped φ κ) (b : Bytes) (r : Res α) (P : Req φ κ → α → Prop) : Prop :=
  ((∀ y : Req φ κ, ¬ IsReveal a.i b y) → Refuses r .malformed) ∧
  ∀ hd' S cms sum ctx msg, IsReveal (φ := φ) (κ := κ) a.i b (.reveal hd' S cms sum ctx msg) →
    if hd' ≠ hd ∨ S ≠ z.2.1 then Refuses r .refused else if cms a.i ≠ z.1.commit then Refuses r .coordinator else
      Gives r (P (.reveal hd S cms sum ctx msg))
/-- A call on the Sign request b, with the seeds of all signers and the tags of the co-signers. -/
def OnSign (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Store φ κ) (hd : Dig) (z : Session φ κ) (b : Bytes)
    (r : Res α) (P : α → (Fin ρ.K → Option (Vec 5 Fq)) → Prop) : Prop :=
  (b.length ≠ 32 + 80 * ρ.t → Refuses r .malformed) ∧ ∀ hd' sd tags, b = signRequest a.i hd' z.S sd tags →
    if hd' ≠ hd then Refuses r .refused else Matches r (step O g a () (.sign hd sd tags) st).1 (signBlame O g.gid a z sd tags) P
/-- The seeds and tags that party i takes from its own Reveal value w and the other signer's value other. -/
def early (i : Fin ρ.n) (w : Seed × (Fin ρ.n → B 80)) (other : Bytes) : (Fin ρ.n → Seed) × (Fin ρ.n → Key) :=
  (fun j => if j = i then xor w.1 (fix 48 (other.drop 80)) else xor (fix 48 other) ((w.2 j).drop 32 48), fun _ => fix 32 (other.drop 48))
/-- Reveal and then Sign, in the mode μ, for two signers. A false gate of the other signer leaves the own seed closed, so the reason is
that of a changed own message. -/
def OnPair (μ : Mode) (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Store φ κ) (approved : Prop) (hd : Dig) (S : SignerSet (G φ κ))
    (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) (other : Slice U8) (r : Res α)
    (P : Bytes → α → (Fin ρ.K → Option (Vec 5 Fq)) → Prop) : Prop :=
  if ρ.t ≠ 2 ∨ other.length ≠ 128 then Refuses r .malformed else if ¬ approved ∨ Form.mode ≠ μ then Refuses r .refused else
    let y := step O g a () (.reveal hd S cms sum ctx msg) st
    ∃ w ∈ y.1, ∃ z ∈ y.2.1.revealed hd, let e := early a.i w (bytes other.val)
      Matches r (step O g a () (.sign hd e.1 e.2) y.2.1).1 (signBlame O g.gid a z.2 e.1 e.2) (P (valueBytes a.i S w))
structure Signs (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) (st : Store φ κ) : Prop
    extends Guards O R.toLinks x g a where
  offer : ∀ fresh, session.Signer.offer x fresh ⦃ o m =>
    ∃ hd ∈ (step O g a (seed fresh) .offer st).1, bytes m.val = hd.bytes ∧ R.offer g a o hd ⦄
  commit : ∀ o hd b fresh, R.offer g a o hd → st.offered hd → session.Signer.commit x o b fresh ⦃ r =>
    ((∀ hd' salt S hds, bytes b.val ≠ commitRequest (φ := φ) (κ := κ) hd' salt S hds) →
      Refuses r (if b.length = 96 ∨ b.length = 98 + 64 * ρ.t then .refused else .malformed)) ∧
    ∀ hd' salt S hds, bytes b.val = commitRequest hd' salt S hds → if hd' ≠ hd ∨ a.i ∉ S.1 ∨ hds a.i ≠ hd then Refuses r .refused else
      let y := step O g a (seed fresh) (.commit hd salt S hds) st
      Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧ R.offer g a z.2.1 rep.2.2 ∧
        ∃ v ∈ y.2.1.committed hd, R.stamped g a z.1 hd v ⦄
  read : ∀ c hd z b, R.stamped g a c hd z → session.Signer.read_reveal x c b ⦃ r =>
    OnReveal a hd z (bytes b.val) r fun y q => R.asked g a q z y ⦄
  asks : ∀ q z hd S cms sum ctx msg, R.asked g a q z (.reveal hd S cms sum ctx msg) →
    session.Pending.impl.signers q ⦃ s => s.val = setNo S.1 ⦄ ∧ session.Pending.impl.ctx q ⦃ y => bytes y.val = ctx ⦄ ∧
      session.Pending.impl.msg q ⦃ y => bytes y.val = msg ⦄
  reveal : ∀ q z hd S cms sum ctx msg k s c m, R.asked g a q z (.reveal hd S cms sum ctx msg) → st.committed hd = some z →
    session.Signer.reveal x q k s c m ⦃ r => if ¬ (dig k = g.gid ∧ Approves s c m S ctx msg) then Refuses r .refused else
      let y := step O g a () (.reveal hd S cms sum ctx msg) st
      ∃ w ∈ y.1, ∃ z' ∈ y.2.1.revealed hd, Gives r fun o => bytes o.2.val = valueBytes a.i S w ∧ R.opened g a o.1 hd z' ⦄
  sign : ∀ c hd z b, R.opened g a c hd z → st.revealed hd = some z → session.Signer.sign x c b ⦃ r =>
    if Form.mode ≠ .plain then Refuses r .refused else OnSign O g a st hd z.2 (bytes b.val) r fun m y => bytes m.val = answerBytes y ⦄
  flag : ∀ c hd z b, R.opened g a c hd z → st.revealed hd = some z → session.Signer.flag x c b ⦃ r =>
    if Form.mode ≠ .flags then Refuses r .refused else OnSign O g a st hd z.2 (bytes b.val) r fun o y =>
      bytes o.2.val = flagBytes (fun k => (y k).isSome) ∧ R.flagged g a o.1 hd y ⦄
  wants : ∀ c b, wanted.Signer.sign_wanted x c b ⦃ r => Refuses r .refused ⦄
  readPair : ∀ c hd z b, R.stamped g a c hd z → pair.Signer.read_pair x c b ⦃ r =>
    if ρ.t ≠ 2 ∨ b.length < 128 then Refuses r .malformed else OnReveal a hd z ((bytes b.val).take (b.length - 128)) r fun y q =>
      R.asked g a q.1 z y ∧ bytes q.2.val = (bytes b.val).drop (b.length - 128) ⦄
  signPair : ∀ q z hd S cms sum ctx msg k s c m other, R.asked g a q z (.reveal hd S cms sum ctx msg) → st.committed hd = some z →
    pair.Signer.reveal_and_sign x q k s c m other ⦃ r =>
      OnPair O .plain g a st (dig k = g.gid ∧ Approves s c m S ctx msg) hd S cms sum ctx msg other r fun w o y => bytes o.val = w ++ answerBytes y ⦄
  flagPair : ∀ q z hd S cms sum ctx msg k s c m other, R.asked g a q z (.reveal hd S cms sum ctx msg) → st.committed hd = some z →
    pair.Signer.reveal_and_flag x q k s c m other ⦃ r =>
      OnPair O .flags g a st (dig k = g.gid ∧ Approves s c m S ctx msg) hd S cms sum ctx msg other r fun w o y =>
        bytes o.2.val = w ++ flagBytes (fun k => (y k).isSome) ∧ R.flagged g a o.1 hd y ⦄

/-! ## The coordinator -/
structure Relays : Prop extends Ends O p d R.toLinks where
  round : ∀ x (t : Board φ κ) (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    if v.length ≠ ρ.n ∨ t matches .five .. then Refuses r .refused ∧ R.relay x' t else match t with
    | .four vw₂ vw₃ rho sid e₃ =>
      (∀ w ∈ unnamed (parties (G φ κ)) fun j => (entry v.val (parties _) j).length ≠ 48 * BoundSessions.fourLength j,
        Refuses r w ∧ R.relay x' t) ∧
      ∀ e, (∀ j, (e j).length = BoundSessions.fourLength j ∧ strings (e j) = entry v.val (parties _) j) →
        match closeFour O vw₂ vw₃ rho sid e₃ e with
        | .error w => Refuses r w ∧ R.relay x' t
        | .ok t' => Gives r (fun out => Each out.val (parties (G φ κ)) fun i => replyBytes i (.four e)) ∧ R.relay x' t'
    | _ => (∀ w ∈ unnamed (parties _) fun j => ∀ y, ¬ t.Takes j y (entry v.val (parties _) j), Refuses r w ∧ R.relay x' t) ∧
      ∀ y, (∀ j, t.Takes j y (entry v.val (parties _) j)) → match t.close O p y with
        | .error w => Refuses r w ∧ R.relay x' t
        | .ok t' => Gives r (fun out => Each out.val (parties _) fun i => Tie.replyBytes i (y.reply i)) ∧ R.relay x' t' ⦄
structure Coordinates (y : group.Group) (g : Group (G φ κ)) : Prop extends Desks O R.toLinks y g where
  begin : ∀ (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)), coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      let hd (j : Fin ρ.n) : Dig := fix 64 (entry hds.val (listOf S.1) j)
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun j s => commitRequest (hd j) (key s) S hd) (listOf S.1) salts.val ∧
          R.desk g z.1 ⟨0, S, hd, 0, 0, [], [], 0, 0, 0, fun _ => true, 0, 0⟩) (Refuses r) ⦄
  /-- The coordinator removes the gates. A seed that stays closed names nobody, since the false gate can be a co-signer's. -/
  revealed : ∀ x t v, R.desk g x t → coordinator.Session.revealed x y v ⦃ r x' =>
    AtStage R.toLinks g t 2 v r x' (fun _ b => b.length + 32 = 80 * ρ.t)
      (∀ w, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = valueBytes j t.S (w j)) → let sd := cleared t.S w
        let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
        if (∃ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).1 ≠ t.cm j) ∨ ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
          Gives r (fun out => Each out.val (listOf t.S.1) fun j => signRequest j (t.hd j) t.S sd (tagsFor w j)) ∧
            R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄
  wanted : ∀ x t v i b c, R.desk g x t → coordinator.Session.revealed_first x y v i ⦃ r x' => Refuses r .refused ∧ R.desk g x' t ⦄ ∧
    coordinator.Session.follow x y b c ⦃ r x' => Refuses r .refused ∧ R.desk g x' t ⦄
  /-- Two signers: the seed of the signer i lies under a gate, so the length alone is tested. -/
  pair : ∀ x t (i : U16) (b c : Slice U8), R.desk g x t → Room b.length → pair.Session.pair_request x y i b c ⦃ r =>
    if ρ.t ≠ 2 ∨ t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then Refuses r .refused else
      if c.length = 128 then Gives r fun out => out.val = b.val ++ c.val else Refuses r (sender i.val c) ⦄
  split : ∀ x t j (b : Slice U8), R.desk g x t → rime.pair.Session.split_reply x j b ⦃ r =>
    if b.length < 128 then Refuses r (sender j.val b) else Gives r fun z => z.1.val = b.val.take 128 ∧ z.2.val = b.val.drop 128 ⦄
  counts : ∀ x t, R.desk g x t → coordinator.Session.attempts x ⦃ a b => a.val = t.made ∧ b.val = t.passed ⦄ ∧
    coordinator.Session.impl.members x ⦃ l => nats l.val = (listOf t.S.1).map (·.val + 1) ⦄ ∧
    coordinator.Session.is_bound x ⦃ b => b = true ⦄
/-- Where the members hold the same pair keys and the model's Reveal names one session, the coordinator's readings give each
seed and tags that pass the test of Sign, and so do the readings of the peer of two signers. No clause says that
an honest run gives these premises. -/
def Clears : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) g (a : Fin ρ.n → Held (G φ κ)) (st : Fin ρ.n → Store φ κ)
  (hd : Fin ρ.n → Dig) S cms sum ctx msg w (z : Fin ρ.n → Masked.Values ρ × Session φ κ) ssid,
  (∀ j, (a j).i = j) → (∀ j l, (a j).pairKeys l = (a l).pairKeys j) → List.length ctx < 256 →
  (∀ j ∈ S.1, let y := step O g (a j) () (.reveal (hd j) S cms sum ctx msg) (st j)
    y.1 = some (w j) ∧ y.2.1.revealed (hd j) = some (z j) ∧ (z j).2.ssid = ssid) →
  ∀ j ∈ S.1, cleared S w j = (z j).1.sd ∧ ∀ l ∈ S.1.erase j,
    tagsFor w j l = (φ.F ((a j).pairKeys l) 4 (number (G := G φ κ) l) ssid).cut 0 32 ∧
    (ρ.t = 2 → let e := early j (w j) (valueBytes l S (w l)); e.1 j = (z j).1.sd ∧ e.1 l = (z l).1.sd ∧ e.2 l = tagsFor w j l)

def Refines : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O →
  (∀ s, describe.identity_key s ⦃ r => let xi := Tie.hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄) ∧
  Acknowledges O ∧ Refused ∧ ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    describe.description_id d ⦃ a => dig a = pid O p ⦄ ∧
    (∀ (t : U8) (k : U16) (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), t.val = ρ.t → (k.val ≠ 0 ↔ Form.fewer) →
      bytes label.val = p.name → Each keys.val (parties _) (fun j => B.bytes (n := 2592) (p.keys j)) →
      describe.describe_with (suiteName ρ) ⟨true, false, k⟩ t label keys ⦃ x =>
        bytes x.val = paramsBytes { wire φ κ with attempts := if Form.fewer then some k.val else none } p ⦄ ∧
        (¬ Form.fewer → describe.describe (suiteName ρ) true t label keys ⦃ x => x.val = d.val ⦄)) ∧
    ∃ R : Links φ κ, Keys O p d R ∧ Relays O p d R ∧
      (∀ x g a st, R.signer x g a → Signs O R x g a st) ∧ ∀ y g, R.group y g → Coordinates O R y g
end Rime.Tie.Gated
