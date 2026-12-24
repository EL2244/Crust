import Refine.MoulinHelped.Proof.Prepare.Claim
import Rust.MoulinMajoritySealed.Funs
open Common MoulinMajority MoulinHelped
/-! # The inner batch in a sealed session

A step of the proof of the claims in `MoulinHelpedSealed/Statement`, in the terms of the proofs on unsealed batches. It is no claim of its own.

The state of the model is that of an unsealed batch, with three changes. Each transcript hash also covers the list that
ends a sealed reply. The seeds follow from the secret of the draw and the first hash. Their hashes leave in round 2 and not
in round 1. The parts of the task are read for the identifier alone, so the state drops them at the first reply. -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} (X : Tables)

theorem label_seeds : Labels suite.SEALED_SEED "sealed seed" := by unfold suite.SEALED_SEED; exact names_toStr _ _
/-! ## The model -/
/-- The caller's side, which a batch does not read after its start. -/
def idle : Host := ⟨0, 0, 0⟩
/-- The hash after a reply with the pieces x, which covers the list tail. -/
def shutView (H : Here G) (x : Cut G) (common tail : Bytes) : Bytes :=
  hashed X "view" [if H.l.n = 0 then H.ridAt X x else H.l.digest, common, tail]
/-- The seeds of a rounding party, from the secret of its draw and the first hash. -/
def shutSeeds (H : Here G) (secret view : Bytes) : List Bytes :=
  (List.range (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0)).map fun c =>
    (X.prfOf secret "sealed seed" [view, le 2 (H.l.task.number H.l.party)]).read (64 * c) 64
/-- The state after a reply that has passed its tests. -/
def shutAfter (H : Here G) (secret : Bytes) (x : Cut G) (common tail : Bytes) : Here G :=
  let H' := H.afterAt X idle x common; let v := shutView X H x common tail
  { H' with l := { H'.l with digest := v, parts := [] }, seeds := if H.l.n = 0 then shutSeeds X H secret v else H'.seeds }
/-- The hashes of the seeds. -/
def seedHashes (H : Here G) : Bytes :=
  H.seeds.zipIdx.flatMap fun (y, c) => (X.gOf "seed" [y, H.l.nonce, le 2 (H.l.task.number H.l.party), le 2 c]).read 0 192
/-- The message of the body b in the state H, in which it has left. -/
def shutMessage (H : Here G) (b : Message G) : Bytes :=
  if H.l.n = 0 then H.l.nonce
  else if H.l.n = 1 then ((programFields H.l).filter (H.l.party ∈ ·.senders H.l.task)).flatMap (H.entryAt X b) ++ seedHashes X H ++
    H.entryAt X b (.octets H.l.task.partyList)
  else H.messageAt X b
/-- The state in which the nonce has left. -/
def opened (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) (nonce : Bytes) (keys : Party G → Bytes) : Here G :=
  ({ Here.begin j t parts with l := { (Here.begin j t parts).l with nonce := nonce }, keys := keys } : Here G).sending {} ∅ false false .other

/-! ## The code -/
/-- The channel without the list. -/
def bareCh (c : channel.Channel) : channel.Channel := { c with tail := alloc.vec.Vec.new _ }
/-- The task without its parts and its flag. -/
def bareTask (c : committee.Task) : committee.Task := { c with sealed := false, parts := alloc.vec.Vec.new _ }
def bareEarly (e : prepare.Early) : prepare.Early := { e with ch := bareCh e.ch, task := bareTask e.task }
def bare {P : Type} (s : prepare.Prepare P) : prepare.Prepare P := { s with early := bareEarly s.early }
/-- A field that goes to the coordinator alone and carries no tag. -/
def Told (t : MoulinHelped.Task G) (f : wire.Field) : Prop := ∃ l : Link G, l.task = t ∧ l.n = 0 ∧ FieldIs l f (.octets (t.rounders.sort (· ≤ ·)))
/-- The two programs, where CA reads the check of a plain batch. -/
def Runs (CA : engine.Engine → Here G → ℕ → CheckRest G → Prop) (t : MoulinHelped.Task G) (p : prepare.Either) (H : Here G) (k : EarlyRest G) : Prop :=
  (∃ q, p = .Plain q ∧ t.slots = 0 ∧ Plain.At .live CA t.attempts t q H k) ∨ ∃ q, p = .Packed q ∧ t.slots ≠ 0 ∧ Packed.At .live t q H k
/-- Where a batch waits: for the first reply, before the commit point, for the echo that commits, and in the two rounds of the load. -/
inductive Place (G : Setup)
  | first (secret : Bytes) | early (k : EarlyRest G) | locked (κ : PrepResult G)
  | spread (keep : OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
  | listed (keep : OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
variable (key : KeyInfo) (share : Vals)
/-- The batch has sent its nonce. -/
structure Opening (s : prepare.Prepare prepare.Either) (H : Here G) (secret : Bytes) : Prop where
  model : ∃ j S K parts nonce keys, H = opened j (.batch S key K) parts nonce keys ∧ nonce.length = 64 ∧ parts.length ≤ 10 ∧ H.Keyed
  core : Core X .live key share { s with draw := alloc.vec.Vec.new _ }
  draw : bytes (show alloc.vec.Vec U8 from s.draw).val = H.l.nonce ++ secret ∧ secret.length = 64
  sealed : s.early.task.sealed = true
  parts : owned s.early.task.parts.val = H.l.parts
  task : BatchTaskIs (bareTask s.early.task) H.l.task []
  params : ClassReads s.early.params (G.params H.l.task.committee)
  widths : s.early.dithers.widths.val.map Draw.chainOf = [H.l.task.roundingRow.d1, H.l.task.roundingRow.d2]
  ch : ChannelIs .live false 0 (bareCh s.early.ch) H
  fields : ∃ f e, s.early.ch.fields.val = [f] ∧ s.early.ch.listed.val = [e] ∧ FieldIs H.l f .nonces ∧ bytes (show alloc.vec.Vec U8 from e).val = H.l.nonce
  program : ∃ CA p, Checks X .live CA ∧ s.stage = .Early p ∧ ∀ H₀ : Here G, H₀.l.task = H.l.task → H₀.l.n = 0 → H₀.handed = 0 →
    Runs CA H.l.task p H₀ fun _ _ => afterFirst H.l.task H₀.l.party
/-- The state s less the field of the hashes of seeds, which round 2 holds before its last two fields. -/
def Less (t : MoulinHelped.Task G) (n : ℕ) (s s' : prepare.Prepare prepare.Either) : Prop :=
  if n = 1 then ∃ f e, ∃ fs : alloc.vec.Vec wire.Field, ∃ es : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8)), Told t f ∧ 2 ≤ fs.val.length ∧
    es.val.length = fs.val.length ∧ s.early.ch.fields.val = fs.val.insertIdx (fs.val.length - 2) f ∧
    s.early.ch.listed.val = es.val.insertIdx (fs.val.length - 2) e ∧
    s' = { s with early := { s.early with ch := { s.early.ch with fields := fs, listed := es } } }
  else s' = s
/-- The code s stands at the place, in the state H. -/
def InnerAt (s : prepare.Prepare prepare.Either) (H : Here G) : Place G → Prop
  | .first secret => Opening X key share s H secret
  | .early k => H.l.n ≠ 0 ∧ H.l.parts = [] ∧ ∃ s' CA p d, Less H.l.task H.l.n s s' ∧ Core X .live key share (bare s') ∧
      Waiting' X .live key (bare s').early H ∧ Checks X .live CA ∧ s.stage = .Early p ∧
      Runs CA H.l.task p { H with l := { H.l with digest := d } } k
  | .locked κ => LockedAt X .live key share (bare s) H κ
  | .spread keep word told => ∃ o own, s.stage = .Spread o own ∧ Lately X .live key keep word told (bare s) o H 17 ∧
      Prep.Holding X .live (bare s).early.ch H ∧ OwnSymbols .live own H
  | .listed keep word told => ∃ o, s.stage = .Listed o ∧ Lately X .live key keep word told (bare s) o H 18 ∧
      Prep.Holding X .live (bare s).early.ch H ∧ H.spread = false

/-! ## The claims -/
/-- What each place shows of the state. -/
structure Shown (s : prepare.Prepare prepare.Either) (H : Here G) (pl : Place G) : Prop where
  batch : IsBatch H.l.task key
  ch : ∃ early skew, ChannelIs .live early skew (bareCh s.early.ch) H
  (flies : Flies .live H) (back : H.ReadsBack X) (keyed : H.Keyed) (start : H.l.start = 0) (attempts : H.l.attempts = 0)
  (waits : s.early.ch.fields.val ≠ [])
  count : match pl with
    | .first _ => H.l.n = 0 ∧ H.past = [] ∧ (s.stage matches .Early _)
    | .early _ => 0 < H.l.n ∧ H.l.n < lockAt H.l.task ∧ H.past.length = H.l.n ∧ H.spread = false ∧ H.Named X ∧ (s.stage matches .Early _)
    | .locked _ => H.l.n = lockAt H.l.task ∧ H.past.length = H.l.n ∧ H.lists = false ∧ H.l.party ∈ H.l.task.holders ∧ (s.stage matches .Committed _)
    | .spread .. => H.l.n = 17 ∧ H.spread = true ∧ H.l.task.slots = 0 ∧ (s.stage matches .Spread ..)
    | .listed .. => H.l.n = 18 ∧ H.spread = false ∧ H.l.task.slots = 0 ∧ (s.stage matches .Listed _)
abbrev Turned := core.result.Result (moulin_majority.Step (Option sign.Batch)) Abort × prepare.Prepare prepare.Either
/-- A round before the commit point, in the state H' after the reply, where the model goes on as f. -/
def EarlyGoes (H' : Here G) (f : PreCommit G (PrepResult G)) (r : Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H'.why) ∧ r.2.stage = .Ended
  | .send m k => ∃ v, bytes v.val = shutMessage X (H'.sent' m) (m.body H'.own) ∧ if m.step matches .commit then
      H'.l.fields = [.echo "locked" H'.l.task.partyList (H'.l.task.holders.sort (· ≤ ·))] ∧
      (m.lists = false ∧ m.spread = false ∧ H'.l.n = lockAt H'.l.task ∧ (H'.l.party ∈ H'.l.task.holders → m.echo = H'.l.task.parties)) ∧
      if H'.l.party ∉ H'.l.task.holders then r.1 = .Ok (.Done none v) ∧ r.2.stage = .Ended
      else r.1 = .Ok (.Send v) ∧ ∃ κ, (∀ c l, k c l = .done κ) ∧ InnerAt X key share r.2 (H'.sent' m) (.locked κ)
    else r.1 = .Ok (.Send v) ∧ (m.step = .other ∧ m.spread = false) ∧ (H'.sent' m).Sized X ∧ ¬ (H'.sent' m).IsLast ∧ InnerAt X key share r.2 (H'.sent' m) (.early k)
  | _ => False
/-- A round on a reply with the pieces x that has passed the tests on form, own entry and tags. -/
def Goes' (H : Here G) (x : Cut G) (common tail : Bytes) (r : Turned) : Place G → Prop
  | .first secret => EarlyGoes X key share (shutAfter X H secret x common tail) (afterFirst H.l.task H.l.party) r
  | .early k => if H.SpentAt X x then r.1 = .Err .Spent ∧ r.2.stage = .Ended else
      EarlyGoes X key share (shutAfter X H [] x common tail) (k (H.landingAt X x common).r (H.landingAt X x common).lst) r
  | .locked κ => let H' := shutAfter X H [] x common tail; let keep := keepOf H' κ share; let H₁ := passedAt H'
      let H₂ := sentL H₁ keep (loadSent H₁.l.task)
      ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = H₂.messageAt X ((loadSent H₁.l.task).body keep) ∧
        InnerAt X key share r.2 H₂ (.spread keep H.images κ.revealed)
  | .spread keep word told => match fit G.point H.l.task.parties H.l.task.f (H.landingAt X x common).lst with
    | none => r.1 = .Err .Inconsistent ∧ r.2.stage = .Ended
    | some a => let H₂ := sentL (shutAfter X H [] x common tail) keep (listedSent H.l.task H.l.party a)
      ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = H₂.messageAt X ((listedSent H.l.task H.l.party a).body keep) ∧
        InnerAt X key share r.2 H₂ (.listed keep word told)
  | .listed keep word told => r.2.stage = .Ended ∧ match fit G.point H.l.task.parties H.l.task.f (H.landingAt X x common).lst with
    | none => r.1 = .Err .Inconsistent
    | some a => ∃ b v, r.1 = .Ok (.Done (some b) v) ∧ v.val = [] ∧
        Short.Batched X b (shutAfter X H [] x common tail) keep (poolAt H.l.task key word told (X.ora (.a key.rho)) a)
variable (G) in
structure InnerClaim : Prop where
  /-- The start on the sealed form c' of the task c, with a nonce and a secret in a row. -/
  start : letI := X.ext; ∀ (own : committee.Share) (j : Party G) key y x S K (c c' : committee.Task) (draw : alloc.vec.Vec U8) nonce secret,
    ShareIs X own j key y x → x.keys (G.point j) = List.replicate 64 0 → let t : MoulinHelped.Task G := .batch S key K; let parts := taskParts X y [] x.view t
    TaskIs c t parts → c' = { c with parts := c'.parts, sealed := true } → owned c'.parts.val = parts ++ [text "sealed"] →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    prepare.Prepare.start_sealed (either X) own c' draw ⦃ r => if j ∈ S then ∃ s v, r = .Ok (s, v) ∧ bytes v.val = nonce ∧
      InnerAt X key x.share s (opened j t (parts ++ [text "sealed"]) nonce fun i => if i = j then [] else x.keys (G.point i)) (.first secret) else r = .Err .Task ⦄
  shown : ∀ key share s (H : Here G) pl, InnerAt X key share s H pl → Shown X key s H pl
  /-- The list that the layer leaves with the channel changes no place. -/
  listed : ∀ key share s (H : Here G) pl tail, InnerAt X key share s H pl →
    InnerAt X key share { s with early := { s.early with ch := { s.early.ch with tail := tail } } } H pl
  /-- A round on any reply, with a list that is not empty. -/
  round : letI := X.ext; ∀ key share s (H : Here G) pl (y : Slice U8), InnerAt X key share s H pl → s.early.ch.tail.val ≠ [] →
    let c := unframe (bytes y.val)
    prepare.Prepare.round (either X) s y ⦃ r => match H.testAt X c.1 c.2 with
      | .error (a, w) => r.2.stage = .Ended ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Goes' X key share H x c.1 (bytes s.early.ch.tail.val) r pl ⦄
  /-- The start keeps the parts of the task, and so does each round. -/
  keeps : letI := X.ext; (∀ own c draw s v, prepare.Prepare.start_sealed (either X) own c draw = ok (.Ok (s, v)) → s.early.task.parts = c.parts) ∧
    ∀ s (y : Slice U8) r s', prepare.Prepare.round (either X) s y = ok (r, s') → s'.early.task.parts = s.early.task.parts
  /-- Between the first reply and the commit point a party discloses its seeds and session keys, and else nothing. -/
  disclose : letI := X.ext; ∀ key share s (H : Here G) pl, InnerAt X key share s H pl →
    prepare.Prepare.disclose (either X) s ⦃ r => r.map (bytes ·.val) = match pl with
      | .early _ => some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs)
      | _ => none ⦄
/-- The claim, for setups whose points are laid out as the code lays them, and words of 64 bits. -/
def Inner : Prop := ∀ (G : Setup) (X : Tables), Laid G → System.Platform.numBits = 64 → InnerClaim G X
end Refine.Helped.Shut
