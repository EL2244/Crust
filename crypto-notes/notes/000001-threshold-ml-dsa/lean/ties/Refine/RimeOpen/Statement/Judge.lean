import Refine.RimeOpen.Statement.Calls
import Rime.Proof.OpenForm.Spec
import Refine.Rime.Statement.Coordinator
/-! # The coordinator of the open form

judge.rs tests each message of each signer, and a message that fails convicts its sender. The tests are those of the model,
Rime.OpenForm.Blame.judge. The requests, the order of blame, the choice of a signature, the counts and the suspects are
written here from the specification. Each claim says that a call returns. Two groups with one name of the key have no
claim together. The calls committed, revealed and signed convict the least signer whose value does not decode or fails the
judge on the request that was sent to it. They pass over a signer that was named silent or whose value is empty, and then end with
Abort::Nobody if they convict nobody. Else they give the next handles, the next requests (or Abort::Nobody if no attempt has a pick),
or the signature of the first live attempt that all signers answered and that combines, if there is one. No clause says
that honest responses combine. A signer whose value marks each attempt that has a pick and is idle at the others is not convicted on it, nor is one that sends
an empty value, or, in the order for two
signers, a reply that ends after a Reveal part that passes. A suspect can be honest, and where begin gives Abort::Nobody no clause here names the suspects,
which Statement/Face does for the public call. The
audit opens 4 of the K + 4 nonces of a signer, and the host draws its bytes afresh once all commitments and the message are in. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-- What the coordinator keeps of a session: the number of calls that have passed (255 once a verdict, or the lack of any pick, has ended it), the signer
set, the batch of each signer as the model's judge reads it, the silent signers, and the outcomes of Sign. -/
structure Record (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  (step : ℕ) (S : SignerSet (G φ κ)) (batch : Fin ℓ.n → Batch ℓ (φ.world κ)) (quiet : Finset (Fin ℓ.n))
  (outs : Fin ℓ.n → Fin ℓ.K → Outcome)
variable (O : Oracles φ κ) (g : Group (G φ κ)) (t : Record φ κ)
def Record.ended : Record φ κ := { t with step := 255 }
/-- The model's judge on the value v of signer j, at the request r. -/
def Judged (j : Fin ℓ.n) (r : Req ℓ (φ.world κ)) (v : Value ℓ (φ.world κ)) : Prop :=
  value (oracle O) () (judge none g j r (some (t.batch j)) v)
/-- The value of each kind as bytes. -/
def valueBytes : Value ℓ (φ.world κ) → Bytes
  | .offer u => u.bytes | .commit v => commitBytes v | .reveal v => revealBytes v | .sign v => signBytes v
def Record.sd (j : Fin ℓ.n) : Seed := ((t.batch j).sd).getD 0
/-- The request that the coordinator sent to signer j at the step. The judge reads no signature of a Sign request. -/
def Record.request (j : Fin ℓ.n) : Req ℓ (φ.world κ) :=
  let b := t.batch j
  match t.step, b.asked, b.sd with
  | 0, _, _ => .commit b.u b.salt t.S
  | 2, some c, _ => .reveal b.u c.pick c.cms c.sealed c.ctx c.M
  | _, some _, _ => .sign b.u (fun k => ((t.batch k).sd).getD 0) (fun _ => 0)
  | _, _, _ => .offer
/-- A signer's value fails where it decodes to no value of the step's kind that the judge passes. -/
def Record.Fails (kind : Value ℓ (φ.world κ) → Prop) (j : Fin ℓ.n) (b : Bytes) : Prop :=
  ¬ ∃ v, kind v ∧ valueBytes v = b ∧ Judged O g t j (t.request j) v
/-- The strings encode these values, which the judge passes. -/
def Record.Took (v : Slice (alloc.vec.Vec U8)) (w : Fin ℓ.n → Value ℓ (φ.world κ)) : Prop :=
  ∀ j ∈ t.S.1, valueBytes (w j) = entry v.val (Rime.Tie.listOf t.S.1) j ∧ Judged O g t j (t.request j) (w j)
/-- The least signer of S that replied and fails, by its number, or else nobody if a signer was silent. -/
def Record.verdict (fails : Fin ℓ.n → Prop) : Option Why :=
  ((Rime.Tie.listOf t.S.1).find? fun j => decide (j ∉ t.quiet ∧ fails j)).map (fun j => .party (j.val + 1)) <|>
    if t.quiet = ∅ then none else some .nobody
/-- The record in which the signers with an empty value in v are silent too. -/
def Record.heard (v : Slice (alloc.vec.Vec U8)) : Record φ κ :=
  { t with quiet := t.quiet ∪ t.S.1.filter fun j => entry v.val (Rime.Tie.listOf t.S.1) j = [] }
/-- The call at the step k: at another step or count it refuses and changes nothing, and a verdict ends the session. -/
def AtStep (R : rime.judge.OpenSession → Record φ κ → Prop) (k : ℕ) (v : Slice (alloc.vec.Vec U8)) (r : Res α)
    (x' : rime.judge.OpenSession) (kind : Value ℓ (φ.world κ) → Prop) (next : Prop) : Prop :=
  if t.step ≠ k ∨ v.length ≠ ℓ.t then Refuses r .refused ∧ R x' t else
    ((t.heard v).verdict fun j => t.Fails O g kind j (entry v.val (Rime.Tie.listOf t.S.1) j)).elim next fun w =>
      Refuses r w ∧ R x' (t.heard v).ended

/-- What a Reveal request holds: the digests of the signers and the live parts of the sum of their padded commitments. -/
def Record.ask (pick : Key) (ctx msg : Bytes) : Asked ℓ :=
  ⟨pick, fun j => if j ∈ t.S.1 then ((t.batch j).kept.map (·.1)).getD 0 else 0,
    fun m => ∑ j ∈ t.S.1, ((t.batch j).kept.map (·.2.1 (live ℓ.K pick m))).getD 0, ctx, msg⟩
/-- The request that went to all signers. -/
def Record.asked : Option (Asked ℓ) := (Rime.Tie.listOf t.S.1).head?.bind fun j => (t.batch j).asked
def Record.content (c : Asked ℓ) : Content ℓ := value (oracle O) () (Rime.OpenForm.Blame.content g t.S c)
/-- The sum of the pads, the opened sum of a live attempt, and the picks. -/
def Record.pad : Index ℓ → Wrap ℓ.t := ∑ j ∈ t.S.1, (hs O (.cm g.gid j t.S (t.sd j))).2
def Record.opened (c : Asked ℓ) (m : Fin ℓ.K) : Vec 6 Fq := dec ℓ.t (c.sealed m - t.pad O g (live ℓ.K c.pick m))
def Record.picks (c : Asked ℓ) : Fin ℓ.K → Option Pick :=
  value (oracle O) () (Open.picks g Rime.OpenForm.Blame.stock (Record.content O g t c) (t.pad O g))
/-- The attempts with a pick, once the Reveal values have passed. -/
def Record.made : ℕ :=
  if ∀ j ∈ t.S.1, (t.batch j).sd.isSome then t.asked.elim 0 fun c => (Finset.univ.filter fun m => (t.picks O g c m).isSome).card else 0
/-- The model's Combine on the pick x and the sum z of the responses, encoded, if FIPS 204's Verify accepts it within the bounds of the crate mldsa. -/
def signatureAt (mu ctx msg : Bytes) (opened : Vec 6 Fq) (x : Pick) (z : Vec 5 Fq) : Option Bytes :=
  let C := cells g.A ℓ.hidden opened
  ((((List.finRange 8).find? fun j => decide (x.point = mu ++ w1Encode (C.w1 j))).bind fun j =>
    combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)).map sigBytes).filter fun s =>
      Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode msg s ctx = some (some true)
def responseOf : Outcome → Vec 5 Fq | .answer z => modq z | _ => 0
/-- All signers responded to live attempt m. -/
def Record.Every (z : Fin ℓ.n → Fin ℓ.K → Outcome) (m : Fin ℓ.K) : Prop := ∀ j ∈ t.S.1, codeOf (z j m) = 1
/-- The signature of the first live attempt that all signers answered and that combines. -/
def Record.first (z : Fin ℓ.n → Fin ℓ.K → Outcome) : Option Bytes := t.asked.bind fun c =>
  (List.finRange ℓ.K).findSome? fun m => if t.Every z m then (t.picks O g c m).bind fun x =>
    signatureAt O g (Record.content O g t c).mu c.ctx c.M (t.opened O g c m) x (∑ j ∈ t.S.1, responseOf (z j m)) else none
/-- The abstentions of a signer, and the signers whom the coordinator suspects: the silent ones, or else those with the
most abstentions. -/
def Record.marks (j : Fin ℓ.n) : ℕ := if t.step = 4 then (Finset.univ.filter fun m => codeOf (t.outs j m) = 3).card else 0
def Record.suspects : Finset (Fin ℓ.n) :=
  if t.quiet ≠ ∅ then t.quiet else t.S.1.filter fun j => 0 < t.marks j ∧ ∀ i ∈ t.S.1, t.marks i ≤ t.marks j

variable [X : rime.Ext]
/-- The claims on the coordinator of the open form for the group g, where R relates the code's session to the record. -/
structure Judges (R : rime.judge.OpenSession → Record φ κ → Prop) (y : group.Group) : Prop where
  begin : ∀ (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)), (∀ h ∈ hds.val, Room h.val.length) →
    rime.judge.OpenSession.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ℓ.t ∨ salts.length ≠ ℓ.t then Refuses r .refused else
      let l := Rime.Tie.listOf S.1
      (l.find? fun j => decide ((entry hds.val l j).length ≠ 64 ∧ entry hds.val l j ≠ [])).elim
        (if ∃ j ∈ S.1, entry hds.val l j = [] then Refuses r .nobody else
          let b (j : Fin ℓ.n) : Batch ℓ (φ.world κ) := ⟨fix 64 (entry hds.val l j), (salts.val.map key).getD (l.idxOf j) 0, S, none, none, none⟩;
          Gives r fun z => Each z.2.val l (fun j => commitRequestBytes (b j).u (b j).salt S) ∧ R z.1 ⟨0, S, b, ∅, fun _ _ => .idle⟩)
        fun j => Refuses r (.party (j.val + 1)) ⦄
  silent : ∀ x t (q : U16), R x t → rime.judge.OpenSession.silent x q ⦃ x' =>
    R x' { t with quiet := t.quiet ∪ t.S.1.filter fun j => q.val.testBit j.val } ⦄
  committed : ∀ x t v, R x t → rime.judge.OpenSession.committed x y v ⦃ r x' =>
    AtStep O g t R 0 v r x' (fun w => w matches .commit _) (∀ c : Fin ℓ.n → Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig,
      t.Took O g v (fun j => .commit (c j)) →
        Gives r (fun out => Each out.val (Rime.Tie.listOf t.S.1) fun j => (c j).2.2.2.bytes) ∧
          R x' { t with step := 1, batch := fun j => { t.batch j with kept := some ((c j).1, (c j).2.1, (c j).2.2.1) } }) ⦄
  reveal : ∀ x t ctx msg aud, R x t → Room msg.length → rime.judge.OpenSession.reveal x y ctx msg aud ⦃ r x' =>
    if 255 < ctx.length ∨ t.step ≠ 1 then Refuses r .refused ∧ R x' t else
      let c := t.ask (key aud) (bytes ctx.val) (bytes msg.val)
      Gives r (fun out => Each out.val (Rime.Tie.listOf t.S.1) fun j =>
        revealRequestBytes (t.batch j).u c.pick t.S c.cms c.sealed c.ctx c.M) ∧
      R x' { t with step := 2, batch := fun j => { t.batch j with asked := some c } } ⦄
  revealed : ∀ x t v, R x t → rime.judge.OpenSession.revealed x y v ⦃ r x' =>
    AtStep O g t R 2 v r x' (fun w => w matches .reveal _) (∀ z : Fin ℓ.n → Seed × List Seed × B 4627,
      t.Took O g v (fun j => .reveal (z j)) →
        let t' : Record φ κ := { t with step := 3, batch := fun j => { t.batch j with sd := some (z j).1 } }
        if ∀ c ∈ t.asked, ∀ m, t'.picks O g c m = none then Refuses r .nobody ∧ R x' t.ended else
          Gives r (fun out => Each out.val (Rime.Tie.listOf t.S.1) fun j =>
            signRequestBytes (t.batch j).u t.S j (fun k => (z k).1) fun k => (z k).2.2) ∧ R x' t') ⦄
  signed : ∀ x t v, R x t → rime.judge.OpenSession.signed x y v ⦃ r x' =>
    AtStep O g t R 3 v r x' (fun w => w matches .sign _) (∀ z : Fin ℓ.n → Fin ℓ.K → Outcome, t.Took O g v (fun j => .sign (z j)) →
      Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ R x' { t with step := 4, outs := z }) ⦄
  attempts : ∀ x t, R x t → rime.judge.OpenSession.attempts x ⦃ a b =>
    a.val = t.made O g ∧ b.val = if t.step = 4 then (Finset.univ.filter (t.Every t.outs)).card else 0 ⦄
  suspects : ∀ x t, R x t → rime.judge.OpenSession.suspects x ⦃ s => s.val = setNo t.suspects ⦄
  split : ∀ (j : U16) (b : Slice U8), rime.judge.OpenSession.split_reply j b ⦃ r =>
    if 0 < b.length ∧ b.length < 4867 then Refuses r (.party j.val) else Gives r fun z => z.1.val = b.val.take 4867 ∧ z.2.val = b.val.drop 4867 ⦄
  /-- The face calls request_pair, which gives the result of this call (Host.Notes). -/
  pair : ∀ x t (own : U16) (b c : Slice U8), R x t → Room b.length → rime.judge.OpenSession.pair_request x y own b c ⦃ r =>
    if ℓ.t ≠ 2 ∨ t.step ≠ 2 ∨ ∀ j ∈ t.S.1, own.val ≠ j.val + 1 then Refuses r .refused else
    if t.quiet ≠ ∅ ∨ c.val = [] then Refuses r .nobody else ∀ j ∈ t.S.1, own.val = j.val + 1 →
      if t.Fails O g (· matches .reveal _) j (bytes c.val) then Refuses r (.party own.val) else
        Gives r fun out => out.val = b.val ++ c.val.take 48 ++ c.val.drop 240 ⦄
  /-- A call with the group of another key is refused, and changes nothing. -/
  foreign : ∀ x t (y' : group.Group) v ctx msg aud own b c, R x t → dig y'.gid ≠ g.gid →
    rime.judge.OpenSession.committed x y' v ⦃ r x' => Refuses r .refused ∧ R x' t ⦄ ∧
    rime.judge.OpenSession.reveal x y' ctx msg aud ⦃ r x' => Refuses r .refused ∧ R x' t ⦄ ∧
    rime.judge.OpenSession.revealed x y' v ⦃ r x' => Refuses r .refused ∧ R x' t ⦄ ∧
    rime.judge.OpenSession.signed x y' v ⦃ r x' => Refuses r .refused ∧ R x' t ⦄ ∧
    rime.judge.OpenSession.pair_request x y' own b c ⦃ r => Refuses r .refused ⦄
end Rime.Tie.OpenTie
