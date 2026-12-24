import Refine.MoulinUnaided.Statement.Reading
import Refine.MoulinUnaided.Statement.Signing
import Refine.MoulinUnaided.Statement.Store
/-! # Honest runs on bytes

These claims speak of the specification, not of the code. They say that honest parties and an honest coordinator go on together. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- The parties at these places share the list of parties, the digest and their pair keys. -/
def Alike (ps : Parties) (dg : Bytes) (ch : ℕ → Chan) : Prop := ∀ i ∈ ps.places .all,
  (ch i).parties = ps ∧ (ch i).place = i ∧ (ch i).party ∧ (ch i).dg = dg ∧ ∀ k ∈ ps.places .all, (ch i).key k = (ch k).key i
/-- Each sender has sent its message in its form, and no message is owed. -/
def Gather.Sent (g : Gather) (O : Calls) (ch : ℕ → Chan) (data : ℕ → List Bytes) : Prop := g.owing = [] ∧ ∀ i y, g.came i = some y →
  y = (ch i).message O ⟨g.fields, data i⟩ ∧ Fits (g.fields.flatMap (·.sent g.parties i)) y ∧ List.Forall₂ (Sized (ch i)) g.fields (data i)
/-- Each party, old or new, takes the reply. It reads its private bytes and the common bytes of the fields that go to it,
and the reply moves the digest dg as it does at the coordinator. -/
def Takes : Prop := ∀ O ch data (g : Gather) handed dg, Alike g.parties dg ch → g.parties.Fine → (∀ f ∈ g.fields, f.Fine g.parties) →
  Hands g handed → g.Sent O ch data → ∀ j ∈ g.parties.places .all,
  ∃ l, (ch j).receive O ⟨g.fields, data j⟩ (g.reply handed O j) = .ok (l, (ch j).absorb O l) ∧
    l.digest O dg = (g.landed handed).digest O dg ∧ l.own = g.fields.zipIdx.map (fun (f, i) => g.own handed j i f) ∧
    ∀ i f, g.fields[i]? = some f → f.ReadBy g.parties j → l.common.getD i [] = g.common handed i f
/-- In a field that hands each reader its own entry, place j gets from each sender k the entry x k j that k wrote for it. -/
def Routed : Prop := ∀ O ch data (g : Gather) handed dg i f (x : ℕ → ℕ → Bytes), Alike g.parties dg ch → g.Sent O ch data →
  g.fields[i]? = some f → f.route = .handed → (∀ k j, (x k j).length = len (f.entryOf g.parties k)) →
  (∀ k ∈ g.parties.places f.src, (data k).getD i [] = (g.parties.others f.dst k).flatMap (x k)) →
  ∀ j ∈ g.parties.places f.dst, g.own handed j i f = (g.parties.others f.src j).flatMap (x · j)
/-- A padded round of signing returns the sums of the signers' values. -/
def Summed : Prop := ∀ O ch (g : Gather) dg ι n (v : ℕ → Fin n → Fp), Alike g.parties dg ch → g.fields = [.values n] →
  g.Sent O ch (fun i => (padded O (ch i) ι (List.ofFn (v i))).data) →
  (g.landed []).values P 0 = List.ofFn ((g.parties.places .signers).map v).sum

/-- Each party encapsulates, and gets the ciphertexts that were made for it. If each of these ciphertexts has 1,568 bytes and
decapsulates to its secret, then each party sets its keys, and both ends of a pair hold one key. -/
def Paired : Prop := ∀ O (K : Kem) (ps : Parties) (ch : ℕ → Chan) (coins : ℕ → Coins) (old new : Com) (seed : ℕ → Bytes) ctx
    (mine : ℕ → List (Bytes × Bytes)), let x i j := (mine i).getD ((ps.keyed i).idxOf j) default
  (∀ i ∈ ps.places .all, (ch i).parties = ps ∧ (ch i).place = i ∧ encapsulate O K (ch i) (coins i) old new = .ok (mine i) ∧
    ∀ j ∈ ps.keyed i, K.dec (seed j) (x i j).1 = some (x i j).2 ∧ (x i j).1.length = 1568) →
  ∃ ch' : ℕ → Chan, ∀ i ∈ ps.places .all, setKeys O K (ch i) (seed i) ctx (mine i) ((ps.keyed i).flatMap fun k => (x k i).1) = .ok (ch' i) ∧
    ∀ j ∈ ps.keyed i, (ch' i).key j = (ch' j).key i
/-- The coordinator's pick and signature for an attempt are those of Machine.gather. -/
def Gathers : Prop := ∀ g ok n (m : Machine) key msg k pub W' Z (f : Fixed) (t : Item),
  let H := fun y => g (.hash y); let A := g (.expandA key.1)
  f.pk = ⟨key.1, A, key.2⟩ → t.a.pub = pubDigits k A pub → t.ypub = liftVec k.lift₁ pub.1 0 →
  play g ok (m.gather n key msg k pub W' Z) = some (match f.shareV H msg t W' with
    | some (p, _) => ((none, (f.signature H msg ⟨t, W', p⟩ Z).toList.map .signature), m.set n none)
    | none => ((none, []), m), [])

/-- The bytes that a party sends. -/
def spoken {A : Type} : Except Abort (Step A) → Bytes | .ok (.send y) | .ok (.last y) | .ok (.store _ y) => y | _ => []
/-- An honest network for at most n rounds: the coordinator takes the messages ys that are owed and closes the round, and
each party takes its reply. -/
def relay {σ A B : Type} (O : Calls) (S : ℕ → Session σ A B) (T : Session σ A B) :
    ℕ → (ℕ → Option (Party σ)) → (ℕ → Bytes) → Coordinator σ → Except Abort B
  | 0, _, _, _ => .error .OutOfTurn
  | n + 1, ps, ys, c => do
    let c ← c.owing.foldlM (fun c j => (fun _ => (c.take j (ys j)).2) <$> (c.take j (ys j)).1) c
    let t ← (c.close O T).1
    let next j := Party.round O (S j) (ps j) (t.reply j)
    match t.done with
    | some b => pure b
    | none => relay O S T n (fun j => (next j).2) (fun j => spoken (next j).1) (c.close O T).2
/-- The signers and the coordinator agree on the session, the key and the public values of a batch, and the coordinator opens the session c with the request y. -/
def OneBatch (O : Calls) (b : ℕ → Batch) (bc : Batch) (ns : List ℕ) (msg : Bytes) (c : Coordinator Request) (y : Bytes) : Prop :=
  let ps := bc.ch.parties
  ps.Fine ∧ ps.new = 0 ∧ Alike ps bc.ch.dg (fun i => (b i).ch) ∧ bc.ch.sid.length < 2 ^ 61 ∧ msg.length < 2 ^ 61 ∧
  (∀ i ∈ ps.places .all, (b i).ch.sid = bc.ch.sid ∧ (b i).fixed.pk = bc.fixed.pk ∧
    List.Forall₂ (Option.Rel fun t u => t.a.pub = u.a.pub) (b i).left bc.left) ∧ (bc.request O ns msg).1 = .ok (c, y)
/-- The signature of one attempt, which is u at the coordinator and t i at signer i, on the sums of the signers' four shares. -/
def outcome (H : Bytes → Out) (S : List ℕ) (f : ℕ → Fixed) (fc : Fixed) (msg : Bytes) (t : ℕ → Item) (u : Item) : Option Sig :=
  let W' := (S.map fun i => (f i).shareW (t i)).sum
  (fc.shareV H msg u W').bind fun (p, _) =>
    let v' := (S.map fun i => (((f i).shareV H msg (t i) W').map (·.2)).getD 0).sum
    let σ' := (S.map fun i => (f i).shareCheck ⟨t i, W', p⟩ v').sum
    fc.signature H msg ⟨u, W', p⟩ (S.map fun i => (f i).shareZ ⟨t i, W', p⟩ σ').sum
/-- The signatures of the listed attempts that have one. -/
def outcomes (H : Bytes → Out) (b : ℕ → Batch) (bc : Batch) (ns : List ℕ) (msg : Bytes) : List Sig :=
  ns.filterMap fun n => (bc.left.getD n none).bind fun u => outcome H (bc.ch.parties.places .signers)
    (fun i => (b i).fixed) bc.fixed msg (fun i => ((b i).left.getD n none).getD u) u
/-- Then each signer starts on the request, and within four rounds the coordinator ends with these signatures, each
of which the verifier accepts. -/
def Finishes : Prop := ∀ O H b bc ns msg c y, OneBatch O b bc ns msg c y → (∀ n ∈ ns, n < 256) →
  let sigs := outcomes H b bc ns msg
  ∃ (p : ℕ → Party Request) (ys : ℕ → Bytes), (∀ i ∈ bc.ch.parties.places .all, ((b i).start O y msg).1 = .ok (p i, ys i)) ∧
    relay O (fun i => signing O H (b i)) (signing O H bc) 4 (fun i => some (p i)) ys c = .ok sigs ∧
    ∀ s ∈ sigs, Gives H (accepts call 55 bc.fixed.pk msg s) True
/-- The premises can be met: a KEM that always answers and decapsulates, and two signers with one batch that gives a signature.
That batch has key 0 and matrix 0, under a constant hash, and in the proof it signs the empty message by the plain start. -/
def Possible : Prop := (∃ K : Kem, ∀ k r, ∃ x ∈ K.enc k r, x.1.length = 1568 ∧ ∀ seed, K.dec seed x.1 = some x.2) ∧
  ∀ O, ∃ H b bc ns msg c y, OneBatch O b bc ns msg c y ∧ (∀ n ∈ ns, n < 256) ∧ bc.ch.parties.signers.length = 2 ∧
    outcomes H b bc ns msg ≠ []
def HonestRun : Prop := Takes ∧ Routed ∧ Summed ∧ Paired ∧ Gathers ∧ Finishes ∧ Possible
end Refine.MoulinUnaided.Wire
