import Refine.RimeOpen.Statement.Keys
/-! # The calls of a party of the open form

Each claim says that a call of open.rs returns on all incoming bytes and gives the bytes of the model's reply, the model's
next state, or a refusal with its reason where the model gives nothing. The model is Open.step at caps that allow every
step, since the code keeps no count, and on a link that holds the one state that the call takes. The code also answers
orders that one link of the model cannot hold, such as a Commit on the next handle while a commitment waits; the game of
Rime/OpenForm/Model/Game.lean has these orders, and its reduction pays one more Offer for each Commit. Each step takes its state by
value, so the compiler lets a caller use it once; the translation does not show this. The host draws new fresh bytes for
each call, copies no state and keeps the counts, since repeated bytes or a copied state give two responses on one nonce. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-! ## Bytes -/
def commitRequestBytes (u : Dig) (salt : Key) (S : SignerSet (G φ κ)) : Bytes := u.bytes ++ salt.bytes ++ le16 (setNo S.1)
def commitBytes (x : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) : Bytes := x.1.bytes ++ wraps x.2.1 ++ listBytes x.2.2.1 ++ x.2.2.2.bytes
def revealRequestBytes (u : Dig) (pick : Key) (S : SignerSet (G φ κ)) (cms : Fin ℓ.n → Dig) (padded : Fin ℓ.K → Wrap ℓ.t) (ctx M : Bytes) :
    Bytes := u.bytes ++ pick.bytes ++ members S.1 (cms ·) ++ wraps padded ++ .ofNat 256 ctx.length :: ctx ++ M
def revealBytes (x : Seed × List Seed × B 4627) : Bytes := x.1.bytes ++ x.2.1.flatMap B.bytes ++ x.2.2.bytes
def signRequestBytes (u : Dig) (S : SignerSet (G φ κ)) (i : Fin ℓ.n) (sd : Fin ℓ.n → Seed) (sig : Fin ℓ.n → B 4627) : Bytes :=
  u.bytes ++ (Rime.Tie.listOf S.1).flatMap (fun j => (sd j).bytes) ++ (Rime.Tie.listOf (S.1.erase i)).flatMap fun j => (sig j).bytes
/-- The code of an outcome: 0 idle, 1 a response, 2 an excuse, 3 a mark. -/
def codeOf : Outcome → ℕ | .idle => 0 | .answer _ => 1 | .excuse _ => 2 | .mark => 3
/-- A response goes as 2^19 - z in 20 bits for each value. -/
def outcomeBytes : Outcome → Bytes
  | .answer z => bitPack 20 fun i => (2 ^ 19 - z i).toNat | .excuse cs => cs.bytes | _ => []
/-- Two bits for each attempt, four to a byte, low bits first. -/
def codesBytes {K : ℕ} (c : Fin K → ℕ) : Bytes := Rust.le ((2 * K + 7) / 8) (∑ k : Fin K, c k * 4 ^ k.val)
def signBytes (r : Fin ℓ.K → Outcome) : Bytes := codesBytes (fun k => codeOf (r k)) ++ (List.finRange ℓ.K).flatMap fun k => outcomeBytes (r k)

/-! ## States -/
structure Links (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  offer : Group (G φ κ) → Held (G φ κ) → open.OpenOffer → Seed × Dig → Prop
  committed : Group (G φ κ) → Held (G φ κ) → open.OpenCommitted → Token ℓ (φ.world κ) → Prop
  request : Group (G φ κ) → Held (G φ κ) → open.OpenRequest → Token ℓ (φ.world κ) → Req ℓ (φ.world κ) → Prop
  revealed : Group (G φ κ) → Held (G φ κ) → open.OpenRevealed → Token ℓ (φ.world κ) → Content ℓ → Prop
variable [X : rime.Ext] (O : Oracles φ κ) (R : Links φ κ)
def owns (w : session.Owner) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop := dig w.gid = g.gid ∧ w.i.val = number a.i
/-- The link of a process that holds an offer alone, a commitment, or a commitment and a request. -/
def ofOffer (o : Seed × Dig) : Link ℓ (φ.world κ) := ⟨some o, none⟩
def ofToken (k : Token ℓ (φ.world κ)) (c : Option (Content ℓ)) : Link ℓ (φ.world κ) := ⟨none, some (k, c)⟩

/-- The bytes are a Reveal request on the signer set S. -/
def IsAsk (S : SignerSet (G φ κ)) (b : Bytes) : Req ℓ (φ.world κ) → Prop
  | .reveal u pick cms padded ctx M => ctx.length < 256 ∧ b = revealRequestBytes u pick S cms padded ctx M
  | _ => False
/-- Why Sign refuses: a seed that does not open its commitment or another signer that did not sign the session, both of
which the coordinator tests first, no attempt with a pick, and the test on the sums. -/
def signBlame (g : Group (G φ κ)) (a : Held (G φ κ)) (S : SignerSet (G φ κ)) (c : Content ℓ) (sd : Fin ℓ.n → Seed) (sig : Fin ℓ.n → B 4627) : Why :=
  (((listOf S.1).find? fun j => decide ((hs O (.cm g.gid j S (sd j))).1 ≠ c.cms j)).map
      (fun _ => Why.coordinator) <|>
    ((listOf (S.1.erase a.i)).find? fun j => decide (¬ ∃ v ∈ g.vs j,
      φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true)).map fun _ => Why.coordinator).getD
    (if ∀ m, runAs O a () (picks g fips c (∑ j ∈ S.1, (hs O (.cm g.gid j S (sd j))).2)) m = none then .refused else .nobody)
/-- A call that reads a Reveal request from the bytes b, for a state with the token k. -/
def OnAsk (g : Group (G φ κ)) (a : Held (G φ κ)) (k : Token ℓ (φ.world κ)) (b : Bytes) (r : Res α) (P : α → Req ℓ (φ.world κ) → Prop) : Prop :=
  ((∀ y, ¬ IsAsk k.S b y) → Refuses r .malformed) ∧ ∀ u pick cms padded ctx M, IsAsk k.S b (.reveal u pick cms padded ctx M) →
    if u ≠ k.u then Refuses r .refused else if cms a.i ≠ (runAs O a () (values g a.toShare k)).cm then Refuses r .coordinator else
      Gives r (P · (.reveal u pick cms padded ctx M))

/-- After n bytes come a context with its length in one byte, and a message. -/
def Long (n : ℕ) (b : Bytes) : Prop := ∃ c ∈ b[n]?, n + 1 + c.val ≤ b.length
/-- The two bytes after the first n name a signer set that holds i. -/
def Among (i : Fin ℓ.n) (n : ℕ) (b : Bytes) : Prop := ∃ S : Finset (Fin ℓ.n), S.card = ℓ.t ∧ i ∈ S ∧ le16 (setNo S) <+: b.drop n

/-- The claims on a signer x of the open form that holds the share a of the group g. -/
structure Signs (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  offer : ∀ fresh, open.Signer.open_offer x fresh ⦃ r => let y := step O g a (seed fresh) .offer ⟨none, none⟩
    ∃ u ∈ y.1, ∃ o ∈ y.2.1.offer, Gives r fun z => bytes z.2.val = u.bytes ∧ R.offer g a z.1 o ⦄
  commit : ∀ c o b fresh, R.offer g a c o → open.Signer.open_commit x c b fresh ⦃ r =>
    ((∀ u salt (S : SignerSet (G φ κ)), bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
    ∀ u salt (S : SignerSet (G φ κ)), bytes b.val = commitRequestBytes u salt S → if a.i ∉ S.1 then Refuses r .malformed else
      if u ≠ o.2 then Refuses r .refused else
        let y := step O g a (seed fresh) (.commit u salt S) (ofOffer o)
        Matches r y.1 .nobody fun z rep => bytes z.2.2.val = commitBytes rep ∧
          (∃ k, y.2.1.other = some (k, none) ∧ R.committed g a z.1 k) ∧ ∃ o' ∈ y.2.1.offer, R.offer g a z.2.1 o' ⦄
  read : ∀ c k b, R.committed g a c k → open.Signer.read_open_reveal x c b ⦃ r => OnAsk O g a k (bytes b.val) r (R.request g a · k) ⦄
  asks : ∀ q k u pick cms padded ctx M, R.request g a q k (.reveal u pick cms padded ctx M) →
    open.OpenRequest.impl.signers q ⦃ s => s.val = setNo k.S.1 ⦄ ∧ open.OpenRequest.context q ⦃ y => bytes y.val = ctx ⦄ ∧
      open.OpenRequest.message q ⦃ y => bytes y.val = M ⦄
  /-- The approval names the key id, which must be the signer's. -/
  reveal : ∀ q k u pick cms padded ctx M id s c m, R.request g a q k (.reveal u pick cms padded ctx M) →
    open.Signer.open_reveal x q id s c m ⦃ r =>
      if ¬ (dig id = g.gid ∧ s.val = setNo k.S.1 ∧ bytes c.val = ctx ∧ bytes m.val = M) then Refuses r .refused else
      let y := step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)
      Matches r y.1 .nobody fun z rep => bytes z.2.val = revealBytes rep ∧
        ∃ cn, y.2.1.other = some (k, some cn) ∧ R.revealed g a z.1 k cn ⦄
  sign : ∀ w k cn b, R.revealed g a w k cn → open.Signer.open_sign x w b ⦃ r =>
    (b.length ≠ 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) → Refuses r .malformed) ∧
    ∀ u sd sig, bytes b.val = signRequestBytes u k.S a.i sd sig → if u ≠ k.u then Refuses r .refused else
      Matches r (step O g a () (.sign u sd sig) (ofToken k (some cn))).1 (signBlame O g a k.S cn sd sig)
        fun z rep => bytes z.val = signBytes rep ⦄
  /-- Two signers: the request is a Reveal request, then the other signer's seed and signature, and the answer is Reveal, then Sign. -/
  readPair : ∀ c k b, R.committed g a c k → open.Signer.read_open_pair x c b ⦃ r =>
    if ℓ.t ≠ 2 ∨ b.length < 4675 then Refuses r .malformed else OnAsk O g a k ((bytes b.val).take (b.length - 4675)) r
      fun z y => R.request g a z.1 k y ∧ bytes z.2.val = (bytes b.val).drop (b.length - 4675) ⦄
  signPair : ∀ q k u pick cms padded ctx M id s c m (other : Slice U8), R.request g a q k (.reveal u pick cms padded ctx M) →
    open.Signer.open_reveal_and_sign x q id s c m other ⦃ r => if other.length ≠ 4675 then Refuses r .malformed else
      if ¬ (dig id = g.gid ∧ s.val = setNo k.S.1 ∧ bytes c.val = ctx ∧ bytes m.val = M) then Refuses r .refused else
      let y := step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)
      y.1.elim (Refuses r .nobody) fun rep => if ℓ.t ≠ 2 then Refuses r .malformed else
        let sd (j : Fin ℓ.n) : Seed := if j = a.i then rep.1 else fixed 48 other.val
        let sig (_ : Fin ℓ.n) : B 4627 := fixed 4627 (other.val.drop 48)
        ∃ cn, y.2.1.other = some (k, some cn) ∧ Matches r (step O g a () (.sign u sd sig) y.2.1).1 (signBlame O g a k.S cn sd sig)
          fun z rep' => bytes z.val = revealBytes rep ++ signBytes rep' ⦄
  /-- A state of another key or party is refused, for a reason that the request fixes. -/
  foreign : let n := 96 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K
    (∀ c b fresh, ¬ owns c.owner g a → open.Signer.open_commit x c b fresh ⦃ By (b.length = 98 ∧ Among a.i 96 (bytes b.val)) ⦄) ∧
    (∀ c b, ¬ owns c.owner g a → open.Signer.read_open_reveal x c b ⦃ By (Long n (bytes b.val)) ⦄ ∧ open.Signer.read_open_pair x c b
      ⦃ By (ℓ.t = 2 ∧ 4675 ≤ b.length ∧ Long n ((bytes b.val).take (b.length - 4675))) ⦄) ∧
    (∀ q id s c m other, ¬ owns q.c.owner g a → open.Signer.open_reveal x q id s c m ⦃ By True ⦄ ∧
      open.Signer.open_reveal_and_sign x q id s c m other ⦃ By (other.length = 4675) ⦄) ∧
    ∀ w b, ¬ owns w.c.owner g a → open.Signer.open_sign x w b ⦃ By (b.length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1)) ⦄
  /-- The other forms give a handle, which is a hash of the fresh bytes alone, and no state after it under this key. Their
  later steps refuse a state of another key or party, and no seed leaves for a repair. -/
  forms : (∀ fresh, session.Signer.offer x fresh ⦃ _ m =>
      bytes m.val = first (O.shake256 (frame "rime/open-65/handle" [(seed fresh).bytes])) 64 ⦄) ∧
    (∀ o b fresh, session.Signer.commit x o b fresh ⦃ By (b.length = 96 ∨ b.length = 98 + 64 * ℓ.t) ⦄ ∧
      once.Signer.commit_once x o b fresh ⦃ By (b.length = 98 ∧ Among a.i 96 (bytes b.val)) ⦄) ∧
    (∀ c b, pair.Signer.read_pair x c b ⦃ By False ⦄ ∧ (¬ owns c.owner g a → session.Signer.read_reveal x c b
      ⦃ By (Long (66 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K) (bytes b.val) ∧ Among a.i 64 (bytes b.val)) ⦄)) ∧
    (∀ q id s c m b, ¬ owns q.c.owner g a → session.Signer.reveal x q id s c m ⦃ By True ⦄ ∧
      pair.Signer.reveal_and_sign x q id s c m b ⦃ By (ℓ.t = 2 ∧ b.length = 48) ⦄ ∧
      pair.Signer.reveal_and_flag x q id s c m b ⦃ By (ℓ.t = 2 ∧ b.length = 48) ⦄) ∧
    (∀ c b, session.Signer.sign x c b ⦃ By True ⦄ ∧ session.Signer.flag x c b ⦃ By True ⦄ ∧ wanted.Signer.sign_wanted x c b ⦃ By True ⦄) ∧
    (∀ c b, ¬ owns c.owner g a → session.Signer.respond_to x c b
      ⦃ By (∃ (hd : Dig) (want : Fin ℓ.K → Bool), bytes b.val = hd.bytes ++ flagBytes want) ⦄) ∧
    (∀ c b, once.Signer.bind x c b ⦃ By (b.length = 64 + 64 * ℓ.t + 1920 * ℓ.K) ⦄ ∧
      once.Signer.ask_plain x c b ⦃ By (Long (96 + 64 * ℓ.t + 1920 * ℓ.K) (bytes b.val)) ⦄) ∧
    (∀ c b, ¬ owns c.x.owner g a → once.Signer.ask x c b
      ⦃ By (Long (66 + 48 * ℓ.t) (bytes b.val) ∧ ∀ y ∈ (bytes b.val)[66 + 48 * ℓ.t]?, y.val ≤ 189) ⦄) ∧
    (∀ q id s c m, ¬ owns q.b.x.owner g a → once.Signer.sign_once x q id s c m ⦃ By True ⦄) ∧
    (∀ o b fresh, stuck.Signer.hedged x o b fresh ⦃ By True ⦄) ∧ ∀ gid j ek, repair.Signer.repair_parcel x gid j ek ⦃ By True ⦄
end Rime.Tie.OpenTie
