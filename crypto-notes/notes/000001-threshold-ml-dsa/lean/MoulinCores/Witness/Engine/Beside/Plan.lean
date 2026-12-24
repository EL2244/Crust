import MoulinCores.Witness.Engine.Runs.MailSigns

/-! # A run on the messages of the engine beside corrupt parties that follow the steps

The adversary keeps a memory and an engine of its own. It answers each move of a corrupt party by the code of the game (`turn` and `engine`) on
them, with the known streams, its own salts and noise, and no secret of the key. All other moves go to the game. The coordinator is that of
`Runs/Mail`, where honest parties move first at salts, starts and passes. -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named

/-- The code of the engine's parties, where any party draws salts at any time. -/
def anyone {G : Setting} [G.Chosen] (X : G.Profile) : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .draw i, s => (fun a => (some a, { s with
      count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })) <$> sample (unif G.Dg)
  | c, s => engine X c s

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (N : Counts) (c : p.Crew)
  (write : ℕ → (F.setting C C').Msg → F.Str) (lead : p.Party) (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
variable (F C C') in
/-- The replies to moves. -/
abbrev Shows := Two (fun _ : Bytes => Out) (Turn.Reply (F := F) (F.Dg × (p.Party → F.Mac)) fun z : F.Mail C C' => Call.Ans _ z.call)
def mail (x : Bytes ⊕ F.Turn (F.Mail C C')) : F.MailPlayer C C' (Shows F C C' x) :=
  askOn (F.Dg × (p.Party → F.Mac)) (fun z : F.Mail C C' => Call.Ans _ z.call) x

/-! ## The corrupt parties -/
/-- Zero as each hidden key and blind. -/
def noSecrets (R : Rings p) : R.Secrets := 0
/-- The party that makes a step after the message. -/
def actor : MoulinCores.Call p → Option p.Party
  | .act _ (.top _ j _) | .act _ (.hear _ j _) | .act _ (.open _ j _) | .act _ (.tell _ j ..) | .act _ (.release _ j) | .act _ (.close _ j)
  | .drop j _ | .restart j => some j
  | _ => none
/-- The party that makes a move. -/
def mover : Bytes ⊕ F.Turn (F.Mail C C') → Option p.Party
  | .inr (.draw j) | .inr (.start j _) | .inr (.collect j _) | .inr (.fail j _) | .inr (.engine (.join j ..)) | .inr (.engine (.reply j ..))
  | .inr (.engine (.verdict j ..)) => some j
  | .inr (.late x _) => actor x
  | _ => none
/-- A result without its addresses, which signers do not read. -/
def stripped (r : (F.setting C C').Result) : (F.setting ∅ C').Result :=
  ⟨r.digest, r.shown, fun s o => (r.held s o).map fun h => ⟨none, h.point, h.value⟩⟩
variable (F C C') in
/-- The ports of `mailPorts`, for a memory in which each party may act. -/
def ownPorts : Ports F ∅ C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call where
  store := (F.mailPorts C C').store
  draw := (F.mailPorts C C').draw
  start := (F.mailPorts C C').start
  result j n := Option.map stripped <$> (F.mailPorts C C').result j n
  pass := (F.mailPorts C C').pass
/-- What the code of a corrupt party calls: the adversary's engine, whose hash is the game's, and the hashes of the game. Pads with a corrupt
party are left out as in the game, zero stands for the hidden keys and blinds, and a refused call for weights gives a fixed value. -/
def inside : (z : ((F.setting C C').Call ⊕ Bytes) ⊕ Wire.Table F.rings) → (F.setting C C').Real →
    F.MailPlayer C C' (Two (Two (Call.Ans _) fun _ => Out) Table.Val z × (F.setting C C').Real)
  | .inl (.inl z), a => (anyone X.profile z a).via fun y => mail (.inr (.engine (.hash y)))
  | .inl (.inr z), a => (·, a) <$> mail (.inl z)
  | .inr (.hash z), a => (fun o : Option z.Val => (o.getD (Table.law (.hash z)).support_nonempty.some, a)) <$> mail (.inr (.hash z))
  | .inr (.pads _), a => pure (0, a)
  | .inr (.secrets ..), a => pure (noSecrets F.rings, a)
variable (F C C') in
/-- The memory and the engine of the adversary. -/
abbrev Own := F.Home ∅ C' × (F.setting C C').Real
/-- A move of a corrupt party runs the code of the game on the adversary's side, with zero in place of the secret key. Other moves go to the game. -/
def mimic (k : Public) (x : Bytes ⊕ F.Turn (F.Mail C C')) (m : Own F C C') : F.MailPlayer C C' (Shows F C C' x × Own F C C') :=
  match x with
  | .inr x => if ∃ j ∈ C, mover (.inr x) = some j then
      (fun r => (r.1.1, r.1.2, r.2)) <$> (turn N (ownPorts F C C') (k.1, 0) x m.1).serve (inside X) m.2
    else (·, m) <$> mail (.inr x)
  | .inl z => (·, m) <$> mail (.inl z)

/-! ## The coordinator -/
/-- The calls of a batch, as moves of the game. -/
def toMail : (z : (F.setting C C').Call) → F.MailPlayer C C' (Call.Ans _ z)
  | .hash z => mail (.inr (.engine (.hash z))) | .join j n y _ => mail (.inr (.engine (.join j n y)))
  | .reply j n e _ => mail (.inr (.engine (.reply j n e))) | .verdict j n y => mail (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
variable (F C C') in
/-- The known streams. They are zero but for `side`, the part that serves the link and the check, which holds one arbitrary value. -/
def blank : (F.setting C C').Table := ⟨fun _ _ => (default, 0), fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩
variable (F C C') in
/-- The store after key generation, with zero at `C⁺`. -/
def keyStore (key : Key) : (F.setting C C').Store
  | .short n, i => if n.val = 16 then some (F.short.alg (key.2.1 i.2), F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (key.2.1 i.2)) 0) else none
  | .low, _ | .high, _ => none
variable (C) in
/-- The honest parties of a set, and then the corrupt ones. -/
def inOrder (S : Finset p.Party) : List p.Party := (S \ C).toList ++ (S ∩ C).toList
/-- Batch number `n`. It gives the last digest and the replies. -/
def mailBatch (k : Program) (n : ℕ) (g : F.Dg) : F.MailPlayer C C' (F.Dg × F.Values) := do
  let M := inOrder C (F.preparers c)
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order c k g salt))))) (g, 0)
  let u := plan X c k g 0 (blank F C C') 0 write lead (back k)
  let r ← (Post.post u.prog u.gather write (n + 1) () b.1 b.2).via toMail
  (inOrder C (p.signers c)).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j (n + 1)))
  pure r
/-- Three batches and the steps after the message, for all parties. -/
def mailRun (a₀ : F.Index) (g : F.Dg) (k : Public) (msg : Bytes) : F.MailPlayer C C' (Option Sig) := do
  let _ ← mailBatch X c write lead back .kits 0 g
  let r ← mailBatch X c write lead back .nonces 1 g
  let e ← mailBatch X c write lead back .attempts 2 r.1
  (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e.2 i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _)
variable (F C C') in
/-- The adversary's side after key generation: the public key, the known streams, and the named points of the key. -/
def firstOwn (k : Public) : Own F C C' := ({ desk := { book := { key := some k, keyed := True } } },
  { Real.first (blank F C C') with known := some fun _ => blank F C C', store := keyStore F C C' (k.1, 0) })
/-- The coordinator, which plays the corrupt parties. -/
def coordinator (a₀ : F.Index) (g : F.Dg) (msg : Bytes) : F.MailPlayer C C' (Option Sig) := do
  let some k ← mail (.inr (.key default 0)) | pure none
  mail (.inr (.engine (.fix fun _ => blank F C C')))
  Prod.fst <$> (mailRun X c write lead back a₀ g k msg).serve (mimic X N k) (firstOwn F C C' k)

/-- `signingOn` beside the corrupt set `C`: the stock verifier accepts the output on `msg`, and all honest signers have handed it to Top. -/
def signing (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) : Prog (F.setting C C').Call (Call.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N (F.mailPorts C C') key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
/-- Packed values read back. -/
def ReadsBack : Prop := ∀ k g x b, let P := (plan X c k g 0 (blank F C C') 0 write lead (back k)).prog
  P.bundle x = some b → ∀ τ : F.Values, back k x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x
/-- **A run on the messages of the engine can sign beside corrupt parties that follow the steps,** under the premises of `SignsOnEngine`, for each
corrupt set inside `C⁺`. -/
def SignsBeside : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (c : p.Crew) (k : ℕ) (ε : ℝ)
  (N : Counts) write lead back (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes), Joined X k → F.tagged = false → 16 ≤ k →
  F.rings.Ok ε → a₀.val = 0 → 1 ≤ N.tries → 1 ≤ N.tests → (∀ i, ∃ x, p.Inside i x) →
  (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) → (∀ P r y, X.read P r (write r y) = some y) →
  ReadsBack X c write lead back → 0 < (real X.profile).Pr (signing N (coordinator X N c write lead back a₀ (g 1) msg) msg)

/-! ## Under fixed functions -/
variable (hash : (z : (F.setting C C').Hash) → Hash.Ans _ z) (H : Bytes → Out) (T : (z : Wire.Table F.rings) → z.Val)
/-- On the digest `d` the coins meet no node, as the program `k` of the run reads them. -/
def Misses (k : Program) (g d : F.Dg) : Prop := ∀ r e, let o := order c k g fun _ => g
  ¬ Proof.Honest.Hits (o.program' (X.layout o)) r ((X.layout o).coins r (hash (.chain r d e)).2)
/-- `stepOn`, for any corrupt set. -/
def stepIn {Q Z β σ : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (h : (z : Q) → σ → PMF (A z × σ)) (key : Key) :
    (x : Bytes ⊕ F.Turn Z) → F.Home C C' × σ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home C C' × σ) :=
  under h fun x s => plainOn H T (match x with | .inl z => (·, s) <$> hashed z | .inr x => turn N E key x s)
/-- The honest parties of the engine, and the adversary's. -/
def parties (z : (F.setting C C').Call) (u : (F.setting C C').Real) : PMF (Call.Ans _ z × (F.setting C C').Real) := fixed hash (engine X.profile z u)
def owned (z : (F.setting C C').Call) (u : (F.setting C C').Real) : PMF (Call.Ans _ z × (F.setting C C').Real) := fixed hash (anyone X.profile z u)
/-- A move of the game. -/
abbrev onMail (key : Key) := stepIn N H T (F.mailPorts C C') (parties X hash) key
/-- A move of either side. -/
def both (key : Key) : (x : Bytes ⊕ F.Turn (F.Mail C C')) → Own F C C' × F.Home C C' × (F.setting C C').Real →
    PMF (Shows F C C' x × Own F C C' × F.Home C C' × (F.setting C C').Real) := under (onMail X N hash H T key) (mimic X N key.pub)
/-- The oracles as the adversary's side reads them. -/
def seen (W : Desk F.rings) : (z : Wire.Table F.rings) → z.Val
  | .hash z => if W.Answers z then T (.hash z) else (Table.law (.hash z)).support_nonempty.some
  | .pads _ => 0
  | .secrets .. => noSecrets F.rings
/-- A move on the adversary's side, beside the desk `W` of the game. -/
abbrev onOwn (key : Key) (W : Desk F.rings) := stepIn N H (seen T W) (ownPorts F C C') (owned X hash) (key.1, 0)
/-- One memory for all parties. -/
def merged (M : F.Home ∅ C') (s : F.Home C C') : F.Home ∅ C' where
  toFront := s.book { s.desk.book with
    held j := if j ∈ C then M.desk.book.held j else s.desk.book.held j, phase j := if j ∈ C then M.desk.book.phase j else s.desk.book.phase j }
  results j := if j ∈ C then M.results j else fun n => (s.results j n).map stripped
  noise a j := if j ∈ C then M.noise a j else s.noise a j
/-- No step after the message was made, and no attempt but the first one of batch 2 is open. -/
def Calm (W : Desk F.rings) : Prop := W.book.tops = (fun _ _ => none) ∧ W.book.opens = (fun _ _ _ => none) ∧ W.book.releases = (fun _ _ => none) ∧
  W.marks = (fun _ _ => none) ∧ W.tested = ∅ ∧ ∀ j a, a ≠ (2, 0) → W.book.phase j a = none
/-- **The same for each hash and each short key.** The challenge at `w₁ = 0` is admitted. For some hash and hidden streams of the engine, some path of the run
ends with a valid signature on the signed message. A guess drawn at random after the moves up to Top meets this claim too. -/
def SignsEach : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (c : p.Crew) (k : ℕ) (ε : ℝ)
  (N : Counts) write lead back (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes) H T (key : Key), Joined X k → F.tagged = false →
  16 ≤ k → F.rings.Ok ε → a₀.val = 0 → 1 ≤ N.tries → 1 ≤ N.tests → (∀ i, ∃ x, p.Inside i x) →
  (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) → (∀ P r y, X.read P r (write r y) = some y) →
  ReadsBack X c write lead back → GoodKey key → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  ∃ hash hid, ∃ r ∈ (lawWith (onMail X N hash H T key) (coordinator X N c write lead back a₀ (g 1) msg) ({}, Real.first hid)).support,
    ∃ σ, r.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ msg ∈ r.2.1.desk.book.signed

end MoulinCores.Run.Mixed
