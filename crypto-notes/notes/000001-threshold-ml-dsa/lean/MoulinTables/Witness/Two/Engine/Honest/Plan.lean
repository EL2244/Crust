import MoulinTables.Proof.Two.Engine.Relation
import MoulinTables.Witness.Two.Wire.Run.Hosts
import MoulinCores.Witness.Engine.Honest.Batch
import MoulinCores.Witness.Engine.Runs.Post
import SeedEngine.Statement.Honest

/-! # An honest coordinator around the engine, in two rounds

No party is corrupt. One batch makes an attempt and a coin. Then the clerk of `Statement/Two/Wire/Honest` runs Commit, List and Answer for one list with one position.

**Limits.** The known streams are zero but for the pieces `υ_U` and the part `side`, which serves the link and the check, and the set `C⁺` names zero points. So
all values of the batch come from the one hidden
stream (one of 1,081,575 at 17 of 25), the holders in `C⁺` have zero seeds and labels, and a run from true seeds almost never lies there. A fault in how known
pieces or points of `C⁺` enter would not show. A second position or list, Reclaim and a chance are not covered. The items have index 0 and lie in the first slot, so no run reads another slot.
`w*` is formed from the true sum with any terms, not from the digits sent. The true values (`attemptOf`, `tossOf`,
`ownOf`) stand in `Proof/Two/Engine/Plan`. -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores (Valid commitment)
open MoulinCores.Run (Post.post)
open MoulinCores.Run.Honest (drive host resultOf)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-! ## The steps after the batch, on the items with the name `n` -/
/-- The list on these items. -/
def listAt (n : Name) (S : Finset p.Party) (msg : Bytes) (w : Moulin.Digits) : Listing p := ⟨S, msg, n, [⟨n, w, n⟩]⟩
/-- `w*` from the sums `s`, where `terms` holds all terms of a place but the last one. -/
def commitOf (terms : List (Vec 6 Fq)) (r : ℕ) (k : Public) (s : Sums) : Moulin.Digits := committed r k.1.2 s.1 (terms ++ [s.2 - terms.sum])
/-- Commit and `w*`, with `r` digits. -/
def starting (terms : List (Vec 6 Fq)) (n : Name) (points : Split p) (r : ℕ) (k : Public) : Adversary p (Sums × Moulin.Digits) := do
  let s := (← Two.ask (.commit n points)).getD 0
  p.preparers.toList.forM fun j => do let _ ← Two.ask (.take j n (commitOf terms r k s))
  pure (s, commitOf terms r k s)
/-- The book after the batch: each preparer holds the attempt and the coin. -/
def filled (n : Name) (p : Profile) (k : Public) : Book p where
  key := some k
  keyed := True
  made := Set.univ
  mark j y := if j ∈ p.preparers then (if y = .attempt n then some .waits else if y = .coin n then some .free else none) else none
/-- Commit and one list on messages. It gives the sums, `w*` and the result of the list. The list of `n + 1` sums, up to `2^519`, stands for a table. -/
def ending (terms : List (Vec 6 Fq)) (n : Name) (R : Rings p) (C' : Finset p.Party) (Q r : ℕ) (S : Finset p.Party) (k : Public) (msg : Bytes) :
    Wire.Player R ((Sums × Moulin.Digits) × Option Result) := do
  let (o, T) ← (starting terms n (Named.split (R := R) C' {} n) r k).serve (clerk ∅ Q 0) { book := filled n p k }
  (fun x => (o, x.1)) <$> (serveList ∅ k (List.replicate (n + 1) o.1) (listAt n S msg o.2) [1]).serve (clerk ∅ Q fun a => if a = n then o.1.1 else 0) T
/-- The moves that stand after a batch. -/
def After {R : Rings p} : Bytes ⊕ Move R → Prop | .inr (.call x _) => Frame.Late x | _ => True

/-! ## Moves behind any ports -/
section Ports
variable {Q Z β τ : Type} {A : Q → Type} {B : Z → Type}
def askOn (β : Type) (B : Z → Type) (x : Bytes ⊕ F.Turn ∅ C' Z) : F.Player ∅ C' Z β B (Two (fun _ => Out) (Turn.Reply β B) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := ∅) (C' := C') β B)) x
/-- A move of `Two/Wire/Game` after the batch. -/
def lateOn (β : Type) (B : Z → Type) : (x : Bytes ⊕ Move F.R) → F.Player ∅ C' Z β B (Two (fun _ => Out) Move.Reply x)
  | .inl z => askOn β B (.inl z)
  | .inr (.hash z) => askOn β B (.inr (.hash z))
  | .inr (.commit j a) => askOn β B (.inr (.commit j a))
  | .inr (.show j n i k) => askOn β B (.inr (.show j n i k))
  | .inr (.call x _) => askOn β B (.inr (.late x))
variable (N : ℕ) (H : Bytes → Out) (g : (z : Wire.Table F.R) → z.Val)
/-- The code with `H` and `g` in place of the oracles beside the engine. -/
def plainOn {α : Type} (m : F.Code Q A α) : Prog Q A α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g z)
/-- One move, with the memory of the preparers and the state of a host `h` behind the ports. -/
def stepOn (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) (υ : F.Dg → F.Rounds) :
    (x : Bytes ⊕ F.Turn ∅ C' Z) → F.Home × τ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home × τ) :=
  Common.under h fun x s => plainOn H g (match x with | .inl z => (·, s) <$> Frame.hashed z | .inr x => turn N E key υ x s)
/-- Key generation and a run of the coordinator `P` behind the ports. The result says that the stock verifier accepts the output, and that the message is signed. -/
def signingOn (E : Ports F ∅ C' Q A Z β B) (P : F.Player ∅ C' Z β B (Option Sig)) (msg : Bytes) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
    let (σ, s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn N E key υ x s) {}
    match σ with
    | some σ => pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
end Ports

/-! ## The batch on the functionality -/
variable (X : F.Rules ∅ C')
/-- All known streams are zero but for `side`, the part that serves the link and the check, which holds one arbitrary value. -/
def zero (F : Frame p) (C' : Sets p.Party p.f) : (F.setting ∅ C').Table :=
  ⟨fun _ _ => (default, 0), fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩
/-- The request for one attempt and one coin. -/
def order (salt : p.Party → F.Dg) : F.Order := ⟨1, 1, salt⟩
/-- The name of the first items of a batch. -/
def firstName (rid : F.Dg) : Name := (Fintype.equivFin F.Dg rid).val * F.most
/-- The key, the known streams and one batch, which ends with the digest `d`. It gives the key and the name of the items. -/
def prepare (d : F.Dg) : F.RunPlayer ∅ C' (Option (Public × Name)) := do
  let ask := askOn (F := F) (C' := C') ℕ (Adv.Ans (F.setting ∅ C'))
  let k ← ask (.inr (.key (fun _ => {}) (fun _ => 0) fun _ => 0))
  ask (.inr (.fix (zero F C')))
  let M := p.preparers.toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> ask (.inr (.draw j))) fun _ => d
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl (order salt))))) d
  let _ ← (drive ((order salt).program (X.layout (order salt))) (fun _ _ => 0) rid 1 d).via fun z => ask (.inr (.engine z))
  M.forM fun j => do let _ ← ask (.inr (.collect j 1 0))
  pure (k.map (·, firstName rid))
/-- What a whole run gives: the name of the items, the sums, `w*` and the result of the list. -/
abbrev Outcome' := Option (Name × (Sums × Moulin.Digits) × Option Result)
/-- The signature, if Verify accepts it. -/
def Outcome'.sig (o : Outcome') : Option Sig := o.bind fun x => x.2.2.bind (·.sig)
/-- The coordinator: key, batch, Commit and one list. -/
def whole (terms : List (Vec 6 Fq)) (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) : F.RunPlayer ∅ C' Outcome' := do
  let some (k, n) ← prepare X d | pure none
  (fun o => some (n, o)) <$> (ending terms n F.R C'.1 N r S k msg).via (lateOn _ _)
/-- The first state of the functionality, with the hidden streams `t`. -/
def start (t : F.Dg → F.Sources × F.Values) : (F.setting ∅ C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
/-- One move on the functionality, with a fixed function for the engine's hash. -/
abbrev step (N : ℕ) (H : Bytes → Out) (g : (z : Wire.Table F.R) → z.Val) (key : Key) (υ : F.Dg → F.Rounds)
    (hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z) := stepOn N H g (F.runPorts ∅ C') (host X.profile matching hash) key υ

/-! ## The true values -/
variable (C') in
/-- The values of the items at the index `a`, from the streams `u`, under the name `n`. -/
def vaultOf (u : F.Streams) (key : Key) (a : F.Index) (n : Name) (shifts : Toss × Listing p × ℕ → Option Plus) : Vault p where
  attempts := update ({} : Vault p).attempts n (attemptOf C' u key.2 a)
  coins := update 0 n (invFun F.R.enc (tossOf u a))
  shifts := shifts
/-- The tables `g`, with the true seeds, labels, keys and blinds of these items. -/
def keysOf (g : (z : Wire.Table F.R) → z.Val) (u : F.Streams) (a : F.Index) (n : Name) : (z : Wire.Table F.R) → z.Val
  | .keys m => if m = n then fun l => ((ownOf u l (·.seed a l false), ownOf u l (·.seed a l true)), ownOf u l (·.label a l),
      ((g (.keys m) : Keys F.R) l).2.2) else g (.keys m)
  | .deltas b => if b = F.R.batch n then fun l => ownOf u l (·.delta l) else g (.deltas b)
  | .coinKeys m => if m = n then fun l => (ownOf u l (·.toss a (.inr (l, 0))), ∑ U, (u U).1.toss a (.inr (l, 1)), ∑ U, (u U).1.toss a (.inr (l, 2)))
      else g (.coinKeys m)
  | z => g z
/-- The streams of a batch. -/
def streamsOf (C' : Sets p.Party p.f) (t : F.Sources × F.Values) (υ : F.Rounds) : F.Streams :=
  Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)
/-- The premises on frame, signers and key. The first attempt lies in the first slot. -/
def Fit (k N : ℕ) (ε : ℝ) (S : Finset p.Party) (key : Key) (a : F.Index) : Prop := Joined X k ε ∧ a.val = 0 ∧ F.slot 0 = default ∧
  (S ⊆ p.preparers ∧ #S = p.T) ∧ 1 ≤ N ∧ size key.2.1 ≤ 4 ∧ KeyTest key.2
/-- An end of the run with the name `rid` of its batch meets `E`, which reads whether the noise is short and the locks are shut. -/
def Ends (g : (z : Wire.Table F.R) → z.Val) (key : Key) (υ : F.Dg → F.Rounds) (t : F.Dg → F.Sources × F.Values) (a : F.Index) (S : Finset p.Party) (msg : Bytes)
    (out : Outcome') (s : F.Home) (E : Prop → Vault p → Listing p → List Sums → Option Result → Prop) : Prop :=
  ∃ rid o, out = some (F.name rid a, o) ∧ let n := F.name rid a; let u := streamsOf C' (t rid) (υ rid); let V := vaultOf C' u key a n s.shifts
    E (size (centred (o.1.1.1 + (V.attempts n).mask)) < 2 ^ 20 - 196 ∧ Wide ∅ C'.1 (keysOf g u a n) s.desk.book) V (listAt n S msg o.1.2)
      (List.replicate (n + 1) o.1.1) o.2
/-- The position has a pick, and its verdict refuses. -/
def Refused (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p) : Prop := AllPicked H key V.masks l ∧ (∃ x y j, Picked H key V.masks l 0 x y j) ∧
  ∀ x y j, Picked H key V.masks l 0 x y j → ¬ V.Passes x (chalAt H key l x y j)

/-! ## The batch on the messages of the engine -/
/-- The plan of `SeedEngine/Statement/Honest` for a batch with these numbers of items. The key `s` is stored, with the points `ring` and `gram` at `C⁺`. -/
def plan {C : Finset p.Party} (X : F.Rules C C') (o : F.Order) (s : Pair) (ring : F.R.Slot × Entry → p.Party → F.words.R) (gram : Fin 128 → p.Party → F.L)
    (known : (F.setting C C').Table) (write : ℕ → (F.setting C C').Msg → F.Str) (lead : p.Party)
    (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V) : (F.setting C C').Plan where
  prog := o.program (X.layout o)
  known := known
  lasting := storeOf s ring gram
  priv _ := ()
  salt := o.salt
  name ν := .inl { o with salt := ν }
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ _ := 0
  write := write
  lead := lead
  back := back
section Mail
variable (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
def mail (x : Bytes ⊕ F.Turn ∅ C' (F.Mail ∅ C')) := askOn (p.Party → F.Mac) (fun z : F.Mail ∅ C' => Setting.Call.Ans _ z.call) x
/-- The calls of a batch, as moves of the game. -/
def toMail : (z : (F.setting ∅ C').Call) → F.MailPlayer ∅ C' (Setting.Call.Ans _ z)
  | .hash z => mail (.inr (.engine (.hash z))) | .join j n y _ => mail (.inr (.engine (.join j n y)))
  | .reply j n e _ => mail (.inr (.engine (.reply j n e))) | .verdict j n y => mail (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
/-- The key, the known streams and one batch. The coordinator draws salts, sends the request, adds the MACs of Join, the messages of each round and those of
Verdict, and keeps the chain of digests by calls of the engine's hash. -/
def prepareMail (d : F.Dg) : F.MailPlayer ∅ C' (Option (Public × Name)) := do
  let k ← mail (.inr (.key (fun _ => {}) (fun _ => 0) fun _ => 0))
  mail (.inr (.fix (zero F C')))
  let M := p.preparers.toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> mail (.inr (.draw j))) fun _ => d
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order salt))))) (d, 0)
  let u := plan X (order fun _ => d) 0 0 0 (zero F C') write lead back
  let _ ← (Post.post u.prog u.gather write 1 () b.1 b.2).via toMail
  M.forM fun j => do let _ ← mail (.inr (.collect j 1 0))
  pure (k.map (·, firstName b.1))
/-- The coordinator on messages. -/
def wholeMail (terms : List (Vec 6 Fq)) (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) : F.MailPlayer ∅ C' Outcome' := do
  let some (k, n) ← prepareMail X write lead back d | pure none
  (fun o => some (n, o)) <$> (ending terms n F.R C'.1 N r S k msg).via (lateOn _ _)
end Mail

/-! ## The claims -/
/-- **An honest batch passes on the functionality.** Under all fixed functions, hidden streams and pieces `υ_U`, each preparer holds the attempt and the coin. -/
def BatchPasses : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N : ℕ) (ε : ℝ) H g hash (key : Key) υ (d : F.Dg) t
  (a : F.Index), Joined X k ε → a.val = 0 → KeyTest key.2 → ∀ e ∈ (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)).support,
    ∃ rid, ∀ j ∈ p.preparers, e.2.1.desk.book.mark j (.attempt (F.name rid a)) = some .waits ∧ e.2.1.desk.book.mark j (.coin (F.name rid a)) = some .free
/-- **A batch passes on messages,** but for the chance that the coin of a level meets a node. It is the first batch of the engine's game, and corrupt parties run
honest code on any known streams. The layouts do not read the salts, packed values read back, and strings read as they were written, for messages that are zero
at the coins of the link, which no batch has. -/
def PassesOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (k : ℕ) (ε : ℝ) (o : F.Order)
  s ring gram known write lead back, Joined X k ε → o.Fits → (∀ ν, X.layout { o with salt := ν } = X.layout o) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → let u := plan X o s ring gram known write lead back
  (∀ x b, u.prog.bundle x = some b → ∀ τ : F.Values, back x b (u.prog.joined b (fun x' => (F.kind _).up (τ x')) (u.prog.maskSlot x)) = τ x) →
  mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ u.prog.nodeChance
/-- **The run signs whenever the tests pass on the true values, and gives no result at a refusal.** This holds at each end with short noise and shut locks. -/
def SignsWhenOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) H g hash (key : Key) υ t (a : F.Index) (terms : List (Vec 6 Fq)), Fit X k N ε S key a → terms.length + 1 = p.T₂ →
  ∀ e ∈ (lawWith (step X N H g key υ hash) (whole X terms N r S d msg) ({}, start t)).support, Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o =>
    ok → Serves H key V l (digitError r p.T₂) sums e.2.1.desk.book o ∧ (Refused H key V l → o = none)
/-- **After the batch the run is that of the game on messages, on the true values,** with its desk and its shifts. Its sums have the distribution of the ideal
Commit on the true nonce. -/
def AfterBatch : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) H g hash (key : Key) υ t (a : F.Index) (terms : List (Vec 6 Fq)), Fit X k N ε S key a →
  ∀ e ∈ (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)).support, ∃ rid, let n := F.name rid a; let u := streamsOf C' (t rid) (υ rid)
    let V := vaultOf C' u key a n fun _ => none; let P := ending terms n F.R C'.1 N r S key.pub msg
    let rest := (lawWith (step X N H g key υ hash) (P.via (lateOn _ _)) e.2).map fun z => (z.1, z.2.1.desk, z.2.1.shifts)
    e.1 = some (key.pub, n) ∧
      rest = ((lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) P ({ book := filled n p key.pub }, V)).map fun z => (z.1, z.2.1, z.2.2.shifts)) ∧
      rest.map (·.1.1.1) = (Vault.answer key (.commit n ∅ (Named.split (R := F.R) C'.1 {} n)) V).map (·.1)
/-- **All tests can pass together, and a refusal can occur,** under each name of the batch and each hash whose challenge at `w₁ = 0` is admitted. Both points have a zero
nonce, a zero mask and cancelled noise. -/
def TestsMet : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) (key : Key) (a : F.Index) (terms : List (Vec 6 Fq)) (rid : F.Dg) (H : Bytes → Out), Fit X k N ε S key a → terms.length + 1 = p.T₂ →
  size key.2.2 ≤ 4 → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → ∀ pass : Bool,
  ∃ g hash υ t, ∃ e ∈ (lawWith (step X N H g key υ hash) (whole X terms N r S d msg) ({}, start t)).support, (∃ o, e.1 = some (F.name rid a, o)) ∧
    Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o => ok ∧
      if pass then (∃ x ∈ o, Met H key V l (digitError r p.T₂) sums x) ∧ msg ∈ e.2.1.desk.book.signed else Refused H key V l
/-- **An honest run on the functionality can sign,** beside random oracles and from key generation on. -/
def SignsOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) (terms : List (Vec 6 Fq)), Joined X k ε → 0 < F.most → F.slot 0 = default → S ⊆ p.preparers → #S = p.T → 1 ≤ N →
  p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → terms.length + 1 = p.T₂ →
  0 < (func X.profile matching).Pr (signingOn N (F.runPorts ∅ C') (Outcome'.sig <$> whole X terms N r S d msg) msg)
/-- **An honest run on the messages of the engine can sign,** beside random oracles and from key generation on. The layouts do not read the salts, packed values
and strings for messages that are zero at the coins of the link read as they were written, and each check ring has 16 or more residues. -/
def SignsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) (terms : List (Vec 6 Fq)) write lead back, Joined X k ε → 16 ≤ k → 0 < F.most → F.slot 0 = default → S ⊆ p.preparers → #S = p.T →
  1 ≤ N → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → terms.length + 1 = p.T₂ → (∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → (let P := (order fun _ => d).program (X.layout (order fun _ => d))
    ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  0 < (real X.profile).Pr (signingOn N (F.mailPorts ∅ C') (Outcome'.sig <$> wholeMail X write lead back terms N r S d msg) msg)

/-! ## The parts of the proof -/
section Points
variable {R : Rings p} (C' : Finset p.Party) (key : Key) (V : Vault p) (g : (z : Wire.Table R) → z.Val) (j : p.Party) (m : Mine R) (n : Name)
/-- What `j` holds under the name `n`, but for the nonce, are its points of the values in `V` and of the keys in `g`, with zero at `C⁺`. The verdict bits have the points
`Y` at `C⁺`. -/
structure Holds (Y : Cell p → p.Party → R.K) : Prop where
  slot : m.slot n = default
  key' : m.s₁ = fun t l => R.ptsQ.fill (R.lanes.x t) C' (modq key.2.1 l) 0 j
  mask : (m.μ₀ n = fun i => R.ptsQ.fill 0 C' ((V.attempts n).mask i) 0 j) ∧
    ∀ i : Fin (5 * 256), ∀ s : Fin (p.T - p.f), i.val % (p.T - p.f) = s.val → m.μ n i = R.ptsQ.fill (R.lanes.x s) C' ((V.attempts n).mask i) 0 j
  test : (m.second n = fun c i => (R.pts i).fill 0 C' (secondOf (V.attempts n) c).val 0 j) ∧
    (m.gram n = fun c i => (R.pts i).fill 0 C' (gramOf (V.attempts n) c).val 0 j) ∧ m.mask n = fun i => (R.pts i).fill 0 C' (maskOf (V.attempts n)).val 0 j
  bit : m.bit n = fun b => R.ptsK.fill (R.slotK default) C' ((values key V : Values R).bit n b) (Y b) j
  seeds : let s := Clerk.hiddenAt g n; let z : Named R := {}
    (m.seed n = fun l => (R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).1 0 j, R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).2 0 j)) ∧
    (m.label n = fun l => (fun i e => (R.pts i).fill 0 C' ((z.labels C' s l).1 i e) 0 j, fun i e => (R.pts i).fill 0 C' ((z.labels C' s l).2 i e) 0 j)) ∧
    m.ownSeed n = z.seeds C' s j ∧ m.ownLabel n = z.labels C' s j
  coin : let s : CoinKeys R := g (.coinKeys n); let z : Named R := {}; let κ := R.enc (V.coins n)
    m.toss n = (R.ptsK.fill 0 C' κ.1 0 j, R.ptsK.fill 0 C' κ.2 0 j) ∧
    (m.gate n = fun l => (R.ptsK.fill 0 C' (z.gateKey C' s l) 0 j, R.ptsK.fill 0 C' (s l).2.1 0 j, R.ptsK.fill 0 C' (s l).2.2 0 j)) ∧
    m.ownGate n = z.gateKey C' s j
/-- Its points of the nonce, with zero at `C⁺`. -/
def Exact : Prop := (m.x₁ n = fun i => R.pts₁.fill (R.slot₁ default) C' ((V.attempts n).x.1 i) 0 j) ∧
  m.x₂ n = fun i => R.pts₂.fill (R.slot₂ default) C' ((V.attempts n).x.2 i) 0 j
end Points
variable (F C') in
/-- The points of the key, with zero at `C⁺`. -/
def keyMine (key : Key) (j : p.Party) : Mine F.R where
  s₁ t l := F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) 0 j
/-- The state after the batch on the functionality. -/
def Prepared (key : Key) (υ : F.Dg → F.Rounds) (hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z) (t : F.Dg → F.Sources × F.Values)
    (d : F.Dg) (a : F.Index) (n : Name) (s : F.Home) : Prop :=
  ∃ salt h named, let o := order salt; let rid : F.Dg := hash (.name (.inl o)); let P := o.program (X.layout o)
    n = F.name rid a ∧ Fair key.2 h ∧ h.t = streamsOf C' (t rid) (υ rid) ∧ (s.shifts = fun _ => none) ∧ s.desk = { book := filled n p key.pub } ∧
    ∀ j ∈ p.preparers, s.mine j = learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) named P.depth) d j) 0

/-- The batch on the functionality ends in this state, at each end or at some end. -/
def Prepares : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (N : ℕ) H g hash (key : Key) υ (d : F.Dg) t (a : F.Index) (all : Bool),
  F.Ok → X.Ok → KeyTest key.2 → a.val = 0 → MoulinCores.Run.Honest.Meet all (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)) fun e =>
    ∃ n, e.1 = some (key.pub, n) ∧ Prepared X key υ hash t d a n e.2.1
/-- After the batch each party holds its points of the true values. -/
def Gives : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (L : F.Layout ∅ C') salt (key : Key) (h : (F.setting ∅ C').Hand) named rid d j
  (a : F.Index) g t υ sh, F.Ok → Fair key.2 h → a.val = 0 → F.slot 0 = default → h.t = streamsOf C' t υ →
  let P := (order salt).program L; let n := F.name rid a; let V := vaultOf C' h.t key a n sh
  let m := learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) named P.depth) d j) 0
  Holds C'.1 key V (keysOf g h.t a n) j m n 0 ∧ Exact C'.1 V j m n
/-- Some streams give an attempt with a zero mask and three zero replies that passes or refuses at a fit challenge, and the keys of given tables. -/
def Wanted : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (key : Key) (c : MoulinCores.Chal) (a : F.Index) ck kk dd (pass : Prop),
  p.Ok → F.Ok → MoulinTables.Fit c → ShortShift (shift c key.2) → ∃ t υ, let u := streamsOf C' t υ; let x := attemptOf C' u key.2 a
    x.mask = 0 ∧ x.reply = 0 ∧ (x.Passes (arc p.row p.digit (x.value c)) ↔ pass) ∧ Keyed C' u a ck kk dd
/-- After the batch the moves have the distribution of those of `Two/Wire/Game`. -/
def SameLaw : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (N : ℕ) (ε : ℝ) H (g₀ g : (z : Wire.Table F.R) → z.Val) (Q Z β τ α : Type)
  (A : Q → Type) (B : Z → Type) (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) υ (s : F.Home) (u : τ) (V : Vault p) (n : Name)
  (P : Wire.Player F.R α), p.Ok → F.R.Ok ε → (∀ z, g₀ (.hash z) = g (.hash z)) → (∀ l, g₀ (.pads l) = g (.pads l)) →
  (∀ l, ((g₀ (.keys n) : Keys F.R) l).2.2 = ((g (.keys n) : Keys F.R) l).2.2) → s.desk = { book := filled n p key.pub } → s.shifts = V.shifts →
  (∀ j ∈ p.preparers, Holds C'.1 key V g j (s.mine j) n 0 ∧ Exact C'.1 V j (s.mine j) n) → Only After P →
  (lawWith (stepOn N H g₀ E h key υ) (P.via (lateOn β B)) (s, u)).map (fun r => (r.1, r.2.1.desk, r.2.1.shifts)) =
    (lawWith (wire H g key ∅ C'.1 N) P (s.desk, V)).map fun r => (r.1, r.2.1, r.2.2.shifts)
/-- With other points of the nonce and of the bits, each end of `Two/Wire/Game` is reached under other pads. -/
def Reaches : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (N : ℕ) (ε : ℝ) H (g : (z : Wire.Table F.R) → z.Val) (Q Z β τ α : Type)
  (A : Q → Type) (B : Z → Type) (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) υ (s : F.Home) (u : τ) (V : Vault p) (n : Name)
  (P : Wire.Player F.R α) Y, p.Ok → F.R.Ok ε → s.desk = { book := filled n p key.pub } → s.shifts = V.shifts →
  (∀ j ∈ p.preparers, Holds C'.1 key V g j (s.mine j) n Y) → Only After P →
  ∃ g', ∀ e ∈ (lawWith (wire H g key ∅ C'.1 N) P (s.desk, V)).support,
    ∃ e' ∈ (lawWith (stepOn N H g' E h key υ) (P.via (lateOn β B)) (s, u)).support, e'.1 = e.1 ∧ e'.2.1.desk = e.2.1
/-- What the steps after the batch take for granted. -/
def Ready' (R : Rings p) (C' S : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (n : Name) (V : Vault p) (terms : List (Vec 6 Fq)) : Prop :=
  p.Ok ∧ R.Ok ε ∧ #C' = p.f ∧ (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ (∀ i, p.narrow a i ⊆ p.preparers) ∧ R.panel a ⊆ p.preparers) ∧
  (S ⊆ p.preparers ∧ #S = p.T) ∧ 1 ≤ Q ∧ size key.2.1 ≤ 4 ∧ (∀ a, a ≠ n → (V.attempts a).mask = 0) ∧ (V.shifts = fun _ => none)
/-- On messages the steps after the batch serve the list. -/
def Serving : Prop := ∀ (p : Profile) (R : Rings p) (C' S : Finset p.Party) (Q r : ℕ) (ε : ℝ) H g (key : Key) (msg : Bytes) (n : Name) (V : Vault p)
  (terms : List (Vec 6 Fq)), Ready' R C' S Q ε key n V terms → let P := ending terms n R C' Q r S key.pub msg
  let run := lawWith (wire H g key ∅ C' Q) P ({ book := filled n p key.pub }, V)
  Only After P ∧ run.map (·.1.1.1) = (Vault.answer key (.commit n ∅ (Named.split (R := R) C' {} n)) V).map (·.1) ∧ (terms.length + 1 = p.T₂ →
    ∀ e ∈ run.support, size (centred (e.1.1.1.1 + (V.attempts n).mask)) < 2 ^ 20 - 196 → Wide ∅ C' g e.2.1.book →
      let W : Vault p := { V with shifts := e.2.2.shifts }; let l := listAt n S msg e.1.1.2
      Serves H key W l (digitError r p.T₂) (List.replicate (n + 1) e.1.1.1) e.2.1.book e.1.2 ∧ (Refused H key W l → e.1.2 = none))
/-- From an attempt with a zero mask, some end meets all tests if the verdict passes, and shows a refusal if it does not. -/
def Meets : Prop := ∀ (p : Profile) (R : Rings p) (C' S : Finset p.Party) (Q r : ℕ) (ε : ℝ) H g (key : Key) (msg : Bytes) (n : Name) (V : Vault p)
  (terms : List (Vec 6 Fq)) (pass : Bool), Ready' R C' S Q ε key n V terms → terms.length + 1 = p.T₂ → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 →
  size key.2.2 ≤ 4 → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → (∀ B, Wide ∅ C' g B) → (V.attempts n).mask = 0 →
  (∀ w, V.Passes ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0))) ↔ pass) →
  ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).support,
    let W : Vault p := { V with shifts := e.2.2.shifts }; let l := listAt n S msg e.1.1.2
    size (centred (e.1.1.1.1 + (V.attempts n).mask)) < 2 ^ 20 - 196 ∧
      if pass then (∃ x ∈ e.1.2, Met H key W l (digitError r p.T₂) (List.replicate (n + 1) e.1.1.1) x) ∧ msg ∈ e.2.1.book.signed else Refused H key W l
/-- The batch on the messages of the engine can end with each party on its points of the true values, if the three replies are zero. -/
def Mails : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N : ℕ) (ε : ℝ) H g (key : Key) (d rid : F.Dg) write lead back
  (a : F.Index) t υ, Joined X k ε → 16 ≤ k → a.val = 0 → F.slot 0 = default → KeyTest key.2 → (∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → (let P := (order fun _ => d).program (X.layout (order fun _ => d))
    ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  let u := streamsOf C' t υ; let n := F.name rid a; (attemptOf C' u key.2 a).reply = 0 →
  ∃ hash hid s w Y, (∀ g', (some (key.pub, n), s, w) ∈ (lawWith (stepOn N H g' (F.mailPorts ∅ C') (fun z u => fixed hash (Setting.engine X.profile z u)) key fun _ => υ)
      (prepareMail X write lead back d) ({}, Real.first hid)).support) ∧ (s.shifts = fun _ => none) ∧ s.desk = { book := filled n p key.pub } ∧
    ∀ j ∈ p.preparers, Holds C'.1 key (vaultOf C' u key a n fun _ => none) (keysOf g u a n) j (s.mine j) n Y

end MoulinTables.Two.Run.Honest
