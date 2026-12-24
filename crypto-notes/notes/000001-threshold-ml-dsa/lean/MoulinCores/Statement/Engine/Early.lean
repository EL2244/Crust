import MoulinCores.Statement.Engine.Heard
import MoulinCores.Statement.Wire.Pledged

/-! # Serac on the engine: calls for weights at any time

In `Engine/Game` the weights of an attempt are refused until a signer has taken the pass of its batch, where the specification allows them once the last digest of the batch is known.
This file adds calls that are answered earlier, in two parts. The old move stays beside them. All other parts of the model, and its other limits, are those of `Engine/Heard`.

* The reply `J` of an attempt is *fixed* once one honest signer of its batch has taken the reply to the round of the terms and gone on (`Ready`), also if others have not yet sent their terms. In the first game
  (`onMessagesEarly`) the weights are answered from then on, before the later rounds, the check and Verdict.
* In the second game (`onMessagesAnytime`) the label of the weights begins with a digest, and each call is answered at any time. The digest of an attempt is ideal: one uniform value,
  shown to the adversary once `J` is fixed. It stands for the last digest, which holds replies under fresh masks that are sent after `J`. No claim derives this from the engine's chain of
  digests, where the coordinator can form one candidate for each list of later replies. Here only one digest leads to the values that honest signers read, and a guess of it has the chance of a
  uniform digest. Each attempt has a digest of its own, and the label still names the batch.
* A helper that goes on after `J` fixes nothing. So the first game covers the time from the last digest on only where each later reply needs a message of an honest signer.
* The games on the engine as specified and on keys keep the refusal. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable {Q Z β α : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)

/-! ## The two games -/
/-- For each signer and batch, the number of rounds that it has sent. -/
abbrev Steps (p : Profile) := p.Party → ℕ → ℕ
/-- The run `m` of `j` has sent one more round. -/
def Front.took (s : F.Front) (k : Steps p) (j : p.Party) (m : ℕ) : Steps p := (s.runs j m).elim k fun n => update k j (update (k j) n (k j n + 1))
/-- The terms leave in round `sends`, and an honest signer has gone on after the reply. -/
def Front.Ready (s : F.Front) (C : Finset p.Party) (k : Steps p) (a : Name) : Prop := ∃ o, s.orders[a.1]? = some o ∧ o.program = .attempts ∧ a.2 < o.size ∧
  ∃ l ∈ p.signers o.crew \ C, o.sends < k l a.1
/-- The question whether `J` is fixed, and the call for weights. -/
inductive Early | ready (a : Name) | weights (a : Name) (v : View)
abbrev Early.Reply (F : Frame p) : Early → Type | ready _ => Prop | weights .. => Option F.rings.Weights
variable (F) in
/-- The calls of `Engine/Heard`. -/
abbrev Heard (Z : Type) := (Bytes ⊕ F.Turn Z) ⊕ p.Party × ℕ
variable (F) in
abbrev Heard.Reply (β : Type) (A : Z → Type) : F.Heard Z → Type := Two (Two (fun _ => Out) (Turn.Reply β A)) fun _ => Prop
variable (F) in
abbrev Eager (Z β : Type) (A : Z → Type) (α : Type) := Prog (F.Heard Z ⊕ Early) (Two (Heard.Reply F β A) (Early.Reply F)) α
/-- One call under a key. `sent` names the run that has sent a round on a call of the engine. If `always` holds, no new call for weights is refused. -/
def early (always : Prop) (sent : (z : Z) → B z → Option (p.Party × ℕ)) (key : Key) : (c : F.Heard Z ⊕ Early) → F.Home C C' × Steps p →
    Code F Q A (Two (Heard.Reply F β B) (Early.Reply F) c × F.Home C C' × Steps p)
  | .inl (.inl (.inl z)), s => (·, s) <$> hashed z
  | .inl (.inl (.inr (.engine z))), s => (fun r => (r, s.1, (sent z r).elim s.2 fun y => s.1.took s.2 y.1 y.2)) <$> port (E.pass z)
  | .inl (.inl (.inr x)), s => (fun r => (r.1, r.2, s.2)) <$> turnWith ν N E key x s.1
  | .inl (.inr y), s => (fun o => (o ≠ none, s)) <$> port (E.result y.1 y.2)
  | .inr (.ready a), s => pure (s.1.Ready C s.2 a, s)
  | .inr (.weights a v), s => if always ∨ s.1.Ready C s.2 a then (fun y => (some y, s)) <$> look (.hash (.weights a v)) else pure (none, s)
/-- `playHeard` with these calls. -/
def playEarly (always : Prop) (sent : (z : Z) → B z → Option (p.Party × ℕ)) (P : Opened → F.Eager Z β B (Bytes × Sig)) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s, _) ← (P w).serve (early ν N E always sent key) ({}, 0)
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- A party sends a round, or Verdict, unless it stops. -/
def Mail.sent : (z : F.Mail C C') → Call.Ans _ z.call → Option (p.Party × ℕ)
  | .join _ _ _, .stop | .reply _ _ _, .stop => none
  | .join j n _, _ | .reply j n _, _ => some (j, n)
  | _, _ => none
variable (F C C') in
abbrev MailEager := F.Eager (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call
/-- A program that makes no early call. -/
def patient (P : F.Hearer Z β B α) : F.Eager Z β B α := P.via fun c => call (R := Two (Heard.Reply F β B) (Early.Reply F)) (.inl c)

variable (F) in
/-- The call that shows the digest of an attempt, and the call for weights under a digest `g`. -/
inductive Labelled | digest (a : Name) | weights (g : F.Dg) (a : Name) (v : View)
abbrev Labelled.Reply : F.Labelled → Type | digest _ => Option F.Dg | weights .. => F.rings.Weights
variable (F) in
abbrev Caller' (Z β : Type) (A : Z → Type) (α : Type) := Prog (F.Heard Z ⊕ F.Labelled) (Two (Heard.Reply F β A) Labelled.Reply) α
variable (F) in
/-- The digest of each attempt, and the values of the hash under other digests. -/
abbrev Cell := Name ⊕ F.Dg × Name × View
abbrev Cell.Val : F.Cell → Type := Two (fun _ => F.Dg) fun _ => F.rings.Weights
def Cell.law : (z : F.Cell) → PMF z.Val | .inl _ => unif _ | .inr _ => unif _
/-- The hash for weights under digests. Under the digest of the attempt it is the hash that honest signers read. If that call is refused, a table of its own answers. -/
def labelled (P : F.Caller' Z β B α) : F.Eager Z β B α :=
  let ask (c) := call (R := Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) (.inl c)
  let cell (z : F.Cell) := call (R := Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) (.inr z)
  aside Cell.law <| P.via fun
    | .inl c => ask (.inl c)
    | .inr (.digest a) => do if (← ask (.inr (.ready a)) : Prop) then some <$> cell (.inl a) else pure none
    | .inr (.weights g a v) => do
      if g = (← cell (.inl a) : F.Dg) then (← ask (.inr (.weights a v)) : Option _).elim (cell (.inr (g, a, v))) pure else cell (.inr (g, a, v))
variable (F C C') in
abbrev MailCaller := F.Caller' (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call
/-- A program that makes none of these calls. -/
def unlabelled (P : F.Hearer Z β B α) : F.Caller' Z β B α := P.via fun c => call (R := Two (Heard.Reply F β B) Labelled.Reply) (.inl c)
variable (X : F.Rules C C')
/-- The chance of a forgery, where weights are answered once `J` is fixed. -/
def onMessagesEarly (P : Opened → F.MailEager C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (playEarly ν N (F.mailPorts C C') False Mail.sent P)
/-- The chance of a forgery, where weights are answered at any time. -/
def onMessagesAnytime (P : Opened → F.MailCaller C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (playEarly ν N (F.mailPorts C C') True Mail.sent fun w => labelled (P w))

/-! ## The translators -/
variable (F C C') in
/-- The calls beside the functionality. The last one reports that a run has sent a round. -/
abbrev RunCall := (F.Heard (F.setting C C').Adv ⊕ Early) ⊕ p.Party × ℕ
abbrev RunCall.Reply : F.RunCall C C' → Type := Two (Two (Heard.Reply F (F.Dg × ℕ) (Adv.Ans _)) (Early.Reply F)) fun _ => Unit
variable (F C C') in
abbrev RunEager := Prog (F.RunCall C C') RunCall.Reply
/-- The code of `throughEarly` for one call. -/
def throughCall : (c : F.Heard (F.Mail C C') ⊕ Early) → (F.setting C C').Sim →
    F.RunEager C C' (Two (Heard.Reply F (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call) (Early.Reply F) c × (F.setting C C').Sim) :=
  let move (c s) : F.RunEager C C' _ := (throughMove X c s).via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))
  fun
  | .inl (.inl (.inr (.engine z))), s => do
    let r ← move (.inr (.engine z)) s
    (Mail.sent z r.1).elim (pure r) fun y => (fun _ => r) <$> call (R := RunCall.Reply) (.inr y)
  | .inl (.inl c), s => move c s
  | .inl (.inr y), s => (·, s) <$> call (R := RunCall.Reply) (.inl (.inl (.inr y)))
  | .inr e, s => (·, s) <$> call (R := RunCall.Reply) (.inl (.inr e))
/-- The adversary of the functionality. -/
def throughEarly (P : F.MailEager C C' α) : F.RunEager C C' α := Prod.fst <$> P.serve (throughCall X)
  ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩
/-- The record of the batch shows the terms of an honest signer, and the round of `J` is named. -/
def Front.Fixed (s : F.Front) (f : (F.setting C C').Func) (a : Name) : Prop := ∃ o rid b, s.orders[a.1]? = some o ∧ f.records rid = some b ∧ b.x = .inl o ∧
  o.program = .attempts ∧ a.2 < o.size ∧ o.sends ≤ b.stage ∧ ∃ l ∈ p.signers o.crew \ C, (b.given l o.sends).isSome
/-- The values of the rounding, as `Copy.pass` would name them, from the named replies. -/
def Copy.rounding (s : F.Copy C C') (a : Name) : Pledge p := match s.orders[a.1]?, s.name a.1 with
  | some o, some rid => if h : a.2 < F.most then (Order.sumOfCells ⟨a.2, h⟩ ((s.func.records rid).elim 0 (·.named)),
      fun i => o.others (C' := C') (s.under rid) (fun _ => True) ⟨a.2, h⟩ i, F.named (s.standing a.1 a.2)) else (0, 0, default)
  | _, _ => (0, 0, default)
variable (F C C') in
/-- Code that calls `H`, the game with pledges and an oracle of its own for the engine's hash. -/
abbrev Pledging := Prog (((Bytes ⊕ Wire.Move F.rings) ⊕ Name × Pledge p) ⊕ (F.setting C C').Hash)
  (Two (Two (Two (fun _ => Out) Wire.Move.Reply) fun _ => Unit) (Hash.Ans _))
/-- The code of `translateEarly` for one call. At an early call for weights it pledges the rounding first. -/
def translateCall : (c : F.RunCall C C') → F.Copy C C' × Steps p → F.Pledging C C' (c.Reply × F.Copy C C' × Steps p) :=
  let ask := call (R := Two (Two (Two (fun _ => Out) (Wire.Move.Reply (R := F.rings))) fun _ : Name × Pledge p => Unit) (Hash.Ans (F.setting C C')))
  let up {γ : Type} (x : F.Relay C C' γ) : F.Pledging C C' γ := x.via fun | .inl z => ask (.inl (.inl z)) | .inr z => ask (.inr z)
  fun
  | .inl (.inl (.inl (.inl z))), s => (·, s) <$> ask (.inl (.inl (.inl z)))
  | .inl (.inl (.inl (.inr x))), s => (fun r => (r.1, r.2, s.2)) <$> up (Copy.move N X x s.1)
  | .inl (.inl (.inr y)), s => pure (∃ out, s.1.func.stand y.1 y.2 = .passed out, s)
  | .inl (.inr (.ready a)), s => pure (s.1.Ready C s.2 a, s)
  | .inl (.inr (.weights a v)), s => if s.1.Ready C s.2 a ∧ s.1.Fixed s.1.func a then do
      let _ ← ask (.inl (.inr (a, s.1.rounding a)))
      (·, s) <$> ask (.inl (.inl (.inr (.hash (.weights a v)))))
    else pure (none, s)
  | .inr y, s => pure ((), s.1, s.1.took s.2 y.1 y.2)
/-- The adversary of the game with pledges. -/
def translateEarly (P : F.RunEager C C' α) : Pledger F.rings α := Prod.fst <$> aside (Setting.Hash.law _) (P.serve (translateCall N X)
    ({ func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ }, 0))
/-- The adversary of the game on ideal steps. It runs `P` once. -/
def earlyAdversary (P : Opened → F.MailEager C C' (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  Wire.translate C C'.1 N (Wire.moving roundings (feigning fun w => redeeming (translateEarly N X (throughEarly X (P w)))))
/-- The counts of `HeardCalls`, beside a further family of calls, of which at most `e` are marked. -/
structure CallsBeside {Y : Type} {V : Y → Type} (marked : Y → Bool)
    (P : Prog (F.Heard (F.Mail C C') ⊕ Y) (Two (Heard.Reply F (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call) V) α) (h h' h'' m b e : ℕ) : Prop where
  hash : P.Calls (fun | .inl (.inl (.inl _)) => true | _ => false) h
  late : P.Calls (fun | .inl (.inl (.inr (.hash _))) => true | _ => false) h'
  engine : P.Calls (fun | .inl (.inl (.inr (.engine (.hash _)))) => true | _ => false) h''
  moves : P.Calls (fun | .inl (.inl (.inr (.hash _))) | .inl (.inl (.inr (.engine (.hash _)))) => false | .inl (.inl (.inr _)) => true | _ => false) m
  names : Few (fun c (r : Two (Heard.Reply F _ _) V c) => match c, r with | .inl (.inl c), r => taken c r | _, _ => none) b P ∅
  early : P.Calls (fun | .inr y => marked y | _ => false) e
end Frame
open Frame

/-- **Weights from the reply `J` on.** An adversary that makes no early call wins as often as in `onMessagesHeard`. With `e` early calls for weights, the bound is that of
`HeardOnEngine`, where each such call counts as one call of `Hash` and `N + 1` calls of the game with ideal batches. -/
def EarlyOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (d : Chains),
  (∀ P, onMessagesEarly d.draw N X (fun w => patient (P w)) = onMessagesHeard d.draw N X P) ∧
  ∀ (P : Opened → F.MailEager C C' (Bytes × Sig)) (k h h' h'' m b e : ℕ) (ε a : ℝ), d.Serve p N → Joined X k → F.rings.Ok ε →
    (∀ w, CallsBeside (fun | .weights .. => true | _ => false) (P w) h h' h'' m b e) → let m' := F.perMove * m + (p.N + 1) * e
    onMessagesEarly d.draw N X P ≤ F.error k h'' m b +
      joinedBound p N a ((h' + e + m') * ε) (endTerm C N (earlyAdversary N X P) (h + 4 * m + 4 * m') (2 * m')) ∧
    ∀ key, Law.Calls (fun _ => true) (forger N C (earlyAdversary N X P) key) (h + 4 * m + 12 * m')
/-- **Weights at any time.** An adversary that makes none of the new calls wins as often as in `onMessagesHeard`. Each call for weights under a digest adds the chance that it guesses
the digest before `J` is fixed. -/
def AnytimeOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (d : Chains),
  (∀ P, onMessagesAnytime d.draw N X (fun w => unlabelled (P w)) = onMessagesHeard d.draw N X P) ∧
  ∀ (P : Opened → F.MailCaller C C' (Bytes × Sig)) (k h h' h'' m b e : ℕ) (ε a : ℝ), d.Serve p N → Joined X k → F.rings.Ok ε →
    (∀ w, CallsBeside (fun | .weights .. => true | _ => false) (P w) h h' h'' m b e) → let m' := F.perMove * m + (p.N + 1) * e
    let A := earlyAdversary N X fun w => labelled (P w)
    onMessagesAnytime d.draw N X P ≤ e / Fintype.card F.Dg + F.error k h'' m b +
      joinedBound p N a ((h' + e + m') * ε) (endTerm C N A (h + 4 * m + 4 * m') (2 * m')) ∧
    ∀ key, Law.Calls (fun _ => true) (forger N C A key) (h + 4 * m + 12 * m')

end MoulinCores.Run
