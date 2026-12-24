import Block.Statement.Composed
import Common.Threshold.Refused.Statement.Bearing
/-! # Blocks with requests that name a list of attempts

A request names a block, a list of its attempts and a message. A party takes it only if the list has no repeat and none of its
attempts is spent. Each attempt then runs the four rounds of `Block.Statement.Scheme`, and the messages of one round go out as one message. Its
place binds the list, the message, all replies so far and the attempts that still have a pick, so a sum shows only if all honest
signers agree on these. A message counts as signed only if each honest signer took one and the same request for it. The definitions
are those of `MoulinUnaided.Statement.Lists`, on the scheme with blocks.

All else is as in `Scheme`: the board, the coin and preprocessing are ideal, corruption is static, and there is one key generation. The win
is that of Model.bearing, as in `Block/Refused`: no command to reshare voids it, since the resource names no session on a committee with `T`
corrupt parties or more, a test that no real party can make. `Block/Requests/Joined` has the form on the engine. The forms on real messages, on tossed
coins and with many keys take requests of one attempt. The protocol asks for a rising list, and here any list without a repeat is taken. -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot Loss Holds bound toLattices toForgery lines18)
section
variable [kit : Kit]

/-! ## Names -/
abbrev τ' : Types :=
  { Id := ℕ, Card := ℕ, Pub := Unit, Key := Key, Msg := Bytes, Sig := Sig, Aux := Aux ⊕ ℕ × List Slot, Mark := Bytes }
def com (c : Committee τ') : Committee τ := ⟨c.T, c.parties, c.label⟩
def hold (h : Holding τ') : Holding τ := ⟨h.key, com h.com⟩
/-- The commands other than requests are those of `Scheme`. -/
def plain : Command τ' → Option (Command τ)
  | .keygen c (.inl x) => some (.keygen (com c) x)
  | .reshare h c (.inl x) => some (.reshare (hold h) (com c) x)
  | .other (.inl x) => some (.other x)
  | .coordinate r => some (.coordinate ⟨hold r.share, r.signers, r.msg, .keygen 0⟩)
  | _ => none
def note : Note τ → Option (Note τ') | .key k => some (.key k) | .signature s => some (.signature s) | .token x => some (.token x) | _ => none
/-- The replies of rounds 1 to 3, with a part for each attempt. -/
inductive Reply | W (W' : Slot → Fin 768 → Fp) | v (v' : Slot → Fp) | sum (σ' : Slot → F)
def Reply.at (a : Slot) : Reply → In | W x => .W (x a) | v x => .v (x a) | sum x => .sum (x a)
/-- A request, with the replies so far. -/
structure Order where (sid : ℕ) (list : List Slot) (once : list.Nodup) (msg : Bytes) (view : List Reply)
/-- The place of a round: the request, the attempts that send, the task of the block and the view of the block. -/
structure Round where (order : Order) (alive : List Slot) (task : Task) (batch : List In)
abbrev rounds' : Rounds ℕ :=
  { Pl := Place ⊕ Round, Cx := ℕ × ℕ, V := Val × (Slot → Val), D := F, ctx p := p.elim rounds.ctx fun r => (r.order.sid, 0),
    watchers p := (p.elim Place.task Round.task).receivers.elim ∅ (·.parties), N := 256 }
/-- An act outside the requests, on the larger board. -/
def widen {V V' D : Type} (f : V → V') : Act rounds V D → Act rounds' V' D
  | .send a x => .send (.inl a.1, a.2) (f x) | .commit a δ => .commit (.inl a.1, a.2) δ | .release a => .release (.inl a.1, a.2)
  | .passes a => .passes (.inl a.1, a.2) | .follow n => .follow n
/-- The machine's own number for run `n`, and for each attempt of the request in run `n`. -/
def run (n : ℕ) : Option Slot → ℕ | none => (kit.m + 1) * n | some a => (kit.m + 1) * n + (a + 1)

/-! ## A party -/
abbrev Party' := Prog ((Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds'))
/-- A step of one attempt, whose acts are caught before they reach the board. -/
def caught (p : Machine.Result) : Prog Oracle Oracle.Answer (List (Act rounds Val F) × Machine) :=
  (fun r => (r.2, r.1.2)) <$> p.serve (fun
    | .inl (.inl z), l => (·, l) <$> call z
    | .inl (.inr (.name ..)), l => pure ((), l)
    | .inl (.inr (.fetch ..)), l => pure (none, l)
    | .inl (.inr (.join _)), l => pure ((), l)
    | .inl (.inr (.coin _)), l => pure (none, l)
    | .inr y, l => pure (Act.idle (τ := τ) y, l ++ [y])) []
/-- Each listed attempt takes its step, and its acts are marked with the attempt. -/
def turns {M : Type → Type 1} [Monad M] {σ V : Type} (step : Slot → σ → M (List V × σ)) : List Slot → σ → M (List (Slot × V) × σ)
  | [], s => pure ([], s)
  | a :: l, s => do let (x, s) ← step a s; let (y, s) ← turns step l s; pure (x.map (a, ·) ++ y, s)
/-- The messages among these acts. -/
def sends {V D : Type} (l : List (Slot × Act rounds V D)) : List (Slot × Place × V) :=
  l.filterMap fun | (a, .send p x) => some (a, p.1, x) | _ => none
/-- The place of the joint message, if any attempt sends. -/
def placeOf {V : Type} (o : Order) (l : List (Slot × Place × V)) : Option rounds'.At :=
  l.head?.map fun x => (.inr ⟨o, l.map (·.1), x.2.1.task, x.2.1.view.drop o.view.length⟩, x.2.1.task.S)
/-- The run whose history a request takes over. -/
def follows {V D : Type} (l : List (Slot × Act rounds V D)) : Option ℕ := l.findSome? fun | (_, .follow n) => some (n / (kit.m + 1)) | _ => none
abbrev State := Machine × (ℕ → Option Order)
abbrev Result' := Party' ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ')) × State)
/-- One round of the request `o` in run `n`, where attempt `a` gets the input `x a`. -/
def round (i n : ℕ) (s : State) (o : Order) (x : Slot → Command τ ⊕ In) (notes : List (Note τ')) : Result' := do
  let (l, m) ← (turns (fun a m => caught (m.step i (run n a) (x a))) o.list s.1).via fun z => .ask (.inl (.inl z)) .ret
  match placeOf o (sends l) with
  | none => pure ((none, []), m, s.2)
  | some p =>
    if let some k := follows l then call (R := Two _ (Act.Ans rounds')) (.inr (.follow k))
    call (R := Two _ (Act.Ans rounds')) (.inr (.send p (0, fun a => (((sends l).lookup a).map (·.2)).getD 0)))
    pure ((none, notes), m, update s.2 n o)
def wide : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Party' (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y)
  | .inl y => .ask (.inl y) .ret
  | .inr (.send a x) => .ask (.inr (widen (·, 0) (.send a x))) .ret
  | .inr (.commit a x) => .ask (.inr (widen (·, 0) (.commit a x))) .ret
  | .inr (.release a) => .ask (.inr (widen (·, 0) (.release a))) .ret
  | .inr (.passes a) => .ask (.inr (widen (·, 0) (.passes a))) .ret
  | .inr (.follow n) => .ask (.inr (.follow n)) .ret
/-- A step outside the requests. -/
def aside (i n : ℕ) (s : State) (x : Command τ ⊕ In) : Result' :=
  (fun r => ((r.1.1, r.1.2.filterMap note), r.2, s.2)) <$> (s.1.step i (run n none) x).via wide
def step (i n : ℕ) (s : State) : Command τ' ⊕ In ⊕ Reply → Result'
  | .inl (.sign ⟨h, S, msg, .inr (sid, l)⟩) => if ok : l.Nodup ∧ ∀ a ∈ l, (sid, a) ∉ s.1.spent then
      round i n s ⟨sid, l, ok.1, msg, []⟩ (fun a => .inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)) [.release []]
    else pure ((none, []), s)
  | .inl c => (plain c).elim (pure ((none, []), s)) fun c => aside i n s (.inl c)
  | .inr (.inl x) => aside i n s (.inr x)
  | .inr (.inr y) => (s.2 n).elim (pure ((none, []), s)) fun o => round i n s { o with view := y :: o.view } (fun a => .inr (y.at a)) []

/-! ## The scheme -/
@[reducible] def protocol' (Q : Caps) : Protocol τ' Oracle Oracle.Answer rounds' where
  In := In ⊕ Reply
  Out := (protocol Q).Out
  State := State
  Shared := Prep × Pair
  Ask := Ask
  Ans := Ask.Ans
  setup := do pure ((), fun _ => (.init, fun _ => none), .empty, ← sample Stock.key)
  card _ i := i
  coins := .pure ()
  step i n x _ s := step i n s x
  ideal := (protocol Q).ideal
  verify := (protocol Q).verify
abbrev lists (Q : Caps) : Scheme τ' Oracle Oracle.Answer := (protocol' Q).onBoard
/-- Static corruption of fewer than `T` parties of each committee, and requests that list at most `Q.attempts` attempts in all. -/
def model' (Q : Caps) : Model (lists Q) :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
def forgery' (Q : Caps) (C : Finset ℕ) (A : Adversary (lists Q) (Forgery τ')) : ℝ :=
  (model' Q).adv (.random Oracle.law) C ((model' Q).bearing.unanswered 4) A

/-! ## The reduction to requests of one attempt -/
variable {Q : Caps}
abbrev Outer (Q : Caps) := Prog (Move (scheme Q)) Move.Reply
def pass (x : Move (scheme Q)) : Outer Q x.Reply := call x
/-- What the reduction keeps, all of it public: the log, the requests, the spent attempts, and a board with the joint messages
at the value 0 and the order of all acts. -/
structure Seen (Q : Caps) where (log : Log (lists Q)) (orders : ℕ → ℕ → Option Order) (spent : Set (ℕ × ℕ × Slot)) (board : Board rounds')
/-- A step in the game with single attempts, and the acts that it made. -/
def pushed (i k : ℕ) (x : Command τ ⊕ In) : Outer Q ((Move.step (S := scheme Q) i k x).Reply × List (Act rounds Unit Unit)) := do
  pure (← pass (.step i k x), (← pass (.ideal none (.inr (.inr .heads)))).getD [])
/-- The place of attempt `a` in the round `r`. -/
def Round.single (r : Round) (a : Slot) : rounds.At := Place.at ⟨r.order.sid, r.task, (a, r.order.msg), r.order.view.map (·.at a) ++ r.batch⟩
def narrow (p : rounds'.At) : Option rounds.At := p.1.getLeft?.map (·, p.2)
namespace Seen
variable (u : Seen Q) (i n : ℕ)
def round (o : Order) (x : Slot → Command τ ⊕ In) (notes : List (Note τ')) : Outer Q (((lists Q).Out × List (Note τ')) × Seen Q) := do
  let (l, _) ← turns (fun a _ => (fun r => (r.2, ())) <$> pushed i (run n a) (x a)) o.list ()
  pure <| match placeOf o (sends l) with
    | none => ((none, []), u)
    | some p =>
      let B := (follows l).elim u.board fun k => (u.board.act u.log.Corrupt i (.follow k)).2
      ((none, notes), ⟨u.log, update u.orders i (update (u.orders i) n o), u.spent ∪ {y | ∃ a ∈ sends l, y = (i, o.sid, a.1)},
        (B.act u.log.Corrupt i (.send p 0)).2⟩)
def aside (x : Command τ ⊕ In) : Outer Q (((lists Q).Out × List (Note τ')) × Seen Q) := do
  let (y, l) ← pushed i (run n none) x; let y := y.getD (none, [])
  pure ((y.1, y.2.filterMap note), { u with board := { u.board with heads := u.board.heads ++ l.map (widen id) } })
def step : Command τ' ⊕ In ⊕ Reply → Outer Q (((lists Q).Out × List (Note τ')) × Seen Q)
  | .inl (.sign ⟨h, S, msg, .inr (sid, l)⟩) => if ok : l.Nodup ∧ ∀ a ∈ l, (i, sid, a) ∉ u.spent then
      u.round i n ⟨sid, l, ok.1, msg, []⟩ (fun a => .inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)) [.release []]
    else pure ((none, []), u)
  | .inl c => (plain c).elim (pure ((none, []), u)) fun c => u.aside i n (.inl c)
  | .inr (.inl x) => u.aside i n (.inr x)
  | .inr (.inr y) => (u.orders i n).elim (pure ((none, []), u)) fun o => u.round i n { o with view := y :: o.view } (fun a => .inr (y.at a)) []
/-- The sums of single attempts are read only once the joint message of each honest signer is in. -/
def look : (y : Look rounds') → Outer Q (y.Ans × Seen Q)
  | .sum (.inl p, S) => if p.attempt = none then (fun v => (v.join.map (·, 0), u)) <$> pass (.ideal none (.inr (.inr (.sum (p, S)))))
    else pure ((u.board.look u.log.Corrupt (.sum (Sum.inl p, S))).1, u)
  | .sum (.inr r, S) => let v := (u.board.look u.log.Corrupt (.sum (Sum.inr r, S))).1
    if v.isSome ∧ (honest u.log.Corrupt S).Nonempty then do
      let (l, _) ← turns (fun a _ => (fun v => ([v.join.getD 0], ())) <$> pass (.ideal none (.inr (.inr (.sum (r.single a))))))
        (r.order.list.filter (· ∈ r.alive)) ()
      pure (some (0, fun a => (l.lookup a).getD 0), u)
    else pure (v, u)
  | .check (.inl p, S) => (fun v => (v.join, u)) <$> pass (.ideal none (.inr (.inr (.check (p, S)))))
  | .offer j σ p => (fun _ => ((), u)) <$>
      pass (.ideal none (.inr (.inr (.offer j (σ.bind fun x => (narrow x.1).map (·, x.2)) (p.bind narrow)))))
  | y => pure ((u.board.look u.log.Corrupt y).1, { u with board := (u.board.look u.log.Corrupt y).2 })
end Seen
def listHost : (x : Move (lists Q)) → Seen Q → Outer Q (x.Reply × Seen Q)
  | .oracle z, u => (·, u) <$> pass (.oracle z)
  | .step i n x, u => if ¬ u.log.Corrupt i ∧ (model' Q).allows u.log i n x ∧ (x.isLeft → ∀ c, ¬ u.log.Started i n c) then
      (fun r => (some r.1, { r.2 with log := u.log.add (.step i n x r.1.1 r.1.2) })) <$> u.step i n x
    else pure (none, u)
  | .corrupt _, u => pure (none, u)
  | .ideal c (.inl y), u => (·, u) <$> pass (.ideal c (.inl y))
  | .ideal c (.inr (.inl y)), u => pure (if ∀ i ∈ c, u.log.Corrupt i then some (Act.idle (τ := τ') y) else none, u)
  | .ideal c (.inr (.inr y)), u => if ∀ i ∈ c, u.log.Corrupt i then (fun r => (some r.1, r.2)) <$> u.look y else pure (none, u)
/-- The adversary against single attempts that the reduction makes of `A`. -/
def unlist (C : Finset ℕ) (A : Adversary (lists Q) (Forgery τ')) : Adversary (scheme Q) (Forgery τ) := fun _ =>
  (fun r => ⟨hold r.1.origin, r.1.msg, r.1.sig⟩) <$> (A ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)).serve listHost
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩

end

/-! ## Claims -/
/-- **The scheme with lists shows no more than the core.** The step passes through the scheme with single attempts, but not
through its goal: two signers may share an attempt in two different lists, and then the message does not count as signed here. -/
def ToCore : Prop := ∀ [Kit] Q C A, Q.names = 1 → forgery' Q C A ≤ (Core.game Q).chance (toCore Q C (unlist C A))
/-- **The adversary sees the same in both games.** Whatever it outputs, the output has one distribution against the parties with
lists and inside the reduction, where each joint sum is made of the sums of single attempts. -/
def SameView : Prop := ∀ [Kit] Q C (α : Type) (A : Adversary (lists Q) α) (P : α → Prop),
  (model' Q).adv (.random Oracle.law) C (fun a _ => pure (P a)) A = (model Q).adv (.random Oracle.law) C (fun r _ => pure (P r.1)) fun _ =>
    (A ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)).serve listHost ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩
/-- The reduction forwards each oracle call once, and makes at most one oracle call and `2 (m + 1)` other moves for each other move, which is 478 for blocks of 238. -/
def Cheap : Prop := ∀ [kit : Kit] Q, MoulinUnaided.Light Move.isOracle Move.isOracle (listHost (Q := Q)) 1 (2 * (kit.m + 1))
/-- The two bounds of `Composed`, for an adversary with `n` oracle calls and `M` other moves. -/
def Bounded [kit : Kit] (Q : Caps) (l : Loss) : Prop := ∀ C (A : Adversary (lists Q) (Forgery τ')) α n M, let M' := 2 * (kit.m + 1) * M
  Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + M + 510 * M' ≤ 2 ^ 256 →
  let B := reduction Q C (unlist C A)
  forgery' Q C A ≤ bound l Q.resharings α (toLattices Q.signer B) + Q.extra (n + M) M' ∧
  forgery' Q C A ≤ bound l Q.resharings α (toForgery Q.signer B + hashed (n + M) M' / 2 ^ 512) + Q.extra (n + M) M'
/-- **Any kit**, given a bound on its ideal signer under the caps `cap`. -/
def Composes : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l → ∀ Q : Caps, cap Q.signer → Bounded Q (l Q.signer)
/-- The claim when the drawn blocks hold at most `N` attempts in all, and the requests list at most `2^60` attempts. -/
def Secure [kit : Kit] (N : ℕ) (l : Loss) : Prop := ∀ Q : Caps, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Bounded Q l
/-- **Blocks of 238 attempts on lines, with lists**, at each of the two sets as the only set under the key. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- At `2^22` resharings, `2^190` calls and moves and the order `2^12`: the figures of `Composed`, with `2^-71` for the added terms. -/
def InNumbers [kit : Kit] (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C (A : Adversary (lists Q) (Forgery τ')) n M, Q.resharings ≤ 2 ^ 22 →
  kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  n + M ≤ 2 ^ 190 → let B := reduction Q C (unlist C A)
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300], forgery' Q C A ≤ k * Y ^ p + 1.05 / 2 ^ E + 1 / 2 ^ 71
/-- **In numbers**, at both sets and both caps. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
/-- The chance is at least that of the win which a command to reshare can void. -/
def Larger : Prop := ∀ [Kit] Q C A, (model' Q).adv (.random Oracle.law) C ((model' Q).unanswered 4) A ≤ forgery' Q C A
end Block.Requests
