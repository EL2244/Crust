import Block.Requests.Statement
import Block.Joined.Statement.Joined
/-! # Requests that list attempts, on the lattice engine

This is the game of `Block.Joined.Statement.Joined`, where the scheme after the final check is that of `Block.Requests.Statement`. A request lists
attempts of a block, and it is refused if one of them is void. The win is that of Model.bearing, as in `Block/Refused/Joined`, so no command
to reshare voids it. Each definition is the one of that file with the same name, on the scheme with lists. All rules around the engine, all ideal
parts and all limits of these files stay: the fixed list of fit committees, ideal channels, tosses, string, board and pads, one try of key
generation, static corruption and a classical adversary. -/
noncomputable section
namespace Block.Listed
open Common Common.Threshold Common.Channels Moulin Classical Function
open Block.Joined
open Block.Requests (τ' rounds' State lists model' forgery' unlist)
open MoulinBlock.Engine (Rest Draw Rules Crs Digest Tossed Consistent simulator soundnessError factor)
open Block.Joined.Layout (opened coinOf overwrite)
open MoulinTracked.Signer (Slot Loss bound toLattices toForgery)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-- The adversary names no preprocessing, and asks for no void attempt. -/
def Open (live : Lives) : Move (lists Q) → Prop
  | .ideal _ (.inl (.name ..)) => False
  | .step _ _ (.inl (.sign ⟨_, _, _, .inr (sid, l)⟩)) => ∀ a ∈ l, live sid a
  | _ => True
/-- A move, which is answered by `h` if it is open and refused if not. -/
def gate {O σ : Type} {RO : O → Type} (live : Lives) (h : (x : Move (lists Q)) → σ → Prog O RO (x.Reply × σ)) :
    (x : Move (lists Q)) → σ → Prog O RO (x.Reply × σ)
  | .oracle z, w => h (.oracle z) w
  | .corrupt i, w => h (.corrupt i) w
  | .step i n x, w => if Open Q live (.step i n x) then h (.step i n x) w else pure (none, w)
  | .ideal c x, w => if Open Q live (.ideal c x) then h (.ideal c x) w else pure (none, w)
/-- The session enters with the parts `f` of the parties, and with its live attempts. -/
def entered (trusted : Bool) (C : Finset ℕ) (w : Config (lists Q) × Lives) (sid : ℕ) (t : Task) (live : Slot → Prop)
    (f : ℕ → Fetched) : Config (lists Q) × Lives := let b := w.1.shared.1.1
  ({ w.1 with shared := (({ enrol Q trusted C b sid t with drawn := update b.drawn sid f }, 0), w.1.shared.2) }, update w.2 sid live)
/-- The scheme's game as the protocol that follows the engine. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Rest (Z.setup C R) (Forgery τ') where
  σ := Config (lists Q) × Lives
  Z := IdealSigner.Oracle
  Q := Move (lists Q)
  I := Unit × (ℕ → Option State)
  W := Entry
  T := Unit
  V := IdealSigner.Oracle.Answer
  R := Move.Reply
  ν := IdealSigner.Oracle.law
  init := pure (((), fun i => if i ∈ C then some (.init, fun _ => none) else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False)
  answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (model' Q).answer x w.1
  takes _ _ := True
  enter v e w := let t := taskOf v.key (coinOf e.told) e.t
    if Takes Q false C w.1.shared.1.1 v.sid t then
      (fun f => ((), entered Q false C w v.sid t (Live e.t (opened e.told)) f)) <$> sample (handed v e)
    else pure ((), w)
  last f w := (decide ·) <$> (model' Q).bearing.unanswered 4 f w.1
/-- The calls into the later game. -/
abbrev face (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).face
/-- The moves of both halves. -/
abbrev Play (Z : Members) (C : Finset ℕ) (R : ℕ) := MoulinBlock.Engine.Move (face Q Z C R)
/-- An adversary against the joined protocol. It gets the reference string. -/
abbrev Attacker (Z : Members) (C : Finset ℕ) (R : ℕ) := (face Q Z C R).I × Crs (Z.setup C R) →
  Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (Forgery τ')
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
/-- The rules around the engine. The state counts the runs of `i₀` that opened toss 1 of a block, and `look` lists all runs. -/
def admit : (x : Play Q Z C R) → ℕ → Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (x.Reply × ℕ)
  | .base (.inl (.ideal _ (.inl (.coin _)))), n => pure (none, n)
  | .start j t@⟨.batch _ _ old _⟩, n => do
    let c := (← call (.look : Play Q Z C R)).length
    let r ← call (.base (.inl (.step (Z.card j) c (.inl (.other (.inl (.coin c old)))))) : Play Q Z C R)
    if ∃ y ∈ r.join, .token () ∈ y.2 then (·, n) <$> call (.start j t : Play Q Z C R) else pure (none, n)
  | .reply c r held off, n => do
    let go := call (.reply c r held off : Play Q Z C R)
    if ∃ x ∈ (← call (.look : Play Q Z C R))[c]?, Opens x.1 x.2.1 then
      if n < Q.blocks then (fun y => (y, n + y.isSome.toNat)) <$> go else pure (none, n)
    else (·, n) <$> go
  | .pass c v, n => do
    let named := ∃ x ∈ (← call (.look : Play Q Z C R))[c]?, x.2.1.1.kind matches .batch ..
    (·, n) <$> call (.pass c (if named then { v with sid := c } else v) : Play Q Z C R)
  | x, n => (·, n) <$> call x
variable {Q} in
/-- The adversary under these rules. -/
def admitted (A : Attacker Q Z C R) : Attacker Q Z C R := fun i => Prod.fst <$> (A i).serve (admit Q) 0
/-- **The chance of a forgery against the joined protocol.** -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance (admitted A)

/-- The final call of the functionality as a written program: it draws by `redrawn` and hands the result over. -/
def draw (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) : Draw (rest Q Z C R) := fun v a u out w =>
  let t := taskOf v.key (coinOf out.told) a.t
  if Takes Q trusted C w.1.shared.1.1 v.sid t then
    (fun f => ((), entered Q trusted C w v.sid t (Live a.t (opened out.told)) f)) <$> sample (redrawn v a u out)
  else pure ((), w)
/-- The game after the final check with this program. The engine's solvers run the form in which a block brings its own coin. -/
abbrev drawn (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q trusted Z C R).after layout
/-- **The written draw has the distribution of the functionality's draw**, so the engine's solvers condition on nothing. -/
def Right : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ), Z.Ok C → (draw Q false Z C R).Right layout
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := let K := drawn Q false Z C R
  K.trapdoorTerms (rules n) (admitted A) + soundnessError n + factor n * (K.hidingTerms (rules n) (admitted A) + x)

/-! ## From toss 1 to the trusted coin -/
/-- The engine's simulator, with one more step. Once `i₀` has sent the message that opens toss 1 of a block, the newest tag holds the
value of the toss, which no one has read. The step calls the coin under the number of the run, and writes it into the bits of this
value that lines read. -/
def tossing (n : ℕ) : Layer ((face Q Z C R).I × Crs (Z.setup C R)) (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ')
    (face Q Z C R).I (face Q Z C R).R (Forgery τ') :=
  { simulator (rules n) with
    host := fun
      | .reply c r held off, t => do
        let y ← (simulator (rules n)).host (.reply c r held off) t
        if (∃ a ∈ t.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then
          let k ← call (Sum.inl (Sum.inl (Move.ideal (S := lists Q) none (.inl (.coin c)))))
          let write (g : MoulinBlock.Engine.Coins _) := ((g.1.1, k.join.elim g.1.2 (overwrite · g.1.2)), g.2)
          pure (y.1, y.2.1, { y.2.2 with tags := y.2.2.tags.modifyHead fun τ => { τ with coin := τ.coin.map write } })
        else pure y
      | x, t => (simulator (rules n)).host x t }
/-- **Toss 1 becomes the trusted coin**, with no loss. -/
def Tosses : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R),
  (drawn Q false Z C R).ideal.chance ((simulator (rules n)).run (admitted A)) ≤
    (drawn Q true Z C R).ideal.chance ((tossing Q n).run (admitted A))

/-! ## From an adversary against the functionality to one against the scheme -/
/-- Clears the fields of void attempts in a sum outside the requests. -/
def cleared (live : Lives) (a : rounds'.Pl) (v : rounds'.V) : rounds'.V := (a.elim (fun x => clear (live x.sid) v.1) fun _ => v.1, v.2)
def patch (live : Lives) : (x : Move (lists Q)) → x.Reply → x.Reply
  | .ideal _ (.inr (.inr (.sum a))), r => r.map (·.map (cleared live a.1))
  | _, r => r
/-- Notes a coin that the resource shows for the first time. -/
def heard (b : Prep) : (x : Move (lists Q)) → x.Reply → Prep
  | .ideal _ (.inl (.coin sid)), some (some k) => if b.coins.lookup sid = none then b.toss sid k else b
  | _, _ => b
/-- The translator passes moves on, draws the tosses that test dealings, tests each account and names its shares to the resource. It
keeps the live attempts, these tosses, and the resource's lists of names and coins. The test `Consistent` is a proposition and no program,
here and in the engine's solvers. On the accounts of the engine's simulator the layout is the task's own, its fit and that of the setup
hold by `LayoutsFit` and `Members.Ok`, and the rest is decided by running the program on the opened values, testing these and the announced sums on the named
secrets, and comparing the dealt points with the list of tosses. -/
def translator (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (face Q Z C R).Q) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (lists Q)) Move.Reply ((face Q Z C R).R x × Lives × Tossed (Z.setup C R) × Prep)
  | .inl x, w => gate Q w.1 (fun x w => (fun r => (patch Q w.1 x r, w.1, w.2.1, heard Q w.2.2 x r)) <$> call x) x w
  | .inr (none, .toss ρ v), w => if w.2.1.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2.1, w.2.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => let t := taskOf v.key (coinOf out.told) a.t
    if Consistent layout w.2.1 a u out then
      if Takes Q true C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := lists Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (opened out.told)), w.2.1, enrol Q true C w.2.2 v.sid t)
      else pure (some (), w)
    else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (face Q Z C R).I → Prog (face Q Z C R).Q (face Q Z C R).R (Forgery τ')) : Adversary (lists Q) (Forgery τ') :=
  fun i => Prod.fst <$> (B i).serve (translator Q Z C R) (fun _ _ => False, [], .empty)
/-- **With a trusted coin, the functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (drawn Q true Z C R).ideal.chance B ≤ forgery' Q C (translate Q B)

/-! ## The claims -/
/-- The adversary against the scheme: the simulator with the coin around `A`, under the translator. -/
def reduce (n : ℕ) (A : Attacker Q Z C R) : Adversary (lists Q) (Forgery τ') :=
  translate Q (Z := Z) (C := C) (R := R) ((tossing Q n).run (admitted A))
/-- **A forger against the joined protocol is a forger against the scheme**, but for the engine's terms. -/
def ToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (forgery' Q C (reduce Q n A))
/-- Marks the adversary's calls of the oracles. -/
def isOracle : Play Q Z C R → Bool | .base (.inl (.oracle _)) => true | _ => false
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move. -/
def Counted : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduce Q n A i) k) ∧ Sends Move.isOracle (reduce Q n A) M
/-- The claim of `Block.Joined.Secure`, where each move counts 478 times and the requests list at most `2^60` attempts. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M + 510 * (478 * M) ≤ 2 ^ 256 →
  let B := reduction Q C (unlist C (reduce Q n A))
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toLattices Q.signer B) + Q.extra (k + M) (478 * M)) ∧
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toForgery Q.signer B + hashed (k + M) (478 * M) / 2 ^ 512) + Q.extra (k + M) (478 * M))
/-- **Down to the engine's LWE problems and to those of ML-DSA-65**, at each of the two sets as the only set under the key. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- At the order `2^12`, with at most `2^64` runs of single parties, `2^22` resharings and `2^190` calls and moves. -/
def InNumbers (N : ℕ) (κ e : ℝ) : Prop :=
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + M ≤ 2 ^ 190 → let K := drawn Q false Z C R; let B := reduction Q C (unlist C (reduce Q n A))
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300], forgery Q n A ≤
    K.trapdoorTerms (rules n) (admitted A) + 1.0012 * (K.hidingTerms (rules n) (admitted A) + κ * Y ^ e) + 1 / 2 ^ 66
/-- **The bound in numbers**, for the four rows of `Lines` in their order. -/
def Figure : Prop := (@InNumbers .small (2 ^ 60) 1.06 0.9991 ∧ @InNumbers .small (2 ^ 64) 1.24 0.9982) ∧
  @InNumbers .large (2 ^ 60) 1.09 0.999 ∧ @InNumbers .large (2 ^ 64) 1.37 0.9976
end Block.Listed
