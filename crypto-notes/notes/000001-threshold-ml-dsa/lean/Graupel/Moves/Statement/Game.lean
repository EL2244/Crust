import Graupel.Adaptive.Keys.Statement.Game
import Graupel.Statement.IdealKeygen.Resharing.Game
/-! # Graupel under adaptive corruption across resharing: the game

The key moves along a line of committees by the seven rounds of Resharing/Steps, in which a new party adds its points only
after a tag of each old signer on its dealing. Each machine runs the code of that file and of Protocol. The PRF is a random
oracle on its key and input, which the adversary may call. ML-KEM is real. The adversary may corrupt any machine at any
time. A corruption shows each state that the machine ever had, with its key store, so its decapsulation key, its points and
the fresh string of each batch and run.

Committee 0 gets its sharing in the three stages of Adaptive/Keys: a choice, a change, and then all steps. The change adds
vectors to the halves c0 and to the shares, picks the keys of pairs of a corrupted and an honest party, and may pick the
handle of the first sharing, which enters its group key as in IdealKeygen/Resharing. A forgery counts only if all rows have
short errors after the change, which no party tests, and if no honest party stores a share under the picked handle.

The set-up makes an ML-KEM key for each machine. The adversary may replace the key of a corrupted machine until a machine is
first asked to reshare from or to its committee (Roll). So it can name a committee with keys of its own.

A machine holds a share of a sharing of the key if it belongs to committee 0, or if it stored its share in a run on whose
request and list of nonces a holder dealt (Holds). A message counts as signed only by such machines: all signers of one
request that are never corrupted reached the moment on the same inputs, each with such a share. So a signature that another
committee helped to make counts as a forgery. The committees of the key are committee 0 and each target of a move in which a
holder dealt and for which the parties that were asked and the corrupted ones reach the old threshold (Covered). A forgery
counts only if each of them has fewer corrupted machines than its threshold at the end, where all 128 places count (Fit).
Any other committee may fall whole.

Not covered: the protocol of key generation; committees whose threshold, size or order number are named during the run,
since the line is fixed at the start; a machine that serves two committees with one key; records from a corrupt dealer;
erasure, marks and key files; several keys; strong unforgeability; and quantum adversaries. Each later machine has the
changed table from the change on, while the specification has a new party load it after a test of its hash. Four duties of
the specification are left out, which favours the adversary: the checks at admission on ML-KEM keys, the test of the old
threshold and size at a new party, one run for each request, and the end of a party's other runs when it stores a share. The
caps are 2 ^ 64 blocks, 2 ^ 60 attempts and 2 ^ 32 requests to reshare, over all committees. -/
noncomputable section
namespace Graupel.Reshare.Moves
export Graupel.Adaptive.After (Source dealer ideal withParts)
export Graupel.IdealKeygen (Drawn fill)
export Graupel.Tamper (Change Named Short)
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (dealing machines title)
open Graupel.Tamper.Release (Test)
open Graupel.Release (padInputs)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-! ## The key store over a random oracle -/
/-- The oracles of the static game, and the PRF on a key and an input. -/
abbrev Query (CT : Type) := Oracles ⊕ Key × PrfIn CT
abbrev Query.Ans : Query CT → Type := Two Oracles.Ans fun x => x.2.Ans
def Query.law : (z : Query CT) → PMF z.Ans := laws Oracles.dist fun x => x.2.dist
/-- Which key of its store a party reads the PRF under: the secret hk, a stored key, the secret of its own capsule, the
secret of a capsule that it got, or the pair key of a run. The game does not read this mark. -/
inductive Under (CT : Type) | hk | held (j : Party) | sent (r : ℕ) (k : Number) (c : CT) | got (c : CT) | made (r : ℕ) (k : Number)
/-- A store reads the PRF, makes a capsule on coins, or opens a capsule. -/
inductive Need (L : Line) (CT : Type) | prf (u : Under CT) (k : Key) (x : PrfIn CT) | wrap (dest : Seat L) (coins : Key) | unwrap (c : CT)
abbrev Need.Ans : Need L CT → Type | prf _ _ x => x.Ans | wrap .. => CT × Key | unwrap _ => Key
variable (F : Prims E L kem.CT)
/-- The hash of the record of a new share: the share, and the stored pair keys with zero at the party's own place. -/
def record (i : Party) (share : RQ) (N : ℕ) (pair : Party → Key) : Digest :=
  F.hash (.inr (.record share fun j => if j.val < N then some (if j = i then 0 else pair j) else none))
/-- The store of party i, as Ring.answer, with each use of the PRF and of ML-KEM as a call. -/
def store (i : Party) (x : KeyCall L kem.CT) (g : Ring kem) : Prog (Need L kem.CT) Need.Ans (x.Ans × Ring kem) :=
  let prf (u) (k) (x : PrfIn kem.CT) : Prog (Need L kem.CT) Need.Ans x.Ans := call (Need.prf u k x)
  let coin (me : Number) := if me.val < 128 then prf (.held i) (g.held i) else prf .hk g.hk
  let key : Ref → (x : PrfIn kem.CT) → _ | .held j => prf (.held j) (g.held j) | .made r k => prf (.made r k) (g.made r k)
  match x with
  | .sign j x => (·, g) <$> key (.held j) (.base x)
  | .draw me fresh d view => (·, g) <$> coin me (.draw me fresh d view)
  | .send r me fresh k tid dest => do
      let y ← call (Need.wrap dest (← coin me (.capsule me fresh k tid))); pure (y.1, { g with sent := put g.sent r k (some y) })
  | .link r me k tid got => (g.sent r k).elim (pure ((), g)) fun (c, mine) => do
      let half (a b : Number) := PrfIn.pair a b tid (if me < k then c else got) (if me < k then got else c)
      let a ← prf (.sent r k c) mine (half me k); let b ← prf (.got got) (← call (Need.unwrap got)) (half k me)
      pure ((), { g with sent := put g.sent r k none, made := put g.made r k (xor a b) })
  | .point r me k rid pad => (·, g) <$> key (.made r k) (.point rid (min me k) (max me k) pad)
  | .tag ref x => (·, g) <$> key ref (.tag x)
  | .test ref x t => (fun y => (decide (y = t), g)) <$> key ref (.tag x)
  | .keep r rid handle share N => do
      let pair ← each 128 fun j => if j = i then pure 0 else key (.made r (newNo j)) (.stored rid (min i j) (max i j))
      (fun c => ((), { g with held := update pair i c })) <$> prf .hk g.hk (.coinKey handle (record F i share N pair))
/-- How the needs of a store are met, for the encapsulation keys ek and its own decapsulation key. -/
def meets (ek : Seat L → kem.EK) (dk : kem.DK) : (x : Need L kem.CT) → Prog (Query kem.CT) Query.Ans x.Ans
  | .prf _ k x => call (R := Query.Ans) (.inr (k, x))
  | .wrap dest u => pure (kem.encaps (ek dest) u)
  | .unwrap c => pure (kem.decaps dk c)
/-- How the calls of a party's code are answered. The hash of F stays a fixed function, and the PRF of F is not read. -/
def answers (ek : Seat L → kem.EK) (i : Party) : (x : Ask E L kem.CT) → Ring kem → Prog (Query kem.CT) Query.Ans (x.Ans × Ring kem)
  | .oracle z, g => (·, g) <$> call (R := Query.Ans) (.inl z)
  | .hash x, g => pure (F.hash x, g)
  | .key x, g => (store F i x g).via (meets ek g.dk)

/-! ## The scheme -/
/-- A machine: its core and its key store. -/
abbrev Machine (E : Evaluator) (L : Line) (kem : Kem) := Core E L × Ring kem
/-- What a step reads. -/
abbrev Input' (L : Line) (kem : Kem) := Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT
/-- The list of all encapsulation keys, and the committees whose keys are fixed. -/
abbrev Roll (L : Line) (kem : Kem) := (Seat L → kem.EK) × Finset L.Place
/-- Enter a key for a machine, or read the list and fix the keys of some committees. -/
abbrev Entry (L : Line) (kem : Kem) := Seat L × kem.EK ⊕ Finset L.Place
/-- A key is entered only for a corrupted machine of a committee whose keys are not fixed. -/
def Roll.after (bad : Seat L → Prop) (z : Roll L kem) : Entry L kem → Roll L kem
  | .inl (s, k) => if bad s ∧ s.1 ∉ z.2 then (update z.1 s k, z.2) else z
  | .inr P => (z.1, z.2 ∪ P)
/-- The committees that a request to reshare names. -/
def told : Input' L kem → Finset L.Place | .inl (.reshare h new _) => {.ofNat _ h.com.label, .ofNat _ new.label} | _ => ∅
/-- The core with the hashes of all committees under the keys ek. -/
def knowing (ek : Seat L → kem.EK) (c : Core E L) : Core E L := { c with names := fun r => F.hash (.inr (roster ek r)) }
/-- The first state of each machine, for the stores k, the table, the name of the first sharing and the shares x. -/
def first (k : (Seat L → kem.EK) × (Seat L → Ring kem)) (t : Table) (name : Digest) (x : Party → RQ) (s : Seat L) :
    Machine E L kem × List (Machine E L kem) := ((machines F k.1 t name x s, k.2 s), [])
/-- A machine keeps each of its earlier states beside the present one. Each step first reads the list of keys. -/
def scheme : Scheme (types L kem.EK) (Query kem.CT) Query.Ans where
  In := Input ⊕ Msg kem.CT
  Out := Output ⊕ Reply kem.CT
  State := Machine E L kem × List (Machine E L kem)
  Shared := Roll L kem
  Ask := Entry L kem
  Ans _ := Seat L → kem.EK
  setup := do
    let k ← closed (rings L kem); let d ← (dealt L).via fun z => call (R := Query.Ans) (.inl (.inl z))
    pure ((d.1, k.1), first F k d.1 (F.hash (title none d.1)) d.2, k.1, ∅)
  card _ s := s
  given pub h := h = ⟨pub.1.pk, committee 0⟩
  coins := pure ()
  step s r x _ m := call (Sum.inr (Sum.inr (told x))) >>= fun (ek : Seat L → kem.EK) => onOracles <|
    (fun y => ((y.1.1, notes m.1.1.table.pk y.1.1), (y.1.2, y.2), m.1 :: m.2)) <$>
      ((knowing F ek m.1.1).step r x).serve (answers F ek s.2) m.1.2
  ideal bad _ x z := pure ((z.after bad x).1, z.after bad x)
  verify _ pk msg σ := accepts (fun x => call (R := Query.Ans) (.inl (.inl (Oracle.H x)))) 55 pk msg σ

/-! ## The model -/
variable {F} (w : Log (scheme F))
/-- Blocks, attempts and requests to reshare are counted as in the static game, over all committees. -/
def blocks : ℕ := (w.events.map fun | .step _ _ (.inl (.other (.inl (.inl t)))) .. => t.extra.val + 1 | _ => 0).sum
def attempts : Set (Digest × Attempt) := {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inl (.inr (x.1, I)) ∧ x.2 ∈ I}
def requests : ℕ := (w.events.map fun | .step _ _ (.inl (.reshare ..)) .. => 1 | _ => 0).sum
/-- The machines that hold a share of a sharing of the key. These are the machines of committee 0, and each machine that
stored a share in a run on a request and a list of nonces on which a machine with such a share dealt. -/
inductive Holds : Seat L → Prop
  | dealt (j) : Holds (0, j)
  | moved {s j h new aux run run' u caps caps' t t' t'' x d} : Holds j → w.Started j run (.reshare h new aux) →
      .step j run (.inr (.inr (.greetings u caps))) (.inr (.tags t)) [] ∈ w.events →
      .step j run (.inr (.inr (.tags t'))) (.inr (.points x d)) [] ∈ w.events → w.Started s run' (.reshare h new aux) →
      .step s run' (.inr (.inr (.greetings u caps'))) (.inr (.tags t'')) [] ∈ w.events → w.Noted s run' (.key h.key) → Holds s
/-- In one run on the request r, machine c opened on the view y.1, answered the openers y.2.1 in step W2, and answered the
values y.2.2 in step W3 for one attempt or more. -/
def Finished (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Seat L)
    (r : Threshold.Request (types L kem.EK)) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.inl (.openers y.2.1))) (.inl (.valueShares x)) [] ∈ w.events ∧
  .step c run (.inr (.inl (.values y.2.2))) (.inl (.responseShares x')) [] ∈ w.events
/-- The same, and the record l lists this run with the pad inputs z. -/
def Released (l : List (Release.Entry L)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (z : Context × Context)
    (c : Seat L) (r : Threshold.Request (types L kem.EK)) : Prop := Finished w y c r ∧ ∃ run, w.Started c run (.sign r) ∧ (c, run, z) ∈ l
variable (F) in
/-- Corruption of any machine at any time, with the caps of the static game. -/
def model : Model (scheme F) where
  tolerates c B := #B < c.T
  corruptible _ _ := True
  allows w i run x := let w' := w.add (.step i run x (Sum.inr Reply.refused) [])
    blocks w' ≤ 2 ^ 64 ∧ (attempts w').ncard ≤ 2 ^ 60 ∧ requests w' ≤ 2 ^ 32
/-- The committees of the key: committee 0, and each target of an agreed move in which a machine with such a share dealt. A
move is agreed if the parties of the old committee that were asked for it, also if they refused, or are corrupted reach the
threshold. -/
def Covered (r : L.Place) : Prop := r = 0 ∨ ∃ (j : Seat L) (aux : _), let h : Threshold.Holding (types L kem.EK) := ⟨w.pub.1.pk, committee j.1⟩
  Holds w j ∧ j.2.val < L.n j.1 ∧ (model F).Enough w h (fun c => ∃ run, w.Started c run (.reshare h (committee r) aux)) ∧
    ∃ run t x d, w.Started j run (.reshare h (committee r) aux) ∧ .step j run (.inr (.inr (.tags t))) (.inr (.points x d)) [] ∈ w.events
/-- Each of them has fewer corrupted machines than its threshold, where all 128 places count. -/
def Fit : Prop := ∀ r, Covered w r → #{j | w.Corrupt (r, j)} < L.t r
/-- In no committee of the key did all signers of a request for the message that are never corrupted take part as did says, each
with a share of a sharing of the key (level 4 of the hierarchy). -/
def New (did : Seat L → Threshold.Request (types L kem.EK) → Prop) (msg : Bytes) : Prop :=
  ∀ r, Covered w r → ¬ (model F).Trivial w (fun c q => did c q ∧ Holds w c) true ⟨w.pub.1.pk, committee r⟩ msg 4

/-! ## The game in three stages -/
variable (S : Source) (F)
/-- A move, a change or a choice. -/
abbrev Call := (Move (scheme F) ⊕ Change) ⊕ S.Choice
abbrev Replies : Call F S → Type := Drawn (Named (Move.Reply (S := scheme F)) Change) S.Choice IdealKeygen.Bodies
/-- The adversary first sees the table with no half c0, and all encapsulation keys. It ends with a message and a signature. -/
abbrev Adversary := Table × (Seat L → kem.EK) → Prog (Call F S) (Replies F S) (Bytes × Sig)
/-- What a corruption shows before the change: the state with no half c0, no name and no stored key. -/
def bare (m : Machine E L kem × List (Machine E L kem)) : Machine E L kem × List (Machine E L kem) :=
  (({ m.1.1 with
      table := fill 0 m.1.1.table
      held := m.1.1.held.map fun s => { s with secrets := { s.secrets with table := fill 0 s.secrets.table, handle := 0 } } },
    { m.1.2 with held := 0 }), m.2)
/-- The answers before the change. Steps are refused. -/
def early : (x : Move (scheme F)) → Config (scheme F) → Prog (Query kem.CT) Query.Ans (x.Reply × Config (scheme F))
  | .step .., g => pure (none, g)
  | .corrupt i, g => (fun r => (r.1.map bare, r.2)) <$> (model F).answer (.corrupt i) g
  | x, g => (model F).answer x g
/-- The store of s after the change. A pair of a corrupted and an honest party of committee 0 gets the picked key. -/
def picked (bad : Seat L → Prop) (keys : Party × Party → Key) (s : Seat L) (g : Ring kem) : Ring kem :=
  { g with held := fun j => if s.1 = 0 ∧ ¬ (bad s ↔ bad (0, j)) then keys (min s.2 j, max s.2 j) else g.held j }
/-- The log and all states after the change, for the dealer's table and shares. -/
def changed (d : Change) (t : Table) (x : Party → RQ) (g : Config (scheme F)) : Config (scheme F) := let t := d.table t
  ⟨{ g.log with pub := (t, g.log.pub.2) }, first F (g.log.pub.2, fun s => picked g.log.Corrupt d.keys s (g.state s).1.2) t
    (F.hash (title d.handle t)) (x + d.shares), g.shared⟩
/-- The entries that a move adds to the record: one for each attempt that a step W3 answers and that meets the test. -/
def entries (test : Test E) (κ : Keys) (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List (Release.Entry L)
  | .step i run (.inr (.inl (.values v'))), some (.inl (.responseShares _), _) => (core i).held.elim [] fun s =>
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test κ s.secrets a k l then some (i, run, padInputs F.base s.secrets (F.base.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The handle under which a new party stores its share in round 7. -/
def handles (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List Digest
  | .step i run (.inr (.inr (.lists l))), some (.inr (.stored _), _) =>
    match (core i).runs run with | .listed _ _ view .. => [F.hash (.inr (.handle view l))] | _ => []
  | _, _ => []
/-- Whether the choice and the change were made, the keys, the picked handle, the state of the game and both records. -/
structure Play where
  (chosen changed : Bool) (κ : Keys) (handle : Option Digest) (g : Config (scheme F)) (record : List (Release.Entry L)) (formed : List Digest)
/-- The game's answers, for the dealer's shares x. Only the first choice counts, and only the first change after it. -/
def answer (test : Test E) (x : Party → RQ) : (y : Call F S) → Play F → Prog (Query kem.CT) Query.Ans (Replies F S y × Play F)
  | .inl (.inl y), s => let core (i : Seat L) : Core E L := (s.g.state i).1.1
      if s.changed then (fun r => (r.1, { s with
        g := r.2, record := entries F test s.κ core y r.1 ++ s.record, formed := handles F core y r.1 ++ s.formed })) <$> (model F).answer y s.g
      else (fun r => (r.1, { s with g := r.2 })) <$> early F y s.g
  | .inl (.inr d), s => pure ((), if s.chosen ∧ ¬ s.changed then
      { s with changed := true, κ := d.moved s.κ, handle := d.handle, g := changed F d s.κ.table x s.g } else s)
  | .inr c, s => if s.chosen then pure (none, s) else
      (fun y => (some y.1, { s with chosen := true, κ := withParts s.κ y })) <$> sample (S.draw c s.κ)
/-- The chance that A makes a choice and a change that leaves all errors short, that no new share is stored under the
picked handle, that the committees of the key are fit, and that A forges on a message that meets new, which reads the record and the log. -/
def chance (test : Test E) (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop) (A : Adversary F S) : ℝ :=
  (Env.random Query.law).Pr do
    let k ← closed (rings L kem); let (κ, x) ← (dealing L).via fun z => call (R := Query.Ans) (.inl (.inl z))
    let r ← (A (fill 0 κ.table, k.1)).serve (answer F S test x)
      ⟨false, false, κ, none, ⟨⟨(κ.table, k.1), []⟩, first F k κ.table 0 x, k.1, ∅⟩, [], []⟩
    (fun valid => r.2.changed ∧ Short r.2.κ ∧ (∀ h ∈ r.2.handle, h ∉ r.2.formed) ∧ Fit r.2.g.log ∧ valid ∧
      new r.2.record r.2.g.log r.1.1) <$>
      (scheme F).verify r.2.g.log.pub κ.table.pk r.1.1 r.1.2
/-- The count at the opening or at the last message, which reads no record. -/
def forge : Moment → Adversary F S → ℝ
  | .opened => chance F S (fun _ _ _ _ _ => True) fun _ w m => ∀ y, New w (w.Released y) m
  | .answered => chance F S (fun _ _ _ _ _ => True) fun _ w m => ∀ y, New w (Finished w y) m
/-- The count at a release, which the test decides. -/
def forgeBy (test : Test E) := chance F S test fun l w m => ∀ y z, New w (Released w l y z) m
end Graupel.Reshare.Moves
