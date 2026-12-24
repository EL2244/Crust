import OutsideTables.Statement.Engine.Program

/-! # Frazil for outside signers, on the engine: helpers and signers around the engine, and two games

A dealer makes the key. The helpers run batches on the engine, and hand off from the points that they got at their own passes. Enrolment, Take and signing are the
moves of `Wire/Game`. The same code stands around the real engine (`onMessages`) and around its functionality (`onRuns`).

* **Names.** Helpers and signers hash a request to its name by the engine's hash. A request is filed under its name when a helper starts on it or a signer is
  asked to join it, also if the signer refuses. If two filed requests with different sets, sizes or salts of holders (a request holds one for each holder, also
  outside `S`) share a name, the adversary wins. The
  engine's error pays for all other collisions. The salts of signers stay ideal. An item is named by the name of its batch and its index.
* **Known streams** are as in `MoulinTables/Statement/Engine/Game`. The adversary names them once, before the first salt of a helper, but for the pieces `υ_U`, which are
  uniform and which it reads name by name.
* A helper hands off once for a run, when the adversary says. It has no restart and no timeout, and the adversary plays both by silence. The lock keys are ideal, as in `Wire/Game`. The centres of the noise are not moved. -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinTables (Name Plus Fp KeyTest)
namespace Frame
variable {p : Profile} (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder)
/-- The pieces `υ_U` under one name. -/
abbrev Rounds := Sets p.Helper p.h → F.Index → Fp
/-- The moves of the adversary beside `H`. It names the points of `C⁺` on the key as a function of `ρ`, `A` and `t`. A helper draws a salt, starts on a request or hands off, where a
run is named by the number of the helper's salt and `ν` names the known parts of tokens and seeds of all keepers. It counts at the first
hand-off on a name. The named points of the key include those of the lock keys. A signer joins a request. `late` holds moves of `Wire/Game`, and `Z` the
calls of the engine. -/
inductive Turn (Z : Type)
  | key (named : Public → p.Helper → KeyPart F.R) (ring : Public → Slot F.R × Entry → p.Helper → F.words.R)
  | fix (known : (F.setting C C').Table) | read (rid : F.Dg) | draw (a : p.Helper) | start (a : p.Helper) (x : F.Order ⊕ Bytes)
  | hand (a : p.Helper) (n : ℕ) (ν : Named F.R) | join (j : p.Holder) (o : F.Order) | late (x : Move F.R) | engine (z : Z)
variable {F C C'} in
/-- A start shows the name and what else the engine shows, a value of `β`. -/
abbrev Turn.Reply {Z : Type} (β : Type) (A : Z → Type) : F.Turn C C' Z → Type
  | key .. => Option Public | fix _ => Unit | read _ => Option F.Rounds | draw _ => Option F.Dg | start .. => Option (F.Dg × β)
  | hand .. => Option (Handed F.R) | join .. => Prop | late x => x.Reply | engine z => A z
abbrev Player (Z β : Type) (A : Z → Type) (α : Type) := Prog (Bytes ⊕ F.Turn C C' Z) (Two (fun _ => Out) (Turn.Reply β A)) α
variable {F} in
/-- The moves of `Wire/Game` that stay as they are. -/
def Late : Move F.R → Prop
  | .key _ | .hand .. | .call (.nonce ..) | .call (.kit ..) | .call (.order ..) | .call (.join ..) => False
  | _ => True
/-- The reply to a move that is refused. -/
def refuse : (x : Move F.R) → x.Reply
  | .oracle (.commit ..) | .oracle (.show ..) | .oracle (.wrap ..) | .oracle (.cover ..) => 0
  | .key _ | .enrol .. | .hand .. | .answer .. => none | .take .. | .seeds .. | .show .. => False | .call x => (x.refuse, none)
/-- The name of a batch, as a number. -/
def number (rid : F.Dg) : Name := (Fintype.equivFin F.Dg rid).val
variable {F} in
/-- The streams under one name, with these pieces `υ_U`. -/
def withRounds (t : Sets p.Helper p.h → F.Sources × F.Values) (υ : F.Rounds) : Sets p.Helper p.h → F.Sources × F.Values :=
  fun U => ({ (t U).1 with round := υ U }, (t U).2)
variable {F} in
/-- The points on the items of a batch, from the points `y` on the outputs. -/
def learn (y : (s : Sort') → F.Made s → (F.kind s).P) : Mine F.R :=
  let put {β : Type} [Zero β] (g : F.Index → β) (n : Name) : β := beyond g n.unpair.2
  { x₁ := put fun a i => F.down₁ (y (.ring 16) (a, .inl i)), x₂ := put fun a i => F.down₂ (y (.ring 15) (a, .inr i))
    second := put fun a c => y .wide (a, some c), bit := put fun a j => F.embE (y .bit (a, j))
    wiresP := put fun a => (y .wide (a, none), y .guard (a, none), fun t => (y .guard (a, some (t, false)), y .guard (a, some (t, true))))
    wires2 := put fun a => (y .key (a, none), fun t b => y .key (a, some (t, b))) }
variable {F} in
/-- What is read of `ν`: the known parts of tokens and seeds. -/
def parts (ν : Named F.R) : Named F.R := { slot n := F.nonceSlot n.unpair.2, token := ν.token, seed := ν.seed }

/-- The memory: the desk of `Wire/Game` (its named points on items are not used), the table of `H₊`, whether the streams were named, the number of salts, the runs and
the hand-offs of a helper, and whether two requests got one name. -/
structure Home where
  desk : Desk F.R := {}
  shifts : Seeds p × Listing p × ℕ → Option Plus := fun _ => none
  fixed : Prop := False
  salts : p.Helper → ℕ := 0
  runs : p.Helper → ℕ → Option (F.Dg × F.Order) := fun _ _ => none
  done : Set (p.Helper × ℕ) := ∅
  clash : Prop := False
variable {F} in
/-- Files the request under its name. -/
def Home.file (s : F.Home) (rid : F.Dg) (o : F.Order) : F.Home := let B := s.desk.book; match B.orders (F.number rid) with
  | none => { s with desk := { s.desk with book := { B with orders := update B.orders (F.number rid) (some o.toOrder) } } }
  | some x => { s with clash := s.clash ∨ x ≠ o.toOrder }
/-- How honest code reaches the engine, and how the adversary's own calls do. -/
structure Ports (Q : Type) (A : Q → Type) (Z β : Type) (B : Z → Type) where
  store : Slot F.R × Entry → F.words.R → (p.Helper → F.words.R) → Prog Q A Unit
  fix : (F.setting C C').Table → Prog Q A Unit
  draw : p.Helper → Prog Q A (Option F.Dg)
  start : p.Helper → F.Order ⊕ Bytes → Prog Q A (Option (F.Dg × β))
  result : p.Helper → ℕ → Prog Q A (Option (F.setting C C').Result)
  name : F.Order → Prog Q A F.Dg
  pass : (z : Z) → Prog Q A (B z)
/-- Code that calls the engine, `H` and the oracles of `Wire/Game`. -/
abbrev Code (F : Frame p) (Q : Type) (A : Q → Type) := With F.R (Q ⊕ Bytes) (Two A fun _ => Out)
variable {F C C'} (cap : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
def port {α : Type} (x : Prog Q A α) : Code F Q A α := x.via fun z => call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inl z))
def hashed (z : Bytes) : Code F Q A Out := call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inr z))
variable (C C') in
/-- A move of `Wire/Game`. -/
def wired (key : Key) (x : Move F.R) (s : F.Home) : Code F Q A (x.Reply × F.Home) :=
  (fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts })) <$>
    (move C C'.1 Cs cap key x (s.desk, { shifts := s.shifts })).via fun | .inl z => hashed z | .inr z => look z
/-- An attempt counts once, up to the cap. -/
def counted (B : Book p) (n : Name) : Book p :=
  if n ∉ B.committed ∧ B.tries < cap then { B with committed := insert n B.committed, tries := B.tries + 1 } else B
/-- A coefficient of the key. -/
def coefficient (key : Key) : Entry → ℤ := Sum.elim key.2.1 key.2.2

/-- One move under a key, with the pieces `υ` under all names. Row A23 of proofs/outside-tables.md caps attempts at the host of a helper, before it joins a
batch, and not at the hand-off. The cap here stands for the count `Q`, and an adversary that keeps to it meets no
refusal. A hand-off that passes it is refused, counts the attempts below the cap and fixes `ν`. -/
def turn (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Code F Q A (x.Reply β B × F.Home)
  | .key named ring, s => do
      let (k, t) ← wired C C' Cs cap key (.key named) s
      let v (l : Slot F.R × Entry) : F.words.R := coefficient key l.2
      match s.desk.book.key, k with
      | none, some k => do
        let all := (univ : Finset (Slot F.R × Entry)).toList
        all.forM fun l => port (E.store l (v l) (F.words.pts.fill (F.words.slot l.1) C'.1 (v l) (ring k l)))
        pure (some k, t)
      | _, k => pure (k, t)
  | .fix k, s => if s.fixed then pure ((), s) else
      (fun _ => ((), { s with fixed := True })) <$> port (E.fix { k with src := fun rid => withRounds (k.src rid) (υ rid) })
  | .read rid, s => pure (if s.fixed ∧ s.desk.book.key ≠ none then some (υ rid) else none, s)
  | .draw a, s => if s.desk.book.key = none then pure (none, s) else
      (fun g => (g, if g.isSome then { s with salts := update s.salts a (s.salts a + 1) } else s)) <$> port (E.draw a)
  | .start a x, s => if s.fixed ∧ s.desk.book.key ≠ none then (fun b => (b, match b, x with
      | some b, .inl o => Home.file { s with runs := update s.runs a (update (s.runs a) (s.salts a) (some (b.1, o))) } b.1 o
      | _, _ => s)) <$> port (E.start a x) else pure (none, s)
  -- The hand-off, after the helper's own pass and once.
  | .hand a n ν, s => (s.runs a n).elim (pure (none, s)) fun r => if (a, n) ∈ s.done then pure (none, s) else do
      (← port (E.result a n)).elim (pure (none, s)) fun out => do
        let b := F.number r.1; let x := r.2.toOrder; let ν := s.desk.naming b (parts ν)
        let W : Desk F.R := { s.desk with
          book := (List.range x.attempts).foldl (fun B i => counted cap B (nameOf b i)) s.desk.book, named := update s.desk.named b (some ν) }
        if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
          let k := (truth key {} (← look .locks) 0).fill C'.1 0 (fun l => { toKeyPart := W.key l }) a
          let m := { learn fun s o => ((out.held s o).map (·.point)).getD 0 with toKeyPart := k.toKeyPart }
          (fun u => (some u, { s with desk := { W with handed := insert (a, b) W.handed }, done := insert (a, n) s.done })) <$>
            hand C Cs m ν key.1.2 a (m.noise ν · a) b x
        else pure (none, { s with desk := W })
  -- A signer hashes the request itself.
  | .join j o, s => if s.desk.book.key = none then pure (False, s) else do
      let rid ← port (E.name o)
      (fun r => (r.1.1, r.2)) <$> wired C C' Cs cap key (.call (.join j (F.number rid))) (s.file rid o)
  | .late x, s => if Late x then wired C C' Cs cap key x s else pure (F.refuse x, s)
  | .engine z, s => (·, s) <$> port (E.pass z)
/-- The game, as a program that calls the engine alone. `H` and the oracles of `Wire/Game` are random oracles inside it. -/
def play (P : F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn Cs cap E key υ x s) {}
  pure (s.clash ∨ (← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The two games -/
variable (F C C')
/-- The adversary's calls of the real engine: its hash, and the replies of the coordinator. -/
inductive Mail
  | hash (z : (F.setting C C').Hash) | join (j : p.Helper) (n : ℕ) (y : F.Mac) | reply (j : p.Helper) (n : ℕ) (e : F.Str)
  | verdict (j : p.Helper) (n : ℕ) (y : (F.setting C C').Ver)
variable {F C C'} in
def Mail.call : F.Mail C C' → (F.setting C C').Call
  | hash z => .hash z | join j n y => .join j n y id | reply j n e => .reply j n e () | verdict j n y => .verdict j n y
/-- The engine's calls. -/
def mailPorts : Ports F C C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (p.Helper → F.Mac) fun z => Call.Ans _ z.call where
  store := fun l v y => call (Setting.Call.store (G := F.setting C C') (.ring 16) l v y)
  fix k := call (Setting.Call.fix (G := F.setting C C') fun _ => k)
  draw j := call (Setting.Call.draw (G := F.setting C C') j)
  start j x := call (Setting.Call.start (G := F.setting C C') j x ())
  result j n := call (Setting.Call.result (G := F.setting C C') j n)
  name o := call (Setting.Call.hash (G := F.setting C C') (.name (.inl o)))
  pass z := call z.call
/-- The two sides of the functionality. Entries are empty, and stand at each call. The adversary names streams by the move `fix` alone. -/
def runPorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv ℕ (Adv.Ans _) :=
  let user (c : (F.setting C C').User) : Prog _ (Both.Ans _) (User.Ans _ c) := call (Sum.inl c)
  { store l v y := user (.store (.ring 16) l v y), fix k := call (R := Both.Ans _) (Sum.inr (Adv.fix fun _ => k.src)), draw j := user (.draw j)
    start j x := user (.start j x ()), result j n := user (.result j n), name o := call (R := Both.Ans _) (Sum.inr (Adv.hash (G := F.setting C C') (.name (Sum.inl o))))
    pass
      | .fix _ => pure ()
      | .enter j n e o => do user (.give j n id); call (R := Both.Ans _) (Sum.inr (Adv.enter j n e o))
      | z => call (R := Both.Ans _) (Sum.inr z) }
abbrev MailPlayer := F.Player C C' (F.Mail C C') (p.Helper → F.Mac) fun z => Call.Ans _ z.call
abbrev RunPlayer := F.Player C C' (F.setting C C').Adv ℕ (Adv.Ans _)
variable {F C C'} (X : F.Rules C C')
/-- The chance of a win with all batches, hand-offs and steps of signing on messages. -/
def onMessages (P : F.MailPlayer C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (play Cs cap (F.mailPorts C C') P)
/-- The chance of a win with the batches on the functionality of the engine. -/
def onRuns (P : F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile matching).Pr (play Cs cap (F.runPorts C C') P)
end Frame

end OutsideTables.Run
