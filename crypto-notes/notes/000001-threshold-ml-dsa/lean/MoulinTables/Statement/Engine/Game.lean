import MoulinTables.Statement.Engine.Program

/-! # Frazil on the engine: the honest preparers around the engine, and two games

A dealer makes the key. Batches run on the engine, and Commit and the steps after the message are the messages of `Wire/Game`, now on the points and
values that a party got at its own passes. The same code stands around the real engine (`onMessages`) and around its functionality (`onRuns`).

* **Known streams.** The adversary names all known streams once, before the first salt, but for the pieces `υ_U`. These are uniform, and it reads
  them name by name after it has named the rest and the key stands, also on names that the hash has not given. One table serves all requests. This stands for `F` as a random oracle on known seeds. A call of `F` on a name before the seeds stand
  is not priced (the second term of Lemma 4 of proofs/frazil.md).
* An item is named by the name of its batch and its index, where that file takes the last digest.
* The adversary says when a party takes the result of a pass. A restart drops no salt and no run of the engine.
* Pads after a pass are those of `Wire/Game`. The centres of the noise are not moved. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (Chal)

/-! ## Messages on own points -/
section Own
variable {p : Profile} (R : Rings p)
/-- What a party holds: its points of the key and of the items, the slots, and its own seeds and keys. -/
structure Mine where
  (s₁ : Fin (p.T - p.f) → Vec 5 Fq := 0) (gram : Fin 256 → R.L := 0)
  (nonceSlot kitSlot : Name → R.Slot := fun _ => default)
  (x₁ : Name → Vec 5 R.R₁ := 0) (x₂ : Name → Vec 6 R.R₂ := 0) (μ₀ μ : Name → Vec 5 Fq := 0) (second : Name → Fin 256 → R.L := 0)
  (mask : Name → R.L := 0) (bit : Name → Fin 128 → R.K := 0) (seed : Name → p.Party → R.K × R.K := 0) (guard : Name → p.Party → R.L × R.L := 0)
  (toss : Name → R.K × R.K := 0) (gate : Name → p.Party → R.K × R.K × R.K := 0)
  (ownSeed : Name → R.K × R.K := 0) (ownGuard : Name → R.L := 0) (ownGate : Name → R.K := 0)
variable {R} (C : Finset p.Party) (m : Mine R) (j : p.Party)
namespace Mine
/-- The noise at Commit, around the shares `a_j`. -/
def noise (a : Name) : PMF Pair := let s := m.nonceSlot a; indep₂
  (fun i => gauss p.dev.1 (Common.q * (R.pr₁ (R.pts₁.weight (R.slot₁ s) (p.wide a i) j * Row.three.k₁ * m.x₁ a i)).val / 2 ^ 17))
  fun i => gauss p.dev.2 (Common.q * (R.pr₂ (R.pts₂.weight (R.slot₂ s) (p.narrow a i) j * Row.three.k₂ * m.x₂ a i)).val / 2 ^ 16)
variable (chals : List Chal) (v : View p)
/-- The point of `T(c*) + r̂` at a position. -/
def masked (i : ℕ) : R.L := let c := chals.getD i 0
  ∑ l, c l * m.second (position v i).attempt l + ∑ l, (mul c (conj c) l : ℤ) * m.gram l + m.mask (position v i).kit
/-- The point of the response at a position. -/
def response (i : ℕ) : Vec 5 Fq := fun t => ∑ s, R.lanes.weight (R.ptsQ.x j) univ s *
  ∑ l with l.val / (p.T - p.f) = t.val ∧ l.val % (p.T - p.f) = s.val, (m.μ (position v i).attempt l + scale (chals.getD i 0) (m.s₁ s) l)
/-- The chain at the body of position `i`. -/
def chain (i : Fin 16) : Chain R := (m.ownGate v.list.coin,
  if j ∈ keepers v.list.signers then (starts 0 (v.steps.dropLast.map (·.2))).map fun n => m.ownGuard (position v n).kit else [],
  (List.range i).map fun n => (m.ownSeed (position v n).kit).1)
/-- The accept seed of a kit. -/
def accept (κ : Name) : R.K := (m.ownSeed κ).1 + (m.ownSeed κ).2
/-- `Wire.term`, on own points. -/
def term (A : Mat) (y : Pair) : (l : Label p) → Finset p.Party → l.Msg R
  | .commit a, O => let w := R.ptsQ.weight 0 O j; (modq y.1 - fun i => w * m.μ₀ a i, modq y.2 + fun i => w * A.app (m.μ₀ a) i)
  | .list l, O => let w := R.ptsK.weight 0 O j; (w * (m.toss l.coin).1, w * (m.toss l.coin).2)
  | .step v, O => let κ := m.toss v.list.coin
    (fun g => let k := m.gate v.list.coin g
        R.ptsK.weight 0 O j * (k.1 + k.2.1 * (κ.1 - (R.enc v.toss).1) + k.2.2 * (κ.2 - (R.enc v.toss).2)),
      fun i => R.pr (R.ptsL.weight 0 O j * m.masked chals v i),
      fun g => R.ptsL.weight 0 O j * ((m.guard (position v (sent v)).kit g).1 +
        ∑ i ∈ univ.filter fun i : Fin 16 => Released v i, (m.guard (position v i).kit g).2 * (m.masked chals v i - R.up (reported v i))),
      fun (i : Fin 16) g => let κ := (position v i).kit
        R.ptsK.weight (R.slotK (m.kitSlot κ)) O j * ((m.seed κ g).1 + m.bit κ (cellOf p (reported v i)) * (m.seed κ g).2))
/-- The locked points of the responses, and the streams over the bodies. -/
def covers {Q : Type} {Y : Q → Type} : (l : Label p) → With R Q Y (l.Msg R × (Fin 16 → Vec 5 Fq))
  | .step v => do
    let z ← each 16 fun i => if Released v i then
      (m.response j chals v i + ·) <$> look (.hash (.lock v i j (m.accept (position v i).kit))) else pure 0
    let b ← each 16 fun i => if Released v i then look (.hash (.body v i j (m.chain j v i))) else pure 0
    pure (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (b i).1), z + fun i => (b i).2)
  | _ => pure 0
/-- `Wire.send`, on own points. -/
def send {Q : Type} {Y : Q → Type} (A : Mat) (y : Pair) (l : Label p) : With R Q Y (l.Msg R × (Fin 16 → Vec 5 Fq)) := do
  let pads ← look (.pads l)
  let u := l.gather j fun O => m.term j chals A y l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((u, 0) + (← m.covers j chals l))
end Mine
end Own

namespace Frame
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)
/-- The pieces `υ_U` under one name. -/
abbrev Rounds := Sets p.Party p.f → F.Index → Fp
/-- The moves of the adversary beside `H`. It names the points of `C⁺` on the key as a function of `ρ`, `A` and `t`. A party draws a salt, starts on a request or collects the result of a
pass, where a run is named by the number of the party's salt. `late` holds the calls of `Signers` after Commit, and `Z` the calls of the engine. -/
inductive Turn (Z : Type)
  | hash (z : Wire.Hash F.R) | key (named : Option Public → Named F.R) (ring : Option Public → F.R.Slot × Entry → p.Party → F.words.R)
  | fix (known : (F.setting C C').Table) | read (rid : F.Dg)
  | draw (j : p.Party) | start (j : p.Party) (x : F.Order ⊕ Bytes) | collect (j : p.Party) (n : ℕ)
  | commit (j : p.Party) (a : Name) | show (j : p.Party) (n i : ℕ) (k : F.R.K) | late (x : MoulinTables.Call p) | engine (z : Z)
variable {F C C'} in
/-- A start shows the name and what else the engine shows, a value of `β`. -/
abbrev Turn.Reply {Z : Type} (β : Type) (A : Z → Type) : F.Turn C C' Z → Type
  | hash z => z.Val | key .. => Option Public | fix _ => Unit | read _ => Option F.Rounds | draw _ => Option F.Dg | start .. => Option (F.Dg × β)
  | collect .. => Prop | commit .. => Option (Message F.R) | «show» .. => Prop | late x => x.Reply × Option (Message F.R) | engine z => A z
abbrev Player (Z β : Type) (A : Z → Type) (α : Type) := Prog (Bytes ⊕ F.Turn C C' Z) (Two (fun _ => Out) (Turn.Reply β A)) α
/-- The calls of `Signers` that stay as they are. -/
def Late : MoulinTables.Call p → Prop
  | .plus .. | .take .. | .list .. | .step .. | .close .. | .spend .. | .restart _ => True
  | _ => False
/-- The name of an item. -/
def name (rid : F.Dg) (a : F.Index) : Name := (Fintype.equivFin F.Dg rid).val * F.most + a
variable {F} in
/-- The items of a batch. -/
def Order.items (o : F.Order) (rid : F.Dg) : List Item := (List.finRange F.most).flatMap fun a =>
  (if a.val < o.nonces then [.attempt (F.name rid a)] else []) ++ (if a.val < o.kits then [.kit (F.name rid a)] else []) ++
    if a.val < o.coins then [.coin (F.name rid a)] else []
variable {F} in
/-- The streams under one name, with these pieces `υ_U`. -/
def withRounds (t : Sets p.Party p.f → F.Sources × F.Values) (υ : F.Rounds) : Sets p.Party p.f → F.Sources × F.Values :=
  fun U => ({ (t U).1 with round := υ U }, (t U).2)
variable {F C C'} in
/-- What a party keeps of a pass on the name `rid`. -/
def learn (m : Mine F.R) (rid : F.Dg) (out : (F.setting C C').Result) : Mine F.R :=
  let pt (k : Sort' p) (o : F.Made k) : (F.kind k).P := ((out.held k o).map (·.point)).getD 0
  let own (k : Sort' p) (o : F.Made k) : (F.kind k).P := ((out.held k o).bind (·.value)).getD 0
  let me (g : p.Party → F.R.K) : F.R.K := ∑ l, g l
  let put {β : Type} (old : Name → β) (g : F.Index → β) : Name → β := fun n => if h : ∃ a, n = F.name rid a then g h.choose else old n
  { m with
    nonceSlot := put m.nonceSlot (F.nonceSlot ·), kitSlot := put m.kitSlot (F.kitSlot ·)
    x₁ := put m.x₁ fun a i => F.down₁ (pt (.ring 16) (a, .inl i)), x₂ := put m.x₂ fun a i => F.down₂ (pt (.ring 15) (a, .inr i))
    μ₀ := put m.μ₀ fun a i => pt .zero (a, i), μ := put m.μ fun a i => ∑ s, pt (.lane s) (a, i)
    second := put m.second fun a c => pt .wide (a, some c), mask := put m.mask fun a => pt .wide (a, none)
    bit := put m.bit fun a b => F.embE (pt .bit (a, b))
    seed := put m.seed fun a l => (pt .key (a, l, false), pt .key (a, l, true))
    guard := put m.guard fun a l => (pt .guard (a, l, false), pt .guard (a, l, true))
    toss := put m.toss fun a => (pt .toss (a, .inl false), pt .toss (a, .inl true))
    gate := put m.gate fun a l => (pt .toss (a, .inr (l, 0)), pt .toss (a, .inr (l, 1)), pt .toss (a, .inr (l, 2)))
    -- A party gets the values that it owns, and no others.
    ownSeed := put m.ownSeed fun a => (me fun l => own .key (a, l, false), me fun l => own .key (a, l, true))
    ownGuard := put m.ownGuard fun a => ∑ l, own .guard (a, l, false), ownGate := put m.ownGate fun a => me fun l => own .toss (a, .inr (l, 0)) }

/-- The memory: the desk of `Wire/Game` (its named points are not used), the table of `H₊`, whether the streams were named, the number of salts and the
runs of a party, and what each party holds. -/
structure Home where
  desk : Desk F.R := { book := { made := Set.univ } }
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
  fixed : Prop := False
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option (F.Dg × F.Order) := fun _ _ => none
  mine : p.Party → Mine F.R := fun _ => {}
/-- How honest code reaches the engine, and how the adversary's own calls do. -/
structure Ports (Q : Type) (A : Q → Type) (Z β : Type) (B : Z → Type) where
  store : F.R.Slot × Entry → F.words.R → (p.Party → F.words.R) → Prog Q A Unit
  fix : (F.setting C C').Table → Prog Q A Unit
  draw : p.Party → Prog Q A (Option F.Dg)
  start : p.Party → F.Order ⊕ Bytes → Prog Q A (Option (F.Dg × β))
  result : p.Party → ℕ → Prog Q A (Option (F.setting C C').Result)
  pass : (z : Z) → Prog Q A (B z)
/-- Code that calls the engine, `H` and the oracles of `Wire/Game`. -/
abbrev Code (F : Frame p) (Q : Type) (A : Q → Type) := With F.R (Q ⊕ Bytes) (Two A fun _ => Out)
variable {F C C'} (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
def port {α : Type} (x : Prog Q A α) : Code F Q A α := x.via fun z => call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inl z))
def hashed (z : Bytes) : Code F Q A Out := call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inr z))
/-- The book after a call that asks neither the hash nor the vault. The parties of `D` may reclaim. -/
def still (C D : Finset p.Party) (N : ℕ) (B : Book p) (x : MoulinTables.Call p) : Book p :=
  match Book.step C D N x B with | .ret r => r.2 | _ => B
/-- A coefficient of the key. -/
def coefficient (key : Key) : Entry → ℤ := Sum.elim key.2.1 key.2.2

/-- One move under a key, with the pieces `υ` under all names. At most `N` attempts are committed. -/
def turn (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Code F Q A (x.Reply β B × F.Home)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .key named ring, s => if s.desk.book.keyed then pure (s.desk.book.key, s) else do
      let k := if KeyTest key.2 then some key.pub else none
      let v (l : F.R.Slot × Entry) : F.words.R := coefficient key l.2
      let all := (univ : Finset (F.R.Slot × Entry)).toList
      if k.isSome then all.forM fun l => port (E.store l (v l) (F.words.pts.fill (F.words.slot l.1) C'.1 (v l) (ring k l)))
      pure (k, { s with
        desk := { s.desk with book := { s.desk.book with key := k, keyed := True } }
        mine := fun j => { s.mine j with
          s₁ := fun t l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named k).s₁ t · l) j
          gram := fun i => F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) ((named k).gram i) j } })
  | .fix k, s => if s.fixed then pure ((), s) else
      (fun _ => ((), { s with fixed := True })) <$> port (E.fix { k with src := fun rid => withRounds (k.src rid) (υ rid) })
  | .read rid, s => pure (if s.fixed ∧ s.desk.book.key ≠ none then some (υ rid) else none, s)
  | .draw j, s => if s.desk.book.key = none then pure (none, s) else
      (fun g => (g, if g.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s)) <$> port (E.draw j)
  | .start j x, s => if s.fixed ∧ s.desk.book.key ≠ none then (fun b => (b, match b, x with
      | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
      | _, _ => s)) <$> port (E.start j x) else pure (none, s)
  | .collect j n, s => (s.runs j n).elim (pure (False, s)) fun r => (fun out => out.elim (False, s) fun out => (True, { s with
      desk := { s.desk with book := (r.2.items r.1).foldl (fun B y => still C C'.1 N B (.hold j y)) s.desk.book }
      mine := update s.mine j (learn (s.mine j) r.1 out) })) <$> port (E.result j n)
  | .commit j a, s => let B := s.desk.book
    if s.desk.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then do
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let y ← sample ((s.mine j).noise j a); let u ← (s.mine j).send C j [] key.1.2 y (.commit a)
      pure (some ⟨.commit a, u⟩, { s with desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed } })
    else pure (none, s)
  | .show j n i k, s => pure (if ∃ κ ∈ s.desk.kitAt j n i, k = (s.mine j).accept κ then
      (True, { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } }) else (False, s))
  | .late x, s => if Late x ∧ s.desk.Admits x then do
      let ((r, B), V) ← (Book.step C C'.1 N x s.desk.book).serve (σ := Vault p) (fun
        | .inl z, V => (·, V) <$> hashed z
        | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) { shifts := s.shifts }
      let (W, sends) := s.desk.note (fun _ => {}) B x r
      let s := { s with desk := W, shifts := V.shifts }
      match sends with
      | some (j, l, chals) => (fun u => ((r, some ⟨l, u⟩), s)) <$> (s.mine j).send C j chals key.1.2 0 l
      | none => pure ((r, none), s)
    else pure ((x.refuse, none), s)
  | .engine z, s => (·, s) <$> port (E.pass z)
/-- The game, as a program that calls the engine alone. `H` and the oracles of `Wire/Game` are random oracles inside it. -/
def play (P : F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key υ x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The two games -/
variable (F C C')
/-- The adversary's calls of the real engine: its hash, and the replies of the coordinator. -/
inductive Mail
  | hash (z : (F.setting C C').Hash) | join (j : p.Party) (n : ℕ) (y : F.Mac) | reply (j : p.Party) (n : ℕ) (e : F.Str)
  | verdict (j : p.Party) (n : ℕ) (y : (F.setting C C').Ver)
variable {F C C'} in
def Mail.call : F.Mail C C' → (F.setting C C').Call
  | hash z => .hash z | join j n y => .join j n y id | reply j n e => .reply j n e () | verdict j n y => .verdict j n y
/-- The engine's calls. -/
def mailPorts : Ports F C C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (p.Party → F.Mac) fun z => Call.Ans _ z.call where
  store := fun l v y => call (Setting.Call.store (G := F.setting C C') (.ring 16) l v y)
  fix k := call (Setting.Call.fix (G := F.setting C C') fun _ => k)
  draw j := call (Setting.Call.draw (G := F.setting C C') j)
  start j x := call (Setting.Call.start (G := F.setting C C') j x ())
  result j n := call (Setting.Call.result (G := F.setting C C') j n)
  pass z := call z.call
/-- The two sides of the functionality. Entries are empty, and stand at each call. The adversary names streams by the move `fix` alone. -/
def runPorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv ℕ (Adv.Ans _) :=
  let user (c : (F.setting C C').User) : Prog _ (Both.Ans _) (User.Ans _ c) := call (Sum.inl c)
  { store l v y := user (.store (.ring 16) l v y), fix k := call (R := Both.Ans _) (Sum.inr (Adv.fix fun _ => k.src)), draw j := user (.draw j)
    start j x := user (.start j x ()), result j n := user (.result j n)
    pass
      | .fix _ => pure ()
      | .enter j n e o => do user (.give j n id); call (R := Both.Ans _) (Sum.inr (Adv.enter j n e o))
      | z => call (R := Both.Ans _) (Sum.inr z) }
abbrev MailPlayer := F.Player C C' (F.Mail C C') (p.Party → F.Mac) fun z => Call.Ans _ z.call
abbrev RunPlayer := F.Player C C' (F.setting C C').Adv ℕ (Adv.Ans _)
variable {F C C'} (X : F.Rules C C')
/-- The chance of a forgery with all batches, Commit and all steps after the message on messages. -/
def onMessages (P : F.MailPlayer C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (play N (F.mailPorts C C') P)
/-- The chance of a forgery with the batches on the functionality of the engine. -/
def onRuns (P : F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile matching).Pr (play N (F.runPorts C C') P)
end Frame

end MoulinTables.Run
