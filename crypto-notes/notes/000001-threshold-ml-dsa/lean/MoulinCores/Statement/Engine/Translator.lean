import MoulinCores.Statement.Engine.Game
import MoulinCores.Statement.Wire.Translator

/-! # Serac on the engine: two translators and the joined bound

`through` puts the engine's simulator around an adversary on messages. `translate` turns an adversary of the functionality into one of
`Wire/Game`. It runs a copy of the functionality on hidden streams of its own, with a zero key and empty entries, and takes from the
ideal batches only the values `e_u` and the terms `d_j`. It reads no secret.

**Cost.** Running time is not counted. Both translators run the adversary once. For each move they run the program on values and sum over the
seeds and the keys for covers, as honest parties do. They read the table of known streams only at names in use and their programs, and an even root takes `n`
steps of lifting. The engine's simulator draws a stream under a condition after a spoil alone, and the programs are sealed (`ProgramsGood`), so this draw is never
reached. The engine refuses a request whose size passes `most`, so its other tests need not run. The claims have content only for a frame whose
circuits with their coefficient maps, rings, slots, bundles, roles, weights, layouts with their readings of coins, `named` and `read` are few and cheap. A uniform
message or stream is drawn at the entries that are read. Sizes are shown for a frame on one slot (`Witness/Engine/Cheap`), and not for one with packed places.

**All limits.**
* *Key and parties.* One key from a dealer, on a uniform matrix, with `T ≥ 2f + 1` signers (the second kind), `2f + 1` or more preparers and
  `C(N, f) ≤ 2^23` seeds. Corruption is static, and no state is copied.
* *Goal.* A signature on a message on which not all honest signers of an attempt have called Top. The strong form is not claimed. The bound ends at
  key-only forgery with `t` given, and no theorem here goes on to a standard problem.
* *Counts.* At most `2^67` attempts, orders 2 to 1,024, and classical calls of all oracles.
* *Ideal parts.* Seeds, pair keys, keys for covers and the set-up, the streams that they give, exact noise, and digests after the message. The weights of Release
  are refused until a signer has taken the pass of the batch, which takes a move from the adversary, and in the second kind the pass of a helper shows to it
  only at a later start that carries a block of the batch (`Engine/Game`).
* *The engine* is the model of `SeedEngine`, with ideal streams, salts and coins. `Engine/Specified` takes the engine as specified.
* *The programs.* A layout may leave out rings, read coins from a stream, order the tree and place the tags as specs/seed-engine.md does. The programs
  are still not those of specs/serac.md. They differ in the rounds of gates, the summand of a set on rows with one line, the products of a
  star that the check joins where it folds (with no fold the tested values agree), the high bits of pieces under folds, groups that cross blocks, the
  shift of half a cell, and the names in a request. So the bound is not one for the signer as specified or built.
* *Forms.* Slots on seeds with packed places are covered (section 2 of proofs/seed-engine-packed.md). Not covered are key generation with no dealer, noise from chains (`Engine/Joined` adds it), streams from AES and spare strings (`Engine/Specified` adds them),
  many keys, a matrix from ExpandA, the ring form, the form with leaders, the first kind (`Engine/First` adds it), the shift of half a cell, top bits first, outsiders, the four variants, layouts (1),
  (2) and (7), layout (4) with groups that change with the slots of an attempt, packed wires on dealt values, and own lists that are not sent back.
* *Runs.* Written runs sign at one point, with no corrupt party and exact noise. Blocks are carried on the functionality alone, all at once and
  at the same index. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type}

/-! ## From messages to the functionality -/
/-- The adversary of the functionality. -/
def through (P : F.MailPlayer C C' α) : F.RunPlayer C C' α :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let sim (c : (F.setting C C').Bare) (s : (F.setting C C').Sim) := (simulator X.profile X.matching c s).via fun z => ask (.inr (.engine z))
  Prod.fst <$> P.serve (σ := (F.setting C C').Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.key a b), s => (·, s) <$> ask (.inr (.key a b))
    | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j))
    | .inr (.collect j n), s => (·, s) <$> ask (.inr (.collect j n))
    | .inr (.fail j n), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.late x m), s => (·, s) <$> ask (.inr (.late x m))
    | .inr (.start j x), s => do
      match (← ask (.inr (.start j x)) : Option (F.Dg × ℕ)) with
      | none => pure (none, s)
      | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> sim (.started j n x rid) s
    | .inr (.engine (.hash z)), s => (·, s) <$> ask (.inr (.engine (.hash z)))
    | .inr (.engine (.fix k)), s => sim (.fix k) s
    | .inr (.engine (.join j n y)), s => sim (.join j n y) s
    | .inr (.engine (.reply j n e)), s => sim (.reply j n e) s
    | .inr (.engine (.verdict j n y)), s => sim (.verdict j n y) s)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-! ## From the functionality to ideal batches -/
variable (F C C') in
/-- The public memory, the copy of the functionality, and the name of each batch. -/
structure Copy extends F.Front where
  func : (F.setting C C').Func
  name : ℕ → Option F.Dg := fun _ => none
variable (F C C') in
/-- Code that calls `H`, the game of `Wire/Game` and an oracle of its own for the engine's hash. -/
abbrev Relay := Prog ((Bytes ⊕ Move F.rings) ⊕ (F.setting C C').Hash) (Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _))
def relay (x : Bytes ⊕ Move F.rings) : F.Relay C C' (Two (fun _ => Out) Move.Reply x) := call (R := Two (Two _ Move.Reply) (Hash.Ans _)) (.inl x)
/-- No named points of keys and blinds. -/
def unmarked (R : Rings p) : R.Marks := fun _ _ => (0, default, 0)
/-- A call of the game that sends no message. -/
def ideal' (x : MoulinCores.Call p) (named : ℕ → F.rings.Holds := fun _ => default) : F.Relay C C' x.Reply :=
  Prod.fst <$> relay (.inr (.call x named (unmarked _)))
def inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : F.Relay C C' α := x.via fun z => call (R := Two (Two _ Move.Reply) (Hash.Ans _)) (.inr z)
/-- One call for each index in use. -/
def forEach {β : Type} [Zero β] (o : F.Order) (f : F.Index → F.Relay C C' β) : F.Relay C C' (F.Index → β) :=
  each F.most fun a => if a.val < o.size then f a else pure 0
/-- The known pieces of a value, in the order of the sets. -/
def spread {β : Type} [Zero β] (g : Sets p.Party p.f → β) : Pieces β := fun i =>
  if h : i.val < Fintype.card (Sets p.Party p.f) then (let U := (Fintype.equivFin _).symm ⟨i, h⟩; if U = C' then 0 else g U) else 0
/-- The streams under one name. -/
abbrev Streams (F : Frame p) := Sets p.Party p.f → F.Sources × F.Values

namespace Order
variable (o : F.Order) (t : F.Streams)
/-- The holder of the dither that stays hidden at a place. -/
def Hidden (i : Place) (h : Fin F.core.holders) : Prop := F.holder o.crew i h ∉ C'.1 ∧ ∀ h' < h, F.holder o.crew i h' ∈ C'.1
/-- The sum of the dithers of the other holders that meet `T`. -/
def others (T : p.Party → Prop) (a : F.Index) (i : Place) : ℕ := ∑ h with ¬ o.Hidden (C' := C') i h ∧ T (F.holder o.crew i h),
  number fun b => ∑ U : Sets p.Party p.f with F.holder o.crew i h ∉ U.1, (t U).1.dither a h i b
/-- What the dealers in `C⁺` enter. Before the replies `e` stand, and if a tie is false, which lets nobody pass, these are the bits of an honest dealer. -/
def dealt (a : F.Index) (e : Option F.Values) : F.e.Dealt :=
  let bad (g : Fin F.e.groups) : Finset (Fin F.e.dealers) := {d | o.dealer (a, g, d) ∈ C'.1}
  let sum {β : Type} [AddCommMonoid β] (c : F.Column) (g : F.Sources × F.Values → β) := ∑ U : Sets p.Party p.f with o.dealer c ∉ U.1, g (t U)
  if h : ∀ g, #(bad g) ≤ F.e.f then ⟨bad, h, fun g d =>
    let ξ := sum (a, g, d) (·.1.xi (a, g, d))
    let B := e.elim (larger ξ) fun e =>
      Fin.ofNat (2 ^ 23) (number fun i => sum (a, g, d) (·.2 (.input (a, g, d) (.inl i))) + e (.input (a, g, d) (.inl i)))
    if tie B = ξ.val then B else larger ξ⟩ else default
/-- The weighted points of a nonce, from the points `y` of `C⁺`. -/
def split (y : (F.setting C C').Outs) (a : ℕ) : Split p :=
  let z := F.short.slot (F.nonceSlot a); let L := F.short.pts.weight z (p.signers o.crew)
  ⟨fun j => F.short.pr (L j * F.short.pts.phi z C'.1 (F.short.pts.x j)), fun j i =>
    if h : a < F.most then F.short.pr (L j * p.k * F.short.pts.fill z C'.1 0 (y (.short ⟨16, by omega⟩) (⟨a, h⟩, i)) j) else 0⟩
end Order
/-- The slots and the points of `C⁺` on the key and on the outputs at an index. -/
def holds (o : F.Order) (key : F.rings.Holds) (y : (F.setting C C').Outs) (a : ℕ) : F.rings.Holds := if h : a < F.most then let a : F.Index := ⟨a, h⟩
  { key with
    top e := (o.bitSlot a e.1, fun j => F.embE (y .bit (.inr (.inl (a, e))) j)), point i := (default, fun j => F.embQ (y .residue (true, a, i) j))
    product c := (default, fun j => F.embP (y .wide (a, some c) j)), mask := (default, fun j => F.embP (y .wide (a, none) j))
    cells c := (F.kitSlot a, fun j => F.embE (y .bit (.inr (.inr (a, c))) j)) } else key

namespace Copy
variable (s : F.Copy C C')
/-- The streams under a name, as the program in its record reads them. -/
def under (rid : F.Dg) : F.Streams := ((s.func.records rid).map fun B => s.func.streams B.req.prog rid).getD fun _ => (default, 0)
/-- A party starts in the copy. A new name gets a hidden stream. -/
def start (j : p.Party) (x : F.Order ⊕ Bytes) : F.Relay C C' (Option (F.Dg × ℕ) × (F.setting C C').Func) := do
  let (b, f) ← inner (user X.profile (.start j x 0) s.func)
  let a ← sample (unif (F.Sources × F.Values))
  pure (b, match (b : Option (F.Dg × ℕ)) with
    | some (rid, _) => if s.func.records rid = none then { f with hid := update f.hid rid a } else f
    | none => f)
/-- Once all honest parties have joined, nonces and kits are made. The hidden piece of `r` is set so that the copy opens `e_u`. -/
def make (o : F.Order) (rid : F.Dg) : F.Relay C C' (F.Copy C C') :=
  let n := s.number o; let t := s.under rid
  if ∃ B, s.func.records rid = some B ∧ B.Joined then match o.program with
    | .nonces => do
      let e ← forEach o fun a => (·.getD 0) <$> ideal' (.act n (.nonce a (spread (C' := C') fun U => (t U).1.r a)))
      let r (a : F.Index) := -e a - ∑ U with U ≠ C', (t U).1.r a
      pure { s with func := { s.func with hid := update s.func.hid rid ({ (t C').1 with r }, (t C').2) } }
    | .kits => (fun _ => s) <$> forEach (β := Unit) o fun a => (fun _ => ()) <$> ideal' (.act n (.kit a (spread (C' := C') fun U => (t U).1.mask a)))
    | .attempts => pure s
  else pure s
/-- Signer `j` sends its terms. They come from the ideal entries, after the blocks and the attempts were made. -/
def enter (j : p.Party) (m : ℕ) (rid : F.Dg) (B : (F.setting C C').Record) (o : F.Order) (e offset : F.Values) :
    F.Relay C C' (F.Values × F.Copy C C') := do
  let n := s.number o; let t := s.func.streams B.req.prog rid
  let d ← forEach o fun a => do
    (List.finRange p.slots).forM fun b => do let _ ← ideal' (.act n (.block a b (F.named (o.dealt (C' := C') t a none))))
    let _ ← ideal' (.act n (.start a))
    (·.getD 0) <$> ideal' (.act n (.enter a j (offset (.terms a) + fun i => (o.others (C' := C') t (· ∉ C) a i : Fq) * 16⁻¹) 0))
  let u : F.Values | .terms a => d a | _ => 0
  let e := B.extend j o.sends e
  let last := B.shownTerms t 0 j o.sends (B.req.prog.privately j (B.req.prog.own j (B.hand t) 0) e ()) 0 0
  let r := B.enter t 0 j o.sends e () (u - last) u
  pure (r.1, { s with func := { s.func.note rid r.2 with stand := put s.func.stand j m (.going rid (o.sends + 1)), entry := put s.func.entry j m none } })
/-- The bits that stand for the dealers in `C⁺` of the blocks that were new in attempt `y`. -/
def entered (y : Name) : F.e.Dealt := match s.orders[y.1]?, s.name y.1 with
  | some o, some rid => if h : y.2 < F.most then o.dealt (C' := C') (s.under rid) ⟨y.2, h⟩ ((s.func.records rid).map (·.named)) else default
  | _, _ => default
/-- The same for all blocks of attempt `a` of batch `n`, each from the batch that made it. It reads known streams alone. -/
def standing (n a : ℕ) : F.e.Dealt :=
  let D (g : Fin F.e.groups) := s.entered ((s.desk.book.requests[n]?.map fun r => (r.blockAt n a (F.home g)).1).getD 0)
  ⟨fun g => (D g).bad g, fun g => (D g).few g, fun g d => if d ∈ (D g).bad g then (D g).bits g d else 0⟩
/-- Signer `j` takes the pass of batch `n`. The attempts are rounded first, on the bits that stand. -/
def pass (j : p.Party) (n : ℕ) (out : (F.setting C C').Result) : F.Relay C C' Unit :=
  match s.orders[n]?, s.name n with
  | some o, some rid => do
    let y := (((s.func.records rid).bind (·.first)).map (·.2)).getD 0
    if o.program = .attempts then
      let _ ← forEach (β := Unit) o fun a => (fun _ => ()) <$> ideal' (.act n (.round a (Order.sumOfCells a out.shown)
        (fun i => o.others (C' := C') (s.under rid) (fun _ => True) a i) (F.named (s.standing n a))))
    let _ ← ideal' (.act n (.pass j (o.split y))) (holds o s.named y)
  | _, _ => pure ()
/-- The batch of attempts in which signer `j` sends its terms next, if there is one. -/
def Enters (j : p.Party) (m : ℕ) (y : F.Dg × (F.setting C C').Record × F.Order) : Prop :=
  s.func.stand j m = .going y.1 y.2.2.sends ∧ s.func.records y.1 = some y.2.1 ∧ y.2.1.x = .inl y.2.2 ∧ y.2.2.program = .attempts ∧
  j ∈ p.signers y.2.2.crew ∧ y.2.2.sends ≤ y.2.1.stage + 1

/-- One move of the adversary of the functionality. -/
def move : (x : F.Turn (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × F.Copy C C')
  | .hash z, s => if s.desk.Answers z then (·, s) <$> relay (.inr (.hash z)) else pure (none, s)
  | .key named short, s => if s.desk.book.keyed then pure (s.desk.book.key, s) else do
      let k : Option Public ← ideal' .key
      let store := univ.toList.foldl (fun t (i : F.Position × Entry) =>
        t.put (.short ⟨16, by omega⟩) i 0 (F.short.pts.fill (F.short.slot i.1) C'.1 0 (short i))) s.func.store
      pure (k, { s with
        toFront := { s.book { s.desk.book with key := k, keyed := True } with named }
        func := if k.isSome then { s.func with store } else s.func })
  | .draw j, s => if s.desk.book.key = none then pure (none, s) else
      (fun r => (r.1, { s with func := r.2, salts := if r.1.isSome then update s.salts j (s.salts j + 1) else s.salts })) <$>
        inner (user X.profile (.draw j) s.func)
  | .start j (.inl o), s => if j ∈ p.signers o.crew then
      match s.join N C j o with
      | none => pure (none, s)
      | some s' => do
        match ← s.start X j (.inl o) with
        | (none, f) => pure (none, { s with func := f })
        | (some b, f) => do
          if o ∉ s.orders then ideal' (.propose (s.request o))
          let _ ← ideal' (.act (s.number o) (.join j))
          (some b, ·) <$> make ⟨s', f, update s.name (s.number o) (some b.1)⟩ o b.1
    else do
      match ← s.start X j (.inl o) with
      | (none, f) => pure (none, { s with func := f })
      | (some b, f) => (some b, ·) <$> make { s with func := f } o b.1
  | .start _ (.inr _), s => pure (none, s)
  | .collect j m, s => match (s.runs j m).bind fun n => (s.desk.book.requests[n]?).map (n, ·), s.func.stand j m with
    | some (n, r), .passed out => if s.desk.book.status j n = .joined then
        (fun _ => (True, { s with toFront := s.toFront.pass j n r out.digest })) <$> s.pass j n out else pure (False, s)
    | _, _ => pure (False, s)
  | .fail j m, s => match s.runs j m with
    | some n => (fun _ => ((), { s with toFront := s.book (s.local' N C (.act n (.fail j))).2 })) <$> ideal' (.act n (.fail j))
    | none => pure ((), s)
  | .late x marks, s => if Late x ∧ s.desk.Admits N x then do
      let reply ← relay (.inr (.call x (fun _ => default) marks))
      let (r, B) ← (Book.step C N x s.desk.book).via fun | .inl z => relay (.inl z) | .inr z => pure z.refuse
      pure (reply, { s with desk := (s.desk.note (fun _ => default) marks B x r).1 })
    else pure ((Call.refuse x, none), s)
  | .engine (.enter j m e offset), s =>
    if h : ∃ y, s.Enters j m y then s.enter j m h.choose.1 h.choose.2.1 h.choose.2.2 e offset else
      (fun r => (r.1, { s with func := r.2 })) <$>
        inner (adversary X.matching (.enter j m e offset) { s.func with entry := put s.func.entry j m (some fun _ => ()) })
  | .engine z, s => (fun r => (r.1, { s with func := r.2 })) <$> inner (adversary X.matching z s.func)
end Copy
/-- The adversary of `Wire/Game`. It runs the adversary of the functionality once. -/
def translate (P : F.RunPlayer C C' α) : Wire.Player F.rings α := Prod.fst <$> aside (Setting.Hash.law _)
  (P.serve (σ := F.Copy C C') (fun | .inl z, s => (·, s) <$> relay (.inl z) | .inr x, s => Copy.move N X x s)
    { func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })

/-! ## Counts -/
/-- At most `h` calls of `H`, `h'` of `Hash`, `h''` of the engine's hash and `m` other moves. -/
def MailCalls (P : F.MailPlayer C C' α) (h h' h'' m : ℕ) : Prop :=
  P.Calls Sum.isLeft h ∧ P.Calls (fun | .inr (.hash _) => true | _ => false) h' ∧
  P.Calls (fun | .inr (.engine (.hash _)) => true | _ => false) h'' ∧
  P.Calls (fun | .inl _ | .inr (.hash _) | .inr (.engine (.hash _)) => false | _ => true) m
/-- The request of a start that a party takes. -/
def taken : (c : Bytes ⊕ F.Turn (F.Mail C C')) →
    Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call) c → Option (F.Order ⊕ Bytes)
  | .inr (.start _ x), some _ => some x
  | _, _ => none
/-- Parties take at most `b` distinct requests. A refused start does not count, and all parties of a batch count once. The count is
taken over all answers, so a caller that ignores refusals must stop at the cap. -/
def Names (P : F.MailPlayer C C' α) (b : ℕ) : Prop := Few taken b P ∅
/-- A bound on the calls of `Wire/Game` for one move. -/
def perMove (F : Frame p) : ℕ := F.most * (p.slots + 2) + 2
end Frame
open Frame

/-- The premises of the joined claims: a profile, a frame, a setting and layouts in bounds, and residue fields of at least `k` elements. -/
structure Joined {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (k : ℕ) : Prop where
  (profile : p.Ok) (frame : F.Ok) (setting : (F.setting C C').Ok) (rules : X.Ok)
  fields : 1 ≤ k ∧ ∀ c, k ≤ residues ((F.setting C C').ring c).Λ

/-- **From messages to the functionality,** at the engine's error `ε_run`. -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ), Joined X k → MailCalls P h h' h'' m → Names P b →
  onMessages N X P ≤ onRuns N X (through X P) + bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1
/-- **A forger beside the functionality on the three programs gives a forger on ideal batches,** with no added term. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.RunPlayer C C' (Bytes × Sig)) (k : ℕ), Joined X k → onRuns N X P ≤ Pr (Wire.game C C'.1 N (translate N X P))
/-- The two translators together make at most four calls of `H` and `perMove` calls of the game for each move beside the hashes. -/
def JoinedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (α : Type)
  (P : F.MailPlayer C C' α) (h h' h'' m : ℕ), MailCalls P h h' h'' m → (translate N X (through X P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The joined bound,** from messages of batches and of signing to key-only forgery, within the limits at the head of this file. Against Theorem 3 of proofs/serac-keys.md, it
holds `ε_eng` with three of the six rings in `ε_call`, and of `ε_open` the weights, wraps and locks, with `perMove * m` for the count of attempts. It leaves out
`ε_keys`, digests, `n_key`, `κ`
and `exp Λ_n`. -/
def UnforgeableOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε α : ℝ), Joined X k → F.rings.Ok ε → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 →
  MailCalls P h h' h'' m → Names P b → let m' := F.perMove * m
  onMessages N X P ≤ bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1 + (h' + m') * ε + bits 217 + 2 * N.tests * bits 167 +
    smoothFactor ^ (3 * N.tries) * Real.exp (N.tests * loss p.k α) *
      endTerm C N (Wire.translate C C'.1 N (translate N X (through X P))) (h + 4 * m + 4 * m') (2 * m') ^ (1 - 1 / α)

end MoulinCores.Run
