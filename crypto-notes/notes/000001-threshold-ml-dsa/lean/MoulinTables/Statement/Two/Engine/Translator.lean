import MoulinTables.Statement.Two.Engine.Game
import MoulinTables.Statement.Two.Wire.Translator

/-! # Frazil on the engine in two rounds: two translators and the joined bound

`through` puts the engine's simulator around an adversary on messages. `translate` turns an adversary of the functionality into one of `Two/Wire/Game`. It
runs a copy of the functionality on hidden streams of its own, with a zero key. When a name first appears, it has all items under this name made,
and takes from them the values `e_u`, `e_Γ`, `e_o` and `υ_U` alone. It reads no secret.

**Cost.** Running time is not counted. Both translators run the adversary once, run the program on values, sum over the seeds as honest parties do,
and read the table of known streams only at names in use. A read of `υ_U` costs the second one the work of a whole batch on values, with no work of an honest
party: about `2^37` values, `2^36` of them draws, at 17 of 25 with batches of 128, so about `2^150` steps at the caps below. The simulator also draws over all
bundles and slots. The second translator draws a whole answer for each new call of the engine's hash, on the chain the tuple for three rings and the stream.
With coins from a stream this is about 20 MB at 5,900 weights a side, so about `2^149` words of eight bytes at `2^128` calls. So the claims have content only
for a frame whose circuits, rings, slots, panels, bundles, weights, `Tail`, layouts, ranking and `read` are cheap, and for a cheap
numbering of names, which the model takes by choice. No premise asks that a batch can pass, and the claims also hold for rules that refuse all replies.

**Covered:** two rounds on rows 2, 2f and 2s, one key from a dealer who gives points of the key modulo `2^22` and points of `g₀ Γ` in `L`, `f ≥ 1`, `T ≥ 2f + 1` and
`2T - M > f`, at most 5,200,300 seeds, fewer holders than the least prime, a prime `p' ≥ 61` (on row 2s under `2^15` seeds and `p' ≥ 151`), coins that are read from a stream, up to `2^65` attempts, a win on a new message, no copied state, static corruption, classical random oracles, exact noise, one table of known
streams for all requests, and slots with packed places. The end term is key-only forgery with `t` given. **Ideal:** seeds, pair keys, keys for covers, the
pieces `υ_U` as in `Game`, the values `ρ` and the draws of garblers, digests, the keys `k^b` and chain values after a pass. **Not covered:** the options but (3), check
fields with `ℓ = 260`, which Table 2 prices on all rows but 17 of 25, a kit in another slot than its nonce, rows of tables that are made zero, a request that picks the
circuits or the first garbler, the batch of specs/frazil.md, which keeps the key in the right factors, takes bit 0 of `E_lo` as its lift, opens no square modulo 2 and draws `r` whole, points of the key that are named after
further calls of a hash, the inexact draw of layout (1), the set-up, key generation with no dealer, noise from chains (see `Joined`), many keys, a matrix
from ExpandA, quantum calls, and the engine of specs/seed-engine.md, which `Specified` joins. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits smoothFactor)
open MoulinCores.Circuits (number)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {α : Type}

/-! ## From messages to the functionality -/
/-- The adversary of the functionality. It reads the pieces `υ_U` of a name when a party starts on it. -/
def through (P : F.MailPlayer C C' α) : F.RunPlayer C C' α :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C'))))
  let sim (c : (F.setting C C').Bare) (s : (F.setting C C').Sim) := (simulator X.profile matching c s).via fun z => ask (.inr (.engine z))
  Prod.fst <$> P.serve (σ := (F.setting C C').Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.key a b c), s => (·, s) <$> ask (.inr (.key a b c))
    | .inr (.fix k), s => (fun _ => ((), { s with known := some (s.known.getD fun _ => k) })) <$> ask (.inr (.fix k))
    | .inr (.read rid), s => (·, s) <$> ask (.inr (.read rid))
    | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j))
    | .inr (.collect j n ρ), s => (·, s) <$> ask (.inr (.collect j n ρ))
    | .inr (.commit j a), s => (·, s) <$> ask (.inr (.commit j a))
    | .inr (.show j n i k), s => (·, s) <$> ask (.inr (.show j n i k))
    | .inr (.late x), s => (·, s) <$> ask (.inr (.late x))
    | .inr (.start j x), s => do
      match (← ask (.inr (.start j x)) : Option (F.Dg × ℕ)) with
      | none => pure (none, s)
      | some (rid, n) => do
        let υ : Option F.Rounds ← ask (.inr (.read rid))
        let s := { s with known := s.known.map fun k P => { k P with src := update (k P).src rid (withRounds ((k P).src rid) (υ.getD 0)) } }
        (fun o => (some (rid, o.1), o.2)) <$> sim (.started j n x rid) s
    | .inr (.engine (.hash z)), s => (·, s) <$> ask (.inr (.engine (.hash z)))
    | .inr (.engine (.join j n y)), s => sim (.join j n y) s
    | .inr (.engine (.reply j n e)), s => sim (.reply j n e) s
    | .inr (.engine (.verdict j n y)), s => sim (.verdict j n y) s)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-! ## From the functionality to ideal batches -/
variable (F C C') in
/-- The copy of the functionality, the key with its named points, the numbers of salts, the runs, the named values `ρ`, and the pieces `υ_U` of the names that
have appeared. -/
structure Copy where
  func : (F.setting C C').Func
  (keyed : Prop := False) (key : Option Public := none) (named : Named F.R := {})
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option (F.Dg × F.Order) := fun _ _ => none
  pairs : F.Dg → Option (F.Index → Pairs F.R) := fun _ => none
  rounds : F.Dg → Option F.Rounds := fun _ => none
variable (F C C') in
/-- Code that calls `H`, the game of `Two/Wire/Game` and an oracle of its own for the engine's hash. -/
abbrev Relay := Prog ((Bytes ⊕ Move F.R) ⊕ (F.setting C C').Hash) (Two (Two (fun _ => Out) Move.Reply) (Setting.Hash.Ans _))
def relay (x : Bytes ⊕ Move F.R) : F.Relay C C' (Two (fun _ => Out) Move.Reply x) := call (R := Two (Two _ Move.Reply) (Setting.Hash.Ans _)) (.inl x)
/-- A call of the game that sends no message. -/
def ideal' (x : Two.Call p) (named : Option Item → Named F.R := fun _ => {}) : F.Relay C C' x.Reply :=
  Prod.fst <$> relay (.inr (.call x named))
def inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) : F.Relay C C' α :=
  x.via fun z => call (R := Two (Two _ Move.Reply) (Setting.Hash.Ans _)) (.inr z)
/-- The streams under one name. -/
abbrev Streams (F : Frame p) := Sets p.Party p.f → F.Sources × F.Values
/-- The streams under a name in the state `f`. All programs read one table here, so any program serves. -/
def under (f : (F.setting C C').Func) (rid : F.Dg) : F.Streams :=
  if h : Nonempty (F.setting C C').Program then f.streams h.some rid else fun _ => f.hid rid
/-- The known pieces of a value, in the order of the sets, and back. -/
def spread {β : Type} [Zero β] (g : Sets p.Party p.f → β) : Fin p.seeds → β := fun i =>
  if h : i.val < Fintype.card {U // U ≠ C'} then g ((Fintype.equivFin {U // U ≠ C'}).symm ⟨i, h⟩).1 else 0
def gather {β : Type} [Zero β] (g : Fin p.seeds → β) (U : Sets p.Party p.f) : β :=
  if h : U ≠ C' then (let i := Fintype.equivFin {U // U ≠ C'} ⟨U, h⟩; if h' : i.val < p.seeds then g ⟨i, h'⟩ else 0) else 0
/-- `o - E_lo` less the known scaled pieces, on the streams `t`. -/
def opening (t : F.Streams) (a : F.Index) : Dial :=
  (number fun b => parity (∑ U, (t U).1.root (.cell a b)) : ℕ) - ((F.kit.coin (∑ U, (t U).1.coin a)).1 : ℕ) -
    ∑ U with U ≠ C', ((t U).1.piece a).turn ((t U).1.round a)
/-- What is named for an item at index `a`, from the streams `t`, the points `y` of `C⁺` and the values `ρ`. -/
def naming (t : F.Streams) (y : (F.setting C C').Outs) (ρ : Pairs F.R) (a : F.Index) : Item → Named F.R :=
  let known {β : Type} [AddCommMonoid β] (l : p.Party) (g : F.Sources → β) : β := ∑ U with l ∉ U.1, g (t U).1
  fun
  | .attempt _ => {
      slot := F.slot a, x₁ := fun i j => F.down₁ (y (.ring p.row.wideTop) (a, .inl i) j), x₂ := fun i j => F.down₂ (y (.ring p.row.narrowTop) (a, .inr i) j)
      μ₀ := fun j i => y .zero (a, i) j, μ := fun j i => ∑ s with i.val % (p.T - p.f) = s.val, y (.lane s) (a, i) j
      second := fun j c i => y (.small i) (.second a c) j, gram := fun j c i => y (.small i) (.gram a c) j, mask := fun j i => y (.small i) (.mask a) j
      bit := fun b j => F.embE (y .bit (a, b) j)
      seed := fun l => ((known l (·.seed a l false), known l (·.seed a l true)), fun j => (y .key (a, l, false) j, y .key (a, l, true) j))
      label := fun g => ((known g (·.label a g), known g (·.delta g)),
        fun j => (fun i e => y (.small i) (.label a g e) j, fun i e => y (.small i) (.delta g e) j))
      pair := ρ }
  | .kit _ => {}
  | .coin _ => {
      toss := fun j => (y .toss (a, .inl false) j, y .toss (a, .inl true) j)
      gate := fun l => (known l (·.toss a (.inr (l, 0))), fun j => (y .toss (a, .inr (l, 0)) j, y .toss (a, .inr (l, 1)) j, y .toss (a, .inr (l, 2)) j)) }

namespace Copy
/-- A name appears. All items under it are made, and the hidden pieces of `r`, `γ` and `r̂` are set so that the copy opens `e_u`, `e_Γ` and `e_o`. -/
def touch (s : F.Copy C C') (rid : F.Dg) : F.Relay C C' (F.Copy C C') := if (s.rounds rid).isSome then pure s else do
  let k := under s.func rid
  let w ← each F.most fun a => (·.getD 0) <$> ideal' (.attempt (F.name rid a) (spread (C' := C') fun U => (k U).1.piece a))
  let _ ← each F.most fun a => ideal' (.coin (F.name rid a))
  let h ← sample (unif (F.Sources × F.Values)); let u ← sample (unif (F.Index → Piece p.row p.seeds))
  let υ : F.Rounds := fun U a => if U = C' then u a else gather (C' := C') (w a).1 U
  let t : F.Streams := fun U => if U = C' then h else withRounds k υ U
  let h' : F.Sources := { h.1 with
    piece := fun a => (-(w a).2.1 - ∑ U with U ≠ C', ((k U).1.piece a).1, -(w a).2.2.1 - ∑ U with U ≠ C', ((k U).1.piece a).2.1,
      ((modulus p.seeds * (opening (C' := C') t a - (w a).2.2.2).val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ))
    round := 0 }
  pure { s with
    rounds := update s.rounds rid (some υ)
    func := { s.func with hid := update s.func.hid rid (h', h.2), known := s.func.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) } }
/-- One move of the adversary of the functionality. -/
def move : (x : F.Turn C C' (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply ℕ (Adv.Ans _) × F.Copy C C')
  | .hash z, s => (·, s) <$> relay (.inr (.hash z))
  | .key named ring gram, s => if s.keyed then pure (s.key, s) else do
      let k : Option Public ← ideal' .key
      let store := (univ : Finset (F.R.Slot × Entry)).toList.foldl
        (fun t l => t.put (.ring p.row.wideTop) l 0 (F.words.pts.fill (F.words.slot l.1) C'.1 0 (ring k l))) s.func.store
      let store := (List.finRange 128).foldl (fun t i => t.put .wide i 0 (F.ptsL.fill 0 C'.1 0 (gram k i))) store
      pure (k, { s with keyed := True, key := k, named := named k, func := if k.isSome then { s.func with store } else s.func })
  | .fix k, s => pure ((), { s with func := { s.func with known := some (s.func.known.getD fun _ => k.src) } })
  | .read rid, s => if s.func.known.isSome ∧ s.key ≠ none then (fun s => (s.rounds rid, s)) <$> s.touch rid else pure (none, s)
  | .draw j, s => if s.key = none then pure (none, s) else
      (fun r => (r.1, { s with func := r.2, salts := if r.1.isSome then update s.salts j (s.salts j + 1) else s.salts })) <$>
        inner (user X.profile (.draw j) s.func)
  | .start j x, s => if s.func.known.isSome ∧ s.key ≠ none then do
      match (← inner (user X.profile (.start j x ()) s.func) : Option (F.Dg × ℕ) × _), x with
      | (some b, f), .inl o => (some b, ·) <$> touch { s with func := f, runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) } b.1
      | (b, f), _ => pure (b, { s with func := f })
    else pure (none, s)
  | .collect j n ρ, s => match s.runs j n, s.func.stand j n with
    | some (rid, o), .passed _ =>
      let y := (((s.func.records rid).bind (·.first)).map (·.2)).getD 0
      let ρ := (s.pairs rid).getD ρ
      let named : Option Item → Named F.R := fun
        | none => s.named
        | some z => if h : ∃ a, z = .attempt (F.name rid a) ∨ z = .coin (F.name rid a) then
            naming (under s.func rid) y (ρ h.choose) h.choose z else {}
      (fun _ => (True, { s with pairs := update s.pairs rid (some ρ) })) <$> (o.items rid).forM fun z => ideal' (.hold j z) named
    | _, _ => pure (False, s)
  | .commit j a, s => (·, s) <$> relay (.inr (.commit j a))
  | .show j n i k, s => (·, s) <$> relay (.inr (.show j n i k))
  | .late x, s => if Late x then (·, s) <$> relay (.inr (.call x fun _ => {})) else pure ((x.refuse, none), s)
  | .engine (.fix _), s => pure ((), s)
  | .engine (.enter j n e o), s => (fun r => (r.1, { s with func := r.2 })) <$>
      inner (adversary matching (.enter j n e o) { s.func with entry := put s.func.entry j n (some id) })
  | .engine z, s => (fun r => (r.1, { s with func := r.2 })) <$> inner (adversary matching z s.func)
end Copy
/-- The adversary of `Two/Wire/Game`. It runs the adversary of the functionality once. -/
def translate (P : F.RunPlayer C C' α) : Wire.Player F.R α := Prod.fst <$> aside (Setting.Hash.law _)
  (P.serve (σ := F.Copy C C') (fun | .inl z, s => (·, s) <$> relay (.inl z) | .inr x, s => Copy.move X x s)
    { func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })

/-- At most `h` calls of `H`, `h'` of `Hash`, `h''` of the engine's hash and `m` other moves. At most `b` of these make or hold items: reads of `υ_U`, starts and collects. -/
def MailCalls (P : F.MailPlayer C C' α) (h h' h'' m b : ℕ) : Prop :=
  P.Calls Sum.isLeft h ∧ P.Calls (fun | .inr (.hash _) => true | _ => false) h' ∧
  P.Calls (fun | .inr (.engine (.hash _)) => true | _ => false) h'' ∧
  P.Calls (fun | .inl _ | .inr (.hash _) | .inr (.engine (.hash _)) => false | _ => true) m ∧
  P.Calls (fun | .inr (.read _) | .inr (.start ..) | .inr (.collect ..) => true | _ => false) b
variable (F) in
/-- The engine's error `ε_run` for `h` calls of its hash and `m` other moves, with residue fields of at least `k` elements. There is no link. The field for
residues modulo `P` takes the factor 14 of all check rings, where proofs/frazil.md counts 2. -/
def error (k h m : ℕ) : ℝ := let calls : ℕ := h + (2 + (p.N + 1) * parts 0) * m
  3 * ((p.N + 3) * calls + m : ℕ) ^ 2 / Fintype.card F.Dg + m * (1 / Fintype.card F.Mac + 1 / k) +
    calls * (14 * (1 / Fintype.card F.R.K + 1 / residues F.words.check.Λ + 1 / Fintype.card F.L))
end Frame
open _root_.MoulinTables.Two.Run.Frame

/-- The premises of the joined claims: a profile, rings, a frame and layouts in bounds, and residue fields of at least `k` elements. -/
structure Joined {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (k : ℕ) (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : F.R.Ok ε) (frame : F.Ok) (rules : X.Ok) (sets : 1 ≤ p.f ∧ C ⊆ C'.1)
  fields : 1 ≤ k ∧ k ≤ Fintype.card F.R.K ∧ k ≤ residues F.words.check.Λ ∧ k ≤ Fintype.card F.L

/-- **From messages to the functionality,** at the engine's error. -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε : ℝ), Joined X k ε → MailCalls P h h' h'' m b →
  onMessages N X P ≤ onRuns N X (through X P) + F.error k h'' m
/-- **The functionality on the program gives the ideal batches** (what Lemma 1 gives for a forgery), with no added term. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.RunPlayer C C' (Bytes × Sig)) (k : ℕ) (ε : ℝ), Joined X k ε → onRuns N X P ≤ Pr (Wire.game C C'.1 N (translate X P))
/-- The two translators add no call of `H` or `Hash`, and make at most one call of the game for each other move, and `4 most` more for each move on items. The count is loose. -/
def JoinedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (α : Type)
  (P : F.MailPlayer C C' α) (h h' h'' m b : ℕ), MailCalls P h h' h'' m b → (translate X (through X P)).Calls h h' (m + 4 * F.most * b)
/-- **The joined bound,** from the messages of batches, of Commit and of signing to key-only forgery. -/
def UnforgeableOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ), Joined X k ε → N ≤ 2 ^ 65 → MailCalls P h h' h'' m b →
  let m' := m + 4 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X P))
  onMessages N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + p.row.floor N (h + 1088 * m') (49 * m') +
      smoothFactor ^ (3 * N) * Real.exp (N * p.row.loss) * endTerm C C'.1 N A (h + 1088 * m') (49 * m') ^ (1 - 1 / 256 : ℝ) ∧
    onMessages N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + p.row.floor N (h + 1088 * m') (49 * m') +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N A (h + 1088 * m') (49 * m')) (bits a)
/-- **The added terms in numbers.** Take digests of 64 bytes, MACs of 32, residue fields of `2^256` elements or more, `ε = 2^-256` and at most 25 holders. At `2^128` calls
of `Hash` and of the engine's hash, `2^120` other moves and `most · b ≤ 2^120`, the engine's error is under `2^-122`, and the term for the messages under `2^-126`. On rows
2 and 2f the floor is under `2^-204` at `2^65` attempts and `2^128` calls of `H`. The rest is a remark. On row 2s the floor is `2^-94` at `2^65` attempts. Calls of `H₊` count in
`m`, and looks at a name in `m` and in `b`, which the cap holds to `2^113` at batches of 128. These terms are not the whole bound. At `2^128` calls of `H`, guesses of the challenge win with a chance over
`2^-101`, by reading, so on rows 2 and 2f the end term leads. Its forger calls the hash at most `h + 1632 s` times for `s` signing moves (`Two/Fine`), and as written
takes `2^150` steps or more. At `2^128` for each count and batches of 128, the two terms are about `2^-121` and `2^-118`, and the
count in the terms, which charges each move, passes `2^151`. -/
def EngineNumbers : Prop := ∀ (p : Profile) (F : Frame p) (h h' h'' m b : ℕ), p.N ≤ 25 → Fintype.card F.Dg = 2 ^ 512 → Fintype.card F.Mac = 2 ^ 256 →
  2 ^ 256 ≤ Fintype.card F.R.K → 2 ^ 256 ≤ residues F.words.check.Λ → 2 ^ 256 ≤ Fintype.card F.L → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → h'' ≤ 2 ^ 128 →
  m ≤ 2 ^ 120 → F.most * b ≤ 2 ^ 120 → let m' := m + 4 * F.most * b
  F.error (2 ^ 256) h'' m ≤ bits 122 ∧ 2 * (h' + m') * bits 256 ≤ bits 126 ∧
    (p.row = .two ∨ p.row = .twoFine → p.row.floor (2 ^ 65) (h + 1088 * m') (49 * m') ≤ bits 204)

end MoulinTables.Two.Run
