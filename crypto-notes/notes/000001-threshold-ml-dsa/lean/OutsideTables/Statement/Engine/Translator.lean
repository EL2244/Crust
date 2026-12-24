import OutsideTables.Statement.Engine.Game
import OutsideTables.Statement.Wire.Translator

/-! # Frazil for outside signers, on the engine: two translators and the joined bound

`through` puts the engine's simulator around an adversary on messages. `translate` turns an adversary of the functionality into one of `Wire/Game`. It runs a copy of the
functionality on hidden streams of its own, with a zero key. At the first read or start on a name, it has all nonces and kits under this name made, and takes from
them the values `e_u`, `e_o` and `υ_U` alone. It reads no secret. The remarks on cost in `MoulinTables/Statement/Engine/Translator` hold here too. At the caps below a
read costs about `2^50` values, so about `2^150` steps for all reads, and runs of batches cost about `2^159`, as for honest helpers. No premise asks that a batch can pass, and the claims also hold for rules that refuse all replies.
No claim of the statement says that parties sign on the engine. Witnesses do, with no corrupt helper and under fixed oracles (`Witness/Engine/Honest`). They show a
deployment of feasible size with no packed place, and none with packed places.

**Covered:** one key from a dealer who gives points modulo `2^22`, at most `h` corrupt helpers, `1 ≤ h`, `2h + κ ≤ M`, `κ ≤ h + 1` if places are packed, fewer than `T` corrupt
holders, at most 5,200,300 seeds, up to `2^65` attempts, a win on a new message, no copied state, static corruption, classical random oracles, exact noise and one
table of known streams for all requests. The end term is key-only forgery with `t` given. **Ideal:** seeds, pair keys, keys for covers, lock keys, the pieces `υ_U`, the
salts of signers, and all digests outside the engine. The limits in `Steps`, `Signers` and `Wire` stay. **Not priced:** two messages with one `μ`, calls of `F` before the seeds
stand (the second term of Lemma 4 of Frazil), and salts of signers that repeat or are guessed. **Not covered:** the set-up and the run for pair keys, key generation
with no dealer and the MAC on the key, points of the key and of the lock keys that are named after further calls of a hash, a nonce over several slots (option (2)
of Frazil), many keys, other schedules, the smaller check ring of a batch with no kit, which Table 2 prices, the inexact draw of layout (1), a matrix from ExpandA, quantum calls, and the engine of
specs/seed-engine.md, which is no instance of the engine's model. Only the forgery is carried to the engine. Lemma 3, the last claim of Theorem 4 and the law of
screens and factors in Lemma 1 are claimed over ideal batches, or not on their own. -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits smoothFactor)
open MoulinCores.Circuits (number)
open MoulinTables (Row Dial Fp prime scaled floor)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (X : F.Rules C C') {α : Type}

/-! ## From messages to the functionality -/
/-- The adversary of the functionality. It reads the pieces `υ_U` of a name when a helper starts on it. -/
def through (P : F.MailPlayer C C' α) : F.RunPlayer C C' α :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C'))))
  let sim (c : (F.setting C C').Bare) (s : (F.setting C C').Sim) := (simulator X.profile matching c s).via fun z => ask (.inr (.engine z))
  Prod.fst <$> P.serve (σ := (F.setting C C').Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.key a b), s => (·, s) <$> ask (.inr (.key a b))
    | .inr (.fix k), s => (fun _ => ((), { s with known := some (s.known.getD fun _ => k) })) <$> ask (.inr (.fix k))
    | .inr (.read rid), s => (·, s) <$> ask (.inr (.read rid))
    | .inr (.draw a), s => (·, s) <$> ask (.inr (.draw a))
    | .inr (.hand a n ν), s => (·, s) <$> ask (.inr (.hand a n ν))
    | .inr (.join j o), s => (·, s) <$> ask (.inr (.join j o))
    | .inr (.late x), s => (·, s) <$> ask (.inr (.late x))
    | .inr (.start a x), s => do
      match (← ask (.inr (.start a x)) : Option (F.Dg × ℕ)) with
      | none => pure (none, s)
      | some (rid, n) => do
        let υ : Option F.Rounds ← ask (.inr (.read rid))
        let s := { s with known := s.known.map fun k P => { k P with src := update (k P).src rid (withRounds ((k P).src rid) (υ.getD 0)) } }
        (fun o => (some (rid, o.1), o.2)) <$> sim (.started a n x rid) s
    | .inr (.engine (.hash z)), s => (·, s) <$> ask (.inr (.engine (.hash z)))
    | .inr (.engine (.join j n y)), s => sim (.join j n y) s
    | .inr (.engine (.reply j n e)), s => sim (.reply j n e) s
    | .inr (.engine (.verdict j n y)), s => sim (.verdict j n y) s)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-! ## From the functionality to ideal batches -/
variable (F C C') in
/-- The copy of the functionality, the key, the numbers of salts, the runs, and the pieces `υ_U` of the names that have appeared. -/
structure Copy where
  func : (F.setting C C').Func
  key : Option Public := none
  salts : p.Helper → ℕ := 0
  runs : p.Helper → ℕ → Option (F.Dg × F.Order) := fun _ _ => none
  rounds : F.Dg → Option F.Rounds := fun _ => none
variable (F C C') in
/-- Code that calls `H`, the game of `Wire/Game` and an oracle of its own for the engine's hash. -/
abbrev Relay := Prog ((Bytes ⊕ Move F.R) ⊕ (F.setting C C').Hash) (Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _))
def relay (x : Bytes ⊕ Move F.R) : F.Relay C C' (Two (fun _ => Out) Move.Reply x) := call (R := Two (Two _ Move.Reply) (Hash.Ans _)) (.inl x)
/-- A call of the game that sends no message. -/
def ideal' (x : OutsideTables.Call p) : F.Relay C C' x.Reply := Prod.fst <$> relay (.inr (.call x))
def inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : F.Relay C C' α := x.via fun z => call (R := Two (Two _ Move.Reply) (Hash.Ans _)) (.inr z)
/-- The streams under one name. -/
abbrev Streams (F : Frame p) := Sets p.Helper p.h → F.Sources × F.Values
/-- The streams under a name in the state `f`. All programs read one table here, so any program serves. -/
def under (f : (F.setting C C').Func) (rid : F.Dg) : F.Streams :=
  if h : Nonempty (F.setting C C').Program then f.streams h.some rid else fun _ => f.hid rid
/-- The known pieces of a value, in the order of the sets, and back. -/
def spread {β : Type} [Zero β] (g : Sets p.Helper p.h → β) : Fin p.seeds → β := fun i =>
  if h : i.val < Fintype.card {U // U ≠ C'} then g ((Fintype.equivFin {U // U ≠ C'}).symm ⟨i, h⟩).1 else 0
def gather {β : Type} [Zero β] (g : Fin p.seeds → β) (U : Sets p.Helper p.h) : β :=
  if h : U ≠ C' then (let i := Fintype.equivFin {U // U ≠ C'} ⟨U, h⟩; if h' : i.val < p.seeds then g ⟨i, h'⟩ else 0) else 0
/-- `o - E_lo` less the known scaled pieces, on the streams `t`. -/
def opening (t : F.Streams) (a : F.Index) : Dial :=
  (MoulinCores.Circuits.number fun b => parity (∑ U, (t U).1.root (.cell a b)) : ℕ) - ((F.kit.coin (∑ U, (t U).1.coin a)).1 : ℕ) -
    (∑ U with U ≠ C', scaled ((t U).1.mask a, (t U).1.round a) : ℕ)

namespace Copy
/-- The first read or start on a name. All nonces and kits under it are made, and the hidden pieces of `r` and `r̂` are set so that the copy opens `e_u` and `e_o`. -/
def touch (s : F.Copy C C') (rid : F.Dg) : F.Relay C C' (F.Copy C C') := if (s.rounds rid).isSome then pure s else do
  let k := under s.func rid; let b := F.number rid
  let e ← each p.most fun a => (·.getD 0) <$> ideal' (.nonce (nameOf b a) (spread (C' := C') fun U => (k U).1.r a))
  let w ← each p.most fun a => (·.getD 0) <$> ideal' (.kit (nameOf b a) (spread (C' := C') fun U => (k U).1.mask a))
  let h ← sample (unif (F.Sources × F.Values)); let u ← sample (unif (F.Index → Fp))
  let υ : F.Rounds := fun U a => if U = C' then u a else gather (C' := C') (w a).1 U
  let t : F.Streams := fun U => if U = C' then h else withRounds k υ U
  let h' : F.Sources := { h.1 with
    r := fun a => -e a - ∑ U with U ≠ C', (k U).1.r a
    mask := fun a => ((prime * (opening (C' := C') t a - (w a).2).val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ), round := 0 }
  pure { s with
    rounds := update s.rounds rid (some υ)
    func := { s.func with hid := update s.func.hid rid (h', h.2), known := s.func.known.map fun n P => update (n P) rid (withRounds (n P rid) υ) } }
/-- One move of the adversary of the functionality. -/
def move : (x : F.Turn C C' (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply ℕ (Adv.Ans _) × F.Copy C C')
  | .key named ring, s => do
      let k : Option Public ← relay (.inr (.key named))
      let store (k : Public) := (univ : Finset (Slot F.R × Entry)).toList.foldl
        (fun t l => t.put (.ring 16) l 0 (F.words.pts.fill (F.words.slot l.1) C'.1 0 (ring k l))) s.func.store
      pure (k, match s.key, k with
        | none, some k => { s with key := some k, func := { s.func with store := store k } }
        | _, _ => s)
  | .fix k, s => pure ((), { s with func := { s.func with known := some (s.func.known.getD fun _ => k.src) } })
  | .read rid, s => if s.func.known.isSome ∧ s.key ≠ none then (fun s => (s.rounds rid, s)) <$> s.touch rid else pure (none, s)
  | .draw a, s => if s.key = none then pure (none, s) else
      (fun r => (r.1, { s with func := r.2, salts := if r.1.isSome then update s.salts a (s.salts a + 1) else s.salts })) <$>
        inner (user X.profile (.draw a) s.func)
  | .start a x, s => if s.func.known.isSome ∧ s.key ≠ none then do
      match (← inner (user X.profile (.start a x ()) s.func) : Option (F.Dg × ℕ) × _), x with
      | (some b, f), .inl o => do
        let _ ← ideal' (.order (F.number b.1) o.toOrder)
        (some b, ·) <$> touch { s with func := f, runs := update s.runs a (update (s.runs a) (s.salts a) (some (b.1, o))) } b.1
      | (b, f), _ => pure (b, { s with func := f })
    else pure (none, s)
  | .hand a n ν, s => match s.runs a n, s.func.stand a n with
    | some (rid, _), .passed _ => let y := (((s.func.records rid).bind (·.first)).map (·.2)).getD 0
      (·, s) <$> relay (.inr (.hand a (F.number rid) { parts ν with points l := learn fun k o => y k o l }))
    | _, _ => pure (none, s)
  | .join j o, s => if s.key = none then pure (False, s) else do
      let rid : F.Dg ← inner (call (Hash.name (G := F.setting C C') (.inl o)))
      let _ ← ideal' (.order (F.number rid) o.toOrder); (·, s) <$> ideal' (.join j (F.number rid))
  | .late x, s => if Late x then (·, s) <$> relay (.inr x) else pure (F.refuse x, s)
  | .engine (.fix _), s => pure ((), s)
  | .engine (.enter j n e o), s => (fun r => (r.1, { s with func := r.2 })) <$>
      inner (adversary matching (.enter j n e o) { s.func with entry := put s.func.entry j n (some id) })
  | .engine z, s => (fun r => (r.1, { s with func := r.2 })) <$> inner (adversary matching z s.func)
end Copy
/-- The adversary of `Wire/Game`. It runs the adversary of the functionality once. -/
def translate (P : F.RunPlayer C C' α) : Wire.Player F.R α := Prod.fst <$> aside (Setting.Hash.law _)
  (P.serve (σ := F.Copy C C') (fun | .inl z, s => (·, s) <$> relay (.inl z) | .inr x, s => Copy.move X x s)
    { func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })

/-- At most `h` calls of `H`, `g` of `G`, `h'` of the engine's hash and `m` other moves. At most `u` of these are hand-offs or tests, and at most `b` are reads of `υ_U`, starts or joins. -/
def MailCalls (P : F.MailPlayer C C' α) (h g h' m u b : ℕ) : Prop :=
  P.Calls Sum.isLeft h ∧ P.Calls (fun | .inr (.late (.oracle _)) => true | _ => false) g ∧
  P.Calls (fun | .inr (.engine (.hash _)) => true | _ => false) h' ∧
  P.Calls (fun | .inl _ | .inr (.late (.oracle _)) | .inr (.engine (.hash _)) => false | _ => true) m ∧
  P.Calls (fun | .inr (.hand ..) | .inr (.late (.take ..)) | .inr (.late (.seeds ..)) | .inr (.late (.show ..)) => true | _ => false) u ∧
  P.Calls (fun | .inr (.read _) | .inr (.start ..) | .inr (.join ..) => true | _ => false) b
/-- At most `n` moves hash a request. -/
def Names (P : F.RunPlayer C C' α) (n : ℕ) : Prop :=
  Law.Calls (fun | .inr (.engine (.hash (.name _))) | .inr (.start ..) | .inr (.join ..) => true | _ => false) P n
variable (F) in
/-- The engine's error `ε_run` for `h` calls of its hash and `m` other moves, with residue fields of at least `k` elements. There is no link. -/
def error (k h m : ℕ) : ℝ := let calls : ℕ := h + (2 + (p.M + 1) * SeedEngine.parts 0) * m
  3 * ((p.M + 3) * calls + m : ℕ) ^ 2 / Fintype.card F.Dg + m * (1 / Fintype.card F.Mac + 1 / k) +
    calls * (14 * (1 / Fintype.card F.R.K + 1 / residues F.words.check.Λ))
end Frame
open Frame

/-- The premises of the joined claims: those of the layer, a frame and layouts in bounds, and residue fields of at least `k` elements. -/
structure Joined {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (X : F.Rules C C') (k : ℕ) (ε ε' : ℝ) :
    Prop where
  (layer : Fine C C'.1 Cs F.R ε ε') (frame : F.Ok) (rules : X.Ok) (one : 1 ≤ p.h)
  fields : 1 ≤ k ∧ k ≤ Fintype.card F.R.K ∧ k ≤ residues F.words.check.Λ

/-- **From messages to the functionality,** at the engine's error. A signer's call of the engine's hash counts among its calls. -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h g h' m u b : ℕ) (ε ε' : ℝ), Joined Cs X k ε ε' → MailCalls P h g h' m u b →
  onMessages Cs cap X P ≤ onRuns Cs cap X (through X P) + F.error k (h' + b) m
/-- **The functionality on the program gives the ideal batches** (what Lemma 1 gives for a forgery). The term pays for two requests under one name. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ)
  (P : F.RunPlayer C C' (Bytes × Sig)) (k n : ℕ) (ε ε' : ℝ), Joined Cs X k ε ε' → Names P n →
  onRuns Cs cap X P ≤ Pr (Wire.game C C'.1 Cs cap (Frame.translate X P)) + (n : ℝ) ^ 2 / Fintype.card F.Dg
/-- The two translators add no call of `H` or `G` and no hand-off or test. They make at most one call of the game for each other move, and at most `4 most + 1` more for each read,
start or join. -/
def JoinedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (X : F.Rules C C') (α : Type)
  (P : F.MailPlayer C C' α) (h g h' m u b : ℕ), MailCalls P h g h' m u b →
  (Frame.translate X (through X P)).Calls h g (m + (4 * p.most + 1) * b) u ∧ Names (through X P) (h' + b)
/-- **The joined bound,** from the messages of batches, enrolment, hand-offs and signing to key-only forgery. -/
def UnforgeableOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C')
  (cap : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) (k h g h' m u b : ℕ) (ε ε' a : ℝ), Joined Cs X k ε ε' → cap ≤ 2 ^ 65 → MailCalls P h g h' m u b →
  let m₁ := m + (4 * p.most + 1) * b; let h₂ := h + 34 * m₁; let m₂ := 3 * m₁ + p.most * u
  let y := endTerm C Cs cap (Wire.translate C C'.1 Cs cap (Frame.translate X (through X P))) h₂ m₂
  let added := F.error k (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg + layer p cap g u ε ε' + m₂ * bits 256 + floor cap h₂ m₂
  onMessages Cs cap X P ≤ added + smoothFactor ^ (3 * cap) * Real.exp (cap * Row.three.loss) * y ^ (1 - 1 / 256 : ℝ) ∧
    onMessages Cs cap X P ≤ added + 2 ^ (0.19 + a / 256) * max y (bits a)
/-- **The added terms in numbers.** Take digests of 64 bytes, MACs of 32 (as in proofs/outside-serac.md), the fields of proofs/outside-tables.md, at most 25
helpers with 12 corrupt and at most `2^19` items of each kind in a batch. At `2^128`
calls of `G` and of the engine's hash, `2^120` other moves, `2^100` hand-offs, tests, reads, starts and joins, and `2^65` attempts, the engine and the names add under
`2^-122`, and the layer with the guesses of a coin under `2^-125`. Calls of `H₊` count in `m`, and reads of a name, which need no honest party, in `m` and in `b`. At `2^128` for `m`
and `b` the first term is about `2^-121`, and the second about `2^-117` at batches of 128 and `2^-105` at `2^19`. From `2^37` attempts on the printed terms lie under the floor,
which is `2^-94` at `2^65`. With `2^128` calls of `H` the forger calls it under `2^128.5` times at the caps, and reads add no call
(`RequestCalls` in `Work/Statement`). -/
def EngineNumbers : Prop := ∀ (p : Profile) (F : Frame p) (cap g h' m u b : ℕ), p.M ≤ 25 → p.h ≤ 12 → p.most ≤ 2 ^ 19 → Fintype.card F.Dg = 2 ^ 512 →
  Fintype.card F.Mac = 2 ^ 256 → 2 ^ 256 ≤ Fintype.card F.R.K → 2 ^ 256 ≤ residues F.words.check.Λ → cap ≤ 2 ^ 65 → g ≤ 2 ^ 128 → h' ≤ 2 ^ 128 →
  m ≤ 2 ^ 120 → u ≤ 2 ^ 100 → b ≤ 2 ^ 100 → F.error (2 ^ 256) (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg ≤ bits 122 ∧
    layer p cap g u (bits 256) (1 / prime ^ 4) + (3 * (m + (4 * p.most + 1) * b) + p.most * u : ℕ) * bits 256 ≤ bits 125

end OutsideTables.Run
