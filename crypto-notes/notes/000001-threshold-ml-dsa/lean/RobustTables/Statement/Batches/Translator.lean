import RobustTables.Statement.Batches.Game

/-! # Robust Frazil on the engine: the translator and the joined bound

Three steps lead from batches on messages to the game of `Parties`. Leaves become uniform until their messages leave. `RobustTools.Batches` puts the functionality of the engine and its
simulator in place of the parties. `translate` then runs this simulator on a copy of the functionality, with hidden streams of its own. It takes from the game of `Parties` the values
`υ_U`, `e_o` and `e_u` alone, sets the bits of `o` in its copy so that `e_o` opens, and answers a spoil from the copy. It names points, locks and becomes ready there when a party takes
a result, and keeps tables of its own for leaves and roots. It reads no secret.

The second step stands as a premise of `OnBatches` (`Realized`), which is Lemma B (b) of the tools on this setting. `Served` claims that it holds, and `OnLattices` is the bound with no such
premise. A short path reads `turn` and `play` in `Batches/Game`, then `Copy.move`, `Player.Calls`, `Joined` and `OnLattices`. The cap on attempts is `N`, where `Parties` writes `Q`, and
`p.N` is the number of holders.

**Cost.** Running time is not counted, and the notes on cost in `MoulinTables/Statement/Engine/Translator` stand. The simulator of batches makes conditional draws at an opening, at the first
false reply or split view, and when the last tally completes on a view that is not sound. So one false reply of a coordinator reaches them, with no opening. The draw at an opening or at a
last tally conditions a table over all names. No claim puts a sampler into these draws, so the end term is not the advantage of a forger of counted work. This is the main limit of the
claims. Two other limits of the tools do not pass into them. The program has no sum place, so no cut is inverted, and it carries no value. The rest of its matching is a projection,
and its gap is zero. The claims have content only where the maps on the list of these notes are cheap, and with them `decode`, `notes` and the yard (`lot`, `name`, `batch`, `items` and
`crew`), which the holders and the translator run. No premise bounds their work. By reading, a `decode` that searches for the key would give a cheap forger beside a true bound. No
premise asks that a batch can pass, and the claims also hold for rules that read no request. The premises force panels of at most `2f + 1`. `BatchNumbers` gives the counts and figures.

**Against proofs/frazil-robust.md.** A packed place needs `2f` preparers more than the setting has slots. So on `f + 1` slots a batch of fewer than `3f + 1`
preparers sends all its places unpacked, where that file packs them on `M - 2f` slots for `M` preparers. Such a batch is not one of that file, and no one frame
gives the slots of that file both for `3f + 1` and for `2f + 1` preparers. Disputes are those
after the message. The disputes of a dead batch, in which a pair key can open, have no move. That their claims in the clear are functions of an opening is a reading in
`RobustTools/Statement/Batches`, and no claim states it.

**Covered:** one key from a dealer, a uniform matrix, `1 ≤ f`, `3f + 1` holders, any `2f + 1` or more preparers for each batch with the limit on packing above, static corruption, classical
random oracles, no copied state, noise from fitting chains, and a win on a message that no complete list holds. The end term of `OnBatches` is key-only forgery with `t` given.
**Ideal:** seeds, pair keys and keys for covers of batches, the pieces `υ_U`, the mask `r`, noise keys, term keys, masks of sketches, the run for `u`, accounts and signatures, digests and
chain values after a batch, salts of tallies and strings of locks. **Not covered:** the disputes of a dead batch and the accounts after a Join that fails; a batch of coins alone;
slots, panels, digits, variances and chains that change with the number of preparers; points of `x₂` modulo `2^17`; the terms for signatures and for layouts; a join with real accounts
or with the real run for `u` (`Chain/Translator` and `Whole/Game` give these, within further limits); progress; and all that `MoulinTables/Statement/Engine/Translator` lists, but for noise from chains. -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinCores (bits)
open MoulinCores.Circuits (Bit)
open RobustTools (Extra)
open Firm
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C') {α : Type}

variable (Y E) in
/-- The batches with their simulator and the copy of the functionality, the public key, the values `υ_U` and `e_o` of each name and set that has appeared, the values `e_u`, and the
public part of the memory of the holders. -/
structure Copy where
  (mem : E.Mem) (sim : E.Sim) (func : (F.setting C C').Func)
  (keyed : Prop := False) (key : Option Public := none)
  rounds : F.Dg → Finset p.Party → Option (F.Rounds × (F.Index → Dial)) := fun _ _ => none
  replies : Name → Fin 256 → Short := 0
  home : Home Y := {}
variable (Y E) in
/-- The oracles of the translator: the hashes of batches, and those for leaves and roots. -/
abbrev Own := ((F.setting C C').Hash ⊕ E.Hash) ⊕ Y.firm.Early
abbrev Own.Val : Own Y E → Type := Two (Two (Setting.Hash.Ans (F.setting C C')) fun _ => F.Dg) Early.Val
def Own.law : (z : Own Y E) → PMF z.Val
  | .inl (.inl z) => Setting.Hash.law _ z | .inl (.inr _) => unif F.Dg | .inr z => Ahead.law (X := Y.firm) (fun _ => pure 0) (.inl z)
variable (Y E) in
abbrev Relay := Prog ((Bytes ⊕ Y.firm.Move) ⊕ Own Y E) (Two (Two (fun _ => Out) Move.Reply) Own.Val)
def relay (x : Y.firm.Move) : Relay Y E x.Reply := lift (call (R := Two (fun _ => Out) (Move.Reply (X := Y.firm))) (.inr x))
/-- A call of `Signers` that sends no message. -/
def ideal' (x : MoulinTables.Call p) : Relay Y E x.Reply := Prod.fst <$> relay (.late (.call x fun _ => {}))
def inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) : Relay Y E α := x.via fun z => own (V := Own.Val) (.inl (.inl z))
/-- The hidden stream `h`, with the values under the squares for `o` changed to their other roots where needed, so that `e_o` takes the values `e` beside the known streams `k`.
The map `ϱ ↦ -1 - ϱ` keeps `ϱ² + ϱ` and turns the parity. For a uniform `e` the result is uniform. -/
def dialed (k : F.Streams) (h : F.Sources × F.Values) (e : F.Index → Dial) : F.Sources × F.Values :=
  let t : F.Streams := update k C' h
  let o (a : F.Index) : Dial := e a + ((F.kit.coin (∑ U, (t U).1.coin a)).1 : ℕ) + (∑ U, scaled ((t U).1.mask a, (t U).1.round a) : ℕ)
  ({ h.1 with root := fun
      | .cell a b => let ρ := ∑ U, (t U).1.root (.cell a b)
        if parity ρ = (((o a).val / 2 ^ b.val : ℕ) : Bit) then h.1.root (.cell a b) else h.1.root (.cell a b) - 1 - 2 * ρ
      | r => h.1.root r }, h.2)

namespace Copy
variable (s : Copy Y E)
/-- A call of the batches, answered by their simulator over the copy. -/
def engine (c : E.Call) : Relay Y E (Extra.Call.Ans E c × Copy Y E) :=
  let up (c : (F.setting C C').Both) := call (R := Two (Both.Ans (F.setting C C')) fun _ : E.Hash => F.Dg) (.inl c)
  (fun r => (r.1.1, { s with mem := r.1.2.1, sim := r.1.2.2, func := r.2 })) <$>
    (Extra.front X.profile (fun z => up (.inr (.hash z))) (fun z => call (R := Two (Both.Ans (F.setting C C')) fun _ => F.Dg) (.inr z))
      (Extra.simulator X.profile matching up) True c (s.mem, s.sim)).serve (fun
      | .inl (.inl u), f => inner (user X.profile u f)
      | .inl (.inr z), f => inner (adversary matching z f)
      | .inr z, f => (·, f) <$> own (V := Own.Val) (.inl (.inr z))) s.func
/-- The known streams under a name, for a set of preparers. -/
def known (rid : F.Dg) (P : (F.setting C C').Program) : F.Streams := (s.func.known.map (· P rid)).getD fun _ => (default, 0)
/-- A name appears with a set of preparers. All items under it are made, and the pieces `υ_U` enter the known streams. -/
def touch (rid : F.Dg) (S : Finset p.Party) : Relay Y E (Copy Y E) := if (s.rounds rid S).isSome then pure s else do
  let k : F.Streams := if h : Nonempty (F.setting C C').Program then s.known rid h.some else fun _ => (default, 0)
  let e ← each F.most fun a => (·.getD 0) <$> ideal' (.nonce (Y.name rid S a) (spread (C' := C') ((s.home.fixed.getD 0).1 (Y.name rid S a))))
  let w ← each F.most fun a => (·.getD 0) <$> ideal' (.kit (Y.name rid S a) (spread (C' := C') fun U => (k U).1.mask a))
  let _ ← each F.most fun a => ideal' (.coin (Y.name rid S a))
  let u ← sample (unif (F.Index → Fp))
  let υ : F.Rounds := fun U a => if U = C' then u a else gather (C' := C') (w a).1 U
  pure { s with
    rounds := update s.rounds rid (update (s.rounds rid) S (some (υ, fun a => (w a).2)))
    replies := fun n => if h : ∃ a, n = Y.name rid S a then e h.choose else s.replies n
    func := { s.func with known := s.func.known.map fun n P => if P.preparers = S then update (n P) rid (withRounds (n P rid) υ) else n P }
    sim := { s.sim with base := { s.sim.base with known := s.sim.base.known.map fun n P =>
      if P.preparers = S then { n P with src := update (n P).src rid (withRounds ((n P).src rid) υ) } else n P } } }
/-- The first party has started on a name, and the hidden stream under it is drawn. -/
def deal (rid : F.Dg) (o : Request F) : Relay Y E (Copy Y E) := (fun h => { s with func := { s.func with
    hid := update s.func.hid rid (dialed (C' := C') (s.known rid (o.program (X.layout o))) h (((s.rounds rid o.crew).map (·.2)).getD 0)) } }) <$>
  sample (unif (F.Sources × F.Values))
/-- Names the points of `C⁺` on all items of a batch, from the first pass of the copy. -/
def names (rid : F.Dg) (o : Request F) : Relay Y E Unit :=
  let y := (((s.func.records rid).bind (·.first)).map (·.2)).getD 0; let t := s.known rid (o.program (X.layout o)); let beside := s.home.fixed.getD 0
  (List.finRange F.most).forM fun a => do
    let n := Y.name rid o.crew a
    relay (.name (some (.attempt n)) { naming t y a (.attempt n) with second := lifted (beside.1 n) (s.replies n) } (beside.2 n))
    relay (.name (some (.kit n)) (naming t y a (.kit n)) 0)
    relay (.name (some (.coin n)) (naming t y a (.coin n)) 0)
def note (x : Y.firm.Move) : Copy Y E := { s with home := { s.home with front := s.home.front.note ∅ x } }
/-- Sets a leaf when its message leaves. -/
def opens (j : p.Party) (a : Name) (y : Salt × Sent) : Copy Y E :=
  { s with home := { s.home with set := update s.home.set (.leaf a j y.1 y.2) (some (s.home.leaf j a)) } }
/-- The moves of `Parties`. The Commit of an audited attempt is formed again from what (A1) shows. -/
def moved : (x : Y.firm.Move) → Relay Y E (Option x.Reply × Copy Y E)
  | .ask (.leaf a j t m) => (fun y => (some y, s)) <$> (s.home.set (.leaf a j t m)).elim (own (V := Own.Val) (.inr (.leaf a j t m))) pure
  | .ask (.root b j l) => (fun y => (some y, s)) <$> own (V := Own.Val) (.inr (.root b j l))
  | .pass j b K => if p.f < #(s.home.takers b) ∧ ∀ a ∈ K, .attempt a ∈ s.home.has j then (fun r => (some r, s.note (.pass j b K))) <$> relay (.pass j b K)
    else pure (some (), s)
  | .hold j y => if y ∈ s.home.has j then (fun r => (some r, s)) <$> relay (.hold j y) else pure (some (), s)
  | .commit j a => (fun r : Option (Option (Salt × Sent)) => (some r, r.join.elim s (s.opens j a))) <$> relay (.commit j a)
  | .audit j a => do
    let r : Option (Salt × Y.firm.Claimed) ← relay (.audit j a)
    r.elim (pure (some none, s)) fun y =>
      (fun m => (some (some y), s.opens j a (y.1, m))) <$> remake (fun z => relay (.ask z)) ((s.key.map (·.1.2)).getD 0) a j y.2
  | x => (fun r => (some r, s.note x)) <$> relay x
/-- One move. -/
def move : (x : Turn Y E) → Relay Y E (x.Reply × Copy Y E)
  | .hash z => s.engine X (.inl z)
  | .key named => if s.keyed then pure (s.key, s) else do
      let k : Option Public ← ideal' .key
      relay (.name none (named k) 0)
      pure (k, { s with keyed := True, key := k })
  | .fix k marks beside => if s.home.fixed.isSome then pure ((), s) else
      (fun r => ((), { r.2 with home := { s.home with fixed := some beside } })) <$> s.engine X (.inr (.fix (fun _ => k) marks))
  | .read rid S => if s.home.fixed.isSome ∧ s.key ≠ none ∧ p.T ≤ #S then (fun s => ((s.rounds rid S).map (·.1), s)) <$> s.touch rid S else pure (none, s)
  | .draw j => if s.key = none then pure (.refused, s) else (fun r : E.Answer × Copy Y E => (r.1, match r.1 with
      | .salt (some _) => { r.2 with home := { s.home with salts := update s.home.salts j (s.home.salts j + 1) } }
      | _ => r.2)) <$> s.engine X (.inr (.draw j))
  | .start j t => if s.home.fixed.isSome ∧ s.key ≠ none then (X.request t).elim (pure (.refused, s)) fun o => do
      let rid : F.Dg ← inner (call (Setting.Hash.name (G := F.setting C C') (Sum.inr t)))
      let r : E.Answer × Copy Y E ← (← s.touch rid o.crew).engine X (.inr (.start j (.inr t) ()))
      let s' ← if s.func.records rid = none ∧ r.2.func.records rid ≠ none then r.2.deal X rid o else pure r.2
      pure (r.1, match r.1 with
        | .started rid _ => { s' with home := { s.home with runs := update s.home.runs j (update (s.home.runs j) (s.home.salts j) (some (rid, o))) } }
        | _ => s')
    else pure (.refused, s)
  | .post j n z => do
    let r : E.Answer × Copy Y E ← s.engine X (.inr (z.ask j n))
    match r.1, s.home.runs j n with
    | .locked y, some (rid, o) =>
      if s.home.front.stage j (Y.lot rid o.crew) = .fresh then do
        let b := Y.lot rid o.crew
        let d : List (Name × Dig) ← (o.leaves Y rid j).mapM fun a => (a, ·) <$> sample (unif Dig)
        let ρ : Dig ← own (V := Own.Val) (.inr (.root b j (d.map (·.2))))
        pure ((.locked y, some ρ), { r.2 with home := { s.home with
          front := s.home.front.move j b .locked, leaf := update s.home.leaf j (d.foldl (fun g x => update g x.1 x.2) (s.home.leaf j))
          under := update s.home.under j (update (s.home.under j) b n) } })
      else pure ((.locked y, none), r.2)
    | g, _ => pure ((g, none), r.2)
  | .collect j n => (s.home.runs j n).elim (pure (False, s)) fun (rid, o) => let b := Y.lot rid o.crew
    if s.home.front.stage j b = .locked ∧ s.home.under j b = n then do
      let r : E.Answer × Copy Y E ← s.engine X (.inr (.result j n))
      match r.1 with
      | .result (some _) => do
        s.names X rid o; let _ ← relay (.lock j b); relay (.ready j b)
        pure (True, { r.2 with home := { s.home with
          front := s.home.front.move j b .ready, has := update s.home.has j (s.home.has j ∪ {y | o.Makes Y rid y})
          takers := update s.home.takers b (insert j (s.home.takers b)) } })
      | _ => pure (False, r.2)
    else pure (False, s)
  | .cover a => pure (if s.home.Covers a then some (s.replies a) else none, s)
  | .move x => if Stays x then s.moved x else pure (none, s)
end Copy
/-- The adversary of the game of `Parties`. It runs its adversary once. -/
def translate (P : Player Y E α) : Y.firm.Player α := Prod.fst <$> aside Own.law (P.serve (σ := Copy Y E) (fun
    | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) (Move.Reply (X := Y.firm))) (.inl z))
    | .inr x, s => s.move X x)
  { mem := .start
    sim := ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
      fun _ => none, fun _ _ => none, fun _ => none⟩
    func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })

/-- At most `h` calls of `H`, `h'` of the oracles of `Parties` beside `H₊`, `h''` of the hashes of batches and `m` other moves. Calls of `H₊` and reads of known keys count in `m`. At most `b`
moves are reads of `υ_U`, starts or takings of results, and at most `a` are (A1). A read of `υ_U` stands for work that a coordinator does alone, since it can try many values of its 32 bytes
after the salts. It counts in `m` and in `b`. -/
def Player.Calls (P : Player Y E α) (h h' h'' m b a : ℕ) : Prop :=
  Prog.Calls Sum.isLeft P h ∧ Prog.Calls (fun | .inr (.move x) => x.Tries | _ => false) P h' ∧ Prog.Calls (fun | .inr (.hash _) => true | _ => false) P h'' ∧
  Prog.Calls (fun | .inl _ | .inr (.hash _) => false | .inr (.move x) => !x.Tries | _ => true) P m ∧
  Prog.Calls (fun | .inr (.read ..) | .inr (.start ..) | .inr (.collect ..) => true | _ => false) P b ∧
  Prog.Calls (fun | .inr (.move (.audit ..)) => true | _ => false) P a
/-- The error of `RobustTools.Batches` at these counts. There is no link. -/
def error (E : Extra (F.setting C C')) (h'' m : ℕ) : ℝ := E.bound X.profile ⟨h'', h'', h'', h'', m, m, m, m, m, m, m⟩ 0
variable (Y E) in
/-- The premises: those of `Parties`, a frame, layouts and names in bounds, and residue fields of at least `E.least` elements. -/
structure Joined (ε : ℝ) : Prop where
  (fine : Y.firm.Fine C C'.1 ε) (frame : F.Ok) (rules : X.Ok) (names : Y.Ok) (one : 1 ≤ p.f)
  fields : 1 ≤ E.least ∧ ∀ c, E.least ≤ residues ((F.setting C C').ring c).Λ
variable (E) in
/-- Lemma B (b) of the tools, on this setting and profile. -/
def Realized : Prop := ∀ (α : Type) (A : Prog E.Call (Extra.Call.Ans E) α) (n : Extra.Counts), n.Bound A →
  statDist (E.real X.profile A) (E.ideal X.profile matching A) ≤ E.bound X.profile n 0

/-- **The tools give the premise.** -/
def FromTools : Prop := RobustTools.Batches → ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (E : Extra (F.setting C C')) (X : Rules F C C') (ε : ℝ), Joined Y E X ε → Realized E X
/-- **The premise holds.** -/
def Served : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (E : Extra (F.setting C C')) (X : Rules F C C') (ε : ℝ), Joined Y E X ε → Realized E X
/-- **Leaves may be set late.** Each call tests one salt that was not sent. -/
def LateLeaves : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C')
  (N : ℕ) (ν : Shares → PMF Pair) (P : KeyShown → Player Y E (Bytes × Sig)) (h h' h'' m b a : ℕ) (ε : ℝ), Joined Y E X ε → (∀ w, (P w).Calls h h' h'' m b a) →
  onMessages X N ν P ≤ (E.real X.profile (lately X N ν P) True).toReal + h' * bits 256
/-- **From messages to the functionality.** -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair) (P : KeyShown → Player Y E (Bytes × Sig)) (h h' h'' m b a : ℕ) (ε : ℝ),
  Joined Y E X ε → Realized E X → (∀ w, (P w).Calls h h' h'' m b a) →
  (E.real X.profile (lately X N ν P) True).toReal ≤ (E.ideal X.profile matching (lately X N ν P) True).toReal + error X E h'' m
/-- **The functionality on the program gives the ideal batches, and a spoil shows nothing that serves later** (Lemma 1 (a), for a forgery). It is exact. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C')
  (N : ℕ) (ν : Shares → PMF Pair) (P : KeyShown → Player Y E (Bytes × Sig)) (ε : ℝ), Joined Y E X ε →
  (E.ideal X.profile matching (lately X N ν P) True).toReal ≤ Pr (game C C'.1 N ν fun w => translate X (P w))
/-- The translator adds no call of `H` and `p.N + 1` calls of oracles for each (A1). It makes at most two moves for each move, and `3 most` more for each read, start or taking. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C'))
  (X : Rules F C C') (α : Type) (P : Player Y E α) (h h' h'' m b a : ℕ), P.Calls h h' h'' m b a →
  (translate X P).Calls h (h' + (p.N + 1) * a) (2 * m + 3 * F.most * b)
/-- **The joined bound,** from the messages of batches, roots, Commit, audits, signing and disputes to key-only forgery, with the noise from fitting chains. A guess of a salt
is counted twice, in `LateLeaves` and in `AheadStep`. -/
def OnBatches : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (d : MoulinTables.Chains) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ) (P : KeyShown → Player Y E (Bytes × Sig)) (h h' h'' m b a : ℕ) (ε x : ℝ),
  Joined Y E X ε → Realized E X → ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → (∀ w, (P w).Calls h h' h'' m b a) →
  let n' := h' + (p.N + 1) * a; let n := 2 * m + 3 * F.most * b
  onMessages X N (drawn 17 d) P ≤ h' * bits 256 + error X E h'' m + factors p.N * ((3 * n' + 34 * n) * ε + floor N (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + x / 256) * max (endTerm C C'.1 N (reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => translate X (P w)) (h + 1088 * n) (66 * n)) (bits x))
/-- **The joined bound ends in the lattice problems,** with no premise `Realized`: in ML-DSA-65's MLWE and in SelfTargetMSIS in the form with two calls, at written solvers around a forger with
at most `h + 36,992 n` calls of `H`. The steps to the published form of SelfTargetMSIS and to the standard's own game are not joined. -/
def OnLattices : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (d : MoulinTables.Chains) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ) (P : KeyShown → Player Y E (Bytes × Sig)) (h h' h'' m b a : ℕ) (ε x : ℝ),
  Joined Y E X ε → ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → (∀ w, (P w).Calls h h' h'' m b a) →
  let n' := h' + (p.N + 1) * a; let n := 2 * m + 3 * F.most * b
  let B := MoulinTables.forger C C'.1 N (reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => translate X (P w))
  onMessages X N (drawn 17 d) P ≤ h' * bits 256 + error X E h'' m + factors p.N * ((3 * n' + 34 * n) * ε + floor N (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + x / 256) * max (latticeTerm B (h + 1088 * n) (66 * n)) (bits x)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * n)
/-- **The added terms in numbers.** Take digests of 64 bytes, salts and strings of 32, residue fields of `2^256` elements or more, `ε = 2^-256` and at most 25 holders. The caps are `2^128` for
each of `h'` and `h''`, `a ≤ m ≤ 2^120`, and `most · b ≤ 2^120`, which allows `2^113` reads, starts and takings at batches of 128. Then the term for leaves and the error sum to at most
`2^-122`, and the term for messages is at most `2^-126`. The rest is a remark, for 25 holders, fields of exactly `2^256` elements and batches of 128. At `2^128` for each count these two
figures are about `2^-119.6` and `2^-114.3`. The error pays for three check rings at each call, though a batch takes two, which costs 0.55 bit at the caps. These terms are not the whole
bound. The floor is `2^-94` at `2^65` attempts, and the factor on the end term is 1.62 at `x = 128`. The forger may call `H` `2^137.5` times at the caps with `h = 2^128`, and `2^151.8` times at
`2^128` for each count. At `2^137.5` calls guesses of the challenge give over `2^-91`, so the end term cannot be assumed smaller at this count. The step to the published form of
SelfTargetMSIS would add about `2^-109` and `2^-80.5` at these two counts. -/
def BatchNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C')
  (h' h'' m b a : ℕ), p.N ≤ 25 → Fintype.card F.Dg = 2 ^ 512 → 2 ^ 256 ≤ Fintype.card E.Salt → 2 ^ 256 ≤ Fintype.card E.Seed → 2 ^ 256 ≤ E.least →
  (∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) → h' ≤ 2 ^ 128 → h'' ≤ 2 ^ 128 → m ≤ 2 ^ 120 → a ≤ m → F.most * b ≤ 2 ^ 120 →
  h' * bits 256 + error X E h'' m ≤ bits 122 ∧ (3 * (h' + (p.N + 1) * a) + 34 * (2 * m + 3 * F.most * b) : ℕ) * bits 256 ≤ bits 126

end RobustTables.Batch
