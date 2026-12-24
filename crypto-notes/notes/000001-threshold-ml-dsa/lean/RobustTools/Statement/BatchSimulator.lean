import RobustTools.Statement.Batches
/-! # Tools for robust signers on seeds: the simulator of batches, and part (b) of Lemma B

The ideal side is the functionality of the engine on seeds, unchanged, with *pass* read as *ready*. Until a batch is opened, or its last
tally completes on a view that is not true, the simulator is that of the engine, beside drawn entries. At this time it spoils the batch.
It takes the hidden stream of the program from the simulator of the engine, and draws the other hidden streams of the batch among those
that give each honest message so far. From then on it runs honest code on them. It calls the hashes as the parties do, with a second call for each part of an honest tree, and sets no value of them.

**Limits.** The claim is the part of Lemma B (b) toward this functionality. The step to the functionality for nonces and keys is not
covered. Programs are not sealed, so each has a bare place and no covered one. They have no outsider and no loose place, and read no
lasting wire. Entries and reads for other steps are trivial. Places are packed only under the rule of the engine, on all slots of the
setting. On `f + 1` slots among `3f + 1` holders a bundle so needs all holders as preparers, and a batch of fewer sends its places unpacked,
where proofs/exact-robust.md packs them on `M - 2f` slots (see `Statement.BatchFamily`). The draws at a spoil and at an opening are conditional. No claim puts a sampler into these draws,
also not for the stream of the program, and no claim counts their work or the calls of the hash that the simulator makes. An opening
shows the pads of sum places, so the draw inverts cuts, and notes on cut terms. With a one-way cut no reduction can run this simulator
as written. The functions `rest` and `gap` are free, as in the engine: the draw inverts `rest`, and the last entry of a linked batch calls `gap`.
An opening also shows carried values, and no rule here locks or drops them.

**Further limits.** Among `3f + 1` holders only batches of all holders have the packed form of this file. Open, `x₀` and the tested wires stand in
all slots, one family of covers serves all lists, one panel serves the levels of all rings, layouts read no reply, and the side of a tie
and a carried wire have one slot. Known words and blinds are named once for all programs, so their offsets must not depend on the program.
Roots, lists and preimages are typed, and replies parse into rings, so the rules on form stand as types. A Join that fails ends the run
with no further act. The last digest is the one on which a party commits, where the specification also chains over the rounds of commit and reveal, without
their tails. The words of all sets that hold `C` are hidden. Own lists that are not sent back and pages are not covered. Known
streams are whole tables, a draw ranges over a table of all names, and `track` tests programs for equality, at no counted cost.
The number `least` bounds all check rings of the setting, also unused ones. The corrupt set is fixed at the start, and there is one key and one
set-up. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Setting parts residues)
open SeedEngine.Setting

namespace Extra
variable {G : Setting} [G.Chosen] (E : Extra G)
/-- The state of the simulator: that of the engine, the known words and blinds, each honest message with its view and the coins of its
tree, the verdict on each completed check, and for spoiled batches the streams, the carried values, the points of `C⁺`, the runs and
the blinds. -/
structure Sim where
  (base : G.Sim) (marks : Option E.Marks) (said : List (G.H × G.View × (ℕ → G.K.Λ) × G.Msg)) (verdict : G.Dg → Option (G.View × Prop))
  (world : G.Dg → Option (G.Table × G.Cars × G.Track)) (runs : G.H → ℕ → Option G.Live) (shown : G.Dg → Option E.tallies.Blinds)
variable {E} (X : G.Profile) (M : G.Program → G.Matching)
/-- The known words and blinds, with zeros for the hidden ones. -/
def Sim.bare (s : E.Sim) : E.Marks := Marks.mix 0 (s.marks.getD 0)
/-- The values of a batch on the streams `t`. -/
def values (P : G.Program) (rid : G.Dg) (t : G.Table) (car : G.Cars) : G.World :=
  ⟨⟨t.src rid, fun k c => (P.reads k c).map fun _ => car k c, car, 0⟩, t.side rid⟩
/-- The values of the tested wires. -/
def testedOn (P : G.Program) (v : G.View) (w : G.Table × G.Cars) : E.tallies.Blinds :=
  fun c i => ∑ a, P.tested c none (values P v.rid w.1 w.2) v.seen i a
/-- Minus the true entries of the corrupt preparers. -/
def Sim.offset (s : E.Sim) (T : G.Track) (check : Bool) (P : G.Program) (v : G.View) : E.tallies.Entry :=
  -∑ l ∈ P.preparers ∩ G.corrupt, entryOf X check P v (T.world (s.base.table P) v.rid 0 l) s.bare l
/-- The same for Join, where entries are words. -/
def Sim.joined (s : E.Sim) (P : G.Program) (v : G.View) : E.tallies.Entry :=
  -∑ l ∈ P.preparers ∩ G.corrupt, entryOf X false P v ⟨⟨(s.base.table P).src v.rid, fun _ _ => none, 0, 0⟩, (s.base.table P).side v.rid⟩ s.bare l
/-- `Σ_i b_i Δ_i`, for the hidden pieces `β`. -/
def Sim.blinded (s : E.Sim) (P : G.Program) (v : G.View) (w : G.Table × G.Cars) (β : E.tallies.Blinds) : E.tallies.Entry :=
  fun c => ∑ i, (∑ U, s.bare.2 v.rid U c i + β c i) * testedOn (E := E) P v w c i
/-- The run of `j`, from the carried values, the points of `C⁺` and its private values. -/
def rebuilt (T : G.Track) (car : G.Cars) (j : G.H) (c : G.Copy) (x : G.Priv) : G.Live :=
  let P := c.req.prog
  ⟨c.req, x, fun k a => if j ∈ P.knows k a then some (car k a) else none, fun k a => ((P.reads k a).map fun b =>
    (G.kind k).pts.fill ((G.kind k).slot b.slot) G.plus.1 (car k a) (T.car · k a) j).getD 0, 0, c.view, c.sent, c.got⟩
/-- The copy of a run that has not taken its outputs. -/
def copied : G.Mirror → Option G.Copy | .joining c | .live c => some c | _ => none
/-- What the simulator of the engine keeps of a name, while all honest preparers run on it. -/
def Sim.track (s : E.Sim) (P : G.Program) (rid : G.Dg) : Option G.Track :=
  if (P.preparers \ G.corrupt).Nonempty ∧ ∀ j ∈ P.preparers \ G.corrupt, ∃ n, ∃ c ∈ copied (s.base.runs j n), c.req.prog = P ∧ c.view.rid = rid
  then s.base.tracks rid else none
/-- The spoil, once for each name. The simulator of the engine gives the stream of the program: that of its own spoil, if it has made one,
and else a draw as at a doom. The streams of link and check, the pads and the covers are then drawn to fit the honest messages. -/
def redraws (y : G.Request) (rid : G.Dg) (T : G.Track) (s : E.Sim) : G.Acts E.Sim :=
  if s.world rid ≠ none then pure s else do
    let known := s.base.table y.prog
    match (← Setting.spoils (M y.prog) y.prog known rid { T with doomed := True }).spoil with
    | none => pure s
    | some W =>
      let car := W.1.car
      let priv (j : G.H) := if j ∈ y.prog.preparers \ G.corrupt then some (W.2 j) else none
      let u ← sample (given (unif G.Table) fun u => (u.mix known).src rid = W.1.t ∧
        (∀ j v z m x, (j, v, z, m) ∈ s.said → v.rid = rid → priv j = some x →
          (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (u.mix known) j E.entry z = m) ∧
        ∀ v ok, s.verdict rid = some (v, ok) → (ok ↔ ∀ c ∈ X.rings y.prog, testedOn (E := E) y.prog v (u.mix known, car) c = 0))
      pure { s with
        world := update s.world rid (some (u.mix known, car, T))
        runs := fun j n => s.runs j n <|> (copied (s.base.runs j n)).bind fun c =>
          if c.view.rid = rid then (priv j).map (rebuilt T car j c) else none }
/-- What the last entry of a check makes of the honest sum. -/
def closes (i : G.H) (u : Course G) (s : E.Sim) : G.Acts (E.commits.Goal × E.Sim) :=
  let P := u.req.prog
  let v := u.view
  let spoiled (s : E.Sim) : E.commits.Goal := fun c => (s.world v.rid).map fun w =>
    let t := s.offset X w.2.2 true P v c
    (s.shown v.rid).elim (t, (Ideal.span (Set.range (testedOn (E := E) P v (w.1, w.2.1) c))).toAddSubgroup)
      fun β => (t + s.blinded P v (w.1, w.2.1) β c, ⊥)
  if s.world v.rid ≠ none then pure (spoiled s, s) else (s.track P v.rid).elim (pure (fun _ => none, s)) fun T =>
    let ok := (∃ n c, s.base.runs i n = .live c ∧ c.view = v) ∧ v.len = P.last ∧ Others P.preparers i (s.base.told v.now) ∧
      T.Sound (M P) P (s.base.table P) v (s.base.sums P T v)
    let s := { s with verdict := update s.verdict v.rid (some (v, ok)) }
    if ok then pure (fun c => some (s.offset X T true P v c, ⊥), s) else (fun s => (spoiled s, s)) <$> redraws X M u.req v.rid T s
/-- The hidden pieces of the blinds, subject to the honest sum of a completed check. -/
def unveils (m : E.Mem) (u : Course G) (s : E.Sim) : PMF E.tallies.Blinds :=
  (s.shown u.view.rid).elim (given (unif E.tallies.Blinds) fun β => ∀ v ok w y, s.verdict u.view.rid = some (v, ok) →
    s.world v.rid = some w → m.tally.sum (tag true v) (v.rid, true) = some y → ∀ c ∈ X.rings u.req.prog,
      y c = s.offset X w.2.2 true u.req.prog v c + s.blinded u.req.prog v (w.1, w.2.1) β c) .pure
/-- The streams of a batch: drawn if it is spoiled. -/
def Sim.table (s : E.Sim) (P : G.Program) (rid : G.Dg) : G.Table := ((s.world rid).map (·.1)).getD (s.base.table P)
/-- The simulator of the engine has spoken for a run, and the message is kept. -/
def relays (i : G.H) (n : ℕ) (s : E.Sim) (o : G.Sent × G.Sim) : G.Acts (Option (G.View × Option G.Msg) × E.Sim) :=
  match o.1, o.2.runs i n with
  | .round m, .live c => do
    let P := c.req.prog
    let z ← if c.view.len + 1 = P.tied + 4 ∧ i ∈ P.dealers then
        (·.2.1) <$> grow (fun z => call (Adv.hash z)) c.view.now i (fun k _ => pure (m.part i k)) (parts (P.layers i))
      else pure 0
    pure (some (c.view, some m), { s with base := o.2, said := (i, c.view, z, m) :: s.said })
  | .verdict _, .live c => pure (some (c.view, none), { s with base := o.2 })
  | _, _ => pure (none, { s with base := o.2 })
/-- The step of the simulator of the engine on a reply. At a stop it keeps the run. -/
def takes (s : G.Sim) (i : G.H) (n : ℕ) (c : G.Copy) (e : G.Str) : G.Acts (G.Sent × G.Sim) :=
  let P := c.req.prog
  match s.tracks c.view.rid with
  | some T => if c.view.len < P.last then do
      match ← advance (fun z => call (Adv.hash z)) X P i c.view c.sent e with
      | none => pure (.stop, s)
      | some v =>
        let T ← if i ∈ P.preparers then follows P v T >>= Setting.spoils (M P) P (s.table P) v.rid else pure T
        sends X (M P) s i n { c with view := v } T
    else pure (.stop, s)
  | none => pure (.stop, s)
/-- The sum of the MACs toward `i`, and the reply to Verdict, on which the simulator of the engine lets a run go on. -/
def macs (s : G.Sim) (i : G.H) (c : G.Copy) : G.Mac := ∑ j ∈ c.req.prog.targets.erase i,
  if j ∈ G.corrupt then (s.table c.req.prog).join c.view.rid j i else (((s.tracks c.view.rid).bind (·.macs j)).map (· i)).getD 0
def sums (s : G.Sim) (i : G.H) (c : G.Copy) : G.Ver := ((s.tracks c.view.rid).map fun T =>
  s.toward c.req.prog c.view i i - c.req.prog.offsetTo T (s.table c.req.prog) 0 c.view i).getD 0

/-- The simulator, with the calls of honest parties to the functionality. Private values go there, and results come from there. -/
def simulator {Q : Type} {R : Q → Type} (up : (c : G.Both) → Prog Q R (Both.Ans G c)) : E.Core Q R E.Sim :=
  let adv {α : Type} (p : G.Acts α) : Prog Q R α := p.via fun c => up (.inr c)
  let hash (z : G.Hash) : Prog Q R (Setting.Hash.Ans G z) := up (.inr (.hash z))
  { fix k k' s := (fun o => { s with base := o.2, marks := some (s.marks.getD k') }) <$> adv (Setting.simulator X M (.fix k) s.base)
    draw i s := (·, s) <$> up (.inl (.draw i))
    start i x priv s := do
      let a : Option (G.Dg × ℕ) ← up (.inl (.start i x priv))
      match a, X.parse x with
      | some (rid, n), some y => (fun o => (some (n, y, rid), { s with base := o.2 })) <$> adv (Setting.simulator X M (.started i n x rid) s.base)
      | _, _ => pure (none, s)
    go i n s := match s.runs i n, s.base.runs i n with
      | some L, _ => (fun o => (o.1.getD 0, { s with runs := Setting.put s.runs i n (some o.2) })) <$>
          (speaks (E := E) X L (s.table L.req.prog L.view.rid) i).via hash
      | none, .joining c => if s.world c.view.rid ≠ none ∨ s.track c.req.prog c.view.rid = none then pure (0, s) else do
        let _ ← up (.inl (.give i n fun _ => E.entry))
        (fun o => ((o.1.bind (·.2)).getD 0, o.2)) <$> adv (Setting.simulator X M (.join i n (macs s.base i c)) s.base >>= relays i n s)
      | _, _ => pure (0, s)
    reply i n e s := match s.runs i n, s.base.runs i n with
      | some L, _ => (fun o => (o.1, { s with runs := Setting.put s.runs i n (some o.2) })) <$>
          (hears (E := E) X L (s.table L.req.prog L.view.rid) i e).via hash
      | none, .live c => if s.world c.view.rid ≠ none then pure (none, s) else do
        let _ ← up (.inl (.give i n fun _ => E.entry))
        adv (takes X M s.base i n c e >>= relays i n s)
      | _, _ => pure (none, s)
    entry m i _ check u s := do
      let a := frame (E := E) X check u.req.prog u.view
      let last := m.tally.Others (tag check u.view) a.P i
      let y ← if check ∧ last then adv (closes X M i u s) else pure (fun c => some (s.joined X u.req.prog u.view c, ⊥), s)
      let d ← sample (unif E.tallies.Entry)
      pure ((y.1.entry a.rings last (m.tally.total (tag check u.view) a.P i) d, last ∧ y.1.Tight a.rings), y.2)
    finish i n s := match s.base.runs i n with
      | .live c => if s.world c.view.rid = none ∧ s.verdict c.view.rid = some (c.view, True) then
          (fun o => { s with base := o.2 }) <$> adv (Setting.simulator X M (.verdict i n (sums s.base i c)) s.base) else pure s
      | _ => pure s
    result i n _ := up (.inl (.result i n))
    shows m i n u s := do
      let s ← (s.track u.req.prog u.view.rid).elim (pure s) fun T => adv (redraws X M u.req u.view.rid T s)
      let β ← sample (unveils X m u s)
      pure ((s.runs i n).map fun L => opened L (s.table u.req.prog u.view.rid) (Setting.pick β (s.bare.2 u.view.rid)) i,
        { s with shown := update s.shown u.view.rid (some β) })
    pads i r g u s := padsOf (s.table u.req.prog u.view.rid) i r g }

variable (E) in
/-- The result of an environment against the simulator over the functionality. -/
def ideal {α : Type} (A : Prog E.Call (Call.Ans E) α) : PMF α :=
  let up (c : G.Both) := call (R := Two (Both.Ans G) fun _ : E.Hash => G.Dg) (.inl c)
  (E.beside (func X M)).law <| Prod.fst <$> A.serve (front X (fun z => up (.inr (.hash z)))
    (fun z => call (R := Two (Both.Ans G) fun _ => G.Dg) (.inr z)) (simulator X M up) True)
    (.start, ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
      fun _ => none, fun _ _ => none, fun _ => none⟩)

/-! ## The bound -/

/-- The counts of an environment: calls of the hash of the engine, on commitments, on roots and on notes, salts, starts, roots, lists,
replies, lists of preimages, and names. -/
structure Counts where (hashes leaves tops latches salts starts roots lists replies readies names : ℕ)
/-- The input of a start that the party takes. -/
def Call.taken : (c : E.Call) → Call.Ans E c → Option G.Name
  | .inr (.start _ x _), .started .. => some x
  | _, _ => none
def Counts.Bound (N : Counts) {α : Type} (A : Prog E.Call (Call.Ans E) α) : Prop :=
  A.Calls (fun | .inl (.inl _) => true | _ => false) N.hashes ∧ A.Calls (fun | .inl (.inr (.inl (.commit ..))) => true | _ => false) N.leaves ∧
  A.Calls (fun | .inl (.inr (.inl (.root ..))) => true | _ => false) N.tops ∧ A.Calls (fun | .inl (.inr (.inr _)) => true | _ => false) N.latches ∧
  A.Calls (fun | .inr (.draw _) => true | _ => false) N.salts ∧ A.Calls (fun | .inr (.start ..) => true | _ => false) N.starts ∧
  A.Calls (fun | .inr (.root ..) => true | _ => false) N.roots ∧ A.Calls (fun | .inr (.list ..) => true | _ => false) N.lists ∧
  A.Calls (fun | .inr (.reply ..) => true | _ => false) N.replies ∧ A.Calls (fun | .inr (.ready ..) => true | _ => false) N.readies ∧
  Few Call.taken N.names A ∅
/-- The counts for the engine. A reply may add the calls for one tree. Its tests give way to those of tallies and locks. -/
def Counts.engine (N : Counts) (G : Setting) : Setting.Counts :=
  ⟨N.hashes + parts G.deep * N.replies, N.starts + N.lists + N.replies, N.salts, 0, N.names⟩
variable (E) in
/-- The terms of the engine, of tallies and of locks. -/
def bound (N : Counts) (link : ℕ) : ℝ := Setting.bound X (N.engine G) E.least link +
  (E.commits.bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ + E.locks.bound N.latches N.readies).toReal
/-- The programs of a robust profile. -/
def Robust (P : G.Program) : Prop := ¬ P.Sealed ∧ P.targets = P.preparers ∧ (∀ p, ¬ P.Loose p) ∧ ∀ s l, ¬ P.needs s l
end Extra

/-- **Batches with tallies, locks and openings realize the functionality of the engine** (Lemma B (b), within the limits above). -/
def Batches : Prop := ∀ (G : Setting) [G.Chosen] [Subsingleton G.Entry] [Subsingleton G.Read] (E : Extra G), G.Ok →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → (∀ x y, X.parse x = some y → Extra.Robust y.prog) → 1 ≤ E.least →
  (∀ c, E.least ≤ residues (G.ring c).Λ) → ∀ link : ℕ, (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog E.Call (Extra.Call.Ans E) α) (N : Extra.Counts), N.Bound A →
    statDist (E.real X A) (E.ideal X M A) ≤ E.bound X N link

end RobustTools
