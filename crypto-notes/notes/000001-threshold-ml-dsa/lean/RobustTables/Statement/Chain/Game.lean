import RobustTables.Statement.Batches.Game
import RobustTables.Statement.Chain.Shown

/-! # Robust Frazil with batches and the run for `u` on messages: the game

Batches run as in `Batches/Game`. The ideal run for `u` of that file gives way to the run of `Run/Game`. A preparer starts it once, among all preparers, under a name from the batch, its
preparers and the last digest of its own run. The specification, specs/frazil-robust.md, starts it in the act of *ready*, and here the adversary picks any later
time. It forms each message from its own points
of the nonces, as its batch gave them. At an index for which its request made no nonce, it reads a nonce and a mask `r` of zero. On its own pass of the tally it takes its points of `û` from
the reply that it holds, true or not, and its set `K`. If two parties pass with different sets, the adversary has won. A pass on a false `e_u` is no win here. The party goes on with false
points of `û`, and the bound on forgery covers this. A short path reads `act`, `running`, `passing` and `play` here, and then `move`, `Tied` and `OnChain` in `Chain/Translator`.

**What stays ideal.** A dealer makes the key and gives its points modulo `2^17` in each slot. The mask `r` comes from pieces, of which that of `C⁺` is drawn. Masks, blinds, words, noise keys and
term keys are those of `Run/Game` and `Batches/Game`. Accounts have no move. `told` says whether an honest party has sent the values of one of the four statements of `Parties`, which the
adversary already knows. Accounts on the run, on Join and on a dead batch, and step 4 for a corrupt prover, are taken to show nothing. Signatures and pair keys are those of `Parties`.

**Departures.** All departures of the two files stand, but these: nothing shows `e_u` before round 1, no party passes but by its tally, the points of `C⁺` on `r` and `û` are those of the
pieces, and no rule makes parties take one string for the name of a run. The run has a chain, a hash for tallies and streams for words and tallies of its own.
The file proofs/frazil-robust.md, *the text* from here on, takes these from the
hash and the seeds of batches, so a collision between the name of a run and the name of a batch has no term here.

**More for the adversary.** The request names its counts, and the slots, groups and weights of a run cover all `most` indices. So round 1 also sends elements for groups with no nonce, which
hold words alone, and the entries of the first reply at such indices enter the chain and the check. An adversary of the text sends zero there and drops these elements. This step is by reading and is no claim.
It is not the whole step where a check folds, since a slot with no nonce still opens `x₀`. Groups and pairs are numbered alike for all counts, and a wrapper must learn the batch of each call of
the chain to pad a first reply. One cap `most` sizes each run, so a batch of
36 attempts beside 128 kits takes 15 groups or more among 25, and the printed figures move with the cap. A pass also writes points of `û` at indices with no nonce, which nothing reads.
A party tests at its last step that `K` holds attempts of its request, where the text refuses the first reply. A batch with no nonce may have a run too.

**Less for the adversary.** Two cases of the text are not covered.
* *Slots.* The slot of an item follows from its index alone, where the specification puts the item `y` in the slot `y mod (M - 2f)` for `M` preparers. The text also lays the items of `M` preparers on `M - 2f` slots, by a rule for each `M`. Batches that all holders
  prepare, with the nonce `y` in the slot `y mod (f + 1)`, are a case at a cap that holds their kits, and no witness is given above 128, where the specification admits 512 kits. But under this rule fewer than all holders make at most `M - 2f` nonces, so one silent holder ends large batches. All layouts of batches in the witnesses fold, where the calm batch of the text does not. Their run folds only among fewer than all holders. If
  a profile makes all nonces among `2f + 1` preparers, they lie in one slot and round 1 packs nothing, also among `3f + 1`. A corrupt coordinator picks the preparers, so no bound follows for
  holders of the text or of the specification, also in calm. The specification also weighs rows along a basis, where `Run/Forms` takes two uniform coins.
* *Calls on the name of a run* are refused until a first party is ready and the known masks and blinds are named. No real hash can refuse. In the text the coordinator knows the last digest
  from its last reply on, so it can make these calls during the tally and the lock, and let the batch live or die on the answers. The step to this case is not proved and has no price. The
  claims hold for a constant `code`, so the last digest in the name does no work in the proof, and no claim tests this row of Table 1. -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra holding only entry factor)
open Firm Firm.Course Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} (E : Extra (F.setting C C')) (R : Y.firm.Course)
  [Fintype F.R.Slot] [Fintype F.R.R₁]

/-- The moves: those of `Batches/Game`, those of the run, and a look at what a party has sent. -/
inductive Act | batch (x : Batch.Turn Y E) | run (x : R.Turn C) | told (j : p.Party) (c : Y.firm.Fore ⊕ Y.firm.Aft)
variable {E R} in
abbrev Act.Reply : Act E R → Type | batch x => x.Reply | run x => x.Reply | told .. => Prop
abbrev Player := Prog (Bytes ⊕ Act E R) (Two (fun _ => Out) Act.Reply)
/-- The memory of the holders, the views of their runs, the sums and single keys that they have sent, and whether two have passed with different sets. -/
structure Hall where
  (home : Home Y := {}) (track : R.Track := {})
  said : p.Party → Set Y.firm.Fore := fun _ => ∅
  split : Prop := False
variable {E R} {Q : Type} {A : Q → Type} {α : Type}
/-- Code over the batches, the oracles of the holders, and the oracles and tools of the run. -/
abbrev Over (R : Y.firm.Course) (C : Finset p.Party) (Q : Type) (A : Q → Type) := R.Over C (Q ⊕ Inner Y) (Two A Inner.Val)
def below (x : Code Y Q A α) : Over R C Q A α := lift (lift x)
/-- The pieces of `r` for the attempts of a batch. -/
def pieces (C' : Sets p.Party p.f) (s : Home Y) (b : Name) : Code Y Q A (Name → Sets p.Party p.f → Fin 256 → Short) :=
  (Y.firm.attempts b).foldlM (fun g a => (fun h => update g a (update ((s.fixed.getD 0).1 a) C' h)) <$> own (V := Inner.Val) (.inr a)) 0
/-- The point of `j` of `r`, in the slot of its attempt. -/
def coverAt (R : Y.firm.Course) (r : Name → Sets p.Party p.f → Fin 256 → Short) (a : Name) (c : Fin 256) (j : p.Party) : F.R.R₁ :=
  F.R.pts₁.point (F.R.slot₁ (R.slotOf a)) (fun U => F.R.up₁ (r a U c)) j
/-- What `j` holds for a run, in the form that `Run/Forms` reads with `{j}` for `C⁺`: its points of the key, of `r` and of the masks, and its own points of the nonces. At a member of the
set, `fill` gives the named point, so the zero values are not read. -/
def ground (C' : Sets p.Party p.f) (key : Key) (k : R.Known) (o : R.Offer × R.Masks) (r : Name → Sets p.Party p.f → Fin 256 → Short) (m : Mine F) (j : p.Party) : R.Ground :=
  let G : R.Ground := ⟨⟨0, key.2, 0⟩, k, o.1, o.2, fun _ => {}⟩
  { under := ⟨0, 0, 0⟩, masks := 0, named := fun a => m (some (.attempt a))
    known := { k with s₁ := fun t _ => (G.key C'.1 j t).1, s₂ := fun t _ => (G.key C'.1 j t).2 }
    offer := { o.1 with
      r := fun a c _ => coverAt R r a c j
      masks := fun _ => (fun x => G.mask C'.1 j x.1 x.2, fun t => R.pts.fill (R.slotsΛ.a t) C'.1 (o.2.2 t) (fun l => (o.1.masks l).2 t) j) } }
/-- The entry of `j` in the tally, from its own points. -/
def entering (C' : Sets p.Party p.f) (u : R.Sight) (G : R.Ground) (b : Name) (j : p.Party) : (R.tallying C).Own :=
  ⟨fun _ => entry R.slotsΛ default (Y.crew b) (fun i => update (G.offer.blinds i) C' 0) (u.tested {j} G b j) (only (holding p.f C)ᶜ (G.known.tally u.last)) j,
    fun _ i => factor R.slotsΛ (Y.crew b) C' (u.tested {j} G b j i) j⟩
/-- The party has taken the result of the batch and is ready. -/
def Runs (s : Home Y) (j : p.Party) (b : Name) : Prop := s.front.stage j b = .ready ∧ j ∈ s.takers b
/-- The pieces of `r` and the points that `j` reads in a run. They are zero at an index for which its request made no nonce. -/
def readPieces (s : Home Y) (j : p.Party) (r : Name → Sets p.Party p.f → Fin 256 → Short) (a : Name) : Sets p.Party p.f → Fin 256 → Short :=
  if .attempt a ∈ s.has j then r a else 0
def readPoints (s : Home Y) (j : p.Party) : Mine F := fun y => if ∀ z ∈ y, z ∈ s.has j then s.mine j y else {}
/-- The set `K` holds attempts that the request of `j` has made. -/
def Made (s : Home Y) (j : p.Party) (K : Finset Name) : Prop := ∀ a ∈ K, .attempt a ∈ s.has j
section Steps
variable (X : Rules F C C') (N : ℕ) (late : Bool) (W : Ports E Q A) (code : F.Dg → Bytes) (key : Key) (s : Home Y) (T : R.Track)
/-- A step of such a party, on a batch whose known values are named. -/
def onOwn {β : Type} (j : p.Party) (b : Name) (no : β) (f : R.Ground → Over R C Q A β) : Over R C Q A β := match T.known, T.offers b with
  | some k, some o => if Runs s j b then do f (ground C' key k o (readPieces s j (← below (pieces C' s b))) (readPoints s j) j) else pure no
  | _, _ => pure no
/-- One move of a run, as in `Run/Game`. `code` writes a digest as bytes. The claims hold for any such map, and have content where it is cheap. It also gives the party, the batch and the view of a pass. -/
def running : (x : R.Turn C) → Over R C Q A (x.Reply × R.Track × Option (p.Party × Name × R.Sight))
  | .ask z => (·, T, none) <$> if ∃ b x, z = .inl (.name (b, x)) ∧ T.offers b = none then pure none else some <$> extra z
  | .fix k => pure ((), { T with known := some (T.known.getD k) }, none)
  | .offer b o => if T.known ≠ none ∧ T.offers b = none ∧ (s.takers b).Nonempty then
      (fun μ => ((), { T with offers := update T.offers b (some (o, μ)) }, none)) <$> sample (unif R.Masks)
    else pure ((), T, none)
  | .start j b x => onOwn (C' := C') key s T j b (none, T, none) fun G => do
    let g : E.Answer ← below (lift (W.ask (.inr (.result j (s.under j b)))))
    if T.runs j b = none ∧ ∃ out, g = .result (some out) ∧ x = code out.digest then do
      let g : R.Dg ← extra (.inl (.name (b, x))); let u : R.Sight := ⟨g, g, []⟩
      let m : R.Msg ← tool (.inl (u.sending C {j} G b j))
      pure (some m, T.put j b u .talking, none)
    else pure (none, T, none)
  | .reply j b y => onOwn (C' := C') key s T j b (none, T, none) fun G => match T.runs j b with
    | some (u, .talking) => if u.Takes b y then do
        let a : R.Dg × R.Coins ← extra (.inl (.step (u.said.length + 1) u.last y))
        let u : R.Sight := { u with last := a.1, said := u.said ++ [(y, a.2)] }
        if (∃ g, y = Reply.level g) ∧ SeedEngine.Meets R.node a.2.2 then pure (none, T.put j b u .over, none)
        else if u.said.length < Sight.rounds R b then do
          let m : R.Msg ← tool (.inl (u.sending C {j} G b j))
          pure (some (Sum.inl m), T.put j b u .talking, none)
        else do
          let h : Option R.Dg ← tool (.inr (.commit u.last j ⟨Y.crew b, univ, u.name⟩ (entering C' u G b j)))
          pure (h.map Sum.inr, T.put j b u (if h = none then .over else .committed), none)
      else pure (none, T, none)
    | _ => pure (none, T, none)
  | .root j b ρ => onOwn (C' := C') key s T j b (none, T, none) fun _ => match T.runs j b with
    | some (u, .committed) => (fun r : Option (R.Shown C) => (r, T, none)) <$> tool (.inr (.root u.last j ρ))
    | _ => pure (none, T, none)
  | .list j b l => onOwn (C' := C') key s T j b (none, T, none) fun _ => match T.runs j b with
    | some (u, .committed) => if Made s j u.first.2 then
        (fun r : Option Prop => (r, if r = none then T else T.put j b u .over, if r = some True then some (j, b, u) else none)) <$> tool (.inr (.list u.last j l))
      else pure (none, T, none)
    | _ => pure (none, T, none)
/-- The pass: the set `K`, and the points of `û` from the reply. -/
def passing (C' : Sets p.Party p.f) (j : p.Party) (b : Name) (u : R.Sight) : Code Y Q A (Home Y) := (fun r => { s with
    front := s.front.note ∅ (.pass j b u.first.2)
    mine := update s.mine j fun
      | some (.attempt a) => if a ∈ Y.firm.attempts b then { s.mine j (some (.attempt a)) with second := fun c _ => lifted (r a) (u.first.1 a) c j }
        else s.mine j (some (.attempt a))
      | y => s.mine j y }) <$> pieces C' s b
/-- The sums and single keys that an answer holds. -/
def telling (G : Y.firm.Front) (said : p.Party → Set Y.firm.Fore) : (x : Batch.Turn Y E) → x.Reply → p.Party → Set Y.firm.Fore
  | .move (.sums j a t), some (some y) => update said j (insert (.sums a ((G.chosen (Y.batch (.attempt a))).getD ∅) t y) (said j))
  | .move (.single j a), some (some y) => update said j (insert (.keys a y) (said j))
  | _, _ => said
/-- One move under a key. The look at `e_u` and the ideal pass are gone. -/
def act (υ : F.Dg → Finset p.Party → F.Rounds) : (x : Act E R) → Hall R → Over R C Q A (x.Reply × Hall R)
  | .batch (.cover _), s => pure (none, s)
  | .batch (.move (.pass ..)), s => pure (none, s)
  | .batch x, s => (fun r => (r.1, { s with home := r.2, said := telling s.home.front s.said x r.1 })) <$> below (turn X N late W key υ x s.home)
  | .run x, s => do
    let (r, T, passed) ← running W code key s.home s.track x
    passed.elim (pure (r, { s with track := T })) fun y => (fun h => (r, { s with
      home := h, track := T, split := s.split ∨ ∃ K ∈ s.home.front.chosen y.2.1, K ≠ y.2.2.first.2 })) <$> below (passing s.home C' y.1 y.2.1 y.2.2)
  | .told j c, s => pure (j ∉ C ∧ c.elim (· ∈ s.said j) (· ∈ s.home.held.told j), s)
end Steps

/-! ## The games -/
variable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair)
/-- The game, as a program that calls the batches alone. The adversary wins by a forgery, or if two parties pass with different sets. -/
def play (late : Bool) (W : Ports E Q A) (P : KeyShown → Player E R (Bytes × Sig)) : Prog Q A Prop := aside (Inner.law ν) do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let ws ← sample (wordStreams (R.words C)); let ts ← sample (tallyStreams (R.tallying C))
  let (y, s) ← tooled (trueTools ws ts) (.start _, ()) ((P w).serve (σ := Hall R)
    (fun | .inl z, s => (·, s) <$> below (hashed z) | .inr x, s => act X N late W code key υ x s) {})
  (· ∨ s.split) <$> (forged key s.home.held.desk.book y).via hashed
/-- The chance of a win with batches, roots, the run for `u`, Commit, audits and all steps after the message on messages. -/
def onMessages (P : KeyShown → Player E R (Bytes × Sig)) : ℝ :=
  (withPeeks E X.profile (play X N code ν false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩ P) True).toReal
/-- The game in which leaves are set late. -/
def lately (P : KeyShown → Player E R (Bytes × Sig)) : Prog E.Call (Extra.Call.Ans E) Prop := play X N code ν true ⟨call, fun _ _ => pure none⟩ P

end RobustTables.Chain
