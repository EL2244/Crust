import Graupel.Statement.Resharing.Claim
/-! # Graupel across resharing, with the test of the last tags

After round 7 a new party tests the tags of all other new parties on the handle, and marks its share once they hold. The game
of Statement/Resharing leaves this step out. Here the adversary may give a party that has stored any list of tags, as often
as it likes, and it learns the verdict, with the handle if the tags hold. The test changes no state, and all other moves, the caps and the goal are those of
that game. A mark is a function of these verdicts. The game has no request that a mark bars: each message is approved by a
command, the key file among them.

The bound has the form and the constants of Reshare.Unforgeable. The terms on the hash, on ML-KEM and on the PRF are read
at players that also run the test. The other terms are read at the adversary behind teller, which answers the test itself,
and at the function leaking F. This function is no PRF, and no term asks it to be one: the reductions behind these terms
hold random functions for the keys of honest pairs, and use it under the other keys alone. The claim is classical and counts
at the first online round. -/
noncomputable section
namespace Graupel.Reshare.Last
open Classical Finset Function Common Common.Threshold
open Common (Layer)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK β : Type} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The game -/
/-- What a new party keeps with its share: the run, its role in it, the run's name and the handle. -/
structure Due (L : Line) where (run : ℕ) (o : Role L) (rid handle : Digest)
/-- The test of the tags t, under the keys of the run. -/
def Due.check (d : Due L) (t : Number → Option Key) : Steps E L CT Prop := d.o.heard d.run d.o.q.New d.rid .stored d.handle t
/-- What each machine keeps. -/
abbrev Dues (L : Line) := Seat L → Option (Due L)
/-- The record after a move with its reply, where c gives the machines before the move. A party that stores keeps its data. -/
def noted (c : Seat L → Core E L) (u : Dues L) : (x : Move (scheme F)) → x.Reply → Dues L
  | .step i r (.inr (.inr (.lists l))), some (.inr (.stored _), _) => match (c i).runs r with
    | .listed o rid view .. => update u i (some ⟨r, o, rid, F.hash (.inr (.handle view l))⟩)
    | _ => u
  | _, _ => u
/-- A move of the game across resharing, or a list of last tags for a machine. -/
abbrev Act := Move (scheme F) ⊕ Seat L × (Number → Option Key)
/-- The reply to a list of tags is the handle if the tags hold, and else nothing. -/
abbrev Act.Reply : Act F → Type := Two Move.Reply fun _ => Option Digest
/-- Marks the oracle calls. -/
def Act.isOracle : Act F → Bool := Sum.elim Move.isOracle fun _ => false
/-- The game's answer. A machine that has not stored in a run says nothing. -/
def reply : (x : Act F) → Config (scheme F) × Dues L → Prog Oracles Oracles.Ans (x.Reply × Config (scheme F) × Dues L)
  | .inl x, g => (fun r => (r.1, r.2, noted F (fun i => (g.1.state i).1) g.2 x r.1)) <$> (model F).answer x g.1
  | .inr (i, t), g => (g.2 i).elim (pure (none, g)) fun d => let m := g.1.state i
      (fun y => (if y.1 then some d.handle else none, g)) <$> (d.check t).serve (answer F m.2.2 i.2) m.2.1
/-- An adversary of the game, with a result in α. -/
abbrev Caller (α : Type) := Given F → Prog (Act F) (Act.Reply F) α
/-- The run of the game: Model.play with the record, which starts empty. -/
def play {α : Type} (A : Caller F α) : Prog Oracles Oracles.Ans (α × Config (scheme F) × Dues L) := do
  let (pub, state, shared) ← (scheme F).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (reply F) (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, fun _ => none)
variable (A : Caller F (Forgery (types L kem.EK)))
/-- The chance that A forges, with the machines of C corrupt. -/
def forge : ℝ := (Env.random Oracles.dist).Pr (play F C A >>= fun r => goal F .opened r.1 r.2.1)

/-! ## The reductions on keys -/
/-- The layer players, with the record and the test. -/
def testers (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans β) :
    Layer (Given F) (Act.Reply F) (Forgery (types L kem.EK)) (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) β where
  σ := Players F × Dues L
  Z := Oracles
  V := Oracles.Ans
  ν := Oracles.dist
  first k := (fun y => (y.1, y.2, fun _ => none)) <$> (players F C fin).first k
  host
    | .inl x, g => (fun r => (r.1, r.2, noted F g.1.core g.2 x r.1)) <$> (players F C fin).host x g.1
    | .inr (i, t), g => (g.2 i).elim (pure (none, g)) fun d =>
        (fun y => (if y.1 then some d.handle else none, g)) <$> (d.check t).serve (serving F i) g.1.trace
  last f g := (players F C fin).last f g.1
/-- The caller of the stores that stands for A, which loses at a collision of the hash. -/
def caller := (testers F C (verdict F .opened (Apart F))).run A
/-- The reduction to the hash, as in Resharing/Reductions. -/
def toCollision := (testers F C fun _ g => pure ((g.trace.hashed ×ˢ g.trace.hashed).find? fun x =>
  x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)).comp (real F C fun o _ => o)
/-- The terms of Reshare.outer, at this caller. -/
def outer : ℝ := let B := caller F C A
  collision F ((toCollision F C).run A ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ())

/-! ## The adversary that answers the test -/
/-- The functions of F, but a tag on the handle is the key itself. -/
def leaking : Prims E L kem.CT := ⟨F.hash, fun k => fun
  | .tag x => if x.name = .stored then k else F.prf k (.tag x)
  | x => F.prf k x⟩
/-- What the messages of one run show: the request, the number, the name of the request, the capsules that were sent, the
name of the run, the names of its keys with honest machines, and the view. -/
structure Shown (L : Line) (CT : Type) where
  (q : Request L) (me : Number) (tid : Digest) (sent : Number → Option CT) (rid : Digest) (names : Number → Option (Name L CT))
  (view : Digest)
/-- The input of the tag on the handle between this party and k. -/
def Shown.tagIn (a : Shown L CT) (handle : Digest) (k sender : Number) : TagIn := ⟨a.rid, min a.me k, max a.me k, .stored, sender, handle⟩
/-- The runs, the capsules between honest machines, for each machine that stored its run, handle and keys, and the tags on
handles that were sent under the keys of honest pairs. -/
structure Shadow (L : Line) (CT : Type) where
  (run : Seat L → ℕ → Option (Shown L CT)) (caps : List (Seat L × CT))
  (kept : Seat L → Option (Shown L CT × Digest × (Number → Hidden L CT))) (tags : List ((Name L CT × TagIn) × Key))
/-- Sets what run r of machine i shows. -/
def Shadow.put (s : Shadow L CT) (i : Seat L) (r : ℕ) (a : Shown L CT) : Shadow L CT :=
  { s with run := update s.run i (update (s.run i) r (some a)) }
/-- The name that the stores give to the key of the run with k, once the capsule got has come. -/
def Shown.name (a : Shown L CT) (both : Prop) (k : Number) (c got : CT) : Name L CT :=
  .made (min a.me k) (max a.me k) a.tid (if a.me < k then c else got) (if a.me < k then got else c) (if both then none else some (a.me < k))
/-- The shadow and the reply for the caller, after machine i answered y to the input x in run r. A tag on the handle under a key
with a corrupt machine comes as this key, and the tag is formed from it. -/
def Shadow.after (s : Shadow L kem.CT) (names : L.Place → Digest) (i : Seat L) (r : ℕ) :
    Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT → Output ⊕ Reply kem.CT → (Output ⊕ Reply kem.CT) × Shadow L kem.CT
  | .inl (.reshare h new (.inr (S, d))), .inr (.greeting u sent) => let q : Request L := ⟨.ofNat _ h.com.label, d, S, .ofNat _ new.label⟩
      (.inr (.greeting u sent), { s.put i r ⟨q, if i.1 = q.old then oldNo i.2 else newNo i.2, F.hash (.inr (q.task names)), sent, 0, fun _ => none, 0⟩ with
        caps := ((List.finRange 256).filterMap fun k => if q.seat k ∈ C then none else (sent k).map (q.seat k, ·)) ++ s.caps })
  | .inr (.inr (.greetings u got)), .inr (.tags t) => (.inr (.tags t), (s.run i r).elim s fun a => s.put i r { a with
      rid := F.hash (.inr (.run a.tid u))
      names := fun k => if a.q.seat k ∈ C then none else (a.sent k).bind fun c => (got k).map fun c' => a.name ((i, c') ∈ s.caps) k c c' })
  | .inr (.inr (.bytes b)), .inr (.tags t) =>
      (.inr (.tags t), (s.run i r).elim s fun a => s.put i r { a with view := F.hash (.inr (.view a.rid b)) })
  | .inr (.inr (.lists l)), .inr (.stored t) => (s.run i r).elim (.inr (.stored t), s) fun a =>
      let handle := F.hash (.inr (.handle a.view l))
      (.inr (.stored fun k => (t k).map fun y => if (a.names k).isSome then y else F.prf y (.tag (a.tagIn handle k a.me))), { s with
        kept := update s.kept i (some (a, handle, fun k => (a.names k).elim (.inl ((t k).getD 0)) .inr))
        tags := ((List.finRange 256).filterMap fun k => (a.names k).bind fun n => (t k).map ((n, a.tagIn handle k a.me), ·)) ++ s.tags })
  | _, y => (y, s)
/-- The verdict on the tags t for machine i. Under a key that came, the tag is formed. Under a name, it is looked up. -/
def Shadow.holds (s : Shadow L kem.CT) (i : Seat L) (t : Number → Option Key) : Prop := ∃ y ∈ s.kept i,
  On (fun k => y.1.q.New k ∧ k ≠ y.1.me) t ∧ ∀ k, y.1.q.New k → k ≠ y.1.me → let x := y.1.tagIn y.2.1 k k
    (y.2.2 k).elim (fun key => F.prf key (.tag x) = (t k).getD 0) fun n => ((n, x), (t k).getD 0) ∈ s.tags
/-- Passes each move on, and answers each list of tags from the shadow. -/
def telling (names : L.Place → Digest) : (x : Act F) → Shadow L kem.CT →
    Prog (Move (scheme (leaking F))) Move.Reply (x.Reply × Shadow L kem.CT)
  | .inl (.oracle z), s => (·, s) <$> call (Move.oracle z)
  | .inl (.step i r x), s => (fun y => y.elim (none, s) fun y => let z := s.after F C names i r x y.1; (some (z.1, y.2), z.2)) <$>
      call (Move.step (S := scheme (leaking F)) i r x)
  | .inl (.corrupt _), s => pure (none, s)
  | .inl (.ideal _ x), _ => x.elim
  | .inr (i, t), s => pure (if s.holds F i t then (s.kept i).map (·.2.1) else none, s)
/-- The adversary of the game with no test. It runs A once, and keeps lists that it scans. -/
def teller : Adversary (leaking F) := fun y =>
  Prod.fst <$> (A y).serve (telling F C fun r => F.hash (.inr (roster y.1.2 r))) ⟨fun _ _ => none, [], fun _ => none, []⟩

/-! ## The claim -/
/-- Unforgeability across resharing with the test of the last tags, against a classical adversary that makes qH oracle calls
and M other moves. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Caller F (Forgery (types L kem.EK))) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls (Act.isOracle F) (A x) qH ∧ Law.Calls (!Act.isOracle F ·) (A x) M) →
  forge F C A ≤ bound (calls qH M) ε (outer F C A) (machinery (leaking F) C (teller F C A)) (core (leaking F) C (teller F C A))
end Graupel.Reshare.Last
