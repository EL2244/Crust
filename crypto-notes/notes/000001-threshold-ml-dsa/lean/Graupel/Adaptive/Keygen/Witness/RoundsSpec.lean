import Graupel.Adaptive.Keygen.Statement.Rounds
import Graupel.Adaptive.Keygen.Witness.NetSpec
import Graupel.Adaptive.Keygen.Witness.WireSpec
/-! # All rounds on real messages: a store is reached, a fall opens a commitment, and tags and openings are tested

The coordinator relays true sums, lists, openings and tags, and no test on loading is run. One set of parties falls after a round of
the engine that it picks. It reads their coins and openings, works out the tosses from G, and plays them on by their own code, as in
NetSpec. From round 23 on it is the coordinator of WireSpec, and more parties fall by a fixed schedule. The win has a positive
chance along one path, on which all tags, pieces, openings, commitments and pads are 0. So the claim shows a store, and no rate, and
not that the stored key is true or signs. A coordinator that hands on no tag of rounds 0 to 22 meets it too, and no claim counts its
calls. The claims on true and false tags and openings are read on single states. The tags of these rounds are public, so the refusal
of a false tag binds no adversary. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs Echo Got Coins)
open Net (Seat Base Heard task)
open Net.Control (Stop opens said replay code)
open Wire.Control (order turn asks)
variable (T : ℕ) {N : ℕ} (J : Joint N) {E : Evaluator} (F : Primitives E)

/-! ## The coordinator -/
abbrev Player := Prog (Move T J F) (Move.Ans T J F)
def move (x : Move T J F) : Player T J F (x.Ans T J F) := call x
def silent : Message N := ⟨{}, [], 0⟩
def first : Nonces N := fun _ => .inl 0
/-- The replies so far, the last messages, the code of the parties that the coordinator plays, and what each party got. -/
structure Board (N : ℕ) where
  (d : Net.Digest N) (m : Seat N → Message N) (own : Seat N → Stop (Base N) (Option (Net.Ends N))) (past : List (Seat N → Got (Base N)))
/-- All parties start, and each gets the first nonce of all. -/
def starts : Player T J F (Board N) := do
  let _ ← each N fun j => move T J F (.start j)
  (⟨[], ·, fun _ => .inl none, []⟩) <$> each N fun j => (·.getD silent) <$> move T J F (.begin j 0 first)
/-- The sums of the messages m with their lists. -/
def summed (m : Seat N → Message N) : Heard N := { Net.Control.summed N fun j => (m j).body with aux := fun j => (m j).listed }
/-- The toss that the listed openings give. -/
def toss (e : Echo) (z : Board N) : Player T J F (Coins (Base N)) := do
  let y ← each N fun k => move T J F (.hash (.commit (first, e) k ((z.m k).listed.headD 0 : ℕ)))
  move T J F (.hash (.toss (first, e) (∑ k, J.enc.symm (((J.plan ∅).list (first, e) z.d k).2 - (y k).2))))
/-- The replies to message i, where the coordinator plays the parties of S. -/
def replying (S : Finset (Seat N)) (z : Board N) (i : ℕ) : Player T J F (Board N) := do
  let x ← (opens i).elim (pure (0, 0, 1, 0)) fun e => toss T J F e z
  let got (j : Seat N) : Got (Base N) := ⟨(summed z.m).body,
    MoulinUnaided.Engine.Witness.held (task (Base N)) (Keygen.Program.layout (task _)) (fun k => (z.m k).body) j, 0, x, 0, none⟩
  let y ← each N fun j => if j ∈ S then do
      let y ← sample (Net.advance ((z.own j).elim pure (·.2 (got j))) [])
      let o ← (opens (i + 1)).elim (pure none) fun e => move T J F (.opening (first, e) j)
      pure (⟨(said N y.1).getD {}, o.toList.map ZMod.val, 0⟩, y.1)
    else (·.getD silent, z.own j) <$> move T J F (.reply j 0 (summed z.m) (got j).held (fun k => (z.m k).tags j) default)
  pure ⟨summed z.m :: z.d, fun j => (y j).1, fun j => (y j).2, z.past ++ [got]⟩
/-- The parties of S fall, and their coins give the point at which their code stands. -/
def falls (s : Crs (Base N)) (S : Finset (Seat N)) (z : Board N) : Player T J F (Board N) :=
  ({ z with own := · }) <$> each N fun j : Seat N => if j ∉ S then pure (.inl none) else do
    let _ ← move T J F (.late (.fall j.party)); let c ← move T J F (.tape j)
    pure ((replay (code N s j) c.reverse (z.past.map (· j))).getD (.inl none))
/-- Rounds 23 to 32 and the forger with unbounded time, on the name a and the replies d. b holds the parties that fell in the engine. -/
def closing (Λ : Keygen.Links.Tools) (N : ℕ) (when : Party → ℕ) (msg : Bytes) (a : Λ.Name) (d : List Λ.Past) (b : Wire.Control.Board Λ) :
    Wire.Control.Player Λ T N F (Forgery types) := do
  let m ← each 128 fun i => order Λ T N F b i (.begin a d default 0)
  let y ← turn Λ T N F (fun _ => 0) ([], fun i => (m i).1, fun i => (m i).2) 23
  let y ← (List.range' 24 8).foldlM (turn Λ T N F when) y
  let _ ← Wire.Control.falls Λ T N F when 32 y.2.2
  let v ← y.1.zipIdx.foldlM (fun v y => asks Λ T N F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) Keygen.Whole.View.start
  (⟨⟨v.table.pk, committee T N⟩, msg, ·⟩) <$> asks Λ T N F
    (Keygen.Whole.onOracle (Reuse.signZero v.table.pk msg (epsilon (Graupel.Control.Opens v.table.pk))))
/-- All rounds. The parties with when j = 23 fall after ι replies of the engine, and the others fall as in WireSpec. -/
def forging (when : Party → ℕ) (ι : ℕ) (msg : Bytes) : Adversary T J F := fun s => do
  let S : Finset (Seat N) := {j | when j.party = 23}
  let z ← falls T J F s S (← (List.range ι).foldlM (replying T J F ∅) (← starts T J F))
  let z ← (List.range' ι (21 - ι)).foldlM (replying T J F S) z
  let _ ← each N fun j => move T J F (.pass j 0 fun k => (z.m k).tags j)
  (closing T F J.late N when msg first z.d fun i => if i.val < N ∧ when i = 23 then some ({ Keygen.Links.Seat.blank i with
      held := Moulin.Engine.nth (fun j => Net.Control.rows N s j (z.own j)) i, round := 22 }, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
      (blank T N i : State E × _).1.secrets) else none).via fun | .inl x => move T J F (.late x) | .inr _ => pure ()

/-! ## Claims -/
/-- **A store is reached and the game is won**, with fewer than T falls in all. -/
def Reached : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) c n when ι msg, 2 ≤ T → T ≤ N → N ≤ 128 → 1 ≤ n → ι ≤ 21 →
  (∀ j, when j ≠ 30) → #(Wire.Control.falling N when) < T → 0 < forge T J (fun _ => True) F c n (forging T J F when ι msg)
/-- The chance that p ends with a true statement in the game of Rounds. -/
def reach (n : ℕ) (p : Player T J F Prop) : ℝ := (Env.random (laws (Wire.Cell.law J.late) fun _ => unif Key)).Pr (Prod.fst <$> Prog.serve
  (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) (do
    let s ← Moulin.Engine.draws Moulin.Engine.crs
    (·.1.1) <$> (p.serve (tracked n (own T J F s)) (.start J, ∅)).serve (below T J (fun _ => True) F) (false, Keygen.Links.Seat.blank,
      (⟨default, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])) (.init _))
/-- The opening of a piece is refused before the party falls. After the fall it shows, and it opens the listed commitment. -/
def Opens : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) n j ns, 2 ≤ T → N ≤ 128 → 1 ≤ n → ns j = .inl 0 → reach T J F n (do
  let _ ← move T J F (.start j); let m ← move T J F (.begin j 0 ns); let a ← move T J F (.opening (ns, .one) j)
  let f ← move T J F (.late (.fall j.party)); let r ← move T J F (.opening (ns, .one) j)
  let y ← move T J F (.hash (.commit (ns, .one) j (r.getD 0)))
  pure (a = none ∧ f.isSome ∧ r.isSome ∧ m.bind (·.listed.head?) = some y.1.val)) = 1
/-- Let f give the tags. A reply with a false tag of an honest peer is refused, and the run stays as it is. -/
def FalseTag : Prop := ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) n (Q : Type) (R : Q → Type) (P : Parts T J F R) (f : Tag J → Key) C
  (u : Front J) j i r x t names a e k p, P.tag = (fun z => pure (f z)) → (u.world.runs j)[i]? = some a → a.wait = some (some e, k) →
  p ≠ j → Seat.party p ∉ C → t p ≠ f (((u.lines j i).names p.party, min j p, max j p), e, p, j, a.dg, r.aux p) →
  moves n P C (.reply j i r x t names) u = pure (none, u)
/-- A toss gives nothing if an opening does not fit the commitment that the first reply lists, and the reply is then refused. -/
def FalseOpening : Prop := (∀ N (J : Joint N) s d r (z : Tosses.State (J.plan ∅)) p y, z.com (s, p, r p) = some y →
    y.1 ≠ ((J.plan ∅).list s d p).1 → ∀ v ∈ (Tosses.host true (.read s d r) z).support, v.1 = none) ∧
  ∀ T N (J : Joint N) (E : Evaluator) (F : Primitives E) n (Q : Type) (R : Q → Type) (P : Parts T J F R) C (u : Front J) j i r x t names a e k,
    (∀ s d r, P.toss (.read s d r) = pure none) → (u.world.runs j)[i]? = some a → a.wait = some (some e, k) → Net.Opens e →
    Leaves (· = (none, u)) (moves n P C (.reply j i r x t names) u)
/-- True tags pass, if both parties of each pair hold one name and one digest. -/
def TrueTags : Prop := ∀ N (J : Joint N) (Q : Type) (R : Q → Type) C (f : Tag J → Key) (l : Seat N → Line J) (i : Seat N) e d x,
  (∀ j, (l j).names (Seat.party i) = (l i).names (Seat.party j)) → tested (Q := Q) (R := R) (fun z => pure (f z)) C (l i) i e d x
    (fun j => f (((l j).names (Seat.party i), min j i, max j i), e, j, i, d, x j)) = pure True
/-- The list in the first reply is read at the places where the three commitments were written. -/
def TruePlaces : Prop := ∀ N (J : Joint N) ns (a b c : Moulin.Engine.Piece × J.W) (r : Heard N) (d : Net.Digest N) j,
  r.aux j = [a, b, c].flatMap (fun y => [y.1.val, (J.enc.symm y.2).val]) →
  (J.plan ∅).list (ns, .one) (d ++ [r]) j = a ∧ (J.plan ∅).list (ns, .two) (d ++ [r]) j = b ∧ (J.plan ∅).list (ns, .three) (d ++ [r]) j = c
def Claims : Prop := Reached ∧ Opens ∧ TrueTags ∧ TruePlaces ∧ FalseTag ∧ FalseOpening
end Graupel.Adaptive.Keygen.Rounds.Control
