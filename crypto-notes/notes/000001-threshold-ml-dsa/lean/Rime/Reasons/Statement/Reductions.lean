import Rime.Proof.Game.Down
import Rime.Reasons.Model.Game
/-! # Rime with reasons: the reductions

Between the game with reasons and the proof's inner game stands the game with the tell secrets. There a refused reply
or Recover shows what the inner game shows (Run.spill and unboxed of Rime.Model.Protocol). Reply 2 shows the root
value, the coins of the encapsulations, the seeds that the party deals and the opening of the pad on its images. Reply
3 shows the decapsulated keys. Reply 4 shows the root value, the seeds that the party dealt or got, and the values
from which the pair keys come. Recover shows the opened box, if Check and the mac pass. Reply 1, a reply for another
round and the steps of a session show nothing. No reason reads what reply 2 shows. The party's seed, its decapsulation
key, its identity signing key and rnd are never shown. down makes an adversary of the inner game from an adversary of
that game, and passes these values up. explain makes an adversary of that game from an adversary of the game with
reasons. It keeps the public values that reasons read, in a state of the game with zeros for all else, and computes
each reason from this state and the values shown, by calls of the oracles. forget drops the second part of each reply,
and move carries an adversary to the world in which the runs of another party are counted. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α D O : Type} {Rep : O → Type}

/-- What a failed step of a run shows in the inner game, and the bytes of the box at a failed Recover. -/
structure ShownValues where
  /-- At reply 2 the root, the coins of the encapsulations and the seeds that the party deals. At reply 3 the decapsulated
  keys. At reply 4 the root and the seeds that the party dealt or got. -/
  (keys : List Key)
  /-- At reply 2 the opening of the pad on the party's images, and else 0. -/
  (opening : Seed)
  /-- At reply 4 the values from which the pair keys come, one entry for each party, and else the empty list. -/
  (pairs : List Dig)
  /-- At Recover the opened box, if Check and the mac pass, and else no bytes. -/
  (box : Bytes)
/-- Nothing is shown. -/
def ShownValues.none : ShownValues := ⟨[], 0, [], []⟩
/-- The values in the inner game's message for a failed step, and nothing for any other message. -/
def shownBy : Option (Message (setting ρ W)) → ShownValues | some (.failed keys op ps) => ⟨keys, op, ps, []⟩ | _ => .none
/-- What a refused move shows. Only a reply to a run and Recover show values. -/
def shownAt : Move ρ W → Model.State ρ W → Y (signer ρ W) ShownValues
  | .deliver m r, s => do
    test s.description.isSome; let (j, a) ← need s.runs[m]?; let a ← need a; pure (shownBy (← attempt (a.spill j r)))
  | .recover j r, s => do let p ← need s.description; test (j ∉ W.C); pure ⟨[], 0, [], ← unboxed p (s.seed j) j r⟩
  | _, _ => failure
/-- The tell that shows these values. -/
def secrets (W : World ρ.n) : Tell ρ W ShownValues := ⟨.none, fun y s => (·.getD .none) <$> (shownAt y s).run⟩

/-- The answers Rep to oracle calls, and the reply with a second part of the type D to a move. -/
abbrev Upper (ρ : Row) (W : World ρ.n) (D : Type) (Rep : O → Type) := Two Rep (Told (ρ := ρ) (W := W) D)
/-- The move goes down as in Rime.Proof.Game.Down, and nothing is shown beside its reply. -/
def quietly (y : Move ρ W) (s : Links) : Below ρ W Rep (Told ShownValues y × Links) :=
  (fun r => ((r.1, .none), r.2)) <$> Model.relay y s
/-- How down answers a move. A reply to a run and Recover pass up the values that the inner game shows, and the other
moves show nothing. -/
def relay : (y : Move ρ W) → Links → Below ρ W Rep (Told ShownValues y × Links)
  | .deliver m r, s => (fun r : Option (Message (setting ρ W)) => ((r.bind seen, shownBy r), s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => ((r.1, ⟨[], 0, [], r.2⟩), s)) <$> send (.recover j r)
  | .name p, s => quietly (.name p) s
  | .start j, s => quietly (.start j) s
  | .ack j gid, s => quietly (.ack j gid) s
  | .request m y, s => quietly (.request m y) s
/-- The layer into the inner game. It passes the adversary's oracle calls on and makes none of its own. -/
def down (ρ : Row) (W : World ρ.n) (Rep : O → Type) : Layer (Keys ρ W) (Upper ρ W ShownValues Rep) (Output ρ W)
    (Keys ρ W) (Lower ρ W Rep) (Forgery (setting ρ W)) where
  σ := Links
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩
/-- The adversary in the world that counts the runs of the party h, on a face whose calls do not name the world. -/
def move (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W D Rep) (Output ρ W)) :
    Keys ρ (counting W h) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) D Rep) (Output ρ (counting W h)) := fun vk =>
  (fun f => ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => (fun r => (backReply h y r.1, r.2)) <$> call (Sum.inr (moveMove h y))
/-- An adversary of Rime.Model.Game, as an adversary of the game with a second part. It reads the first part of each reply
alone. -/
def forget (D : Type) {Φ : Face (signer ρ W)} (A : Model.Player Φ α) : Player Φ D α := fun vk => (A vk).via fun
  | .inl o => call (Sum.inl o)
  | .inr y => Prod.fst <$> call (Sum.inr y)

/-- The secrets of roundKeys, from what the failed step shows. -/
def keysFrom (d : ShownValues) (i : Party (setting ρ W)) : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (List Key)
  | .three .., .three .. => pure d.keys
  | .four .., .four _ => do
    let κ ← (others i).mapM fun j => H (.pairKey (d.pairs.getD j.val 0))
    pure (d.keys.getD 0 0 :: κ ++ (held i).map fun C => d.keys.getD (1 + (dealtBy i ++ (Rime.below i).flatMap (sent · i)).idxOf C) 0)
  | _, _ => pure []
/-- The reason of a refused move, from the values d that the game shows. -/
def whyFrom (d : ShownValues) : Move ρ W → Model.State ρ W → Y (signer ρ W) Why :=
  whyWith W.C (keysFrom d) fun _ _ _ => do test (d.box ≠ []); pure d.box
/-- The public values that reasons read of a run after the reply r, to which it answered m, with zeros for all else. -/
def after (p : Description (setting ρ W)) : Run (setting ρ W) → (r : Reply (setting ρ W)) → (m : Model.Message ρ W) → Y (signer ρ W) (Run (setting ρ W))
  | .one .., .one e, .two m => do pure (.two 0 0 (← view (← H (.description p)) 1 fun j => .one (e j)) e m)
  | .two _ _ vw₁ e₁ _, .two e, .three m _ => do
    let vw₂ ← view vw₁ 2 fun j => .two (e j).1; let x ← H (.rho vw₁ fun j => (e j).1.coin)
    pure (.three 0 0 vw₁ vw₂ e₁ x.1 x.2 0 m)
  | .three _ _ _ vw₂ _ rho sid .., .three e _, .four op => pure (.four 0 0 vw₂ 0 rho sid e 0 (fun _ => []) op)
  | _, _, _ => failure
/-- A process of party i under the group identifier gid, with zeros for all else. -/
def process (gid : Dig) (i : Fin ρ.n) : Group (setting ρ W) × Held (setting ρ W) := (⟨gid, 0, 0, 0, fun _ => none⟩, ⟨⟨i, 0, 0⟩, 0, 0⟩)
/-- Values of a Commit that hold nothing: zeros and no nonce. -/
def bare : Masked.Values ρ := ⟨0, fun _ => none, 0, 0, 0⟩
/-- The public values that reasons read of what a process of party i keeps after a request with the reply r. -/
def stored (i : Fin ρ.n) : (y : Masked.Req ρ W) → (r : Option y.Rep) → Store ρ W → Store ρ W
  | .offer, r, s => r.elim s fun hd => { s with offered := update s.offered hd true }
  | .commit hd _, r, s => let s' := { s with offered := update s.offered hd false }
    r.elim s' fun z => { s' with offered := update s'.offered z.2.2 true, committed := update s.committed hd (some bare) }
  | .reveal hd S cms _ ctx _, r, s => if i ∈ S.1 ∧ ctx.length < 256 then
      { s with committed := update s.committed hd none
               revealed := if r.isSome then update s.revealed hd (some (bare, ⟨S, [], 0, cms, 0⟩)) else s.revealed }
    else s
  | .sign hd _, _, s => { s with revealed := update s.revealed hd none }
/-- The state that explain keeps, after a move with the reply r. If track fails, this state stays as it is. -/
def track : (y : Move ρ W) → (r : y.Reply) → Model.State ρ W → Y (signer ρ W) (Model.State ρ W)
  | .name p, _, s => do
    test (s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j))
    pure { s with description := p }
  | .start j, r, s => do
    test (s.description.isSome ∧ j ∉ W.C)
    pure { s with runs := s.runs ++ [(j, r.bind fun | .one e => some (.one 0 0 e) | _ => none)] }
  | .deliver m y, r, s => do
    let p ← need s.description; let (j, a) ← need s.runs[m]?; let a ← need a
    pure { s with runs := s.runs.set m (j, ← attempt (need r >>= after p a y)) }
  | .recover j y, b, s => do
    let p ← need s.description; test b
    pure { s with processes := s.processes ++ [process (← H (.group (← H (.description p)) y.view (← H (.publicValues y.publicValues)))) j] }
  | .ack .., _, _ => failure
  | .request m y, r, s => do
    let (_, a) ← need s.processes[m]?; pure { s with kept := update s.kept m (stored a.i y r (s.kept m)) }
section
variable {Φ : Face (signer ρ W)} (read : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans)
/-- Code of the protocol, run by calls of the adversary's oracles. -/
def here (p : X (signer ρ W) α) : Prog (Φ.O ⊕ Move ρ W) (Replies Φ D) α := p.via fun z => (read z).via fun o => call (Sum.inl o)
/-- A call passes on. A move passes on too, and its reason and the next state follow from the reply. -/
def explains : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W →
    Prog (Φ.O ⊕ Move ρ W) (Replies Φ ShownValues) (Replies Φ (Option Why) y × Model.State ρ W)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr y, s => do
    let r : Told ShownValues y ← call (Sum.inr y)
    let w ← (if refuses y r.1 then here read (whyFrom r.2 y s).run else pure none)
    (fun s' => ((r.1, w), s'.getD s)) <$> here read (track y r.1 s).run
/-- The state before the first move. -/
def opened (vk : Keys ρ W) : Model.State ρ W := ⟨0, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
/-- The adversary of the game that shows secrets. -/
def explain (A : Player Φ (Option Why) α) : Player Φ ShownValues α := fun vk => Prod.fst <$> (A vk).serve (explains read) (opened vk)
end
/-- How an adversary on both hashes reads a point: a matrix from its 30 streams, and any other point at its string. -/
def readBoth {G : Setting} {T : Signer G} (C : Whole.Coding T) : (z : Ora T) → Prog (both C).O (both C).Rep z.Ans
  | .a rho => Wide.expandA (fun p => call (Sum.inl p)) rho
  | z => (fun o => C.reading (Whole.stream o) z) <$> call (Sum.inr (C.code z))
end Rime.Reasons
