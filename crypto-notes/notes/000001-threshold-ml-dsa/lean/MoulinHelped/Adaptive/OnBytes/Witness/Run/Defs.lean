import MoulinHelped.Adaptive.OnBytes.Witness.Walk
import MoulinHelped.Adaptive.Witness.Three
import MoulinHelped.Witness.OnBytes.RunRound
import MoulinHelped.Witness.OnBytes.RunMachine
/-! # A key generation on bytes, carried from the static wire

The static witnesses walk the static wire over any machine below it. Here that machine is the lower part of the game with falls. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Witness (three)
open MoulinHelped.ByteMove.Run (Tri Sit)

/-- Three hosts with one place each, a KEM whose ciphertext holds its secret, all pairs, and 128 ciphertexts for a pair. -/
def kit : Kit three := ⟨MoulinHelped.ByteMove.Wit.plainKem, id, univ, 128⟩
def upField : MoulinHelped.Field Tri → Field three
  | .nonces => .nonces | .ciphertexts a b => .ciphertexts a b | .deal b => .deal b | .sum a f => .sum a f | .list f => .list f
  | .echo n a b f m => .echo n a b f m | .batched n x => .batched n x | .toCoordinator a f => .toCoordinator a f | .octets a => .octets a
  | .word n => .word n | .image n => .image n | .packed n => .packed n | .clear n => .clear n
/-- The session identifier of a link and the replies that it got. -/
abbrev Ghost := Option (SessionId three) × List (Broadcast three)
/-- A link of the static wire, with the new fields. -/
def upLink (l : MoulinHelped.Link Tri) (rid : Ghost) (wide : Option ℕ) : Link three :=
  ⟨l.party, MoulinHelped.Task.up (C := ∅) l.task, l.parts, l.runBelow, l.first, l.keys, l.nonce, l.sid, l.digest, l.ditherSalt, l.seeds, l.sent, l.runs, l.apart,
    l.n, l.start, l.attempts, l.live, l.taken, MoulinHelped.Message.up (C := ∅) l.last, l.audited, l.isOpen, l.picks, l.fast, l.masked, l.ctx,
    l.owed, l.extra, rid.1, wide, rid.2, ∅⟩
/-- A link of a key generation, whose seed of wide masks comes with reply 23. -/
def LinkRel (l : MoulinHelped.Link Tri) (l' : Link three) : Prop := l' = upLink l (l'.rid, l'.past) l'.wide ∧ l.task = .keygen 0 ∧ l.attempts = 0 ∧ (l.n < 23 → l'.wide = none)
/-- The two wires hold the same, and nobody has fallen. -/
structure Rel (w : MoulinHelped.Wires Tri) (w' : Wires three) : Prop where
  pk : w'.pk = w.pk
  links : List.Forall₂ LinkRel w.links w'.links
  committees : w'.committees = w.committees
  barred : w'.barred = w.barred
  stored : w'.stored = w.stored.map fun x => (x.1, x.2.1, x.2.2.1.up, x.2.2.2)
  fallen : w'.fallen = ∅
/-- The calls of the safe that the wire makes in a key generation, with their replies. j is the party that draws. -/
inductive SecRel (j : Sit) : (x : MoulinHelped.SecretCall Tri) → x.Reply → (x' : SecretCall three) → x'.Reply → Prop
  | ask f y : SecRel j (.ask f) y (.ask f) y | hash x y : SecRel j (.hash x) y (.hash x) y | source : SecRel j .source () (.source j) ()
  | nonce y : SecRel j .nonce y .nonce y | seed y : SecRel j .seed y .seed y | enc h y : SecRel j (.enc h) y (.enc h) y
  | pair h ct n a b y : SecRel j (.pair h ct n a b) y (.pair h ct n a b) y | run n a y : SecRel j (.run n a) y (.run n a) y
  | tag n a y : SecRel j (.tag n a) y (.tag n a) y | check n a τ y : SecRel j (.check n a τ) y (.check n a τ) y
variable {σ : Type} {o : MoulinHelped.Oracles} {h : Bytes → Dig}
/-- The machine L below the static wire acts as the machine act below the wire with falls. mover is the party that started last. -/
structure Tied (L : MoulinHelped.ByteMove.Run.Low σ o h) (act : (x : Vault three) → σ → x.Reply → σ → Prop) (mover : σ → Sit) : Prop where
  count : ∀ s y s', L.act .count s y s' → act .count s y s'
  look : ∀ s y s', L.act .look s y s' → s' = s ∧ act .look s (y.1.map (·.up), y.2.map fun x => (x.1, x.2.up)) s
  start : ∀ j s b s', L.act (.start j (.keygen 0)) s (.sent b) s' → act (.start j (.keygen 0)) s (.sent (MoulinHelped.Message.up (C := ∅) b)) s' ∧ mover s' = j
  sec : ∃ armed : σ → Prop, ∀ x u s y s' x' y' u', L.act (.sec x u) s y s' → SecRel (mover s) x y x' y' → (x matches .enc _ → armed s) →
    act (.sec x' u') s y' s' ∧ mover s' = mover s ∧ (armed s ∨ x matches .source → armed s')
  step : ∀ l r p s y s' rid wide, L.act (.step l r p) s y s' → l.task = .keygen 0 → l.n ≠ 23 → (l.n < 23 → wide = none) →
    act (.step (upLink l rid wide) (MoulinHelped.Broadcast.up (C := ∅) r) (MoulinHelped.Private.up (C := ∅) p)) s (MoulinHelped.Response.up (C := ∅) y) s'
  wide : ∀ l r p s y s' rid, L.act (.step l r p) s y s' → l.task = .keygen 0 → l.n = 23 → ∃ s₁ s₂ x, act (.sec (.source l.party)) s () s₁ ∧
    act (.sec .seed) s₁ x s₂ ∧ (∀ v, act .look s v s → act .look s₂ v s₂) ∧
    act (.step (upLink l rid (some x)) (MoulinHelped.Broadcast.up (C := ∅) r) (MoulinHelped.Private.up (C := ∅) p)) s₂ (MoulinHelped.Response.up (C := ∅) y) s'
/-- The moves of a key generation, on both wires. -/
inductive MoveRel : (x : MoulinHelped.ByteMove Tri) → x.Reply → (x' : ByteMove three) → x'.Reply → Prop
  | committee d y : MoveRel (.committee 0 d) (some y) (.committee 0 d) (some y)
  | start j c y : c.length = 64 → MoveRel (.start j (encode (MoulinHelped.ByteMove.Run.keyTask c))) (some y)
      (.start j (encode (MoulinHelped.ByteMove.Run.keyTask c))) (some y)
  | reply c a b y : MoveRel (.reply c a b) (some y) (.reply c a b) (some y)
/-- A move of the static wire over L is a move of the wire with falls over act. -/
def WiresTied : Prop := ∀ (σ : Type) (o : MoulinHelped.Oracles) (h : Bytes → Dig) (L : MoulinHelped.ByteMove.Run.Low σ o h) act mover, Tied L act mover →
  ∀ x y x' y' w s w₁ s₁ w', MoveRel x y x' y' → Rel w w' → L.Makes x (w, s) y (w₁, s₁) → ∃ w₁', MoulinHelped.Approvals.Path act (w'.answer kit x') s (y', w₁') s₁ ∧ Rel w₁ w₁'

/-- The states below the wire with falls. -/
abbrev Below := (Mid three).σ × (Lows kit).σ
/-- The steps with falls at a state of the static steps. -/
def standOf (z : MoulinHelped.GameState Tri) : Stand three := ⟨[], MoulinHelped.World.up (C := ∅) z.1, MoulinHelped.State.up (C := ∅) z.2, [], []⟩
/-- The lower part of the game with falls is such a machine, at a table that gives the streams T and the wide masks wd. -/
def Machine : Prop := ∀ (g : MoulinHelped.Oracles) (T : MoulinHelped.Table Tri) (rid : Dig) (wd : Sit → Vals), MoulinHelped.ByteMove.Run.Plain T →
  (∀ j, wd j ∈ (fixed g MoulinHelped.drawWideMask).support) →
  ∃ (σ : Type) (tab : Tab kit) (h : Bytes → Dig) (L : MoulinHelped.ByteMove.Run.Low σ g h) (act : (x : Vault three) → σ → x.Reply → σ → Prop) (mover : σ → Sit) (low : σ → Below),
    Fair kit tab ∧ oraTab kit tab = g ∧ (∀ parts, MoulinHelped.Approvals.hashOf h "rid" parts = List.ofFn rid) ∧ Tied L act mover ∧
    (∀ q m r m', act q m r m' → (r, low m') ∈ (fixed tab (Hop.raise (handler kit q (low m)))).support) ∧ (∀ m, (low m).1.2 = standOf (L.core m)) ∧
    (∃ pk m, (pk, (({ pk := pk }, (low m).1), (low m).2)) ∈ (fixed tab (Hop.raise ((Γ kit).first ()))).support ∧ MoulinHelped.ByteMove.Run.Keys pk ∧
      L.core m = .init ∧ 6 ≤ L.room m) ∧
    (∀ (l : MoulinHelped.Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → l.n ≤ 23 → (l.n = 2 → l.seeds = []) → l.sid.length = 64 →
      (y, z) ∈ (fixed g ((MoulinHelped.StepCall.reply e r { p with named := if l.n = 1 then MoulinHelped.ByteMove.Run.namedOf T l.party else fun _ => none } 0
        (if l.n = 23 ∧ l.task matches .keygen _ then wd l.party else 0)).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
    ∀ (l : MoulinHelped.Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((MoulinHelped.StepCall.next e r p).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
end MoulinHelped.Adaptive.OnBytes.Witness.Run
