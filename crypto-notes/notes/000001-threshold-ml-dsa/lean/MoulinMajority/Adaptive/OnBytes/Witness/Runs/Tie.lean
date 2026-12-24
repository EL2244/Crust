import MoulinMajority.Adaptive.OnBytes.Witness.Walk
import MoulinMajority.Adaptive.Witness.Three
import MoulinMajority.Proof.Approvals.Plan
/-! # Plain runs of the static wire, carried to the wire with falls

The static witnesses walk the static wire over any machine below it. Here that machine is the lower part of the game with falls. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {σ : Type}

/-- The static setup with no corrupt party. -/
abbrev S0 (G : Setup) : MoulinMajority.Setup := G.static ∅
abbrev upT (t : MoulinMajority.Task (S0 G)) : Task G := MoulinMajority.Task.up (G := G) (C := ∅) t
abbrev upM (b : MoulinMajority.Message (S0 G)) : Message G := MoulinMajority.Message.up (G := G) (C := ∅) b
abbrev upR (b : MoulinMajority.Response (S0 G)) : Response G := MoulinMajority.Response.up (G := G) (C := ∅) b
abbrev upB (b : MoulinMajority.Broadcast (S0 G)) : Broadcast G := MoulinMajority.Broadcast.up (G := G) (C := ∅) b
abbrev upP (b : MoulinMajority.Private (S0 G)) : Private G := MoulinMajority.Private.up (G := G) (C := ∅) b
def upField : MoulinMajority.Field (S0 G) → Field G
  | .nonces => .nonces | .ciphertexts a b => .ciphertexts a b | .deal b => .deal b | .sum a f => .sum a f | .list f => .list f
  | .echo n a b f m => .echo n a b f m | .batched n x => .batched n x | .toCoordinator a f => .toCoordinator a f | .octets a => .octets a
  | .word n => .word n | .image n => .image n | .packed n => .packed n | .clear n => .clear n
/-- A link of the static wire, with the two new fields. -/
def upLink (l : MoulinMajority.Link (S0 G)) (rid : Option (SessionId G)) (wide : Option ℕ) : Link G :=
  ⟨l.party, upT l.task, l.parts, l.runBelow, l.first, l.keys, l.nonce, l.sid, l.digest, l.ditherSalt, l.seeds, l.sent, l.runs, l.apart,
    l.n, l.start, l.attempts, l.live, l.taken, upM l.last, l.audited, l.isOpen, l.picks, rid, wide⟩
/-- A property of the parts of a link that no reply changes: party, task, parts, nonce and ciphertexts sent. -/
abbrev Keep (G : Setup) := Party G → MoulinMajority.Task (S0 G) → List Bytes → Bytes → (Party G → Bytes × ℕ) → Prop
/-- The seed of the wide masks comes with reply 23 of a key generation. -/
def WideOk (l : MoulinMajority.Link (S0 G)) (wide : Option ℕ) : Prop := wide = none ∨ l.task matches .keygen _ ∧ 23 ≤ l.n
def LinkRel (Q : Keep G) (l : MoulinMajority.Link (S0 G)) (l' : Link G) : Prop :=
  l' = upLink l l'.rid l'.wide ∧ l.task.slots = 0 ∧ WideOk l l'.wide ∧ Q l.party l.task l.parts l.nonce l.sent
/-- The two wires hold the same, and nobody has fallen. -/
structure Rel (Q : Keep G) (w : MoulinMajority.Wires (S0 G)) (w' : Wires G) : Prop where
  pk : w'.pk = w.pk
  links : List.Forall₂ (LinkRel Q) w.links w'.links
  committees : w'.committees = w.committees
  barred : w'.barred = w.barred
  stored : w'.stored = w.stored.map fun x => (x.1, x.2.1, x.2.2.1.up, x.2.2.2)
  fallen : w'.fallen = ∅
theorem Rel.keeps {Q : Keep G} {w w'} (r : Rel Q w w') : ∀ l ∈ w.links, Q l.party l.task l.parts l.nonce l.sent := by
  have := r.links
  generalize w.links = a at this; generalize w'.links = b at this
  induction this with
  | nil => nofun
  | cons x _ ih => exact List.forall_mem_cons.2 ⟨x.2.2.2, ih⟩
theorem Rel.change {Q Q' : Keep G} {w w'} (r : Rel Q w w') (h : ∀ l ∈ w.links, Q' l.party l.task l.parts l.nonce l.sent) : Rel Q' w w' := by
  refine ⟨r.pk, ?_, r.committees, r.barred, r.stored, r.fallen⟩
  have := r.links
  generalize w.links = a at this h; generalize w'.links = b at this
  induction this with
  | nil => exact .nil
  | cons x _ ih => exact .cons ⟨x.1, x.2.1, x.2.2.1, h _ List.mem_cons_self⟩ (ih fun l m => h l (List.mem_cons_of_mem _ m))
/-- The calls of the safe that the wire makes, with their replies. j is the party that draws. -/
inductive SecRel (j : Party G) : (x : MoulinMajority.SecretCall (S0 G)) → x.Reply → (x' : SecretCall G) → x'.Reply → Prop
  | ask f y : SecRel j (.ask f) y (.ask f) y | hash x y : SecRel j (.hash x) y (.hash x) y | source : SecRel j .source () (.source j) ()
  | nonce y : SecRel j .nonce y .nonce y | seed y : SecRel j .seed y .seed y | enc h y : SecRel j (.enc h) y (.enc h) y
  | pair h ct n a b y : SecRel j (.pair h ct n a b) y (.pair h ct n a b) y | run n a y : SecRel j (.run n a) y (.run n a) y
  | tag n a y : SecRel j (.tag n a) y (.tag n a) y | check n a τ y : SecRel j (.check n a τ) y (.check n a τ) y
  | commitHash n b a y : SecRel j (.commitHash n b a) y (.commitHash n b a) y
abbrev ActS (G : Setup) (σ : Type) := (x : MoulinMajority.Vault (S0 G)) → σ → x.Reply → σ → Prop
abbrev ActA (G : Setup) (σ : Type) := (x : Vault G) → σ → x.Reply → σ → Prop
/-- The calls of the safe carry over. armed: the source has an owner. just: the source was called last, so the next nonce meets Fr. -/
def Secs (a : ActS G σ) (a' : ActA G σ) (mover : σ → Party G) (kind : σ → ℕ) (Fr : ℕ → Bytes → Prop) (armed just : σ → Prop) : Prop :=
  (∀ x u s y s' x' y' u', a (.sec x u) s y s' → SecRel (mover s) x y x' y' → (x matches .enc _ → armed s) →
    a' (.sec x' u') s y' s' ∧ mover s' = mover s ∧ kind s' = kind s ∧ (armed s ∨ x matches .source → armed s') ∧ (x matches .source → just s')) ∧
  ∀ u s (y : Bytes) s', a (.sec .nonce u) s y s' → just s → Fr (kind s) y
/-- The machine a below the static wire acts as the machine a' below the wire with falls. mover is the party that started last, and kind a number
that starts and calls of the safe keep. -/
structure Tied (a : ActS G σ) (a' : ActA G σ) (mover : σ → Party G) (kind : σ → ℕ) (Fr : ℕ → Bytes → Prop) : Prop where
  ora : ∀ z s y s', a (.ora z) s y s' → s' = s ∧ a' (.ora z) s y s
  count : ∀ s y s', a .count s y s' → s' = s ∧ a' .count s y s
  look : ∀ s y s', a .look s y s' → s' = s ∧ a' .look s (y.1.map (·.up), y.2.map fun x => (x.1, x.2.up)) s
  start : ∀ j t s b s', a (.start j t) s (.sent b) s' → a' (.start j (upT t)) s (.sent (upM b)) s' ∧ mover s' = j ∧ kind s' = kind s
  sign : ∀ e ts m s b s', a (.sign e ts m) s (.sent b) s' → a' (.sign e ts m) s (.sent (upM b)) s'
  audit : ∀ l b s y s' rid wide, a (.audit l b) s y s' → a' (.audit (upLink l rid wide) (upM b)) s y s'
  sec : ∃ armed just, Secs a a' mover kind Fr armed just
  step : ∀ l r p s y s' rid wide, a (.step l r p) s y s' → ¬ (l.n = 23 ∧ l.task matches .keygen _) → WideOk l wide →
    a' (.step (upLink l rid wide) (upB r) (upP p)) s (upR y) s'
  wide : ∀ l r p s y s' rid, a (.step l r p) s y s' → l.n = 23 → l.task matches .keygen _ → ∃ s₁ s₂ x, a' (.sec (.source l.party)) s () s₁ ∧
    a' (.sec .seed) s₁ x s₂ ∧ (∀ v, a' .look s v s → a' .look s₂ v s₂) ∧ a' (.step (upLink l rid (some x)) (upB r) (upP p)) s₂ (upR y) s'
/-- The byte that names the kind of a plain task. -/
def kindByte : MoulinMajority.Task (S0 G) → Fin 256 | .keygen _ => 1 | .batch .. => 2 | .reshare .. => 3
/-- The moves of plain runs, on both wires. A first reply of a resharing hands on the ciphertexts as they were sent. -/
inductive MoveRel (Q : Keep G) (Fr : Bytes → Prop) (w : MoulinMajority.Wires (S0 G)) : (x : MoulinMajority.ByteMove (S0 G)) → x.Reply → (x' : ByteMove G) → x'.Reply → Prop
  | committee ρ d y : MoveRel Q Fr w (.committee ρ d) (some y) (.committee ρ d) (some y)
  | start j d y : (∀ parts, decodeParts d = some parts → parts.getD 1 [] ≠ [4] ∧
      ∀ t ν sent, parts.getD 1 [] = [kindByte t] → (t.attempts = 0 → Fr ν) → Q j t parts ν sent) → MoveRel Q Fr w (.start j d) (some y) (.start j d) (some y)
  | reply c a b y : (∀ l x, w.links[c]? = some l → l.n = 0 → l.task.receivers ≠ ∅ → l.cut a b = some x →
      ∀ z ∈ x.ps, ∃ b' ∈ x.peerLink w z.1.2, b'.parts = l.parts ∧ (b'.sent l.party).1 = z.2) → MoveRel Q Fr w (.reply c a b) (some y) (.reply c a b) (some y)
  | sign c d y : MoveRel Q Fr w (.sign c d) (some y) (.sign c d) (some y)
/-- A move of the static wire over a is a move of the wire with falls over a'. -/
def WiresTied : Prop := ∀ (G : Setup) (σ : Type) (a : ActS G σ) (a' : ActA G σ) mover kind Fr, Tied a a' mover kind Fr →
  ∀ (K : Kem) m pairs r Q x y x' y' w s w₁ s₁ w', MoveRel Q (Fr (kind s)) w x y x' y' → Rel Q w w' →
    MoulinMajority.Approvals.Path a (w.answer ⟨K, id, m⟩ x) s (y, w₁) s₁ →
    ∃ w₁', MoulinMajority.Approvals.Path a' (w'.answer ⟨K, id, pairs, r⟩ x') s (y', w₁') s₁ ∧ Rel Q w₁ w₁' ∧ (x matches .start .. → kind s₁ = kind s)
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
