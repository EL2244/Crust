import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Witness.OnBytes.Spec
/-! # Witnesses and controls for the combined claim

The premises can be met, rare answers occur and fail to occur, each part of the event can make it true alone, and one
run makes a key and ends with a true finding while the event is false. With the rule on restarts or the protection of
the coordinator's links switched off, an adversary makes the event true. The states for single parts are built by
hand. -/
open Common.Hop MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteBlame (Account)

/-- A kit meets the premises at each count of messages up to 2^72. Its KEM never fails and rarely repeats a ciphertext.
Committee 0 has threshold 3, three parties and one corrupt party. -/
def Kits : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ (∀ M ≤ 2 ^ 72, Caps k M) ∧ k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256 ∧
  G.n = 3 ∧ G.members 0 = univ ∧ G.threshold 0 = 3 ∧ #(G.members 0 ∩ G.corrupt) = 1
/-- For each count m of hosts up to 2^20 and each r, a setup and a kit meet the premises at the largest stated caps, have
exactly m hosts, and give each valid shape to r or more committees. -/
def Composed : Prop := ∀ m r : ℕ, m ≤ 2 ^ 20 → ∃ (G : Setup) (k : Kit G) (e : Fin m → Party G), k.Ok ∧ (∀ M ≤ 2 ^ 72, Caps k M) ∧
  (G.maxRuns, G.maxBatches, G.maxAttempts, G.maxKeys, G.maxReshares, k.m) = (2 ^ 64, 2 ^ 64, 2 ^ 60, 2 ^ 23, 2 ^ 22, 2 ^ 39) ∧ Injective e ∧ (∀ h, k.host h = h ↔ h ∈ Set.range e) ∧
  ∀ x : ByteMove.Wit.Shape m, x.Fit → ∃ S : Finset ℕ, r ≤ #S ∧ ∀ ρ ∈ S, ByteMove.Wit.Shaped k e ρ x

/-- SampleInBall runs out on some answers and not on others. -/
def ShortBoth : Prop := (∃ o, Short o) ∧ ∃ o, ¬ Short o
/-- A draw runs out on some streams and not on others. -/
def SpentBoth : Prop := (∃ u, Spent u) ∧ ∃ u, ¬ Spent u
/-- The rare answers are the short ones at each point of H, and the spent ones at each point of G and of the PRF. -/
def Reads : Prop := ∀ (G : Setup) (k : Kit G) (level : ℕ),
  (∀ y (o : Out), Odd k level (Sum.inl (Sum.inr (Sum.inr (Ora.h y)))) o ↔ Short o) ∧
  (∀ l y (u : Stream), Odd k level (Sum.inr (Sum.inl (Fun.g l y))) u ↔ Spent u) ∧
  ∀ key l y (u : Stream), Odd k level (Sum.inr (Sum.inl (Fun.prf key l y))) u ↔ Spent u

/-- A move of the adversary on a link of the coordinator gets no reply and changes nothing. -/
def Refused : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type} (g : Option Bytes → Prog (Play G) Play.Reply α)
  (h : CoordinatorProg G (β × List ℕ)) (s : Log G) (c : ℕ), c ∈ links h →
  (∀ a b, meet k (.ask (.inl (.inr (.reply c a b))) g) h s = meet k (g none) h s) ∧
  meet k (.ask (.inl (.inr (.abort c))) g) h s = meet k (g none) h s ∧
  ∀ d, meet k (.ask (.inl (.inr (.sign c d))) g) h s = meet k (g none) h s
/-- Each other move goes to the layer as it is, and the log notes its reply. -/
def Passed : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type} (x : Call G) (g : Reply x → Prog (Play G) Play.Reply α)
  (h : CoordinatorProg G (β × List ℕ)) (s : Log G), (∀ z, x = .inr z → ¬ Holds (links h) z) →
  meet k (.ask (.inl x) g) h s = .ask x fun y => meet k (g y) h (s.after k x y)
/-- A restart of a host marks each link at a party of that host. -/
def Marks : Prop := ∀ (G : Setup) (k : Kit G) (s : Log G) (hs : Party G) (y : Option Unit) (c : ℕ) (j : Party G),
  s.parties[c]? = some j → k.host j = hs → c ∈ (s.after k (.inl (.restart hs)) y).dead
/-- The coordinator's next move on a marked link counts the link's party as cut off, whatever the reply. -/
def Cuts : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type} (f : CoordinatorProg G β → Log G → Prog (Call G) Reply α)
  (x : ByteMove G) (g : ByteMove.Reply x → CoordinatorProg G β) (s : Log G) (c : ℕ) (j : Party G), c ∈ s.dead → s.parties[c]? = some j →
  Holds [c] x → ∃ t : ByteMove.Reply x → Log G, (∀ y, j ∈ (t y).cut ∧ s.cut ⊆ (t y).cut) ∧
    upTo k f (.ask (.inl x) g) s = .ask (.inr x) fun y => upTo k f (g y) (t y)
/-- When the coordinator asks the cheaters, the parties that were cut off count as missing the deadline. -/
def Hands : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type} (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (Play G) Play.Reply α)
  (q : Question G) (f : ByteBlame.CorruptReply G → CoordinatorProg G (β × List ℕ)) (s : Log G),
  meet k (.ask (.inr a) g) (.ask (.inr (some q)) f) s =
    upTo k (fun h s => meet k (g (asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
/-- There is no account until the coordinator ends. -/
def Unended : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type} (a : α) (h : CoordinatorProg G (β × List ℕ)) (s : Log G),
  ((∀ y, h ≠ .ret y) → meet k (.ret a) h s = .ret (a, none, s.odd)) ∧ ∀ y : β × List ℕ, meet k (.ret a) (.ret y) s = .ret (a, some y.1, s.odd)

variable {G : Setup}
/-- A table of the oracles of the steps. -/
abbrev Oracles := (z : Ora) → z.Ans
/-- The five parts of the event, in order: the named output wins, key consistency is broken, the disks are wrong, an
approval is missing, and the coordinator's account is wrong. -/
def parts (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : X (List Bool) := do
  let named ← o.1.2.1.elim (pure false) fun y => ends (BlameFails level) y s
  let w ← outputWins o.2.1 o.2.2 s o.1.1
  let b ← inconsistent () s
  pure [w, b, decide (SharesMisfiled o.2.2 s), decide (RunUnapproved o.2.2 s), named]
/-- The event is the union of these parts. -/
def Split : Prop := ∀ (G : Setup) (level : ℕ) (o : LayerOutput G (End G)) (s : State G),
  lost level o s = (fun l : List Bool => l.any id) <$> parts level o s
/-- The list of five bits with true at place i alone. -/
def only (i : ℕ) : List Bool := (List.range 5).map fun j => decide (j = i)
/-- At the table g, part i alone holds, and the event holds. -/
def AloneAt (level : ℕ) (g : Oracles) (o : LayerOutput G (End G)) (s : State G) (i : ℕ) : Prop :=
  fixed g (parts level o s) = PMF.pure (only i) ∧ fixed g (lost level o s) = PMF.pure true
/-- Each part can hold alone. -/
def Alone : Prop := ∀ i < 5, ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G), G.Ok ∧ AloneAt 1 g o s i
/-- The four kinds of win, by number. -/
def kindOf : Win → ℕ | .forged .. => 0 | .key .. => 1 | .shareModP .. => 2 | .shareModQ .. => 3
/-- Each kind of win can make the verdict true, with no other part. -/
def Kinds : Prop := ∀ w < 4, ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G) (x : Win), G.Ok ∧ o.1.1 = .inl x ∧
  kindOf x = w ∧ fixed g (adversaryWins false x s) = PMF.pure true ∧ AloneAt 0 g o s 0
/-- A forgery can win on an unsigned message and not against approvals, and the other way round. -/
def Forged : Prop := ∀ b : Bool, ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G) (no : ℕ) (m : Bytes) (σ : Sig),
  G.Ok ∧ o.1.1 = .inl (.forged no m σ) ∧ fixed g (adversaryWins false (.forged no m σ) s) = PMF.pure b ∧
  fixed g (unapproved ((no, m, σ), o.2.1, o.2.2) s) = PMF.pure (!b) ∧ AloneAt 0 g o s 0
/-- Each of the two events on certificates can hold alone. -/
def Files : Prop := ∀ b : Bool, ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G), G.Ok ∧
  (if b then ∃ x, o.1.1 = .inr (.inl x) else ∃ x, o.1.1 = .inr (.inr x)) ∧ AloneAt 0 g o s 0
/-- The six cases in which the coordinator's account is wrong, in order and without the levels. -/
def misled : RunSummary G → ℕ → Prop
  | (key, p, l, missed), i => let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
    match i with
    | 0 => ∃ i ∈ p.blamed, i ∉ G.corrupt
    | 1 => ∃ e ∈ p.disputes, Disjoint e G.corrupt
    | 2 => ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
    | 3 => (G.members key.committee).Nonempty ∧ K.card ≤ e ∧ maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty)
    | 4 => (G.members key.committee).Nonempty ∧ K.card ≤ e ∧ ∃ z, (p.pick key.committee z).2 = none
    | _ => ∃ x ∈ l, ¬ x.2.Nonempty
/-- The first five cases count from level 1 on, and the sixth from level 2 on. -/
def MisledSplit : Prop := ∀ (G : Setup) (level : ℕ) (y : RunSummary G),
  BlameFails level y ↔ (1 ≤ level ∧ ∃ i < 5, misled y i) ∨ (2 ≤ level ∧ misled y 5)
/-- Each case can hold alone and then makes the event true at its level. The sixth case does not at level 1. -/
def Tales : Prop := ∀ i < 6, ∃ (G : Setup) (g : Oracles) (o : LayerOutput G (End G)) (s : State G) (y : Account G), G.Ok ∧
  o.1.2.1 = some y ∧ (∀ j < 6, misled y.1 j ↔ j = i) ∧ AloneAt (if i = 5 then 2 else 1) g o s 4 ∧
  (i = 5 → fixed g (lost 1 o s) = PMF.pure false)
/-- At the table g, the last step of Γ answers b on the output o at the state σ. -/
def Says {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (o : α) (σ : Γ.σ) (b : Bool) : Prop :=
  fixed g (raise (Γ.last o σ)) = PMF.pure b
/-- The test on pair keys and names can alone make the verdict true. -/
def Tied : Prop := ∃ (G : Setup) (k : Kit G) (g : (z : (game k 0).Z) → (game k 0).V z) (o : LayerOutput G (End G)) (σ : (game k 0).σ),
  k.Ok ∧ Says (onBytes k (lost 0)) g o σ false ∧ Says (game k 0) g o σ true
/-- A rare answer that the coordinator met can alone make the verdict true. -/
def CoordinatorOdd : Prop := ∃ (G : Setup) (k : Kit G) (g : (z : (whole k 0).Z) → (whole k 0).V z) (o : End G) (σ : (whole k 0).σ), k.Ok ∧
  o.2.2 = true ∧ Says (whole k 0) g o σ true ∧ Says (whole k 0) g (o.1, o.2.1, false) σ false
/-- A rare answer to an honest party can alone make the verdict true. -/
def LogOdd : Prop := ∃ (G : Setup) (k : Kit G) (g : (z : (whole k 0).Z) → (whole k 0).V z) (o : End G) (σ : (whole k 0).σ), k.Ok ∧
  o.2.2 = false ∧ Says (whole k 0) g o σ true ∧ Says (whole k 0) g o (σ.1, []) false

/-- At the table g, the game Γ starts, serves the adversary A, and reaches the state σ with the output a. -/
def Runs {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (A : I → Prog Q R α) (a : α) (σ : Γ.σ) : Prop :=
  ∃ i s₀, (i, s₀) ∈ (fixed g (raise (Γ.first ()))).support ∧ (a, σ) ∈ (fixed g (raise ((A i).serve Γ.host s₀))).support
/-- The state of the steps inside a state of the whole game. -/
def steps (k : Kit G) {level : ℕ} (σ : (whole k level).σ) : State G := σ.1.2.1.2.2.2
/-- A run stores the coordinator's key, and the coordinator ends with a sound finding that names a silent party, while the
verdict at level 2 is false. -/
def Through : Prop := ∃ (G : Setup) (k : Kit G) (n : ℕ) (A : CombinedAdversary G) (g : (z : (whole k 2).Z) → (whole k 2).V z) (o : End G)
  (σ : (whole k 2).σ) (y : Account G), k.Ok ∧ Runs (whole k 2) g (met k n A) o σ ∧ o.2.1 = some y ∧
  (∃ r ∈ (steps k σ).stored, r.2.1 = y.1.1) ∧ (∃ x ∈ y.1.2.2.1, x.2.silent ≠ [] ∧ x.2.Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1) ∧
  Says (whole k 2) g o σ false

variable (k : Kit G) {α β : Type}
/-- A copy of the coordinator's run, with the rule on restarts only if rule is set. -/
def upToC (rule : Bool) (f : CoordinatorProg G β → Log G → Prog (Call G) Reply α) :
    CoordinatorProg G β → Log G → Prog (Call G) Reply α
  | .draw p g, s => .draw p fun b => upToC rule f (g b) s
  | .ask (.inl x) g, s => .ask (.inr x) fun y => upToC rule f (g y)
      { s.after k (.inr x) y with
        cut := if rule then s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j else s.cut
        odd := s.odd || decide (Rare x y) }
  | .ask (.inr none) g, s => upToC rule f (g s.parties.length) s
  | p, s => f p s
/-- A copy of meet, with the rule on restarts only if rule is set, and the refusal of moves on the coordinator's links
only if refuse is set. -/
def meetC (rule refuse : Bool) : Prog (Play G) Play.Reply α → CoordinatorProg G (β × List ℕ) → Log G →
    Prog (Call G) Reply (α × Option β × Bool)
  | .ret a, h, s => .ret (a, (match h with | .ret y => some y.1 | _ => none), s.odd)
  | .draw p g, h, s => .draw p fun b => meetC rule refuse (g b) h s
  | .ask (.inr a) g, .ask (.inr (some _)) f, s =>
      upToC k rule (fun h s => meetC rule refuse (g (asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
  | .ask (.inr _) g, h, s => meetC rule refuse (g none) h s
  | .ask (.inl x) g, h, s =>
    let go := Prog.ask x fun y => meetC rule refuse (g y) h (s.after k x y)
    match x, g, go with
    | .inr z@(.reply ..), g, go | .inr z@(.abort _), g, go | .inr z@(.sign ..), g, go =>
        if refuse ∧ Holds (links h) z then meetC rule refuse (g none) h s else go
    | _, _, go => go
/-- With both flags set, the copy is meet. -/
def Copies : Prop := ∀ (G : Setup) (k : Kit G) {α β : Type}, meetC (α := α) (β := β) k true true = meet k
/-- The adversary with an honest coordinator, under that copy. -/
abbrev metC (rule refuse : Bool) (n : ℕ) (A : CombinedAdversary G) := fun pk => meetC k rule refuse (A pk) (coordinator n) {}
/-- The program makes no draw on any path. -/
def Drawless {Q γ : Type} {R : Q → Type} : Prog Q R γ → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ f => ∀ y, Drawless (f y)
/-- With one rule dropped, an adversary that makes no draw reaches a state at which the verdict is true at level 1 and
false at level 0. With both rules, the same adversary at the same table ends with a false verdict at level 1. -/
def Control (rule refuse : Bool) : Prop := ∃ (G : Setup) (k : Kit G) (n : ℕ) (A : CombinedAdversary G) (g : (z : (whole k 1).Z) → (whole k 1).V z)
  (o : End G) (σ : (whole k 1).σ), k.Ok ∧ (∀ pk, Drawless (A pk)) ∧ Runs (whole k 1) g (metC k rule refuse n A) o σ ∧
  o.2.1 ≠ none ∧ Says (whole k 1) g o σ true ∧ Says (whole k 0) g o σ false ∧
  ∃ o' σ', o'.1 = o.1 ∧ o'.2.2 = o.2.2 ∧ o'.2.1 ≠ none ∧ (refuse = true → σ' = σ) ∧
    Runs (whole k 1) g (met k n A) o' σ' ∧ Says (whole k 1) g o' σ' false
/-- Each of the two rules is needed. -/
def Controls : Prop := Copies ∧ Control false true ∧ Control true false

/-- The calls of a run so far, each with its reply. -/
abbrev Calls (G : Setup) := List (Σ x : Call G, Reply x)
/-- A responder answers each call from the calls before it. -/
abbrev Responder (G : Setup) := (h : Calls G) → (x : Call G) → Reply x
/-- The program, answered by R after the calls h, ends with a and makes no draw on the way. -/
def Answered {γ : Type} (R : Responder G) : Prog (Call G) Reply γ → Calls G → γ → Prop
  | .ret b, _, a => a = b
  | .draw .., _, _ => False
  | .ask x f, h, a => Answered R (f (R h x)) (h ++ [⟨x, R h x⟩]) a
/-- The log that meet keeps of the calls h. -/
def logOf (h : Calls G) : Log G := h.foldl (fun s y => s.after k y.1 y.2) {}
/-- The responder refuses a reply on a link exactly when an earlier abort ended the link or the party's host restarted. -/
def Ends (R : Responder G) : Prop := ∀ (h : Calls G) (c : ℕ) (a b : Bytes), (R h (.inr (.reply c a b)) : Option Bytes) = none ↔
  (∃ y : Bytes, (⟨.inr (.abort c), (some y : Option Bytes)⟩ : Σ x : Call G, Reply x) ∈ h) ∨ c ∈ (logOf k h).dead
/-- At one such responder, the adversary ends with a wrong account at level 1 if one rule is dropped, and with a right one
under both rules. -/
def ControlAt (rule refuse : Bool) : Prop := ∃ (G : Setup) (k : Kit G) (n : ℕ) (A : CombinedAdversary G) (pk : Party G → Bytes)
  (R : Responder G) (o o' : Aim × Option (Account G) × Bool) (y y' : Account G), G.Ok ∧ k.Ok ∧ (∀ pk, Drawless (A pk)) ∧ Ends k R ∧
  Answered R (metC k rule refuse n A pk) [] o ∧ o.2.1 = some y ∧ BlameFails 1 y.1 ∧
  Answered R (met k n A pk) [] o' ∧ o'.2.1 = some y' ∧ ¬ BlameFails 1 y'.1
/-- Both controls at a responder. -/
def ControlsAt : Prop := ControlAt false true ∧ ControlAt true false

/-- The premises can be met. -/
def Premises : Prop := Kits ∧ Composed ∧ ShortBoth ∧ SpentBoth ∧ Reads
/-- How the adversary and the coordinator run side by side. -/
def Beside : Prop := Refused ∧ Passed ∧ Marks ∧ Cuts ∧ Hands ∧ Unended
/-- Each part of the event matters. -/
def Parts : Prop := Split ∧ Alone ∧ Kinds ∧ Forged ∧ Files ∧ MisledSplit ∧ Tales ∧ Tied ∧ CoordinatorOdd ∧ LogOdd
/-- All witnesses and controls of the combined game. -/
def All : Prop := Premises ∧ Beside ∧ Parts ∧ Through ∧ Controls ∧ ControlsAt
end MoulinMajority.OnBytes.Witness
