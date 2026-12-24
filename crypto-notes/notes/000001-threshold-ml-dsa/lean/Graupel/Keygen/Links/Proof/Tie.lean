import Graupel.Keygen.Links.Proof.Plan
/-! # The relation between the last store and the simulator in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open Whole.Order (Takes)
open Graupel.Release (Entry)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-! ## Signing reads no key of a place outside the committee -/
/-- The state with 0 at these places. -/
def trim (g : Config (scheme F T N)) : Config (scheme F T N) := ⟨g.log, fun i => let s : State E := g.state i
  ({ s with secrets := { s.secrets with keys := fun j => if j.val < N then s.secrets.keys j else 0 } } : State E), g.shared⟩
/-- There is a property of states, which holds at the start and after a store, under which signing commutes with trim. -/
def Spare : Prop := ∀ T N (C : Finset Party) (E : Evaluator) (F : Primitives E), ∃ Within : Config (scheme F T N) → Prop,
  Within (firstConfig T N C F) ∧ trim T N F (firstConfig T N C F) = firstConfig T N C F ∧
  (∀ g i (p : Secrets), Within g → p.id = i → p.N = N →
    Within ⟨{ g.log with pub := p.table }, update g.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩) ∧
  ∀ g, Within g → (∀ x : Move (scheme F T N), (∀ i r y, x = .step i r y → i.val < N) →
      (model F T N).answer x (trim T N F g) = (fun r => (r.1, trim T N F r.2)) <$> (model F T N).answer x g ∧
      Leaves (fun r => Within r.2) ((model F T N).answer x g) ∧ ∀ y, entries T N F (trim T N F g) x y = entries T N F g x y) ∧
    ∀ l f, Graupel.Release.goal F T N l f (trim T N F g) = Graupel.Release.goal F T N l f g

/-! ## The two hosts -/
abbrev Left := (Bool × Floor Λ T N F) × Answers × Mid Λ
abbrev Right := (Desk Λ × Bool × Whole.Run × Config (scheme F T N) × List Entry) × Answers
def left (v : Early) : Hosting (Tamper.Named (Call.Ans Λ T N F) Names) (Left (Λ := Λ) T N F) :=
  under (both (ro dist) (Mid.answer N C v)) (upper Λ T N C loads F)
def right : Hosting (Tamper.Named (Call.Ans Λ T N F) Names) (Right (Λ := Λ) T N F) := under (ro dist) fun x s =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simulated T N C F x s.1).serve ((host T N C loads F).ideal N C) s.2

/-! ## The relation -/
/-- The history l leads to the view in which a party sends in round ι. -/
inductive Views (o : Answers) : List (Λ.Past ⊕ Part) → ℕ → View → Prop
  | start (past : List Λ.Past) : Views o (past.map .inl) 23 .start
  | next {l ι w p w'} : Views o l ι w → Takes o w ι (p.reply 0 0 0 0 0) w' → Views o (.inr p :: l) (ι + 1) w'
def Tools.Hist.back (h : Λ.Hist) : Λ.Hist := (h.1, h.2.tail)
/-- The simulator keeps no record of the pads of check shares. -/
def Tables.bare (t : Tables Λ) : Tables Λ := { t with said := update t.said 31 fun _ => none }
/-- The values κ that the simulator names for the list L, which ends the history h. -/
def Tables.Commits (t : Tables Λ) (h : Λ.Hist) (L : Party → Vow) (κ : Party → Moulin.F) : Prop := ∀ c, if c ∈ C ∧ c.val < N then
    ∃ p, t.pads (Λ.sid h.1, c, (L c).1) = some p ∧
      κ c = (partialInv shareBits ((L c).2 - p)).getD 0 + ∑ j ∈ honest N C, (t.side j 31 h.back c).2.2.2
  else κ c = 0
/-- All that is added to the points of honest dealers at party i, for the history h after round 23 and the sealed points that came. -/
def Tables.added (t : Tables Λ) (i : Party) (h : Λ.Hist) (sealed : Party → Point) : Point :=
  ∑ j with j.val < T ∧ j ≠ i, if i ∈ follows T N j then (if j ∈ C then (t.known i j (j, i, .point h.1 h)).2.1 else 0)
    else sealed j - if j ∈ C then (t.known i j (j, i, .encrypt h.1 h)).2.1 else t.sealed j i
/-- The stream that i reads with an honest peer j. -/
def Tables.at (t : Tables Λ) (i j : Party) (x : Input Λ.Name Λ.Hist) : Λ.Paired Λ.Name Λ.Hist := ((t.names i j, min i j, max i j), x)
/-- The rounds whose messages are padded, and the round in which the value under the pads of a round is fixed. -/
def PadRound (ι : ℕ) : Prop := ι = 23 ∨ 25 ≤ ι ∧ ι ≤ 29
def slot (ι : ℕ) : ℕ := if ι = 31 then 30 else ι
/-- The public part of a party, and the public parts that the simulator keeps. -/
def Seat.face (a : Seat Λ) : Seat Λ := { a with held := 0, draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := 0 }
def Faces (a b : Party → Seat Λ) : Prop :=
  ∀ j, (b j).round = (a j).round ∧ (b j).hist.1 = (a j).hist.1 ∧ ((a j).round ≠ 0 → b j = (a j).face)
variable (Λ) in
/-- The oracles, the parties and the store of the real game, the ideal run, and the history log j ι on which j sent in round ι. -/
structure World where (o : Answers) (a : Party → Seat Λ) (m : Mid Λ) (s : Whole.Run) (log : Party → ℕ → Option Λ.Hist)
namespace World
variable (v : Early) (W : World Λ)
/-- What holds once j has sent in round ι on the history h. -/
structure Sent (j : Party) (ι : ℕ) (h : Λ.Hist) : Prop where
  mem : j ∈ honest N C
  range : 23 ≤ ι ∧ ι ≤ 31
  round : (W.a j).round = 0 ∨ ι ≤ (W.a j).round
  name : h.1 = (W.a j).hist.1
  back : 23 < ι → W.log j (ι - 1) = some h.back
  view : ∃ w, Views W.o h.2 ι w ∧ (ι ≠ 31 → W.s.sent j ι = some w) ∧
    (ι = 31 → ∃ κ, W.m.t.Commits N C h (W.a j).vows κ ∧ W.s.sent j 31 = some { w with commits := κ })
  pad : PadRound ι → W.m.fixed ι j = (W.s.sent j ι).map (W.s.share T j · ι) ∧ W.m.t.said ι j = some (W.m.t.names j, h) ∧
    ∃ y, W.m.shown ι j = some y ∧ (W.s.pads j ι = y ∨ ∀ k ∈ honest N C, (W.log k ι).isSome)
  deal : ι = 24 → (W.a j).dealt = h ∧ (∀ c ∈ C, W.s.named j c = (W.m.t.known j c (j, c, .point h.1 h)).2.1) ∧
    (j.val < T → ∀ k ∈ (honest N C).erase j,
      if k ∈ follows T N j then W.m.read (.inl (W.m.t.at j k (j, k, .point h.1 h))) = some (v (.stream j k))
      else W.m.read (.inl (W.m.t.at j k (j, k, .encrypt h.1 h))) = some (less (W.s.dealing T N C j k) (v (.sealed j k))))
  extra : ι = 25 → W.s.extra j = W.m.t.added T N C j (W.a j).dealt (W.a j).sealed
  weights : ι = 29 → ∀ k ∈ honest N C, W.log k 28 = some h.back ∧ (k ≠ j → W.m.t.names k j = W.m.t.names j k)
  vow : ι = 30 → W.m.fixed 31 j = (W.s.sent j 30).map (W.s.share T j · 31) ∧ W.m.t.said 31 j = some (W.m.t.names j, h) ∧
    (W.m.more 31 j = 0 ∨ ∃ k ∈ honest N C, ∃ h' ∈ W.log k 30, h' ≠ h)
  opening : ι = 31 → h.2.head? = some (.inr (.vows (W.a j).vows)) ∧
    (∀ k ∈ honest N C, W.log k 30 = some h.back ∧ (W.a j).vows k = (W.a k).vow) ∧ W.m.shown 31 j = some (W.s.pads j 31) ∧
    W.m.t.com (Λ.sid h.1, j, (W.a j).opening) =
      some ((W.a j).vow.1, (W.a j).vow.2 - shareBits (W.s.pads j 31 + W.m.t.sides N C j 31 h.back).2.2.2)
/-- Party j has sent in round 29, and it holds the weights of the history on which it sent in round 28. -/
def Lists (j : Party) : Prop := ∃ g w, (W.log j 29).isSome ∧ W.log j 28 = some g ∧ Views W.o g.2 28 w ∧ (W.a j).view.weights = w.weights
/-- What holds of the present state of j. -/
structure Now (j : Party) : Prop where
  me : (W.a j).me = j
  range : (W.a j).round = 0 ∨ 21 ≤ (W.a j).round ∧ (W.a j).round ≤ 32
  round : if (W.a j).round = 0 then W.s.round j ≠ 32 else W.s.round j = (W.a j).round
  mem : (W.a j).round = 32 → j ∈ honest N C
  held : (W.a j).held = W.s.held j
  blank : (W.a j).round = 21 ∨ (W.a j).round = 22 → (W.a j).view = .start
  now : 23 ≤ (W.a j).round → (W.a j).round ≤ 31 →
    W.log j (W.a j).round = some (W.a j).hist ∧ Views W.o (W.a j).hist.2 (W.a j).round (W.a j).view
  draw : j.val < T → 23 ≤ (W.a j).round → (W.a j).draw = if (W.a j).round = 23 then masks (v (.masks j)).1 else drawOf v j
  points : (W.a j).round ≠ 0 → (W.a j).round ≠ 32 → (W.a j).points = if (W.a j).round < 24 then 0 else if (W.a j).round < 29 then
    (if j.val < T then W.s.dealing T N C j j else 0) else W.s.points T N C j
  vowed : (W.a j).round ≠ 0 → ((W.a j).round < 30 → W.m.vowed j = none) ∧ ((W.a j).round = 30 →
    W.m.vowed j = some (Λ.sid (W.a j).hist.1, (W.a j).vow, W.m.t.sides N C j 31 (W.a j).hist, none))
  unsent : ∀ ι, W.log j ι = none → W.s.sent j ι = none ∧ W.m.shown ι j = none
  unfixed : ∀ ι, W.log j (slot ι) = none → W.m.fixed ι j = none ∧ W.m.t.said ι j = none
  listed : (W.a j).round ≤ 22 → 6 ≤ (W.a j).hist.2.countP (·.isRight) → W.Lists j
/-- What holds once j has stored. -/
structure Stored (j : Party) : Prop where
  openings : ∃ r, (W.a j).hist.2.head? = some (.inr (.openings r)) ∧ (∀ k : Party, N ≤ k.val → r k = 0) ∧
    (∀ k ∈ honest N C, W.log k 31 = some (W.a j).hist.back ∧ r k = (W.a k).opening) ∧
    ∀ c ∈ C, c.val < N → W.m.t.prints (Λ.sid (W.a j).hist.1, c, r c) = some ((W.a j).vows c).1
  view : Views W.o (W.a j).hist.back.2 31 (W.a j).view
  keys : ∀ k ∈ (honest N C).erase j,
    W.m.read (.inl (W.m.t.at j k (min j k, max j k, .stored (W.a j).hist.1))) = some (v (.stored (min j k) (max j k)))
/-- What a tag of j on the history h says. -/
def Made (j : Party) (h : Λ.Hist) : Echoed → Prop
  | .weights => W.log j 28 = some h | .vow c => W.log j 30 = some h ∧ c = (W.a j).vow
  | .opening r => W.log j 31 = some h ∧ r = (W.a j).opening | .stored _ => (W.log j 23).isSome
def Tagged (x : Λ.Paired Λ.Name Λ.Hist) : Prop := ∃ j i e h, x = W.m.t.at j i (j, i, .tag e h) ∧ W.Made j h e
/-- The round in which the stream of an input is first read has come. -/
def Due : Λ.Secret Λ.Name Λ.Hist → Prop
  | .inr (.masks _ i) => (W.log i 23).isSome
  | .inr (.errors _ i _) | .inl (_, i, _, .point ..) | .inl (_, i, _, .encrypt ..) => (W.log i 24).isSome
  | .inr (.coinKey i ..) => (W.a i).round = 32
  | .inl (_, i, j, .stored _) => (W.a i).round = 32 ∨ (W.a j).round = 32
  | _ => False
def Spent : Class → Prop
  | .masks i => (W.log i 23).isSome | .errors i | .stream i _ | .sealed i _ => (W.log i 24).isSome
  | .coin i => (W.a i).round = 32 | .stored i j => (W.a i).round = 32 ∨ (W.a j).round = 32
/-- The name of the group key and the stored keys of pairs with a corrupt party, as the ideal run holds them. -/
def Named (y : Digest × (Party × Party → Key)) : Prop := (∃ i, (W.a i).round = 32 ∧ y.1 = (W.a i).group) ∧
  ∀ j ∈ honest N C, ∀ c ∈ C, y.2 (min j c, max j c) = (W.m.t.known j c (min j c, max j c, .stored (W.a j).hist.1)).2.2
/-- The relation between the real parties over the last store and the ideal run. -/
structure Core : Prop where
  sent : ∀ j ι h, W.log j ι = some h → W.Sent T N C v j ι h
  now : ∀ j, W.Now T N C v j
  stored : ∀ j, (W.a j).round = 32 → W.Stored N C v j
  first : W.s.draws = drawOf v ∧ W.s.streams = (fun i j => (v (.stream i j)).2.1) ∧ W.s.keys = keyOf v ∧
    W.m.t.sealed = fun i j => (v (.sealed i j)).2.1
  tags : ∀ x, W.m.t.tags x ≠ none → W.Tagged x
  prints : ∀ x c r r' f, W.m.t.prints (x, c, r) = some f → W.m.t.prints (x, c, r') = some f → r = r'
  due : ∀ x, W.m.read x ≠ none → W.Due x
  spent : ∀ n, W.m.used n → W.Spent n
  empty : W.s.stored = none → ∀ i, (W.a i).round ≠ 32
  full : ∀ y, W.s.stored = some y → W.Named N C y
  fine : ¬ W.m.lost
end World
variable (v : Early)
/-- The relation, for a property Within as Spare gives it. -/
def Tie (Within : Config (scheme F T N) → Prop) (x : Left (Λ := Λ) T N F) (y : Right (Λ := Λ) T N F) : Prop :=
  let ((named, a, g, l), o, m) := x; let (((named', b, t), named'', s, g', l'), o') := y
  o' = o ∧ named' = named ∧ named'' = named ∧ l' = l ∧ g = trim T N F g' ∧ Within g' ∧ t = m.t.bare ∧
    (named = false → ∀ i, (a i).round = 21) ∧ Faces a b ∧ ∃ log, World.Core T N C v ⟨o, a, m, s, log⟩
/-- One move keeps the relation, or two fingerprints have met. -/
def Keeps (Within : Config (scheme F T N) → Prop) (z : Call Λ T N F ⊕ Names) : Prop := ∀ x y, Tie T N C F v Within x y →
  Coupled (fun r r' => r.2.2.2.lost ∨ r.1 = r'.1 ∧ Tie T N C F v Within r.2 r'.2) 1 0 (left T N C loads F v z x) (right T N C loads F z y)
end Graupel.Keygen.Links
