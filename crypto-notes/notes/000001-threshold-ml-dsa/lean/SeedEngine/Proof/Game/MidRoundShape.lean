import SeedEngine.Proof.Game.MidTools
import SeedEngine.Proof.Game.MidStruct
/-! What a preparer's round does in the middle game, as named values. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

section Names
variable (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track)

/-- The message of `i` completes the place. -/
def rEnds (y : G.Spot) : Prop :=
  h.P.when y = h.v.len + 1 ∧ h.P.Ends y i (m.1.sent (h.v.len + 1) h.v.now)
def rAsks (p : G.Place) : Prop :=
  rEnds m i h (.prog p) ∧ T.spoil = none ∧ T.record (.prog p) = none ∧ h.P.Asks T.doomed p
def rShow : Finset G.Place := {p | rAsks m i h T p ∧ ¬ h.P.Matched p}
def rWant : Finset G.Spot :=
  {y | h.P.Recorded y ∧ (rEnds m i h y ∨ (h.P.when y = h.v.len + 1 ∧ h.P.owner y = some i)) ∧ Wanted h.P T y}
def rAsk : Finset G.Place := {p | rAsks m i h T p ∧ h.P.Matched p}
def rLas : G.H → G.Lass := fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0
/-- The values that the functionality shows. -/
def rA : G.Replies := fun p => if p ∈ rShow m i h T then
  h.P.truth (m.2.1.world h.rid B).toHand (B.privs h.L.priv) (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv) p else 0
/-- The values that the helper reveals. -/
def rU : G.Msg := fun y => if y ∈ rWant m i h T then actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen 0 y else 0
def rKappa : G.Msg := h.P.offset T (m.1.table h.P) (rLas m) h.v
def rOffset (u' : G.Msg) : G.Replies := fun p => if rEnds m i h (.prog p) then
    rKappa m h T (.prog p) + ((T.spoil.map fun W => h.P.summed W.1 (h.P.replies h.v.seen) p -
      h.P.summed W.1 (h.P.run W.1 W.2 T.named T.stage) p).getD 0)
  else u' (.prog p)
/-- The answer and the record after the party enters, for the entry `y` and the draws `u'` and `w`. -/
def rEnter (y : G.Entry) (u' : G.Msg) (w : G.Replies) : G.Replies × G.Record :=
  if h.v.len ≤ h.P.depth then
    B.enter (m.2.1.F.streams B.req.prog h.rid) h.L.priv i (h.v.len + 1) (h.P.replies h.v.seen) y (rOffset m i h T u') w
  else (0, B)
/-- The functionality's state after the party enters. -/
def rFunc (y : G.Entry) (u' : G.Msg) (w : G.Replies) : G.Func :=
  if h.v.len ≤ h.P.depth then
    { m.2.1.F.note h.rid (rEnter m i h B T y u' w).2 with
      stand := put m.2.1.F.stand i n (.going h.rid (h.v.len + 2)), entry := put m.2.1.F.entry i n none }
  else m.2.1.F
def rTau (a : G.Replies) (u u' : G.Msg) : G.Msg := fun y =>
  match y, T.spoil with
  | .prog p, some W => if h.P.Loose p then u (.prog p) else h.P.truth W.1 W.2 (h.P.replies h.v.seen) p
  | .prog p, none => (T.record (.prog p)).getD (if h.P.Matched p then u (.prog p) else if h.P.Asks T.doomed p then a p else u' (.prog p))
  | y, _ => u y
def rMine (z : ℕ → G.K.Λ) : G.Msg := fun y =>
  if e : Nonempty G.Priv then h.P.listed (T.world (m.1.table h.P) h.rid 0 i) e.some h.v.seen 0 z y else 0
/-- The message before the parts of a tree are put in. -/
def rMsg (las : G.H → G.Lass) (κ τ u' : G.Msg) (b : G.Replies) : G.Msg := fun y =>
  if h.P.when y = h.v.len + 1 ∧ (h.P.owner y = some i ∨ i ∈ h.P.senders y) then
    if h.P.IsSum y ∨ h.P.Given y then (match y with | .prog p => b p | _ => 0)
    else if h.P.owner y = some i then (if i ∈ G.plus.1 then rMine m i h T 0 y else τ y)
    else if y.IsBundle then h.P.packed T (m.1.table h.P) las h.v (m.1.sent (h.v.len + 1) h.v.now)
      (fun p => if h.P.Recorded (.prog p) ∧ rEnds m i h (.prog p) then τ (.prog p) else T.value (.prog p)) i u' y
    else if rEnds m i h y then
      τ y + κ y - ∑ l ∈ (h.P.senders y \ G.corrupt).erase i, ((m.1.sent (h.v.len + 1) h.v.now l).map (· y)).getD 0
    else u' y
  else 0
def rDeals : Prop := h.v.len + 1 = h.P.tied + 4 ∧ i ∈ h.P.dealers
def rCount : ℕ := if rDeals i h then parts (h.P.layers i) else 0
def rFill (μ : G.Msg) (pt : ℕ → G.K.Λ × G.K.Λ) : G.Msg := if rDeals i h then μ.fill i pt (parts (h.P.layers i)) else μ
def rRecord (τ μ : G.Msg) : (y : G.Spot) → Option (Spot.V G y) := fun y =>
  if h.P.Recorded y ∧ rEnds m i h y then some (τ y)
  else if h.P.Recorded y ∧ h.P.when y = h.v.len + 1 ∧ h.P.owner y = some i then some (μ y) else T.record y

/-- The new values of the record. -/
def newTau (u' : G.Msg) : G.Msg := rTau h T (rA m i h B T) (rU m i h B T) u'
/-- The message, for the entry `y`, the draws and the parts `pt`. -/
def newMsg (y : G.Entry) (u' : G.Msg) (w : G.Replies) (pt : ℕ → G.K.Λ × G.K.Λ) : G.Msg :=
  rFill i h (rMsg m i h T (rLas m) (rKappa m h T) (newTau m i h B T u') u' (rEnter m i h B T y u' w).1) pt
def newTrack (y : G.Entry) (u' : G.Msg) (w : G.Replies) (pt : ℕ → G.K.Λ × G.K.Λ) : G.Track :=
  { T with record := rRecord m i h T (newTau m i h B T u') (newMsg m i h B T y u' w pt) }
/-- The simulator's state after the message `μ`, with the track `T'`. -/
def newSim (μ : G.Msg) (T' : G.Track) : G.Sim :=
  { m.1.note h.rid T' with
    runs := put m.1.runs i n (.live { copy h.L with sent := μ })
    sent := update m.1.sent (h.v.len + 1) (update (m.1.sent (h.v.len + 1)) h.v.now
      (update (m.1.sent (h.v.len + 1) h.v.now) i (some μ))) }
/-- The part that the dealer sends, on the coins so far. -/
def rPart (k : ℕ) (z : ℕ → G.K.Λ) : G.K.Λ × G.K.Λ :=
  Msg.part (h.P.listed (m.2.1.world h.rid B) h.L.priv h.v.seen 0 z) i k
end Names

/-- The helper's state after the first `c` parts of `j` are revealed, with the coins `z` and the parts `pt`. -/
def Vault.parts (V : Vault G) (rid : G.Dg) (j : G.H) (v : G.Seen) (c : ℕ) (z : ℕ → G.K.Λ) (pt : ℕ → G.K.Λ × G.K.Λ) : Vault G :=
  { V with log := update V.log rid fun
      | .part l k => if l = j ∧ k.val < c ∧ j ∉ G.plus.1 then
          (V.log rid (.part l k)).or (some (v, fun a => if a < k.val then z a else 0, pt k)) else V.log rid (.part l k)
      | y => V.log rid y }

/-- The helper's state after the round. -/
def newVault (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track) (hit : Bool → Prop) (y : G.Entry)
    (u' : G.Msg) (w : G.Replies) (z : ℕ → G.K.Λ) (pt : ℕ → G.K.Λ × G.K.Λ) : Vault G :=
  Vault.parts { m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit with
    F := rFunc m i n h B T y u' w } h.rid i h.v.seen (rCount i h) z pt

/-- The state after the round, on the tape `Tp`. -/
def newMid (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track) (hit : Bool → Prop) (y : G.Entry)
    (u' : G.Msg) (w : G.Replies) (z : ℕ → G.K.Λ) (pt : ℕ → G.K.Λ × G.K.Λ) (Tp : Tape G) : Mid G :=
  (newSim m i n h (newMsg m i h B T y u' w pt) (newTrack m i h B T y u' w pt), newVault m i n h B T hit y u' w z pt, Tp)

/-- The coin was hashed on its value. -/
def rHit (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) (b : Bool) : Prop :=
  m.2.2.tab (.coin h.rid b (rU m i h B T (.coin b))) ≠ none

/-- The calls of the tree. -/
def rTree (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) :
    Prog G.Hash (Hash.Ans G) (G.Dg × (ℕ → G.K.Λ) × (ℕ → G.K.Λ × G.K.Λ)) :=
  grow call h.v.now i (fun k z => pure (rPart m i h B k z)) (rCount i h)

/-- A preparer is about to send a round with the entry `y`. -/
structure At (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record)
    (T : G.Track) (y : G.Entry) : Prop where
  ok : G.Ok
  hX : X.Ok M
  hs : Inv X M m Γ (some (i, n))
  hh : Γ.hist i n = some h
  hB : m.2.1.F.records h.rid = some B
  hT : m.1.tracks h.rid = some T
  lt : h.v.len < h.P.last
  hp : i ∈ h.P.preparers
  hy : h.entry (h.sent + 1) = some y

/-- The table holds the calls of the tree with the coins `z` and the parts `pt`. -/
structure Treed (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (z : ℕ → G.K.Λ) (pt : ℕ → G.K.Λ × G.K.Λ) : Prop where
  grown : ∃ d, Grown m.2.2.tab h.v.now i pt (rCount i h) d z
  zero : ∀ k, rCount i h ≤ k → z k = 0
  part : ∀ k < rCount i h, pt k = rPart m i h B k fun a => if a < k then z a else 0

/-- The history after the round. -/
abbrev newGhost (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track) (y : G.Entry) (u' : G.Msg)
    (w : G.Replies) (pt : ℕ → G.K.Λ × G.K.Λ) : Ghost G := Γ.set i n (h.after (.round (newMsg m i h B T y u' w pt)))

end SeedEngine.Proof.Game
