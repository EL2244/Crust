import Pingo.Game.Inner.Attempts.Clean
import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Ledger.Seats
import Pingo.Game.Inner.Ledger.Legal
import Common.Tools.Coupled

/-! # Pingo: stage 14 beside the simulator over the game on attempts

`Link` relates the state of stage 14 to the states of the simulator and of the game on attempts, under one ledger. `Match` is its
part for one attempt. `Joined x` says that the call `x` gets one answer on both sides and keeps the relation. -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation
open JointTest (Test)
variable {Γ : Family}

/-- What is fixed in a run: the corrupt parties, the counts, the key and the deal. -/
structure Setting (Γ : Family) where
  (C : Finset (Party Γ)) (h : Handed Γ) (pos : 0 < Γ.row.active) (N : Test.Counts) (k : KeyOnly.Key) (d : Dealt Γ)
  (facts : Facts Γ C d.2) (fits : h.Fits C d k.2)
namespace Setting
variable (G : Setting Γ)
abbrev T : Test := test Γ G.C G.h G.pos
/-- The nonce and the distributions of the score, as stage 14 draws them. -/
def drawer : G.T.Drawer := fun (A : Team Γ) (i : Party Γ) (w : Γ.tw.W) => do
  let u ← Scores.shift
  let y ← lateCommit Γ G.k.1.2 (G.d.2 i A.1) w u Γ.draws.start
  pure (fun c => (lateScore Γ (G.d.2 i A.1) c y.2).map Prod.fst, JointTest.parts y.1)
/-- The game on attempts in its plain form. -/
abbrev below := G.T.cleanAt G.N G.k G.drawer
/-- The team of a block. -/
def team (L : Layout Γ) (b : Serial) : Team Γ := ⟨L.team b, card_team G.facts.row L b⟩
/-- Stage 14 and the simulator on an allowed call. -/
abbrev left (l : Ledger Γ) (x : Inner Γ) (s : St Γ) (t : Fips) := lawWith fipsRo (stage G.C G.k.pub G.d.2 14 l x s) t
abbrev right (l : Ledger Γ) (x : Inner Γ) (u : Sim Γ) (c : G.T.Core) (t : Fips) :=
  lawWith G.below (fake (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) G.k.pub l x u) (c, t)
end Setting

/-- The block was closed on a message. -/
def Closed (l : Ledger Γ) (pid : Dig) (b : Serial) : Prop := ∃ ct L j y, l.place ct = some (pid, b, L) ∧ l.Has (.opens ct j (some y))
/-- The cheaters' early values by party. -/
def entries (T : Tapes Γ) (L : Layout Γ) (pid : Dig) (b : Serial) (x : Place Γ → Fixed) (i : Party Γ) : Option Early :=
  if e : ∃ p, L.S p = i then early T L pid b e.choose (x e.choose) else none
/-- The number of an attempt. -/
def number (u : Sim Γ) (L : Layout Γ) (pid : Dig) (b k : Serial) : ℕ := u.first pid + b * L.size + k
/-- The number of responses in a ledger. -/
def answers (l : Ledger Γ) : ℕ := l.countP fun | ⟨.respond .., _⟩ => true | _ => false

variable (G : Setting Γ) (l : Ledger Γ) (s : St Γ)
/-- The attempt `z` of the game is attempt `k` of block `b`. -/
structure Match (L : Layout Γ) (pid : Dig) (b k : Serial) (z : G.T.Clean) : Prop where
  team : z.team = G.team L b
  tossed : z.tossed = (l.tossed pid b k).map fun y => (entries s.tapes L pid b y.1, y.2)
  images : ∀ j, z.images (L.S j) ≠ none ↔ l.Opened pid b j
  closed : z.closed = if Closed l pid b then some (s.pick pid b k, True) else none
  scored : ∀ j, z.scored (L.S j) = (l.scored pid b k j).map (·.1)
  late : ∀ j, l.Opened pid b j → ∃ a, s.late pid b k j = some a ∧ z.nonce (L.S j) = JointTest.parts a.nonce ∧
    (l.scored pid b k j = none → ∀ c, z.law (L.S j) c = (lateScore Γ (G.d.2 (L.S j) (L.team b)) c a.held).map Prod.fst) ∧
    (l.scored pid b k j ≠ none → z.score (L.S j) = a.score)
  shown : (∀ p, Γ.Active b p → L.S p ∉ G.C → l.scored pid b k p ≠ none) → ∃ v : ℤ, z.shown = some v ∧
    (v : Score) = (l.got (.coins pid)).elim 0 (· b k) - ∑ p ∈ Γ.actives b,
      if L.S p ∈ G.C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else -(l.scored pid b k p).elim 0 (·.2)
  released : z.released → ∃ vw x, l.scene vw = some x ∧ l.place x.ct = some (pid, b, L) ∧ s.locks vw ≠ none
/-- The relation, where pools of `a` more attempts and `r` more responses may follow. -/
structure Link (u : Sim Γ) (c : G.T.Core) (a r : ℕ) : Prop where
  legal : l.Legal G.C
  tapes : u.tapes = s.tapes
  hid : u.hid = s.hid
  pick : u.pick = s.pick
  key : u.key = s.key
  lock : u.lock = s.locks
  good : ¬ s.bad
  msgs : ∀ m ∈ c.2.2, m ∈ s.msgs
  room : ∀ pid L, l.layout pid = some L → u.first pid + L.blocks * L.size ≤ u.next
  apart : ∀ pid L pid' L', l.layout pid = some L → l.layout pid' = some L' → pid ≠ pid' →
    u.first pid + L.blocks * L.size ≤ u.first pid' ∨ u.first pid' + L'.blocks * L'.size ≤ u.first pid
  fresh : ∀ n, u.next ≤ n → c.1 n = none
  slots : ∀ pid L b k, l.layout pid = some L → b < L.blocks → k < L.size →
    Match G l s L pid b k (c.slot (number u L pid b k) (G.team L b))
  locks : ∀ vw, s.locks vw ≠ none → ∃ x y, l.scene vw = some x ∧ l.place x.ct = some y ∧
    ∀ p, Γ.Active y.2.1 p → y.2.2.S p ∉ G.C → l.Has (.respond vw p)
  count : c.2.1 ≤ #{vw | s.locks vw ≠ none}
  value : ∀ vw j x pid b L, l.Has (.respond vw j) → l.scene vw = some x → l.place x.ct = some (pid, b, L) →
    s.value vw j = modq (JointTest.parts (s.nonce 14 pid b x.k j)).1 +
      scale ((l.scored pid b x.k j).elim 0 (·.1)) (G.d.2 (L.S j) (L.team b)).share
  pools : u.next + a ≤ G.N.a
  replies : answers l + r ≤ G.N.s
/-- The attempts that a call adds, and whether it is a response. -/
def weight : Inner Γ → ℕ | .pool _ L => L.blocks * L.size | _ => 0
def isAnswer : Inner Γ → Bool | .respond .. => true | _ => false
/-- The results of one call on both sides. -/
def After (x : Inner Γ) (a r : ℕ) (p : (x.Ans × St Γ) × Fips) (q : (x.Ans × Sim Γ) × G.T.Core × Fips) : Prop :=
  p.1.1 = q.1.1 ∧ p.2 = q.2.2 ∧ Link G (⟨x, p.1.1⟩ :: l) p.1.2 q.1.2 q.2.1 a r
/-- An allowed call gets one answer on both sides and keeps the relation. -/
def Joined (x : Inner Γ) : Prop := ∀ l s u c a r t, Link G l s u c (a + weight x) (r + (isAnswer x).toNat) →
  l.Allows G.C s.tapes s.pick x → Coupled (After G l x a r) 1 0 (G.left l x s t) (G.right l x u c t)

variable {G l s} {u : Sim Γ} {c : G.T.Core} {a r : ℕ} {L : Layout Γ} {pid : Dig} {b k : Serial}
theorem number_lt (hb : b < L.blocks) (hk : k < L.size) : number u L pid b k < u.first pid + L.blocks * L.size := by
  have : (b.val + 1) * L.size.val ≤ L.blocks.val * L.size.val := Nat.mul_le_mul_right _ hb
  have : k.val < L.size.val := hk
  unfold number; nlinarith
theorem Link.number_lt (K : Link G l s u c a r) (e : l.layout pid = some L) (hb : b < L.blocks) (hk : k < L.size) :
    number u L pid b k < u.next ∧ number u L pid b k < G.N.a := by
  have := Attempts.number_lt (u := u) (pid := pid) hb hk; have := K.room _ _ e; have := K.pools; omega
/-- Distinct attempts have distinct numbers. -/
theorem Link.number_inj (K : Link G l s u c a r) (e : l.layout pid = some L) (hb : b < L.blocks) (hk : k < L.size) {pid' L' b' k'}
    (e' : l.layout pid' = some L') (hb' : b' < L'.blocks) (hk' : k' < L'.size) (h : number u L pid b k = number u L' pid' b' k') :
    pid = pid' ∧ L = L' ∧ b = b' ∧ k = k' := by
  have h1 := Attempts.number_lt (u := u) (pid := pid) hb hk; have h2 := Attempts.number_lt (u := u) (pid := pid') hb' hk'
  obtain rfl : pid = pid' := by
    by_contra n; rcases K.apart _ _ _ _ e e' n with q | q <;> (unfold number at *; omega)
  obtain rfl : L = L' := Option.some.inj (e.symm.trans e')
  have q : b.val * L.size.val + k.val = b'.val * L.size.val + k'.val := by unfold number at h; omega
  have m := congrArg (· % L.size.val) q
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show k.val < L.size.val from hk),
    Nat.mod_eq_of_lt (show k'.val < L.size.val from hk')] at m
  have p : 0 < L.size.val := Nat.zero_lt_of_lt (show k.val < L.size.val from hk)
  exact ⟨rfl, rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right p (by omega)), Fin.ext m⟩
/-- A call of the simulator on an attempt, where the game allows it. -/
theorem run_onAttempt (few : number u L pid b k < G.N.a) (x : G.T.Act) (t : Fips)
    (ok : (c.slot (number u L pid b k) (G.team L b)).Allows x) (more : x.isRelease → c.2.1 < G.N.s) :
    lawWith G.below (onAttempt u L pid b k x) (c, t) =
      (lawWith fipsRo (G.T.cleanAct G.k G.drawer x (c.slot (number u L pid b k) (G.team L b))) t).map fun r =>
        (r.1.1, (update c.1 (number u L pid b k) (some r.1.2), c.2.1 + x.isRelease.toNat, x.msgs ++ c.2.2), r.2) := by
  rw [onAttempt, dif_pos (card_team G.facts.row L b)]
  exact Test.start_act few _ x c t ok more
theorem slot_update (n n' : ℕ) (z : G.T.Clean) (m l') (A : Team Γ) :
    Test.Core.slot (T := G.T) (update c.1 n (some z), m, l') n' A = if n' = n then z else c.slot n' A := by
  unfold Test.Core.slot; split_ifs with e
  · subst e; simp
  · simp [update_of_ne e]
end Pingo.Game.Attempts
