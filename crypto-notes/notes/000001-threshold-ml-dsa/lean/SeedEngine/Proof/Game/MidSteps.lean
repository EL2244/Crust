import SeedEngine.Proof.Game.MidInv
/-! The steps of the middle game: updates of the history, and the form of a comparison with the protocol. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The history with a new state of one run. -/
def Ghost.set (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) : Ghost G := { Γ with hist := put Γ.hist i n (some h) }

/-- The run after it has sent `o` on its view. -/
def Past.after (h : Past G) (o : G.Sent) : Past G :=
  { h with sent := h.sent + 1, L := match o with | .round m => { h.L with sent := m } | _ => h.L }

/-- The run after it has taken the view `v`, with the entry `y` for its next act. -/
def Past.took (h : Past G) (v : G.View) (y : G.Entry) : Past G :=
  { h with L := { h.L with view := v }, entry := update h.entry (v.len + 1) (some y) }

/-- The state of the simulator in which the run is live on its newest view, with the track `T`. -/
def pending (s : G.Sim) (i : G.H) (n : ℕ) (c : G.Copy) (T : G.Track) : G.Sim :=
  { s.note c.view.rid T with runs := put s.runs i n (.live c) }

/-- A program of the simulator's side, run on the helper in the mode `true`. -/
def onInner (X : G.Profile) (M : G.Program → G.Matching) {β : Type} (p : Plays G (β × G.Sim)) (m : Vault G × Tape G) :
    PMF (β × Mid G) := (lawWith (inner X M true) p m).map fun r => (r.1.1, r.1.2, r.2)

/-- A program of the protocol, run on the tape. -/
def onTape (X : G.Profile) {β : Type} (p : Prog G.Hash (Hash.Ans G) (β × G.Real)) (T : Tape G) : PMF (β × G.Real × Tape G) :=
  (lawWith (tape X) (lift p) T).map fun r => (r.1.1, r.1.2, r.2)

/-- A step of the protocol, from the real states behind `m`, against a step of the middle game, up to `δ`. Values at bad
states of the middle game are at least one. -/
def Linked (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) {β : Type}
    (left : G.Table → PMF (β × G.Real × Tape G)) (right : PMF (β × Mid G)) (δ : ℝ≥0∞) : Prop :=
  ∀ (φ : β → G.Real × Tape G → ℝ≥0∞) (ψ : β → Mid G → ℝ≥0∞), (∀ a s, φ a s ≤ 1) → (∀ a m', Bad X m'.2 → 1 ≤ ψ a m') →
    (∀ a m' Γ', Backed X M m' Γ' none → mean (post X m' Γ') (fun u => φ a (realOf m' Γ' u)) ≤ ψ a m') →
    mean (post X m Γ) (fun u => mean (left u) fun r => φ r.1 r.2) ≤ mean right (fun r => ψ r.1 r.2) + δ

/-- A step of the middle game keeps the invariant off clashes. -/
def Keeps (X : G.Profile) (M : G.Program → G.Matching) {β : Type} (right : PMF (β × Mid G)) : Prop :=
  ∀ r ∈ right.support, ¬ r.2.2.2.bad → ∃ Γ', Inv X M r.2 Γ' none

/-- What a pending run sends in the middle game. -/
def sendRight (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (T : G.Track) :
    PMF (G.Sent × Mid G) := onInner X M (sends₀ X (M h.P) m.1 i n (copy h.L) T) m.2

/-- What it sends in the protocol, with the entry `y`. -/
def sendLeft (X : G.Profile) (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) (y : G.Entry) (u : G.Table) :
    PMF (G.Sent × G.Real × Tape G) :=
  onTape X ((fun o => (o.1, { (realOf m Γ u).1 with runs := put (realOf m Γ u).1.runs i n (.live o.2) })) <$>
    h.L.send X (tbl m u h.P) i y) m.2.2

/-- The world of holder `j` under a name: streams, known values, and the points that values and the points of `C⁺` fix. -/
def holder (m : Mid G) (rid : G.Dg) (B : G.Record) (T : G.Track) (j : G.H) : G.World :=
  ⟨⟨m.2.1.F.streams B.req.prog rid, (B.req.prog.mine j (m.2.1.world rid B).toHand).vals,
    fun s c => ((B.req.prog.reads s c).map fun a =>
      (G.kind s).pts.fill ((G.kind s).slot a.slot) G.plus.1 (B.car s c) (T.car · s c) j).getD 0,
    m.2.1.F.store.at (some j)⟩, (m.2.1.streams B.req.prog).2 rid⟩

/-- Verdict is complete on the view of the run, apart from the message of `i`. -/
def Complete (m : Mid G) (i : G.H) (h : Past G) : Prop := h.v.len = h.P.last ∧ Others h.P.preparers i (m.1.told h.v.now)

end SeedEngine.Proof.Game
