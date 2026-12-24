import ExactSeeds.SlotRuns.Witness.EngineRings
import ExactSeeds.SlotRuns.Statement.Simulator
import ExactSeeds.Shares.Statement.Simulator
/-! # One slot: the engine and the forms of `Shares`

Each engine of `Shares` with finitely many points of bits gives an engine with one slot at the point 0, no packed place, whole verdicts and
`direct` false. Objects on this slot are read as objects of `Shares` by dropping the slot. This file shows that the engine is valid, and that
terms and tested wires match. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common
open SeedEngine (Points Triple)

/-- The one slot at 0. -/
def atZero {H R : Type} [CommRing R] {π : Points H R} (h : π.Slot 0) : SeedEngine.Slots π Unit :=
  ⟨fun _ => 0, fun _ => h, fun _ _ n => absurd rfl n⟩
variable {Γ : Profile} (G : Shares.Engine Γ) [Fintype G.E] (zero : ∀ c, (G.pts c).Slot 0)
/-- The engine with one slot. All that `Shares` fixes is kept. -/
@[reducible] def single : Engine Γ :=
  { G with
    Sl := Unit, base := (), slotsE := atZero (zero .two), slotsP := atZero (zero .short), slotsQ := atZero (zero .long)
    Vd := G.K, cut := fun _ => .id _, room := room G.most Γ.σ, admits := fun _ => True, laid := ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, trivial⟩⟩
    direct := false, lay := fun one _ c _ => G.lay one c, packs := fun _ _ => False, family := ∅
    wide := 1, θ := fun _ => 1, coordE := fun _ => G.prE, pos := fun c => fill 1 (le_room G.most Γ.σ c) }
/-- **One slot is valid.** The engine with one slot meets the rules if the engine of `Shares` meets its rules. -/
theorem single_valid (v : G.Valid) : (single G v.zero).Valid where
  bits := v.bits
  nodes := v.nodes
  cut _ := surjective_id
  weights s k c d hd hc := by cases c; exacts [v.weights s k .two d hd hc, v.weights s k .short d hd hc, v.weights s k .long d hd hc]
  joined := v.joined
  folds slow one c hc :=
    let ⟨a, b, d, e, f, g⟩ := v.folds slow one c hc
    ⟨a, b, d, e, fun _ _ => ⟨f.injOn, fun p _ => g p⟩⟩
  tops := v.tops
  lows O k hO := ⟨(v.lows O k hO).1, fun late S sub h => (v.lows O k hO).2 late S sub (by rwa [if_neg id] at h)⟩
  bands := v.bands
  releases := v.releases
  packs := nofun
  coords b hb b' hb' x := by rw [if_pos ((Nat.lt_one_iff.1 hb).trans (Nat.lt_one_iff.1 hb').symm), one_mul]; exact v.bits x
  pos c D g y hy := ⟨by cases c <;> exact Nat.mod_lt _ one_pos, fun _ hy' => fill_inj _ (le_room G.most Γ.σ c) D g hy hy'⟩
/-- It fits each corrupt set that the engine of `Shares` fits, with the same bound. -/
theorem single_fits {C k} (h : G.Fits C k) : (single G h.engine.zero).Fits C k ∧
    ∀ n : Engine.Counts, (single G h.engine.zero).bound n k = G.bound ⟨n.hashes, n.steps, n.offers, n.tests, n.approvals⟩ k :=
  ⟨⟨h.profile, single_valid G h.engine, h.corrupt, h.size⟩, fun _ => rfl⟩

/-! ## Dropping the slot -/

namespace Single
variable {G zero}
/-- Values at the places of an attempt. -/
def one (e : (single G zero).One) : G.One
  | .plain c x => e (.plain c x)
  | .level c t m => e (.level c t m)
  | .opened c => e (.opened c ())
/-- The wires of `Shares` modulo `q`. -/
def long : Shares.LongWire → LongWire
  | .kept x i => .kept x i | .fresh x i => .fresh x i | .gate x k => .gate x k | .key₁ i => .key₁ i | .key₂ k => .key₂ k
/-- An element for each wire of `Shares`. -/
def wire (w : (c : Rg) → Wire c → (single G zero).P c) : G.Wires
  | .two, x => w .two x
  | .short, x => w .short x
  | .long, x => w .long (long x)
/-- A hand. -/
def hand (u : (single G zero).Hand) : G.Hand where
  wire := wire u.wire
  mask
    | .plain .two x => u.mask (.plain .two x)
    | .plain .short x => u.mask (.plain .short x)
    | .plain .long x => u.mask (.plain .long x)
    | .level c t m => u.mask (.level c t m)
    | .opened c => u.mask (.opened c ())
/-- The view of an attempt. -/
def seen (s : (single G zero).Seen) : G.Seen := ⟨s.name, s.kept, s.fresh, s.gate, s.tag, s.ct, s.c, s.doubt, one s.got, s.wt, s.z⟩

theorem count_pos (σ : Slots) : ∀ P, 0 < σ.count P | .low => σ.low.pos | .kept => σ.kept.pos | .fresh => σ.fresh.pos
theorem stands {σ : Slots} (L : Layout Unit) : ∀ c, c ≠ .long → ∀ p : Option (Product σ c), L.Stands c () p
  | .two, _, some _ | .short, _, some (.inr _) => rfl
  | .short, _, some (.inl ⟨P, _⟩) => ⟨⟨0, count_pos σ P⟩, rfl⟩
  | .two, _, none => ⟨(⟨.low, 0, count_pos σ _⟩, 0), rfl⟩
  | .short, _, none => ⟨.inr ⟨⟨.low, 0, count_pos σ _⟩, 0, Nat.succ_pos _⟩, rfl⟩
  | .long, h, _ => absurd rfl h

variable (A : Mat) (s : (single G zero).Seen) (u : (single G zero).Hands)
theorem nonce_eq : s.nonce (u ()) = (seen s).nonce (hand (u ())) := funext fun i => by
  unfold Engine.Seen.nonce Engine.Seen.nonceWire Shares.Engine.Seen.nonce
  split_ifs <;> rfl
theorem only_eq (c x) : s.only u c x () = ⟨(u ()).wire, 0⟩ := by simp [Engine.Seen.only]
theorem line_zero (c x) : s.line A ⟨(u ()).wire, 0⟩ c x = s.line A (u ()) c x := by cases c <;> cases x <;> rfl
theorem less_eq (c x e) : s.less A u c x e () = s.line A (u ()) c x + s.known c x - (u ()).masked c x - e := by
  rw [Engine.Seen.less, only_eq, line_zero, if_pos rfl]; ring
theorem line_long (x) : s.line A (u ()) .long x + s.known .long x = (seen s).line A (hand (u ())) .long x := by
  cases x
  · simp only [Engine.Seen.line, Engine.Seen.known, Shares.Engine.Seen.line, nonce_eq, Bool.false_eq_true, if_false]
    change _ + (4190208 - ((seen s).tops _).val : Fq) * _ = 
      _ + scale s.c (fun k => (u ()).wire .long (.key₂ k)) _ + (u ()).wire .long (.gate s.gate _)
    ring
  · exact add_zero _
  · simp only [Engine.Seen.line, Engine.Seen.known, Shares.Engine.Seen.line, nonce_eq]
    exact add_zero _
theorem emb_rest (c x) : (single G zero).emb c (s.rest A u c x ()) = G.emb c ((seen s).rest A (hand (u ())) c x) := by
  rw [Engine.Seen.rest, less_eq]
  cases c
  · cases x <;> exact congrArg (fun y => G.emb .two (y - _ - _)) (add_zero _)
  · cases x <;> exact congrArg (fun y => G.emb .short (y - _ - _)) (add_zero _)
  · rw [line_long]; cases x <;> rfl
theorem emb_row (c x) : (single G zero).emb c (s.row A u c x ()) = G.emb c ((seen s).row A (hand (u ())) c x) := by
  rw [Engine.Seen.row, Shares.Engine.Seen.row, map_add, map_add, emb_rest, Engine.Seen.crossAt, if_pos rfl]
  cases c <;> cases x <;> rfl
theorem factors_eq : ∀ c p, s.factors u () c p = (seen s).factors (hand (u ())) c p
  | .two, _ | .short, .inr _ => rfl
  | .short, .inl ⟨P, i⟩ => by
    simp only [Engine.Seen.factors, filter_true]
    rfl
theorem batch_eq (o c) (h : c ≠ .long) : s.batch A u o c = (seen s).batch A (hand (u ())) o c := by
  simp only [Engine.Seen.batch, Shares.Engine.Seen.batch, stands _ c h, true_and, ← factors_eq, ← emb_rest]
  rfl
theorem folded_eq (o c) (h : c ≠ .long) : ∀ t, s.folded A u o c t = (seen s).folded A (hand (u ())) o c t
  | 0 => batch_eq A s u o c h
  | t + 1 => by rw [Engine.Seen.folded, folded_eq o c h t]; rfl
/-- **Tested wires match.** -/
theorem tested_eq (o k w c i) : s.tested A u o k w c i () = (seen s).tested A (hand (u ())) o k w c i := by
  unfold Engine.Seen.tested Shares.Engine.Seen.tested
  split_ifs with h
  · rw [folded_eq A s u o c h.2.2]; rfl
  · exact sum_congr rfl fun x _ => congrArg _ (emb_row A s u c x)
  · rfl
end Single
end ExactSeeds.SlotRuns.Witness
