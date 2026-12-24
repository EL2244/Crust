import ExactSeeds.Joined.Statement.PartPlayed
import Common.Tools.StatDist
/-! # Another cap on runs keeps the premises -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Cap
open Classical Finset Function Common Setup
open Shares (Engine)
open Prep.Design (program)

variable {Γ : Profile} (G : Engine Γ) (n : ℕ)
/-- The engine with the cap `n` on the attempts and gates of a run. -/
@[reducible] def engine : Engine Γ := { G with most := n }
variable {G}
/-- The same set-up and suite over this engine. -/
def setup (J : Setup Γ G) : Setup Γ (engine G n) := ⟨J.D, J.X, J.π, J.online, J.holder, J.bits, J.digest⟩
def suite (S : Suite Γ G) : Suite Γ (engine G n) := ⟨S.K, S.X, S.π, S.holder, fun A => setup n (S.J A)⟩
variable {J : Setup Γ G} {S : Suite Γ G} {C : Finset G.H} {k : ℕ}
/-- The same session. -/
def session (x : J.Session) : (setup n J).Session :=
  ⟨x.table, Classical.arbitrary _, 0, x.y, x.name, x.write, x.O, x.S, x.msg⟩
theorem engine_valid (h : G.Valid) : (engine G n).Valid :=
  { h with
    zero := fun | .two => h.zero .two | .short => h.zero .short | .long => h.zero .long
    weights := fun short k c => by cases c <;> exact h.weights short k _ }
theorem engine_fits (h : G.Fits C k) : (engine G n).Fits C k := ⟨h.profile, engine_valid n h.engine, h.corrupt, h.size⟩
theorem engine_sized (h : G.Sized) (le : n ≤ 2 ^ 16) : (engine G n).Sized := ⟨h.two, h.short, h.long, h.digest, h.mac, le⟩
theorem setup_fits {A : Mat} (h : J.Fits A C k) : (setup n J).Fits A C k :=
  ⟨h.design, h.matrix, h.slots, h.sets, h.points, h.zero, h.rings, h.programs⟩
theorem suite_fits {e : Rho → Mat} (h : S.Fits e C k) : (suite n S).Fits e C k :=
  ⟨h.design, h.matrix, h.sets, h.points, h.zero, h.rings, h.programs⟩
theorem suite_full {e : Rho → Mat} (h : S.Full e) (le : n ≤ 2 ^ 16) : (suite n S).Full e :=
  let ⟨a, b, c, d, f, g, i, j, l, z, rest⟩ := h
  ⟨engine_fits n a, suite_fits n b, c, d, f, g, i, j, l, ⟨z.batches, ⟨engine_sized n z.runs.1 le, z.runs.2⟩, z.slots⟩,
    fun A => ⟨setup_fits n (rest A).1, (rest A).2⟩⟩
/-- A session that fits under a large cap takes each part within the new cap. -/
theorem session_takes {x : J.Session} (h : x.Fits C k) {m g : ℕ} (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ n) (hk : n ≤ k) :
    Session.Takes (J := setup n J) C (session n x) k m g := by
  obtain ⟨-, a, b, c⟩ := h.sizes
  exact ⟨⟨h.parse, h.read, h.unpacked, h.honest, h.sets, h.attempts⟩, ⟨by omega, hm.trans hk, hm⟩,
    ⟨one, (by omega : g ≤ x.y.r.gates), le.trans hm⟩, (by omega : n ≤ 2 ^ 16)⟩
/-- It also holds the attempts and gates of runs in turn. -/
theorem session_turns {x : J.Session} (h : x.Fits ∅ k) {m g t : ℕ} (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ n) (pos : 1 ≤ t) (all : t * m ≤ k) :
    Session.Turns (J := setup n J) (session n x) k m g t := by
  obtain ⟨-, a, b, c⟩ := h.sizes
  have := Nat.mul_le_mul_left t le
  exact ⟨⟨h.parse, h.read, h.unpacked, h.honest, h.sets, h.attempts⟩, ⟨by omega, all, hm⟩,
    ⟨one, (by omega : t * g ≤ x.y.r.gates), le.trans hm⟩, pos, by omega, by omega⟩
theorem node_nonneg (G : Engine Γ) : 0 ≤ G.nodeChance := by unfold Engine.nodeChance; positivity
theorem session_loss (x : J.Session) (c : Counts) {m : ℕ} (hm : m ≤ k) (k') : (session n x).loss c m k' ≤ x.loss c k k' :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (node_nonneg G))
theorem short_mono (y : J.D.Order) {m : ℕ} (hm : m ≤ k) : short y m ≤ short y k :=
  ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.measure_mono fun _ ho all => ho fun i hi => all i (hi.trans_le hm))
theorem session_short (x : J.Session) {m : ℕ} (hm : m ≤ k) : short (session n x).y m ≤ short x.y k := short_mono x.y hm
end ExactSeeds.Joined.Witness.Cap
