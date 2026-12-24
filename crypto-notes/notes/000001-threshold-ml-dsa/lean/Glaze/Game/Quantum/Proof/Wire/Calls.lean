import Glaze.Game.Quantum.Proof.Wire.Played
import Glaze.Game.Quantum.Proof.Joined.Calls
/-! # All oracles in superposition: the classical calls of the engine's solvers -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine Joining
open Moulin.Engine (Setup Face After Crs Mode)
open MoulinUnaided.EngineWire (Suite naming wire compiling isHash isStep isMessage onPrim)
open MoulinUnaided.EngineWire.Tosses (Plan State Call)
open MoulinUnaided.Engine.Shared (under trapdoors)
open OnWire (limits)
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_via costs_via)

/-! ## The calls of a host on its source -/
section
variable {P : Plan} {Z : Type} {V : Z → Type}
/-- A commitment takes two calls at most, and each other value one. -/
structure Brief (σ : Source P V) : Prop where
  com : ∀ a r, Costs (fun _ => 1) (σ.com a r) 2
  pad : ∀ a f, Costs (fun _ => 1) (σ.pad a f) 1
  toss : ∀ s m, Costs (fun _ => 1) (σ.toss s m) 1
  crs : ∀ m, Costs (fun _ => 1) (σ.crs m) 1
theorem brief_points : Brief (points P) :=
  ⟨fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem brief_direct : Brief (direct P) :=
  ⟨fun _ _ => ⟨one_le_two, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
variable {σ : Source P V} (b : Brief σ) (z : State P)
include b
theorem Brief.commit (s j r) : Costs (α := P.Fp × P.W) (fun _ => 1) (answer σ z (.commit s j r)) 2 := Costs.elim (b.com ..) fun _ => trivial
theorem Brief.value (s m) : Costs (α := P.V) (fun _ => 1) (answer σ z (.toss s m)) 1 := Costs.elim (b.toss ..) fun _ => trivial
theorem Brief.seed (m) : Costs (α := P.U) (fun _ => 1) (answer σ z (.crs m)) 1 := Costs.elim (b.crs ..) fun _ => trivial
theorem Brief.answer (x) : Costs (fun _ => 1) (answer σ z x) 2 := by
  cases x
  exacts [b.commit z .., (b.value z ..).mono one_le_two, (b.seed z _).mono one_le_two]
theorem Brief.total (s k r) : ∀ l m, Costs (fun _ => 1) (total σ z s k r l m) (2 * l.length)
  | [], _ => trivial
  | j :: l, _ => (b.commit z s j (r j)).bind_le (fun _ => .ite (Brief.total s k r l _) trivial) (by simp; omega)
theorem Brief.expand (s m) : Costs (fun _ => 1) (expand σ z s m) 2 :=
  (b.value z s m).bind_le (fun _ => .ite (b.seed z m).map trivial) le_rfl
theorem Brief.pieces (s k) : ∀ l, Costs (fun _ => 1) (pieces σ z s k l) l.length
  | [] => trivial
  | j :: l => Costs.bind_le (a := 1) (Costs.map (Costs.elim (b.pad ..) fun _ => trivial)) (fun _ => (Brief.pieces s k l).map) (by simp; omega)
theorem Brief.opening (s j k c v u) : Costs (fun _ => 1) (opening σ s j k c v u z) (2 * P.N + 2) :=
  Costs.sample_bind fun _ => Costs.sample_bind fun _ => .ite ((b.pieces _ s k _).bind_le (b := 0) (fun _ => trivial)
    (by rw [Finset.length_sort]; have := P.few s; omega)) trivial
theorem Brief.host (real : Bool) (x : Call P) : Costs (fun _ => 1) (host σ real x z) (if isG x then 2 else 2 * P.N + 2) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact (b.answer z x).map
  · simp only [Tossing.host]
    rcases z.vowed (s, j) with _ | c
    · exact .ite (Costs.sample_bind fun _ => Costs.sample_bind fun r => (b.commit z s j r).bind_le (b := 0) (fun _ => trivial)
        (Nat.le_add_left ..)) Costs.sample.map
    · trivial
  · simp only [Tossing.host]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [trivial, Costs.sample_bind fun _ => Costs.sample_bind fun _ => b.opening z s j k c _ _, trivial]
  · refine Costs.map ((b.total z s k r _ 0).bind_le (b := 2) (fun y => ?_) ?_)
    · rcases y with _ | m
      · trivial
      rcases z.done s with _ | ⟨k', v⟩
      exacts [(b.expand z s m).map, .ite trivial (b.expand z s m).map]
    · rw [Finset.length_sort]; have := P.few s
      show _ ≤ 2 * P.N + 2; omega
end
theorem costs_onRight {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} {c : Q → ℕ} {p : Prog Z V β} {n : ℕ} (h : Costs (fun _ => 1) p n) :
    Costs (Paid.price c 1) (onRight (RQ := RQ) p) n := h.via fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_down {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} {c : Q → ℕ} {p n : ℕ} {u : Prog Q RQ β} {T : β → ℕ → Prop}
    (h : Pays (Paid.price c p) (u.via fun y => call (R := Two RQ V) (.inl y)) n T) : Pays c u n T := by
  induction u generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs_down {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} {c : Q → ℕ} {p n : ℕ} {u : Prog Q RQ β}
    (h : Costs (Paid.price c p) (u.via fun y => call (R := Two RQ V) (.inl y)) n) : Costs c u n :=
  (pays_down (Pays.of_costs (b := 0) h le_rfl)).costs

section
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (c : F.Q → ℕ)
/-- The weights of `Joined/Calls`, with the calls for tosses. -/
def primCost (x : MoulinUnaided.EngineWire.Op F ⊕ MoulinUnaided.EngineWire.Prim Φ) : ℕ :=
  opCost' Φ c x + (2 * (onPrim isHash x).toNat + 258 * (onPrim isStep x).toNat)
def mailCost (x : MoulinUnaided.EngineWire.Move F Φ) : ℕ :=
  wireCost Φ c x + (2 * (MoulinUnaided.EngineWire.isG x).toNat + 258 * (4 * (isMessage x).toNat))
variable {c}
theorem costs_mail (W x w) : Costs (primCost Φ c) (wire limits W x w) (mailCost Φ c x) := by
  have a := (MoulinUnaided.EngineWire.calls_wire (F := F) (o := isHash) (a := 0) (b := 1) (c := 0) (fun x => by simp) limits W x w).law
  have b := (MoulinUnaided.EngineWire.calls_wire (F := F) (o := isStep) (a := 0) (b := 0) (c := 1) (fun x => by simp) limits W x w).law
  simp only [mul_zero, add_zero, zero_mul, zero_add, one_mul, mul_one] at a b
  exact (costs_wire Φ W x w).add ((Costs.of_marked a 2).add (Costs.of_marked b 258))
theorem toss_cost (y : Call Φ.plan) : (if isG y then 2 else 2 * Φ.plan.N + 2) = primCost Φ c (.inr (.toss y)) := by cases y <;> rfl
theorem costs_rewiring {Z : Type} {V : Z → Type} {σ : Source Φ.plan V} (b : Brief σ) (S x z) :
    Costs (Paid.price (netCost c) 1) (rewiring σ limits S x z) (primCost Φ c x) := by
  have other (x) : Costs (Paid.price (netCost c) 1) (onLeft (V := V) (compiling (Γ := Φ) limits S x z)) (primCost Φ c x) :=
    (costs_via (costs_compiling Φ S x z)).mono (Nat.le_add_right ..)
  rcases x with x | (_ | _ | _ | _ | y | _)
  case inr.toss =>
    have plainly (y : Call Φ.plan) : Costs (Paid.price (netCost c) 1) (onRight (RQ := Moulin.Engine.Move.Reply (F := F)) (host σ false y z.2.toss))
        (primCost Φ c (.inr (.toss y))) := toss_cost Φ y ▸ costs_onRight (b.host _ false y)
    refine Costs.map ?_
    rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _
    case reveal =>
      rw [tosser]
      split
      · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ _ _ _ => costs_onRight (b.opening _ _ _ _ _ _ _)⟩⟩
      · exact plainly _
    all_goals exact plainly _
  all_goals exact other _
theorem flat_byPoints : Paid.Flat (byPoints (α := α) Φ) (netCost c) 1 (mailCost Φ c) 0 :=
  ⟨fun _ => trivial, fun _ _ => Costs.map (Costs.serve (costs_rewiring Φ brief_points _) (costs_mail ..) _), fun _ _ => trivial⟩
variable (ρ : Moulin.Engine.Rules G) {K : After F α} {T : K.σ → ℕ → Prop} {a : ℕ} (u : Backed K c T a)
include u
attribute [local irreducible] MoulinUnaided.EngineWire.parties MoulinUnaided.EngineWire.primitives wire Moulin.Engine.crs in
theorem solvent_below (s) : Paid.Solvent (fun y => y.isLeft.toNat) (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s K) (opCost' Φ c) fun z => T z.1.2 := by
  have up := u.around.up
  have left {γ : Type} {q : Prog K.Z K.V γ} {n} {P : γ → ℕ → Prop} (up : ∀ a m m', P a m → m ≤ m' → P a m') (h : Pays (fun _ => 1) q n P) :
      Pays (fun y => y.isLeft.toNat) (q.via fun y => .ask (R := Unhashed Φ K) (.inl y) .ret) n P :=
    pays_by (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) up h le_rfl
  refine ⟨fun z => up z.1.2, fun x z m t => ?_⟩
  rcases x with x | x
  · refine Pays.map (left (fun y => up y.2) (u.around.serve ?_ t))
    have := MoulinUnaided.JoinedWhole.cnt_parties (Γ := Φ) ρ s (e := costly c) (fun _ _ => rfl) (fun _ _ => rfl) x z.1.1
    cases x
    case base y =>
      unfold MoulinUnaided.EngineWire.parties
      simp only [Moulin.Engine.answer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    all_goals exact costs_top this
  · exact Pays.map ((Pays.of_costs (b := m) ((Costs.free _).via fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) le_rfl).imp fun _ _ => up _ _ _ t)
theorem solvent_beneath (s) : Paid.Solvent (Paid.price (fun y => y.isLeft.toNat) 1) (beneath Φ ρ K s) (primCost Φ c) fun z => T z.1.2 := by
  refine ⟨fun z => u.around.up z.1.2, fun x z m t => ?_⟩
  by_cases hx : ∃ y, x = .inr (.toss y)
  · obtain ⟨y, rfl⟩ := hx
    exact Pays.map ((Pays.of_costs (b := m) (costs_onRight (brief_direct.host z.2.2 true y)) (by rw [toss_cost Φ y])).imp
      fun _ _ => u.around.up _ _ _ t)
  · rw [beneath_other Φ ρ K s x (not_exists.1 hx), primCost, Nat.add_assoc]
    exact pays_via ((solvent_below Φ ρ u s).pays x z _ (u.around.up _ _ _ t (Nat.le_add_left ..)))
attribute [local irreducible] wire beneath MoulinUnaided.EngineWire.constants Sess.Pays Sess.Costs Prog.via Prog.serve in
theorem fund_unrolled : Paid.Fund (unrolledGame Φ ρ K) (fun y => y.isLeft.toNat) 1 (mailCost Φ c) (fun s => T s.2.2.1.2) a := by
  have o := fund_opened Φ ρ u 1
  refine ⟨fun i => ?_, ⟨fun _ => u.around.up _, fun x s m t => ?_⟩, fun f s m t => ?_⟩
  · exact pays_via (u := (opened Φ ρ K).first i) (pays_down (u := (opened Φ ρ K).first i) (o.first i))
  · exact Pays.map ((solvent_beneath Φ ρ u s.1).serve (costs_mail Φ _ x s.2.1) t)
  · exact costs_via (u := (opened Φ ρ K).last f s) (costs_down (u := (opened Φ ρ K).last f s) (o.last f s m t))
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
  {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l r n : ℕ} (u : AllCounts 𝒜 q d h l)
  (le : a + (2 * h + (b + 1032) * l) ≤ n)
include u le
attribute [local irreducible] unfolded Law.Calls Sess.Costs in
theorem solver_spends {ι G β : Type} {RG : G → Type} {L : Surround M Φ ι RG β} {o : G → Bool} {k : ℕ → ℕ} (pr : L.Profile isHashed o k) (two : k 1 ≤ 2) {T}
    (f : Paid.Fund L (fun y => (o y).toNat) 1 (mailCost (F := (rest C R M).face) Φ (callCost b)) T a) : SpendsWith 𝒜 ν 2 L o q d n := by
  refine solver_caps (solver_held ν pr two one_le_two) u.1 fun j => Law.calls_mono (Costs.calls ?_) le
  have := costs_unfolded ((flat_holding ν _ 1).comp f) (fun i => ((Costs.of_marked (u.1.2 i).skel 2).add (Costs.of_marked (u.2 i) (b + 1032))).of_le fun x => by
    rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact Nat.zero_le _ | exact one_le_two | exact le_rfl | exact (by omega : b + 0 ≤ 0 + (b + 1032) * 1) | exact (by omega : 1032 ≤ 0 + (b + 1032) * 1)) j
  rw [Nat.zero_add] at this
  exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
variable (t : Thrifty M C R b a J)
include t
attribute [local irreducible] trapdoors Light SpendsWith
theorem solver_under {ι β : Type} (pre : ι → Moulin.Engine.M β) {post} (accept) (hp : ∀ y, ∃ f : Moulin.Engine.Trapdoor _ → Crs _ × Mode _,
      post y = (trapdoors (naming limits _) >>= fun π => pure (f π)) ∧ ∀ π, Light (F := (rest C R M).face) (callCost b) (f π).2) :
    SpendsWith 𝒜 ν 2 ((byPoints Φ).comp (under (naming limits _) (rules r) ((draw (C := C) (R := R) (M := M)).after layout) pre post accept))
      (fun _ => false) q d n :=
  solver_spends ν u le (Pass.profile_comp solver_byPoints (profile_under pre post accept)) le_rfl
    (Nat.zero_add a ▸ (flat_byPoints Φ).comp (fund_under (rules r) box_free (backed t).2 _ pre accept hp))
theorem solver_solving {ι : Type} (i back) (pre : ι → _) : SpendsWith 𝒜 ν 2 ((byPoints Φ).comp
    (MoulinUnaided.Engine.Shared.solving (naming limits _) (rules r) ((draw (C := C) (R := R) (M := M)).after layout) i back pre)) (fun _ => false) q d n :=
  solver_under ν u le t pre (i ∈ ·.passed) fun _ => ⟨_, rfl, fun _ => light_hybrid _ box_free ..⟩
theorem solver_each : AllEach M Φ r fun L o => SpendsWith 𝒜 ν 2 L o q d n :=
  ⟨fun _ => solver_under ν u le t _ _ fun _ => ⟨_, rfl, fun _ => light_real _⟩, fun i back => ⟨solver_solving ν u le t i back _,
    fun _ => solver_solving ν u le t i back _, solver_solving ν u le t i back _, solver_solving ν u le t i back _⟩,
    solver_spends ν u le (Pass.profile_comp solver_unrolled (profile_hashing Φ _)) one_le_two (fund_flat (fund_unrolled Φ _ (backed t).1) (flat_hashing Φ 1)),
    solver_spends ν u le (Pass.profile_comp solver_unrolled (profile_finding Φ _)) one_le_two (fund_flat (fund_unrolled Φ _ (backed t).1) (flat_finding Φ 1))⟩
omit u le t
theorem allCalls_of (hF : Frugal) : AllCalls := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m _ u _ row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  refine solver_each ν u ?_ t
  generalize k * 2 ^ (Γ.ρ.N + 2) = x
  omega
end Glaze.Game.Quantum.Tossing
