import Glaze.Game.Quantum.Statement.ShortAnswers
import Glaze.Game.Quantum.Proof.Wire.ShortHosts
import Glaze.Game.Quantum.Proof.Wire.Lifted
import Glaze.Game.Quantum.Proof.Whole.Limits
import Glaze.Game.Quantum.Proof.Whole.Seeds
import Glaze.Game.Quantum.Proof.Whole.Sampled
/-! # The solvers at the end, with short answers for commitments -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Short
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open MoulinUnaided.EngineWire (Suite wire)
open Sess (Costs row_sizes)
open Sessions.Paid Pool.Clerked

section
variable {I Q α I' Q' α' J G β Z Z₀ γ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem right_own {Y : Type} {U : Y → Type} (τ : (z : Z₀) → Prog Z V (V₀ z)) (p : Prog (G ⊕ Z₀) (Two RG V₀) γ) :
    (right (V₀ := U) p).via (own (own τ U) RG) = right (p.via (own τ RG)) := by
  have low {δ : Type} (q : Prog Z V δ) (k : δ → Prog (G ⊕ Z) (Two RG V) γ) : right (V₀ := U) ((q.via fun y => call (R := Two RG V) (.inr y)) >>= k) =
      ((q.via fun y => call (R := Two U V) (.inr y)).via fun y => call (R := Two RG (Two U V)) (.inr y)) >>= fun a => right (k a) := by
    induction q with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
    | ask z f ih => exact congrArg (Prog.ask _) (funext ih)
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask y f ih =>
    rcases y with x | z
    · exact congrArg (Prog.ask _) (funext ih)
    · exact (congrArg (Prog.bind _) (funext ih)).trans (low ..).symm
theorem right_wider {Y : Type} {U : Y → Type} (τ : (z : Z₀) → Prog Z V (V₀ z)) (p : Prog (G ⊕ Y) (Two RG U) γ) :
    (right (V₀ := V₀) p).via (own (wider τ U) RG) = right p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask y f ih => rcases y with x | z <;> exact congrArg (Prog.ask _) (funext ih)
/-- The layer with its private oracles read through a route. -/
def Layer.reading (L : Layer I R α I' R' α') (τ : (z : L.Z) → Prog Z V (L.V z)) (ν : (z : Z) → PMF (V z)) : Layer I R α I' R' α' :=
  ⟨L.σ, Z, V, ν, fun i => (L.first i).via (own τ R'), fun x s => (L.host x s).via (own τ R'), fun a s => (L.last a s).via (own τ R')⟩
theorem through_reading (A : Attacker I Q R α) (L : Layer I R α I' R' α') (τ : (z : L.Z) → Prog Z V (L.V z)) (ν) (i) :
    (A.through (Layer.reading L τ ν)).tree i = reroute (own τ R') ((A.through L).tree i) :=
  .symm ((reroute_after ..).trans (congrArg (_root_.Quantum.after _) (funext fun _ => reroute_serve ..)))
theorem comp_right (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β) (τ : (z : L'.Z) → Prog Z V (L'.V z)) (ν) :
    L.comp (Layer.reading L' τ ν) = Layer.reading (L.comp L') (own τ L.V) (laws L.ν ν) := by
  have inner : (Layer.reading L' τ ν).inner L.V = fun y s => (L'.inner L.V y s).via (own (own τ L.V) RG) := funext₂ fun y s => by
    rcases y with x | z
    exacts [(right_own ..).symm, rfl]
  simp only [Layer.comp, inner]
  simp only [Layer.reading, Common.via_bind, Common.via_map, Common.via_serve, right_own, Law.nest]
  rfl
theorem comp_left (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β) (τ : (z : L.Z) → Prog Z V (L.V z)) (ν) :
    (Layer.reading L τ ν).comp L' = Layer.reading (L.comp L') (wider τ L'.V) (laws ν L'.ν) := by
  have one {δ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) δ) (s) : (p.via (own τ R')).serve (L'.inner V) s = (p.serve (L'.inner L.V) s).via (own (wider τ L'.V) RG) := by
    rw [Common.serve_via, Common.via_serve]
    refine congrArg (Prog.serve · p s) (funext₂ fun y s => ?_)
    rcases y with x | z
    · exact (serve_call ..).trans (right_wider ..).symm
    · refine (serve_still (V := V) (g' := fun y => call (R := Two RG (Two V L'.V)) (.inr (.inl y))) (fun _ => by rfl) _).trans ?_
      show _ = own (wider τ L'.V) RG (.inr (.inl z)) >>= _
      simp only [own, wider, via_via, via_call]; rfl
  simp only [Layer.comp, Layer.reading, Common.via_bind, Common.via_map, right_wider, Law.nest, one]
  congr 1; funext x s
  simp only [Law.nest, one, Common.via_map]
theorem through_heq (A : Attacker I Q R α) {L L' : Layer I R α I' R' α'} (e : L = L') : HEq (A.through L).tree (A.through L').tree := by subst e; rfl
theorem through_three {I₁ Q₁ α₁ : Type} {R₁ : Q₁ → Type} (A : Attacker I₁ Q₁ R₁ α₁) (H : Layer I₁ R₁ α₁ I R α) (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β)
    (τ : (z : L.Z) → Prog Z V (L.V z)) (ν) (i) : (A.through (H.comp ((Layer.reading L τ ν).comp L'))).tree i =
      reroute (own (own (wider τ L'.V) H.V) RG) ((A.through (H.comp (L.comp L'))).tree i) := by
  have e : H.comp ((Layer.reading L τ ν).comp L') = Layer.reading (H.comp (L.comp L')) (own (wider τ L'.V) H.V) (laws H.ν (laws ν L'.ν)) :=
    (congrArg H.comp (comp_left L L' τ ν)).trans (comp_right H (L.comp L') (wider τ L'.V) (laws ν L'.ν))
  have h := through_heq A e
  exact (congrFun (eq_of_heq h) i).trans (through_reading A (H.comp (L.comp L')) (own (wider τ L'.V) H.V) (laws H.ν (laws ν L'.ν)) i)
theorem through_fields {I₁ Q₁ α₁ : Type} {R₁ : Q₁ → Type} (A : Attacker I₁ Q₁ R₁ α₁) (H : Layer I₁ R₁ α₁ I R α) (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β)
    (τ : (z : L.Z) → Prog Z V (L.V z)) (ν) {f h l} (ef : f = (Layer.reading L τ ν).first) (eh : h = (Layer.reading L τ ν).host) (el : l = (Layer.reading L τ ν).last) (i) :
    (A.through (H.comp (Layer.comp ⟨L.σ, Z, V, ν, f, h, l⟩ L'))).tree i = reroute (own (own (wider τ L'.V) H.V) RG) ((A.through (H.comp (L.comp L'))).tree i) := by
  subst ef eh el; exact through_three A H L L' τ ν i
end

variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z Y : Type} {V : Z → Type} {U : Y → Type} (r : ℕ)
section
variable {P : Above Γ} {M : Model P.scheme} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
/-- Some law for the free source, which no claim reads. -/
def anyLaw : (y : Ask Φ.plan) → PMF y.Ans | .com .. => Common.unif _ | .pad .. => Common.unif _ | .toss .. => Φ.plan.μ | .crs _ => Φ.plan.ν
def overFree := (holding' ν).comp ((rewired (F := (rest C R M).face) (α := Forgery (types Γ)) (free Φ.plan) anyLaw).comp (afterCompiler (R := R) (C := C) M r))
/-- The adversary over ideal coins on the free source, and the route of its oracles to a source. -/
def raisedFree : Quantal P.scheme (overFree (M := M) (Φ := Φ) r ν).V := 𝒜.through (overFree r ν)
def lane (σ : Source Φ.plan U) := own (wider σ.route (afterCompiler (R := R) (C := C) M r).V) V
attribute [local irreducible] wire rewiring in
theorem rewired_host (σ : Source Φ.plan U) (μ) : (rewired (F := (rest C R M).face) (α := Forgery (types Γ)) σ μ).host =
    (Layer.reading (rewired (F := (rest C R M).face) (α := Forgery (types Γ)) (free Φ.plan) anyLaw) σ.route μ).host := by
  have e : own σ.route (Moulin.Engine.Move.Reply (F := (rest C R M).face)) = σ.beside _ := funext fun y => by cases y <;> rfl
  funext y u
  exact .symm ((Common.via_map ..).trans (congrArg _ ((Common.via_serve ..).trans (congrArg (Prog.serve · _ _)
    (funext₂ fun y z => e ▸ rewiring_via σ OnWire.limits u.1 y z)))))
attribute [local irreducible] wire rewiring afterCompiler reroute _root_.Quantum.after Tree.serve in
theorem raised_routed (σ : Source Φ.plan U) (μ) (x) :
    (𝒜.through ((holding' ν).comp ((rewired σ μ).comp (afterCompiler (R := R) (C := C) M r)))).tree x =
      reroute (own (lane (M := M) (V := V) r σ) _) ((raisedFree r 𝒜 ν).tree x) := by
  have := through_fields 𝒜 (holding' ν) (rewired (F := (rest C R M).face) (α := Forgery (types Γ)) (free Φ.plan) anyLaw) (afterCompiler (R := R) (C := C) M r) σ.route μ
    (f := (rewired (F := (rest C R M).face) (α := Forgery (types Γ)) σ μ).first) rfl (rewired_host σ μ)
    (l := (rewired (F := (rest C R M).face) (α := Forgery (types Γ)) σ μ).last) rfl x
  exact this
theorem short_routed : raisedShort r 𝒜 ν = routed (lane (M := M) (V := V) r (points Φ.plan)) (raisedFree r 𝒜 ν) :=
  congrArg (Attacker.mk _ _) (funext (raised_routed r 𝒜 ν (points Φ.plan) (Point.law _)))
theorem long_routed : raised r 𝒜 ν = routed (lane (M := M) (V := V) r (bundles Φ.plan)) (raisedFree r 𝒜 ν) :=
  congrArg (Attacker.mk _ _) (funext (raised_routed r 𝒜 ν (bundles Φ.plan) (Bundle.law _)))
theorem trades_lane : Trades (raisedShortLaw (M := M) (Φ := Φ) r ν) (lane (M := M) (V := V) r (points Φ.plan))
    (raisedLaw (M := M) (Φ := Φ) r ν) (lane (M := M) (V := V) r (bundles Φ.plan)) :=
  Trades.left (Trades.right (fun _ p => (lazy_sources p).symm) _) ν
end
theorem calling_points : Calling (points Φ.plan).route := by rintro (_ | _ | _ | _) <;> exact ⟨_, _, rfl⟩
theorem calling_bundles : Calling (bundles Φ.plan).route := by rintro (_ | _ | _ | _) <;> exact ⟨_, _, rfl⟩
theorem single_bundles : Single (bundles Φ.plan).route := by
  rintro (⟨a, r⟩ | ⟨a, f⟩ | ⟨s, m⟩ | m)
  · exact ⟨.site a, fun y => (y.1 r, y.2 (y.1 r)), fun y => ⟨(fun _ => y.1, fun _ => y.2), rfl⟩, rfl⟩
  · exact ⟨.site a, fun y => y.2 f, fun y => ⟨(fun _ => default, fun _ => y), rfl⟩, rfl⟩
  · exact ⟨.toss s m, id, surjective_id, rfl⟩
  · exact ⟨.crs m, id, surjective_id, rfl⟩
theorem counts_back {O Z₀ : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {V₀ : Z₀ → Type} {τ : (z : Z₀) → Prog Z V (V₀ z)} (u : Single τ) {𝒜 : Quantal S V₀} {q d h M : ℕ}
    (c : (routed τ 𝒜).Counts q d h M) : 𝒜.Counts q d h M := by
  refine ⟨⟨c.1.1, fun x => caps_back u _ (c.1.2 x)⟩, fun x => ?_⟩
  have e {Y : Type} : (fun y : Move S ⊕ Y => !Sum.elim Move.isOracle (fun _ => true) y) = Sum.elim (!Move.isOracle ·) fun _ => false := funext fun y => by cases y <;> rfl
  have := c.2 x
  rw [e] at this ⊢
  exact calls_back u _ _ (skel_reroute _ (𝒜.tree x) ▸ this)
theorem plays_routed {O Z₀ : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {V₀ : Z₀ → Type} (τ : (z : Z₀) → Prog Z V (V₀ z)) (𝒜 : Quantal S V₀) (μ) :
    (routed τ 𝒜).plays μ = fun x => aside μ ((𝒜.shadow x).via (own τ _)) := funext fun _ => congrArg (aside μ) (shadow_reroute ..)
theorem same_routed {O Z₀ : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {V₀ : Z₀ → Type} {τ : (z : Z₀) → Prog Z V (V₀ z)} {τ' : (z : Z₀) → Prog Y U (V₀ z)} {μ μ'}
    (u : Trades μ τ μ' τ') (𝒜 : Quantal S V₀) (x) : Same ((routed τ 𝒜).plays μ x) ((routed τ' 𝒜).plays μ' x) := by
  rw [plays_routed, plays_routed]; exact u.same _

variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary with an ideal dealer and exact draws on the free source, and the route below both databases. -/
def strippedFree := recast (unseeded C (raisedFree r 𝒜 ν))
def road (σ : Source Φ.plan U) := wider (wider (wider (lane (M := All.model D oneKey k n Qr) (V := V) r σ) (Ora₄.Ans (ρ := Γ.ρ))) (Apart.Ans (Γ := Γ))) (Mine₂.Ans (Γ := Γ))
theorem stripped_short : strippedShort r 𝒜 ν = routed (wider (lane r (points Φ.plan)) _) (strippedFree r 𝒜 ν) := by
  rw [strippedShort, short_routed]; erw [unseeded_routed, recast_routed]; rfl
theorem stripped_long : stripped r 𝒜 ν = routed (wider (lane r (bundles Φ.plan)) _) (strippedFree r 𝒜 ν) := by
  rw [stripped, long_routed]; erw [unseeded_routed, recast_routed]; rfl
theorem stacked_short : stacked n Qr C (strippedShort r 𝒜 ν) = routed (road r (points Φ.plan)) (stacked n Qr C (strippedFree r 𝒜 ν)) :=
  (congrArg (stacked n Qr C) (stripped_short r 𝒜 ν)).trans (stacked_routed C calling_points.wider.own.wider ..)
theorem stacked_long : stacked n Qr C (stripped r 𝒜 ν) = routed (road r (bundles Φ.plan)) (stacked n Qr C (strippedFree r 𝒜 ν)) :=
  (congrArg (stacked n Qr C) (stripped_long r 𝒜 ν)).trans (stacked_routed C calling_bundles.wider.own.wider ..)
theorem trades_road : Trades (stackedLaw (Γ := Γ) (strippedShortLaw (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν)) (road r (points Φ.plan))
    (stackedLaw (Γ := Γ) (strippedLaw (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν)) (road r (bundles Φ.plan)) := by
  simp only [stackedLaw, strippedShortLaw, strippedLaw, both_laws]
  exact (((trades_lane r ν).right _).right _).right _
theorem plays_same (x) : Same ((stacked n Qr C (strippedShort r 𝒜 ν)).plays (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) x)
    ((stacked n Qr C (stripped r 𝒜 ν)).plays (stackedLaw (strippedLaw (Φ := Φ) r ν)) x) := by
  have := same_routed (trades_road (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (Φ := Φ) r ν) (stacked n Qr C (strippedFree r 𝒜 ν)) x
  rw [stacked_short, stacked_long]
  exact this
theorem free_counts {q d h l : ℕ} (u : AllCounts 𝒜 q d h l) : (strippedFree r 𝒜 ν).Counts q d (h + 520 * l) (2 * l) :=
  counts_back single_bundles.wider.own.wider (stripped_long r 𝒜 ν ▸ Quantum.Whole.counts_recast (Quantum.Whole.Unseed.counts (raised_counts ν u)))
end Glaze.Game.Quantum.Tossing.Short
