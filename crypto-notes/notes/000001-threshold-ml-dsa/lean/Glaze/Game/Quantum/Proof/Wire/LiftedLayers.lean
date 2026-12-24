import Glaze.Game.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Proof.Tosses.Packed
import Glaze.Game.Quantum.Proof.Tosses.Prints
import Glaze.Game.Quantum.Proof.Joined.Lifted
/-! # The compiler on a source: its two forms, its answers to calls of oracles and its own calls -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Raising
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine Joining
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire (Suite Limits naming wire compiling isTest isHash isStep isMessage onPrim)
open MoulinUnaided.EngineWire.Join (netMark calls_compiling)
open MoulinUnaided.EngineWire.Tosses (Plan Call State)
open OnWire (limits)
open Sess (Costs)
open Sessions (Paid.Flat Paid.Fund Paid.price)

theorem same_run {I Q α J Q' β : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α J R' β) {B B' : I → Prog Q R α} (e : ∀ x, Same (B x) (B' x)) (j : J) :
    Same (L.run B j) (L.run B' j) := by
  have all : (unfolded L B j).Same (unfolded L B' j) := Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve (p := B y.1) (p' := B' y.1) (e y.1) _ _) _
  exact Prog.Same.map (all.serve (keeps L.ν) fun _ => none) Prod.fst

section Sources
variable {P : Plan} {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} (σ : Source P V)
theorem left_beside (p : Prog Q RQ β) : (onLeft (V := Ask.Ans (P := P)) p).via (σ.beside RQ) = onLeft p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext ih)
theorem right_beside (p : Prog (Ask P) Ask.Ans β) : (onRight (RQ := RQ) p).via (σ.beside RQ) = onRight (p.via σ.route) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show σ.beside RQ (.inr x) >>= _ = onRight (σ.route x >>= _)
    rw [onRight, Common.via_bind]
    exact congrArg _ (funext ih)
/-- Each read of the source makes at most `k` calls. -/
def Short (k : ℕ) : Prop := (∀ a r, Law.Plain (fun _ => true) (σ.com a r) k) ∧ (∀ s m, Law.Plain (fun _ => true) (σ.toss s m) k) ∧
  ∀ m, Law.Plain (fun _ => true) (σ.crs m) k
theorem short_points : Short (points P) 2 := ⟨fun _ _ => ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩,
  fun _ _ => ⟨rfl, two_pos, fun _ => trivial⟩, fun _ => ⟨rfl, two_pos, fun _ => trivial⟩⟩
theorem short_bundles : Short (bundles P) 1 := ⟨fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩,
  fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
theorem plain_answer {k : ℕ} (h : Short σ k) (z : State P) (x) : Law.Plain (fun _ => true) (answer σ z x) k := by
  cases x <;> simp only [answer]
  · cases z.com _; exacts [h.1 .., trivial]
  · cases z.toss _; exacts [h.2.1 .., trivial]
  · cases z.crs _; exacts [h.2.2 .., trivial]
/-- The calls of the ideal host on bundles. -/
theorem calls_pieces (z : State P) (s k) : ∀ l, Law.Calls (fun _ => true) (pieces (bundles P) z s k l) l.length
  | [] => trivial
  | j :: l => by
    refine calls_le (n := 1) (Law.calls_map.2 ?_) (fun _ => Law.calls_map.2 (calls_pieces z s k l)) (by simp [Nat.add_comm])
    cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_opening (s j k c v u) (z : State P) : Law.Calls (fun _ => true) (opening (bundles P) s j k c v u z) (P.N + 2) := by
  refine fun r _ pad _ => calls_ite (calls_le (m := 0) (calls_pieces ..) (fun _ => trivial) ?_) trivial
  rw [Finset.length_sort]; have := P.few s; omega
theorem calls_host (x : Call P) (z : State P) : Law.Calls (fun _ => true) (host (bundles P) false x z) (if isG x then 1 else P.N + 2) := by
  have one (x : Bundle P) {γ : Type} (f : x.Ans → γ) : Law.Calls (fun _ => true) (f <$> call (R := Bundle.Ans P) x) 1 := ⟨le_rfl, fun _ => trivial⟩
  have h₁ (a r) : Law.Calls (fun _ => true) ((bundles P).com a r) 1 := ⟨le_rfl, fun _ => trivial⟩
  have h₂ (s m) : Law.Calls (fun _ => true) ((bundles P).toss s m) 1 := ⟨le_rfl, fun _ => trivial⟩
  have h₃ (m) : Law.Calls (fun _ => true) ((bundles P).crs m) 1 := ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact Law.calls_map.2 (Printing.calls_answer h₁ h₂ h₃ z x)
  · exact Printing.calls_veiled h₁ h₂ h₃ (.commit s j) z
  · simp only [host]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [trivial, fun v _ u _ => calls_opening s j k c v u z, trivial]
  · exact Printing.calls_veiled h₁ h₂ h₃ (.read s k r) z
theorem costs_onRight {c : Q → ℕ} {p n : ℕ} {u : Prog Z V β} (h : Law.Calls (fun _ => true) u n) : Costs (Paid.price c p) (onRight (RQ := RQ) u) (p * n) :=
  ((Costs.of_marked h p).of_le (c := fun _ => p) fun _ => by simp).via fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
end Sources

section Compiler
variable {G : Setup} {F : Face G} {Φ : Suite G} {α Z : Type} {V : Z → Type} (σ : Source Φ.plan V) (L : Limits) (S : Crs (naming L G).N)
theorem tosser_via (x z) : (tosser (F := F) (free Φ.plan) L S x z).via (σ.beside _) = tosser σ L S x z := by
  have e (x : Call Φ.plan) : (onRight (RQ := Moulin.Engine.Move.Reply (F := F)) (host (free Φ.plan) false x z)).via (σ.beside _) = onRight (host σ false x z) := by
    rw [right_beside, via_host, free_via]
  rcases x with x | ⟨s, j⟩ | ⟨⟨s, e'⟩, i, d⟩ | ⟨s, k, r⟩
  · exact e (.G x)
  · exact e (.commit s j)
  · rw [tosser, tosser]
    split
    · simp only [Common.via_bind, left_beside, via_draw, right_beside, via_opening, free_via]
    · exact e (.reveal (s, e') i d)
  · exact e (.read s k r)
theorem rewiring_via (x z) : (rewiring (F := F) (free Φ.plan) L S x z).via (σ.beside _) = rewiring σ L S x z := by
  rcases x with x | (_ | _ | _ | _ | x | _)
  case inr.toss => exact (Common.via_map ..).trans (congrArg _ (tosser_via σ L S x _))
  all_goals exact left_beside ..
attribute [local irreducible] wire rewiring in
theorem rewired_run (ν) (ν₀) (A : MoulinUnaided.EngineWire.Attacker F Φ α) (x) :
    (rewired σ ν).run A x = aside ν ((unfolded (rewired (free Φ.plan) ν₀) A x).via (σ.beside _)) := by
  refine congrArg (aside ν) ?_
  have one (y u) : ((rewired (F := F) (α := α) (free Φ.plan) ν₀).host y u).via (σ.beside _) = (rewired (α := α) σ ν).host y u :=
    (Common.via_map ..).trans (congrArg _ ((Common.via_serve ..).trans (congrArg (Prog.serve · _ _) (funext₂ (rewiring_via σ limits u.1)))))
  refine .symm ((Common.via_bind _ ((A _).serve _ _) _).trans (congrArg (· >>= _) ((Common.via_serve ..).trans (congrArg (Prog.serve · _ _) (funext₂ one)))))
/-- **The compiler on points and on bundles is one program.** -/
theorem same_compilers (A : MoulinUnaided.EngineWire.Attacker F Φ α) (x) : Same ((byPoints Φ).run A x) ((byBundles Φ).run A x) := by
  let ν₀ : (y : Ask Φ.plan) → PMF y.Ans := fun | .com .. => Common.unif _ | .pad .. => Common.unif _ | .toss .. => Φ.plan.μ | .crs _ => Φ.plan.ν
  rw [byPoints, byBundles, rewired_run _ _ ν₀, rewired_run _ _ ν₀]
  exact same_sources _
/-- The weight of a call of the channel code, with `p` for a private call. -/
def primCost (b : F.Q → Bool) (t : Bool) (p : ℕ) (y : MoulinUnaided.EngineWire.Op F ⊕ MoulinUnaided.EngineWire.Prim Φ) : ℕ :=
  (MoulinUnaided.EngineWire.Join.mark b t y).toNat + (p * (onPrim isHash y).toNat + 130 * p * (onPrim isStep y).toNat)
def moveWeight (b : F.Q → Bool) (t : Bool) (p : ℕ) (x : MoulinUnaided.EngineWire.Move F Φ) : ℕ :=
  MoulinUnaided.EngineWire.Join.weight b t x + (p * (MoulinUnaided.EngineWire.isG x).toNat + 130 * p * (4 * (isMessage x).toNat))
variable (b : F.Q → Bool) (t : Bool) (p : ℕ)
theorem costs_wired (W x w) : Costs (primCost (Φ := Φ) b t p) (wire L W x w) (moveWeight b t p x) := by
  have h₁ := MoulinUnaided.EngineWire.calls_wire (F := F) (Γ := Φ) (o := isHash) (a := 0) (b := 1) (c := 0) (fun x => by simp) L W x w
  have h₂ := MoulinUnaided.EngineWire.calls_wire (F := F) (Γ := Φ) (o := isStep) (a := 0) (b := 0) (c := 1) (fun x => by simp) L W x w
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one] at h₁ h₂
  exact (costs_of_calls' (MoulinUnaided.EngineWire.Join.calls_wire L W x w).law).add ((Costs.of_marked h₁.law p).add (Costs.of_marked h₂.law (130 * p)))
set_option maxRecDepth 4000 in
theorem costs_rewiring (y z) : Costs (Paid.price (fun y => (netMark b t y).toNat) p) (rewiring (F := F) (bundles Φ.plan) L S y z) (primCost b t p y) := by
  have old (y z) : Costs (Paid.price (Z := Bundle Φ.plan) (fun y => (netMark b t y).toNat) p) (onLeft (V := Bundle.Ans Φ.plan) (compiling (F := F) (Γ := Φ) L S y z)) (primCost b t p y) :=
    (Sessions.Paid.costs_via (costs_of_calls' ((calls_compiling L S y z).mono (one_mul _).le).law)).mono (Nat.le_add_right ..)
  have own (x : Call Φ.plan) (z) := costs_onRight (RQ := Moulin.Engine.Move.Reply (F := F)) (c := fun y => (netMark b t y).toNat) (p := p) (calls_host x z)
  rcases y with y | (_ | _ | _ | _ | x | _)
  case inr.toss =>
    refine Costs.map ?_
    rcases x with x | ⟨s, j⟩ | ⟨⟨s, e⟩, i, d⟩ | ⟨s, k, r⟩
    · exact (own (.G x) _).mono (by simp [primCost, isG, onPrim, isHash]; omega)
    · exact (own (.commit s j) _).mono (by simp [primCost, isG, onPrim, isStep, isHash, Nat.mul_comm])
    · rw [tosser]
      split
      · refine Costs.bind_le (a := t.toNat) (b := p * 130) ⟨le_rfl, fun _ => trivial⟩ (fun _ => Costs.free_bind ⟨le_rfl, fun _ => trivial⟩ fun _ =>
          Costs.sample_bind fun _ => Costs.sample_bind fun _ => costs_onRight (calls_opening (P := Φ.plan) _ _ _ _ _ _ _)) ?_
        simp [primCost, MoulinUnaided.EngineWire.Join.mark, onPrim, isStep, isHash, Nat.mul_comm]
      · exact (own (.reveal (s, e) i d) _).mono (by simp [primCost, isG, onPrim, isStep, isHash, Nat.mul_comm])
    · exact (own (.read s k r) _).mono (by simp [primCost, isG, onPrim, isStep, isHash, Nat.mul_comm])
  all_goals exact old ..
theorem flat_bundles : Paid.Flat (byBundles (F := F) (α := α) Φ) (fun y => (netMark b t y).toNat) p (moveWeight b t p) 0 :=
  ⟨fun _ => trivial, fun x _ => Costs.map (Costs.serve (costs_rewiring limits _ b t p) (costs_wired limits b t p _ x _) _), fun _ _ => trivial⟩
end Compiler

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem wire_hashed {x : MoulinUnaided.EngineWire.Move (rest C R M).face Φ} (h : isHashed x) : (∃ z, x = .base (.inl (.oracle z))) ∨ ∃ y, x = .G y := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h
theorem profile_rewired {Z : Type} {V : Z → Type} {σ : Source Φ.plan V} {k : ℕ} (h : Short σ k) (ν) :
    (rewired (α := Forgery (types Γ)) σ ν).Profile (isHashed (M := M)) OnEngine.isOracle (max · k) := by
  intro x s hx
  obtain ⟨z, rfl⟩ | ⟨y, rfl⟩ := wire_hashed hx
  · exact ⟨.ask (.inl (.base (.inl (.oracle z)))) .ret, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨onRight (answer σ s.2.2.2.toss y), ?_, fun _ => weigh_plain ((plain_answer σ h _ y).mono (le_max_right ..))⟩
    have e (q : Prog (Moulin.Engine.Move (rest C R M).face ⊕ Z) (Two Moulin.Engine.Move.Reply V) y.Ans) : (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
        (((fun r => (r.1, s.2.2.1, { s.2.2.2 with toss := r.2 })) <$> (·, s.2.2.2.toss) <$> q) >>= fun r => pure ((r.1, s.2.1), r.2)) = (·, s) <$> q := by
      induction q with
      | ret a => rfl
      | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
      | ask y f ih => exact congrArg (Prog.ask y) (funext ih)
    have e' : onRight (RQ := Moulin.Engine.Move.Reply (F := (rest C R M).face)) ((·, s.2.2.2.toss) <$> answer σ s.2.2.2.toss y) =
        (·, s.2.2.2.toss) <$> onRight (answer σ s.2.2.2.toss y) := Common.via_map ..
    refine .trans ?_ (e _)
    erw [← e']; rfl
theorem profile_points : (overPoints M Φ r).Profile isHashed Move.isOracle (max · 2) :=
  Pass.profile_comp (profile_rewired short_points _) (Pass.profile_comp profile_simulator profile_translation)
theorem profile_bundles : (overBundles M Φ r).Profile isHashed Move.isOracle (max · 1) :=
  Pass.profile_comp (profile_rewired short_bundles _) (Pass.profile_comp profile_simulator profile_translation)
attribute [local irreducible] byPoints byBundles afterCompiler in
theorem same_layers (A : OnWire.Attacker M Φ) (x) : Same ((overPoints M Φ r).run A x) ((overBundles M Φ r).run A x) := by
  rw [overPoints, overBundles, composes, composes]
  exact same_run _ (same_compilers A) x
theorem fund_bundles (c : Move P.scheme → Bool) (t : Bool) (p : ℕ) (h : ∀ z, c (.ideal none z) = t) : Paid.Fund (overBundles M Φ r) (fun y => (c y).toNat) p
    (moveWeight (F := (rest C R M).face) (Sum.elim c fun _ => t) t p) (fun _ _ => True) 0 :=
  (flat_bundles _ t p).comp ((flat_simulator c t p).comp (flat_translation c t p h).fund)
end Glaze.Game.Quantum.Tossing.Raising
