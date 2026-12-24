import Graupel.Keygen.Quantum.Proof.Early.Tools
import Graupel.Keygen.Quantum.Proof.Early.Plan
import Graupel.Keygen.Program.Proof.Quantum
import MoulinUnaided.Proof.Active.EngineCalls
/-! # The whole game as a caller of the tosses -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Function Common Common.Channels MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs Top)
open Program.Fixed (prims wired)
open scoped ENNReal
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (K : After F α)
  (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α)

/-- The game over ideal tags and ciphertexts, with the later game inside. -/
def caller : Prog (Tosses.Call Γ.plan) (Tosses.Call.Ans _) Prop := Prod.fst <$> (prims ρ K C).serve toTosses (.init Γ)
abbrev Side (Γ : Suite G) := Prog (Tosses.Call Γ.plan ⊕ K.Z) (Two (Tosses.Call.Ans _) K.V)
def beneath (s : Crs G) : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Gadgets Γ →
    Side K Γ (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Gadgets Γ)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$>
      ((ofCoins (parties ρ s x z.1.1)).serve K.around z.1.2).via fun y => .ask (.inr y) .ret
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> (toTosses x z.2).via fun y => .ask (.inl y) .ret
variable (Γ) in
/-- The same game as a layer, with the oracles of the later game private. -/
@[reducible] def playing : Layer (F.I × Crs G) (Two (Op.Ans F) (Prim.Ans Γ)) α Unit (Tosses.Call.Ans Γ.plan) Prop where
  σ := Crs G × (Parties G × K.σ) × Gadgets Γ
  Z := K.Z
  V := K.V
  ν := K.ν
  first _ := constants >>= fun s => (fun y => ((y.1, s), s, (⟨[], [], 0⟩, y.2), .init Γ)) <$> K.init.via fun y => .ask (.inr y) .ret
  host x u := (fun r => (r.1, u.1, r.2)) <$> beneath ρ K u.1 x u.2
  last a u := ((· = true) <$> K.last a u.2.1.2).via fun y => .ask (.inr y) .ret
theorem caller_same : (caller ρ K C).Same ((playing Γ ρ K).run C ()) := fun τ g t => ext_mean fun φ => by
  rw [caller, Layer.run, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, prims, mean_lawWith_draw]
  dsimp only [playing]
  rw [LawfulMonad.bind_assoc, mean_lawWith_seq, lawWith_constants, mean_map]
  refine mean_congr _ fun s _ => ?_
  erw [mean_lawWith_draw, bind_map_left, mean_lawWith_seq, keeps_side, mean_map]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine (law_inside (ops ρ K s) (MoulinUnaided.EngineWire.verdict K) (under g toTosses) _ (fun a b => ((s, a.1, b.1), a.2, b.2)) (fun x a b => ?_) (fun x a b => ?_)
    _ _ (fun x a b => ?_) _ ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ, t)).symm
  · simp only [under, beneath, lawWith_map]
    erw [keeps_side]; simp only [ops, PMF.map_comp]; rfl
  · simp only [under, beneath, lawWith_map]
    erw [keeps_below]; simp only [PMF.map_comp]; rfl
  · dsimp only; erw [keeps_side]; rw [MoulinUnaided.EngineWire.verdict, mean_map, mean_map]

/-! ## Counts -/
variable {c : F.Q → Bool}
/-- The marked calls of the later game and the calls of G, among moves and among the calls of the channel code. -/
def moveMark (c : F.Q → Bool) : Move F Γ → Bool | .base y => c y | .G _ => true | _ => false
def codeMark (c : F.Q → Bool) : Op F ⊕ Prim Γ → Bool | .inl (.base y) => c y | .inr (.toss (.G _)) => true | _ => false
theorem wire_pointwise (W) : Law.Pointwise (moveMark c) (codeMark c) 1 (wire (F := F) (Γ := Γ) L W) := fun x w hx => by
  cases x with
  | base y => exact ⟨op (.base y), ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
  | G y => exact ⟨prim (.toss (.G y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem wire_quiet (W) (x : Move F Γ) (w) (hx : ¬ moveMark c x) : Law.Calls (codeMark c) (wire L W x w) 0 := by
  refine calls_or (o := Join.mark c false) (o' := onPrim isHash) (n := 0) (n' := 0) ?_ ?_ ?_
  · rintro ((_ | _ | _ | _ | _) | _ | _ | _ | _ | (_ | _ | _ | _) | _) h <;> first | exact .inl h | exact .inr rfl
  · refine Law.calls_mono (Join.calls_wire L W x w).law ?_
    cases x <;> first | exact le_rfl | simpa [moveMark, Join.weight] using hx
  · refine Law.calls_mono (calls_wire (a := 0) (b := 1) (c := 0) (fun x => by simp) L W x w).law ?_
    cases x <;> first | exact absurd rfl hx | simp [isG]
theorem calls_side {Q Z β : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} (p : Prog Z V β) :
    Law.Calls (onBelow o) (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) _)) 0 :=
  MoulinUnaided.Joined.via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0).law
theorem calls_beneath {o : Tosses.Call Γ.plan → Bool} {o' : Prim Γ → Bool} (e : ∀ y, o (y) → o' (.toss y)) (s) (x : Op F ⊕ Prim Γ) (z) :
    Law.Calls (onBelow o) (beneath ρ K s x z) (onPrim o' x).toNat := by
  rcases x with x | x
  · exact Law.calls_map.2 (calls_side _)
  refine Law.calls_map.2 ?_
  cases x with
  | toss y => exact ⟨by have := e y; revert this; simp only [onPrim, onBelow, Sum.elim_inl, Sum.elim_inr]; cases o y <;> cases o' (.toss y) <;> simp,
      fun _ => trivial⟩
  | _ => exact fun _ _ => trivial
variable {C}
attribute [local irreducible] constants in
theorem acts_caller (pw : Law.Pointwise c (fun _ => true) 1 K.answer)
    (base : ∀ s y z, c y → Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y))
    {q d h} (u : Acts (codeMark c) q d h C) : Acts (· matches .G _) q d h fun _ : Unit => caller ρ K C := by
  have ne : ∀ x : Op F ⊕ Prim Γ, Nonempty (Two (Op.Ans F) (Prim.Ans Γ) x) := by
    rintro ((_ | _ | _ | _ | _) | _ | _ | _ | _ | ((_ | _ | _) | _ | _ | _) | _) <;> infer_instance
  have := u.run (o' := (· matches .G _)) (c := fun _ => false) (M := 0) (playing Γ ρ K) (k := 1) (w₁ := 0) (w := 0) (w₃ := 0)
    (B := fun _ => True) (fun x u hx => ?_) (fun _ => (Prog.Calls.none _ 0).law) (fun _ => ?_) (fun x u hx _ => ?_) fun a u _ => calls_side _
  · exact this.same fun _ => caller_same ρ K C
  · rcases x with (y | _ | _ | _ | _) | _ | _ | _ | _ | (y | _ | _ | _) | _ <;> try cases hx
    · obtain ⟨f, v, e⟩ := Program.Quantum.around_base pw hx (fun r => (some r, u.2.1.1)) u.2.1.2
      refine ⟨some <$> f.via fun y => .ask (.inr y) .ret, leans_map (leans_side v) _, ?_⟩
      simp only [playing, beneath, parties]
      rw [base _ _ _ hx]
      erw [Functor.map_map, e]
      simp only [via_map, Functor.map_map]
    · exact ⟨.ask (.inl (.G y)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · exact Law.calls_iff.1 (Hop.calls_add (n := 0) (m := 0) (Apart.constants_free _).law fun _ => Law.calls_map.2 (calls_side _))
  · refine Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (calls_beneath ρ K (o' := isHash) (by rintro (_ | _ | _ | _) <;> exact id) _ x _) ?_))
    rcases x with _ | _ | _ | _ | _ | (y | _ | _ | _) | _ <;> first | exact le_rfl | exact absurd rfl hx
theorem steps_caller {n} (u : ∀ x, (C x).Calls (onPrim isStep) n) : Law.Calls (fun x => !(x matches .G _)) (caller ρ K C) n := by
  have : (prims ρ K C).Calls isStep n := fun s y => calls_inside _ _ (u _) _
  refine (((Prog.Calls.serve (k := 1) (fun x s => ?_) this _).mono (by omega)).map).law
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) | _ <;> first | exact fun _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Early
