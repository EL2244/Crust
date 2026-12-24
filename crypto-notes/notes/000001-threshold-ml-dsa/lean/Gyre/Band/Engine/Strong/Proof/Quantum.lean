import Gyre.Band.Engine.Proof.QuantumStock
import Gyre.Band.Engine.Strong.Statement.Quantum
import Gyre.Band.Engine.Strong.Proof.Join
import Gyre.Band.Engine.Proof.Quantum
import Gyre.Engine.Proof.Top
import Gyre.Engine.Proof.Release
import Gyre.Engine.Proof.Other
/-! # The strong form with wide masks from the rule Search, and for quantum adversaries -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset Quantum
open Gyre.Band.Engine (band)
open Gyre.Engine.Strong (sum_shift)

theorem byRule' : ByRule := fun p H E 𝒜 NG N a e ok he ha rule => by
  have h1 : BelowReleased H E 𝒜 NG N e := (toLate thetaExists step_parts_twin stepRelease stepOther 𝒜 NG N ok).trans
    (add_le_add (le_of_eq (by simp only [late_released])) (luckRule band H E coinFew ok 𝒜 he ha rule))
  refine ⟨h1, fun L hL => h1.trans (add_le_add_left ?_ _)⟩
  refine (sum_le_sum fun g _ => Band.Released.unforgeable H E N L _ (starts H E g N 𝒜) hL).trans_eq ?_
  exact sum_shift _ _ _ _ _ _
theorem againstQuantum' : AgainstQuantum := fun p H E A NG N a q d k ok caps ha => by
  have l := luck_nonneg p
  refine byRule' p H E _ NG N a _ ok (by positivity) ha fun W X Z Y V Γ ε' R o m f => ?_
  refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.N * a) (luck p) W X Z Y V Γ ε' R o m f).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (roots_le (by positivity) (by positivity)).trans_eq ?_
  push_cast; ring
/-- Under a layer with no private oracle, both layers together make few calls of oracles. -/
theorem own_comp {p : Setup} (H : Bytes → Out) (E : Rho → Mat) {J G β : Type} {RG : G → Type} (g N : ℕ) (L' : Outer H E J RG β) (e : IsEmpty L'.Z)
    (A : Unit → Adversary p) {M : ℕ} (hM : Sends hashes A M) : ((releasedLayer (p := p) H E g N).comp L').Own hashes
      (Sum.elim (fun _ => false) fun _ => true) A (perMove p * (M + 2)) := by
  have right0 {γ : Type} (c : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := Ask.Reply (p := p)) c).Calls
      (Sum.elim (fun _ => false) fun _ => true) 0 := by
    induction c with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (e.false z).elim]
  have inner {γ : Type} {c} {m : ℕ} (h : Prog.Calls Sum.isRight c m) (s) : (Prog.serve (α := γ) (L'.inner (Ask.Reply (p := p))) c s).Calls
      (Sum.elim (fun _ => false) fun _ => true) (1 * m) :=
    Prog.Calls.serve (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) _ ⟨fun i => ?_, fun x s hx _ => ?_, fun a s _ => ?_⟩
  · exact Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (m := 0) (.map (.sample _ _)) _)) (Nat.zero_le _)).law
  · exact Law.calls_iff.1 (Prog.Calls.map ((inner (.map (Band.Engine.answer_asks H E _ _ x _ hx)) _).mono (by simp))).law
  · exact ((inner (m := 0) (.pure _ _) _).bind_le (fun _ => right0 _) (Nat.zero_le _)).law
theorem released_run (H E) (g N : ℕ) {p : Setup} (𝒜 : Adversary p) (pk) :
    (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Coins p))) (funext fun ω => aside_beside Ask.law
    (fun k : Online.Key × Coins p => answer band H E (late H E g N k.1 k.2) k.2) 𝒜 (pk, ω) _ (·.2))
theorem staysQuantum' : StaysQuantum := fun p H E g N => by
  refine ⟨released_run H E g N, ?_, fun L => ?_⟩
  · intro J G β RG _ L' hz A q d h M caps sends
    let L := (releasedLayer (p := p) H E g N).comp L'
    have one : Law.Pointwise hashes (Sum.elim (fun _ => false) fun _ => true) 1 L.host := fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl (.inl x))) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A L hashes (fun _ => false) q d h _
      (own_comp H E g N L' hz A.shadow sends)).1 1 caps one
    rw [Nat.one_mul] at w
    obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
    have s (j) := (s' j).trans ((s'' j).aside L.ν)
    refine ⟨b, fun j => ?_⟩
    rw [← Hop.run_comp]; exact s j
  · intro W
    have e₀ : ∃ k, ∀ B pk, Band.Released.toBand W B pk = Prod.fst <$> (B pk).serve (σ := List Band.Shown) k [] :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨k, e₀⟩ := e₀
    have e (pk) : ∃ f, ∀ B, Band.toStock W L B pk = (B pk).via f := ⟨_, fun _ => rfl⟩
    choose f e using e
    obtain ⟨L', z, h⟩ := layer_of (α := Bytes × Sig) pure id [] (fun pk x u => (k x u).via (f pk)) fun _ r => pure r.1
    refine ⟨L', z, fun B => (h B).trans (funext fun pk => ?_)⟩
    rw [pure_bind, e]
    refine Eq.trans ?_ (congrArg (Prog.via (f pk)) (e₀ B pk)).symm
    rw [via_map, via_serve]; rfl
theorem run_keep (H E B) : (keepLayer H E).run B = Band.Released.toBand (.plain H E) B := funext fun pk => by
  refine (run_codeLayer ..).trans ?_
  rw [pure_bind]
  unfold Band.Released.toBand
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun xs => ?_)) (funext fun r => rfl)
  rcases x with y | x | i <;> rfl
theorem quantumToStock' : QuantumToStock := fun p H E A NG N a q d h M L ok caps ha sends hL => by
  have e (g) : (releasedLayer H E g N).run A.shadow = toReleased H E g N (A.shadow ()) := funext (released_run H E g N (A.shadow ()))
  refine byForgers H E L (fun B => Band.toStock _ L (Band.Released.toBand _ B))
    (fun k B j => by rw [Hop.run_comp, run_keep, Band.Engine.run_stock]) (fun _ => inferInstanceAs (IsEmpty (Empty ⊕ Empty)))
    (fun g => (staysQuantum' p H E g N).2.1) caps sends
    (fun g => Band.asksOnce' _ L N _ (Band.Released.reduces' H E N _ ?_).2) ?_
  · rw [e]; exact starts H E g N _
  · simp only [e, ← add_assoc]; exact (againstQuantum' p H E A NG N a q d h ok caps ha).2 L hL
end Gyre.Engine.BandStrong
