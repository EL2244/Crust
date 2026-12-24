import Freshet.Dealing.Proof.Plan
import RangeKeys.Proof.OuterFixed
/-! # The preparation's game as one program on `H`, with the other oracles private

The first steps of the proof that a forged vouch forges an identity key (`VouchStep`), after range keys' own
(`RangeKeys.Proof.OuterBase`): the game's code runs with `H` below and a table for the other oracles (`down`), which
leaves the law of the game unchanged (`lazy_down`), and the run splits into the identity keys with the adversary's run
(`body`) and the verifier's tests (`play_eq`). -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q α β σ : Type} {R : Q → Type}

instance : Finite (Coins G) := by
  haveI : Finite (Lot G → Op × (Fin G.f → Op)) := inferInstance
  haveI : Finite (Lot G → Fin G.f → Op) := inferInstance
  haveI : Finite (Lot G → Fin G.f → Share G) := inferInstance
  haveI : Finite (Op × (Fin G.f → Op)) := inferInstance
  haveI : Finite (Fin G.V → Fin 4 → Row G) := inferInstance
  haveI : Finite (Fin G.reps → Fq × (Fin G.f → Fq)) := inferInstance
  haveI : Finite (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq)) := inferInstance
  exact Finite.of_injective (fun c : Coins G =>
    (c.seed, c.opCoef, c.extra, c.master, c.rows, c.maskF, c.maskE)) fun a b h => by
      cases a; cases b; simp_all
instance : Countable (Coins G) := Finite.to_countable
instance : Finite (Weights G) := by
  haveI : Finite (Fin G.reps → (Fin G.chunks → Fq) × (Fin 128 → Fq)) := inferInstance
  haveI : Finite (Fin G.repsE → (Lot G → Fq) × (Fin (G.views.Gp * 256) → Fq)) := inferInstance
  exact Finite.of_injective (fun w : Weights G => (w.f, w.e)) fun a b h => by cases a; cases b; simp_all
instance : Countable (Weights G) := Finite.to_countable
instance countableGIn (z : Views.GIn G.views) : Countable z.Ans := by
  cases z <;> (dsimp only [Views.GIn.Ans]; infer_instance)
instance countablePoint (z : Point G) : Countable z.Ans := by
  cases z with
  | g z => exact countableGIn z
  | _ => dsimp only [Point.Ans]; infer_instance

/-! ## Private oracles for all points but those of `H` -/
/-- `H` of the game. -/
def hashG (x : Bytes) : O G Out := read (.h x)
/-- Code of the game, with `H` below and a table for the other points. -/
def down (o : O G α) (T : Tab (Point.Ans (G := G))) : P (α × Tab (Point.Ans (G := G))) :=
  (o.via (apart call)).serve (keeps Point.law) T
theorem down_pure (a : α) (T) : down (pure a : O G α) T = pure (a, T) := rfl
theorem down_bind (o : O G α) (f : α → O G β) (T) : down (o >>= f) T = down o T >>= fun r => down (f r.1) r.2 := by
  simp only [down, Common.via_bind, serve_seq]
theorem down_map (o : O G α) (f : α → β) (T) : down (f <$> o) T = (fun r => (f r.1, r.2)) <$> down o T := by
  simp only [down, Common.via_map, serve_map]
theorem down_sample (p : PMF α) (T) : down (sample p : O G α) T = (·, T) <$> sample p := rfl
theorem down_hash (p : P α) (T) : down (p.via hashG : O G α) T = (·, T) <$> p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [Common.via_bind, Common.via_sample, down_bind, down_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : down (hashG x : O G Out) T = (·, T) <$> call x := rfl
    simp only [Common.via_bind, Common.via_call, down_bind, this, bind_map_left, ih, _root_.map_bind]
def spot : Point G → Bytes ⊕ Point G | .h x => .inl x | z => .inr z
def spotted : (z : Point G) → Two (fun _ => Out) Point.Ans (spot z) → z.Ans
  | .h _, v | .g _, v | .commit .., v | .draw .., v | .list .., v | .salt .., v | .root .., v | .header .., v
  | .weights .., v | .tab .., v | .coins .., v => v
theorem lazy_down (o : O G α) :
    lazy (fun _ => unif Out) (Prod.fst <$> down o fun _ => none) (fun _ => none) = lazy Point.law o fun _ => none := by
  rw [down, moved, ← lazy_renamed (e := spot) (m := spotted)
    (ν' := fun | .inl _ => unif Out | .inr z => Point.law z) (T' := fun _ => none) ?_ ?_ o (fun _ => none) fun _ => rfl]
  · have : o.via (apart call) = renamed spot spotted o := by
      rw [renamed, show (fun z (_ : Unit) => (fun v => (spotted z v, ())) <$> call (spot z)) =
        fun z s => (·, s) <$> apart (G := G) call z from funext fun z => by cases z <;> rfl, serve_still]
      simp only [Functor.map_map, id_map']
    rw [this]; congr 1 <;> (funext c; rcases c with c | c <;> rfl)
  · intro x y h; cases x <;> cases y <;> simp_all [spot]
  · intro z; cases z <;> exact PMF.map_id _

/-! ## The run of the game -/
/-- The identity keys, with their secret parts. -/
abbrev Pairs (G : Setting) := Party G → G.Γ.PK × G.Γ.SK
/-- The identity keys, the adversary's output and the last state. -/
def body (a : Rho × Mat) (𝒜 : Adversary G) : O G (Pairs G × Forgery G × State G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via hashG
  (k, ·) <$> ((𝒜 (a, fun i => (k i).1)).serve (host a) .empty).via (below fun i => (k i).2)
theorem play_eq (a : Rho × Mat) (𝒜 : Adversary G) : play a 𝒜 = body a 𝒜 >>= fun r =>
    (fun ok => (⟨a, fun i => (r.1 i).1, r.2.1, ok, r.2.2⟩ : Ending G)) <$> passes a (fun i => (r.1 i).1) r.2.1 := by
  simp only [play, body, LawfulMonad.bind_assoc, bind_map_left, bind_pure_comp]; rfl
end Freshet.Dealing
