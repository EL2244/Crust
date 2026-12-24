import RangeKeys.Proof.Plan
import Common.Hops.Proof.LawPlay
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Relabel
import Common.Tools.Verify
/-! # The real game as one program, and code of the game behind private oracles -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

instance : Countable (Coins G) :=
  Injective.countable (f := fun c : Coins G => (c.x, c.op, c.coef)) fun a b h => by cases a; cases b; simp_all
instance countablePoint (z : Point G) : Countable z.Ans := by cases z <;> (dsimp only [Point.Ans]; infer_instance)

/-! ## Private oracles for all points but those of `H` -/
/-- Code of the game, with `H` below and a table for the other points. -/
def down (o : O G α) (T : Tab (Point.Ans (G := G))) : P (α × Tab (Point.Ans (G := G))) :=
  (o.via (apart call)).serve (keeps Point.law) T
theorem down_pure (a : α) (T) : down (pure a : O G α) T = pure (a, T) := rfl
theorem down_bind (o : O G α) (f : α → O G β) (T) : down (o >>= f) T = down o T >>= fun r => down (f r.1) r.2 := by
  simp only [down, Common.via_bind, serve_seq]
theorem down_map (o : O G α) (f : α → β) (T) : down (f <$> o) T = (fun r => (f r.1, r.2)) <$> down o T := by
  simp only [down, Common.via_map, serve_map]
theorem down_sample (p : PMF α) (T) : down (sample p : O G α) T = (·, T) <$> sample p := rfl
theorem down_hash (p : P α) (T) : down (p.via hash : O G α) T = (·, T) <$> p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [Common.via_bind, Common.via_sample, down_bind, down_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih =>
    have : down (hash x : O G Out) T = (·, T) <$> call x := rfl
    simp only [Common.via_bind, Common.via_call, down_bind, this, bind_map_left, ih, _root_.map_bind]
def spot : Point G → Bytes ⊕ Point G | .h x => .inl x | z => .inr z
def spotted : (z : Point G) → Two (fun _ => Out) Point.Ans (spot z) → z.Ans | .h _, v | .g .., v | .coins _, v => v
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

/-! ## The run of the real game -/
/-- The identity keys, the adversary's output and the last state. -/
def body (a : Rho × Mat) (𝒜 : Adversary G) : O G (Pairs G × Forgery G × State G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via hash
  (k, ·) <$> ((𝒜 (a, fun i => (k i).1)).serve (host a) .empty).via (below a.2 fun i => (k i).2)
theorem play_eq (a : Rho × Mat) (𝒜 : Adversary G) : play a 𝒜 = body a 𝒜 >>= fun r =>
    (fun ok => ⟨a, fun i => (r.1 i).1, r.2.1, ok, r.2.2⟩) <$> (passes a (fun i => (r.1 i).1) r.2.1).via hash := by
  simp only [play, body, LawfulMonad.bind_assoc, bind_map_left, bind_pure_comp]
theorem serve_const {C : Type} (h : C → (x : Q) → σ → Prog Q' R' (R x × σ)) (c : C) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (u : C × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (c, s) =
      (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, ih, _root_.map_bind]
theorem serve_nest_still {Q'' : Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (g : (y : Q') → Prog Q'' R'' (R' y)) (p : Prog Q R α) (s : σ) :
    p.serve (Law.nest h fun y (u : Unit) => (·, u) <$> g y) (s, ()) = (fun r => (r.1, r.2, ())) <$> (p.serve h s).via g := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih, _root_.map_bind, Common.via_bind, Common.via_sample]
  | hc x k ih =>
    simp only [serve_seq, serve_call, Law.nest, serve_still, Functor.map_map, bind_map_left, _root_.map_bind, Common.via_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A game made by `around`, as one program on its oracles. -/
theorem around_play {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (src : Unit → Under Nothing V (Rho × Mat))
    (h : Bytes → Under Nothing V Out) (start : σ) (meet : Meet G Nothing V σ) (last) (𝒜 : Adversary G) :
    (Game.play (around ν src h start meet last) 𝒜 : Prog Z V Bool) = raise (src ()) >>= fun a =>
      raise (each G.N fun _ => G.Γ.keygen.via h) >>= fun k =>
        (𝒜 (a, fun i => (k i).1)).serve (fun x u => raise (Law.nest (host a) (meetAll h meet a.2 k) x u)) (.empty, start) >>=
          fun r => raise (last a (fun i => (k i).1) r.1 r.2.1) := by
  show Hop.play (Z := Z) (V := V) (raise (src () >>= fun a => (each G.N fun _ => G.Γ.keygen.via h) >>= fun k =>
      pure ((a, fun j => (k j).1), (a, k), State.empty, start)))
    (fun x (u : ((Rho × Mat) × Pairs G) × State G × σ) =>
      raise ((fun r => (r.1, u.1, r.2)) <$> Law.nest (host u.1.1) (meetAll h meet u.1.1.2 u.1.2) x u.2))
    (fun f u => raise (last u.1.1 (fun j => (u.1.2 j).1) f u.2.1)) 𝒜 = _
  simp only [Hop.play, raise_bind, raise_map, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  show Prog.serve _ _ ((a, k), State.empty, start) >>= _ = _
  rw [serve_const (fun (c : (Rho × Mat) × Pairs G) x u => raise (Law.nest (host c.1) (meetAll h meet c.1.2 c.2) x u)) (a, k)]
  simp only [bind_map_left]
theorem realGame_play (𝒜 : Adversary G) : (realGame G).play 𝒜 = sample (unif _) >>= fun a => body a 𝒜 >>= fun r =>
    (fun x => decide (Core false a r.2.1 x r.2.2)) <$> (facts a (fun i => (r.1 i).1) r.2.1).via hash := by
  have up {α : Type} (p : P α) : raise (p.via fun x => lower (hash (G := G) x)) = p.via hash := by
    rw [raise, Common.via_via]; exact congrArg (Prog.via · p) (funext fun x => raise_lower _)
  have all (A : Mat) (k : Pairs G) : (fun x u => raise (meetAll (fun x => lower (hash x))
      (fun A x (u : Unit) => (·, u) <$> lower (real A x)) A k x u)) = fun x u => (·, u) <$> below A (fun i => (k i).2) x := by
    funext x u
    cases x with
    | inl y => exact (raise_map ..).trans (congrArg _ (raise_lower _))
    | inr y => exact (raise_map ..).trans (congrArg _ (up _))
  have nest (a : Rho × Mat) (k : Pairs G) (x : Move G) (u : State G × Unit) :
      raise (Law.nest (host a) (meetAll (fun x => lower (hash x))
        (fun A x (u : Unit) => (·, u) <$> lower (real A x)) a.2 k) x u) =
      Law.nest (host a) (fun x u => (·, u) <$> below a.2 (fun i => (k i).2) x) x u := by
    rw [Law.nest, raise_map, raise_serve, all]; rfl
  have keys : raise (each G.N fun _ => G.Γ.keygen.via fun x => lower (hash (G := G) x)) =
      each G.N fun _ => G.Γ.keygen.via hash := by
    rw [raise, Common.via_each]; exact congrArg _ (funext fun _ => up _)
  refine (around_play _ _ _ _ _ _ 𝒜).trans ?_
  simp only [nest, keys, raise_map, up, body, LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  rw [serve_nest_still]
  simp only [bind_map_left]
end RangeKeys
