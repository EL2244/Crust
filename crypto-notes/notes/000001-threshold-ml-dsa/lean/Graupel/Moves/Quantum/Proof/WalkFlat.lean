import Common.Hops.Proof.Table
import Graupel.Moves.Quantum.Proof.WalkBase
/-! # The game of the box around the player of the proof, as runs of the stores on the box -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common Common.Threshold Adaptive.Tables
open Adaptive.Tables.Box (Distinct)
open scoped ENNReal

/-! ## Private oracles under a host -/
section
variable {Q G Z X α τ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {W : X → Type}
theorem lazy_aside (u : (y : G) → PMF (RG y)) (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    lazy u (aside ν p) (fun _ => none) = lazy (laws u ν) p fun _ => none := by
  refine (moved _ _ _ _ _ u ν p _ _).trans ?_
  congr 1 <;> funext c <;> cases c <;> rfl
/-- The host h, which passes the calls of a second family on. -/
def passing (h : (x : Q) → τ → Prog G RG (R x × τ)) : (y : Q ⊕ Z) → τ → Prog (G ⊕ Z) (Two RG V) (Two R V y × τ)
  | .inl x, s => Quantum.up (h x s) | .inr z, s => .ask (.inr z) fun v => .ret (v, s)
theorem aside_serve (ν : (z : Z) → PMF (V z)) (h : (x : Q) → τ → Prog G RG (R x × τ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : τ) :
    (aside ν p).serve h s = aside ν (p.serve (passing h) s) := by
  have key (T s) : (p.serve (keeps ν) T).serve h s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (passing h) s).serve (keeps ν) T := by
    induction p generalizing T s with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T s)
    | ask c k ih =>
      cases c with
      | inl x =>
        change (h x s).bind _ = _ <$> ((Quantum.up (h x s)).bind _).serve _ T
        rw [Law.serve_bind, Quantum.serve_up, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg _ (funext fun r => ih r.1 T r.2)
      | inr z =>
        change ((keeps (V := R) ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2).serve h s =
          _ <$> (keeps (V := RG) ν (.inr z) T).bind fun r => ((k r.1).serve (passing h) s).serve (keeps ν) r.2
        cases e : T z with
        | some v => simp only [keeps, e]; exact ih v T s
        | none => simp only [keeps, e]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _ s)
  rw [aside, aside, serve_map, key, Functor.map_map]
/-- Three families of oracles in another order. -/
def turn : (G ⊕ Z) ⊕ X → (G ⊕ X) ⊕ Z | .inl (.inl y) => .inl (.inl y) | .inl (.inr z) => .inr z | .inr x => .inl (.inr x)
def turned : (c : (G ⊕ Z) ⊕ X) → Two (Two RG W) V (turn c) → Two (Two RG V) W c | .inl (.inl _), v | .inl (.inr _), v | .inr _, v => v
theorem lazy_turn (u : (y : G) → PMF (RG y)) (ν : (z : Z) → PMF (V z)) (μ : (x : X) → PMF (W x)) (p : Prog ((G ⊕ Z) ⊕ X) (Two (Two RG V) W) α) :
    lazy (laws (laws u μ) ν) (p.via fun c => turned c <$> call (turn c)) (fun _ => none) = lazy (laws (laws u ν) μ) p fun _ => none :=
  Hop.Moment.tables.1 _ _ _ _ _ _ _ turn turned p (by rintro ((_ | _) | _) ((_ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
theorem via_up {G' : Type} {RG' : G' → Type} (g : (y : G ⊕ Z) → Prog G' RG' (Two RG V y)) (p : Prog G RG α) :
    (Quantum.up p).via g = p.via fun y => g (.inl y) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (g (.inl y)).bind (funext ih)
/-- The host keeps its state at the calls that o marks. -/
def Holds (o : Q → Bool) (h : (x : Q) → τ → Prog G RG (R x × τ)) : Prop := ∀ x s, o x → ∃ f, h x s = (·, s) <$> f
theorem Holds.stays {o : Q → Bool} {h : (x : Q) → τ → Prog G RG (R x × τ)} (a : Holds o h) {f : Prog Q R α} {j} (u : Law.Plain o f j) :
    Quantum.Stays h f := Quantum.stays_of_eq fun s => by
  induction f generalizing j with
  | ret b => exact ⟨.ret b, rfl⟩
  | draw => exact u.elim
  | ask x k ih =>
    obtain ⟨g, e⟩ := a x s u.1
    choose g' e' using fun r => ih r (u.2.2 r)
    exact ⟨g.bind g', by rw [Prog.serve, e, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg _ (funext e')⟩
theorem lazy_split {σ : Type} {G' : Type} {RG' : G' → Type} (u : (y : G) → PMF (RG y)) (ν : (z : Z) → PMF (V z)) (μ : (x : X) → PMF (W x))
    {low : (y : Q ⊕ X) → σ → Prog G' RG' (Two R W y × σ)} {box : (y : G') → τ → Prog ((G ⊕ X) ⊕ Z) (Two (Two RG W) V) (RG' y × τ)}
    {h : (x : Q) → σ × τ → Prog (G ⊕ Z) (Two RG V) (R x × σ × τ)}
    (e : Law.nest low box = fun y s => (passing h y s).via fun c => turned c <$> call (turn c)) (p : Prog (Q ⊕ X) (Two R W) α) (s t) (φ : α × σ → ℝ≥0∞) :
    mean (lazy (laws (laws u μ) ν) ((p.serve low s).serve box t) fun _ => none) (fun r => φ r.1) =
      mean (lazy (laws u ν) ((aside μ p).serve h (s, t)) fun _ => none) fun r => φ (r.1, r.2.1) := by
  rw [aside_serve, lazy_aside, ← lazy_turn u ν μ, via_serve, ← e, Law.serve_serve, lazy_map, mean_map]
theorem piece_alike {K κ : Type} {M : Box K} (u : (y : G) → PMF (RG y)) (A : M.Player RG Prop) (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (z)
    (pre : Closed κ) {p : κ → _} (a : Common.Alike (closed pre >>= p) (A.shadow (start z).pub)) : piece (.random u) A id pt z =
    mean (fixed (fun _ => ()) pre) fun k =>
      mean (lazy (laws u fun _ => unif M.Y) ((p k).serve (Adaptive.Tables.plain pt RG) (start z)) fun _ => none) fun r => ind r.1 := by
  have a := ((a.serve_left (Adaptive.Tables.plain pt RG) (start z)).bind_left fun r => .ret r.1).lawWith_eq
    (ro (laws u fun _ : Z => unif M.Y)) fun _ => none
  refine (congrArg (mean · _) ((Env.law_random ..).trans ((lazy_aside ..).trans ((lazy_ro ..).trans (congrArg (PMF.map _) a.symm))))).trans ?_
  have cl : (closed pre).serve (Adaptive.Tables.plain pt RG) (start z) = (·, start z) <$> closed pre := by
    rw [closed, serve_via, closed, ← serve_still]; exact congrArg (Prog.serve · _ _) (funext fun e => e.elim)
  rw [mean_map, ← Law.map_eq, mean_lawWith_map, serve_seq, cl, bind_map_left, mean_lawWith_seq, lawWith_closed, mean_map]
  simp only [lazy_ro, mean_map]; rfl
theorem unif_eq {β : Type} [Nonempty β] (i i' : Fintype β) : @unif β i _ = @unif β i' _ := by rw [Subsingleton.elim i i']
theorem shadow_layered {I I' Q' β γ κ : Type} {R' : Q' → Type} (P : Layer I R α I' R' β) (low : (y : Q' ⊕ P.Z) → τ → Prog G RG (Two R' P.V y × τ))
    (pre : Prog G RG κ) (t : κ → τ) (out : β × τ → γ) (i : I') (B : Quantum.Attacker I Q R α) {o q d h} (c : B.Caps o 1 q d h)
    (a : Holds o (Law.nest P.host low)) :
    Common.Alike (pre >>= fun k => out <$> (P.first i >>= fun y => (B.shadow y.1).serve P.host y.2 >>= fun r => P.last r.1 r.2).serve low (t k))
      ((Quantum.after (pre >>= fun k => (P.first i).serve low (t k)) fun y => (B.tree y.1.1).serve (Law.nest P.host low)
        (fun a s => out <$> (P.last a s.1).serve low s.2) (y.1.2, y.2)).shadow B.start) := by
  refine (congrArg₂ Common.Alike ?_ (Quantum.shadow_after ..)).mpr (Common.Alike.bind_right (pre >>= fun k => (P.first i).serve low (t k))
    fun y => Quantum.shadow_serve _ (c.2 y.1.1) (fun _ u => a.stays u) _ _)
  simp only [serve_seq, _root_.map_bind, ← bind_eq, LawfulMonad.bind_assoc, Law.serve_serve, bind_map_left]
  rfl
end

/-! ## The player -/
variable {E : Evaluator} {L : Line} {kem : Kem} {Z' : Type} (F : Prims E L kem.CT) {n : L.Place → ℕ} (σ : Seeded kem) (S : Source)
  (rel back : Bool) (pub : (box L σ n).Public)
/-- The stores on the box and the oracles of the players. -/
def below : (y : Hatch L kem ⊕ Oracles) → St kem n → Wider σ n (Two Hatch.Reply Oracles.Ans y × St kem n)
  | .inl x, t => (booked F (shells pub back F) x t).via (widen σ n) | .inr y, t => (·, t) <$> call (Box.Call.other (Sum.inr y))
theorem holds_below : Holds (isOracle F) (Law.nest (checked F S rel).host (below F σ back pub)) := by
  rintro (((⟨z | z⟩ | _ | _ | _) | _) | _) ⟨s, t⟩ o <;> try cases o
  · refine ⟨call (Box.Call.other (Sum.inr z)), ?_⟩
    rcases s with s | s <;> rfl
  · refine ⟨(t.1.v.peek (shelled pub t.1) z.1 z.2).via (widen σ n), ?_⟩
    show (_ <$> (below F σ back pub (.inl (.inr z)) t >>= fun r => pure ((r.1, s), r.2)) : Wider σ n _) = _
    simp only [below, booked, shells, via_map, bind_pure_comp, Functor.map_map]
variable {S} (B : QuantumAdversary F S)
/-- The adversary under the checked players, with their oracles in the open. -/
def opened (i : Seat L → kem.EK) : Prog (Hatch L kem ⊕ Oracles) (Two Hatch.Reply Oracles.Ans) Bool :=
  (checked F S rel).first i >>= fun y => (B.shadow y.1).serve (checked F S rel).host y.2 >>= fun r => (checked F S rel).last r.1 r.2
theorem prover_shadow {q d h} (c : B.Caps (isOracle F) 1 q d h) : Common.Alike (closed (rings L kem) >>= fun k =>
    (fun r => Won F true r.1 r.2.2 ∨ ¬ Distinct pub) <$> (opened F rel B pub.1).serve (below F σ back pub) (fresh (.first pub.1 k.2)))
    ((prover F n σ S rel back B).shadow pub) :=
  shadow_layered (checked F S rel) (below F σ back pub) _ _ _ _ B c (holds_below F σ S rel back pub)
variable (pt : (box L σ n).State → (Fin 1 → (box L σ n).Place) → Twin kem → Z')
theorem nest_below : Law.nest (below F σ back pub) (Adaptive.Tables.plain pt Beside.Ans) = fun y s =>
    (passing (Law.nest (booked F (shells pub back F)) (Adaptive.Tables.plain pt Spot.Ans)) y s).via fun c => turned c <$> call (turn c) := by
  funext y s
  rcases y with x | y
  · simp only [Law.nest, below, passing, via_up, serve_via, via_map, via_serve]
    congr 2
    funext c u
    cases c <;> simp only [widen, Box.host, Prog.serve]
    · split <;> rfl
    · rename_i b c; cases Box.pickOne fun e => (box L σ n).dest e = b ∧ u.pub.2 e = c <;> rfl
    all_goals rfl
  · rfl
theorem flat : Flat := fun S _ L kem F B q d h M n u _ cap σ rel back Z' pt => by
  refine (Adaptive.Tables.chance_eq ..).trans (tsum_congr fun z => congrArg₂ _ (congrFun (congrArg _ (unif_eq ..)) z) ?_)
  have one : piece (around L kem) (prover F n σ S rel back B) id pt z = mean (ringsLaw L kem) fun k =>
      run (laws Spot.law fun _ : Z' => unif Key) (Law.nest (booked F (shells (shown σ z) back F)) (Adaptive.Tables.plain pt Spot.Ans))
        ((checked F S rel).run B.shadow (shown σ z).1) (fresh (.first (shown σ z).1 k.2), start z)
        fun b s => Won F true b s.1.2 ∨ ¬ Distinct (shown σ z) := by
    refine (piece_alike _ _ pt z _ (prover_shadow F σ rel back (shown σ z) B cap.1)).trans (congrArg _ (funext fun k => ?_))
    have := lazy_split Spot.law (fun _ : Z' => unif Key) Oracles.dist (nest_below F σ back (shown σ z) pt) (opened F rel B (shown σ z).1)
      (fresh (.first (shown σ z).1 k.2)) (start z) fun r => ind (Won F true r.1 r.2.2 ∨ ¬ Distinct (shown σ z))
    rw [lazy_ro (laws Spot.law _), mean_map] at this
    rw [serve_map, lazy_map, mean_map]
    exact this
  rw [one]; dsimp only
  split
  · rename_i w; simp only [w, not_true, or_false]; rfl
  · rename_i w; simp only [run, w, not_false_eq_true, or_true, ind_true, mean_const]
end Graupel.Reshare.Moves.Steady.Walk
