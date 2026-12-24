import Refine.Nunatak.Proof.JoinedBound.MeanRuns
/-! # The model's run on a pair, with the three families of oracles as calls -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 RState RandState)
open _root_.Nunatak.Whole (Agree corrupt piecesOf keyOf beside bothOn ends won verdict pairRead
  aside_serve batches_eq alone_serve accepts_pure handed after after_eq)
open _root_.Nunatak.Whole.Bound (outside)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Code (Output sigOf)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {B : Keygen.Hashes} (D : Whole.Outside) (F : Prf B) (c : Party) (keys : Identity) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- The batches on the shares u and v, above the reads. -/
def inner {α : Type} (vs : Held B) (u v : Nunatak.Engine.Keygen.Share) (p : Batches B c α) :=
  letI := EarlyRule.specified
  ends <$> p.serve (bothOn c D.Fw H expandA (crateCode h) u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) (keysAt c vs 0))
    ((RState.init gfField etaMac, RandState.init), False)
def below {α : Type} (rs : Both B) (k : ℕ) (u v : Nunatak.Engine.Keygen.Share) (p : Batches B c α) :
    Low B (((α × List (Bytes × Option Sig) × Prop) × Prop) × Both B) :=
  ((inner D c h (fused c rs k) u v p).serve (beside (beside (pairRead (X := Pairs B c) c e e' k))) (probe F c (fused c rs k) 0)).serve
    (beside (beside (real F c keys g))) rs
theorem serve_handed {α : Type} (rs k u v) (p : Batches B c α) :
    (@handed _ _ _ (Pairs B c) c e e' D.Fw EarlyRule.specified H expandA (crateCode h) _ k u v p).serve (real F c keys g) rs =
      twice (below D F c keys e e' h g rs k u v p) := by
  letI := EarlyRule.specified
  unfold handed
  have pk : (Nunatak.Whole.pairKeys (X := Pairs B c) c k).serve (real F c keys g) rs = pure (keysAt c (fused c rs k) 0, rs) :=
    (then_pure (serve_link F c keys g ..) _).trans ((then_pure (serve_link F c keys g ..) _).trans rfl)
  refine (then_pure pk _).trans ((then_pure (serve_bytes F c keys g ..) _).trans ((then_pure (serve_bytes F c keys g ..) _).trans ?_))
  rw [batches_eq, aside_serve, aside_serve, aside_serve, aside_serve]
  rfl
theorem serve_alone {α : Type} (rs) (p : Batches B c α) : (_root_.Nunatak.Whole.alone H expandA p).serve (real F c keys g) rs =
    twice ((p.serve (beside (real F c keys g)) rs).via refusing) := by
  rw [alone_serve]
  unfold _root_.Nunatak.Whole.alone twice
  dsimp only
  congr 3
  funext x
  rcases x with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · rfl
  · exact Empty.elim e
  all_goals rfl
abbrev stage (A : Adversary B) (k : ℕ) (x : (toBound c D.O.mac A).σ) (key : Key) (both : Bool) :=
  closed k (second c D.O.mac x.1 (A.rest x.2.1 key both) x.2.2 key both)
/-- What follows the first stage: whether the forger won, whether a MAC of signing was forged with no slip, forged body or fault, and the runs. -/
def tail (strong : Bool) (A : Adversary B) (k : ℕ) (x : (toBound c D.O.mac A).σ) (rs : Both B) : Low B ((Prop × Prop) × Both B) :=
  match keptAt (fused c rs k) 0 (c + 1), keptAt (fused c rs k) 0 (c + 2) with
  | some u, some v => if Agree c expandA u v then
      (fun r => ((won H strong (.of u.key.1 u.key.2) ((said r.1.1.1, r.1.1.2), r.1.2),
        r.1.1.1.2.2.notes.forged = true ∧ ¬ r.1.1.2.2 ∧ ¬ r.1.2), r.2)) <$> below D F c keys e e' h g rs k u v (stage D c A k x u.key true)
    else pure ((True, False), rs)
  | some u, none | none, some u => (fun r => ((verdict H (.of u.key.1 u.key.2) (said r.1).1 (said r.1).2, False), r.2)) <$>
      ((stage D c A k x u.key false).serve (beside (real F c keys g)) rs).via refusing
  | none, none => pure ((False, False), rs)
/-- The pair, whether it counts when it is named, and what follows. -/
def flat (J : Set ℕ) (strong : Bool) (A : Adversary B) : Low B ((ℕ × Prop) × (Prop × Prop) × Both B) := do
  let r ← up ((toBound c D.O.mac A).one.serve (real F c keys g) [])
  ((r.1.1.1, Counts c J (r.1.1.1, True) (r.2.map (·.note))), ·) <$> tail D F c keys e e' h g strong A r.1.1.1 r.1.1.2 r.2
theorem two_eq (A : Adversary B) (k x key both) : (toBound c D.O.mac A).two k x key both = said <$> stage D c A k x key both := by
  unfold Nunatak.Whole.Forger.two stage closed
  rw [← via_map]
  exact congrArg₂ Prog.via (funext fun y => by cases y <;> rfl) rfl
theorem below_map {α β : Type} (f : α → β) (rs k u v) (p : Batches B c α) : below D F c keys e e' h g rs k u v (f <$> p) =
    (fun r => (((f r.1.1.1, r.1.1.2), r.1.2), r.2)) <$> below D F c keys e e' h g rs k u v p := by
  simp only [below, inner, serve_map, Functor.map_map]; rfl
theorem after_tail (strong) (A : Adversary B) (k x rs) : (@after _ _ _ (Pairs B c) c e e' D.Fw EarlyRule.specified H expandA (crateCode h)
    strong k ((toBound c D.O.mac A).two k x)).serve (real F c keys g) rs =
      (fun r => (r.1.1, r.2)) <$> twice (tail D F c keys e e' h g strong A k x rs) := by
  letI := EarlyRule.specified
  rw [after_eq]
  unfold tail
  refine ((then_pure (serve_share F c keys g (one_ne c) ..) _).trans (then_pure (serve_share F c keys g (two_ne c) ..) _)).trans ?_
  rcases keptAt (fused c rs k) 0 (c + 1) with _ | u <;> rcases keptAt (fused c rs k) 0 (c + 2) with _ | v <;> dsimp only
  · rfl
  · rw [serve_map, two_eq]
    erw [serve_alone, serve_map, via_map, twice_map, twice_map]
    simp only [Functor.map_map]
  · rw [serve_map, two_eq]
    erw [serve_alone, serve_map, via_map, twice_map, twice_map]
    simp only [Functor.map_map]
  · split
    · rw [serve_map, two_eq]
      erw [serve_handed, below_map, twice_map, twice_map]
      simp only [Functor.map_map]
    · rfl
theorem outside_eq (J strong) (A : Adversary B) : (forging D c e e' h strong A).serve (real F c keys g) [] =
    (fun r => ((r.1.1, r.2.1.1), r.2.2)) <$> twice (flat D F c keys e e' h g J strong A) := by
  letI := EarlyRule.specified
  have o : forging D c e e' h strong A = (toBound c D.O.mac A).one >>= fun r => (r.1.1, ·) <$>
    after c e e' D.Fw H expandA (crateCode h) strong r.1.1 ((toBound c D.O.mac A).two r.1.1 r.1.2) := rfl
  unfold flat
  rw [o, serve_seq, twice_up, _root_.map_bind]
  congr 1; funext r
  rw [serve_map]
  erw [after_tail]
  rw [twice_map, Functor.map_map, Functor.map_map]
/-- The same for the forgery alone. -/
def tail' (A : Adversary B) (k : ℕ) (x : (toBound c D.O.mac A).σ) (rs : Both B) : Low B (Prop × Both B) :=
  match keptAt (fused c rs k) 0 (c + 1), keptAt (fused c rs k) 0 (c + 2) with
  | some u, some v => if Agree c expandA u v then
      (fun r => (r.1.1.1.2.2.notes.forged = true ∧ ¬ r.1.1.2.2 ∧ ¬ r.1.2, r.2)) <$>
        below D F c keys e e' h g rs k u v (stage D c A k x u.key true)
    else pure (False, rs)
  | _, _ => pure (False, rs)
def flat' (A : Adversary B) : Low B ((ℕ × Prop) × Both B) := do
  let r ← up ((toBound c D.O.mac A).one.serve (real F c keys g) [])
  (fun y => ((r.1.1.1, y.1), y.2)) <$> tail' D F c keys e e' h g A r.1.1.1 r.1.1.2 r.2
theorem forged_eq (A : Adversary B) : (forged D c e e' h A).serve (real F c keys g) [] = twice (flat' D F c keys e e' h g A) := by
  unfold forged flat'
  rw [serve_seq, twice_up]
  congr 1; funext r
  rw [serve_map, twice_map]
  congr 1
  unfold tail' spot
  refine ((then_pure (serve_share F c keys g (one_ne c) ..) _).trans (then_pure (serve_share F c keys g (two_ne c) ..) _)).trans ?_
  rcases keptAt (fused c r.2 r.1.1.1) 0 (c + 1) with _ | u <;> rcases keptAt (fused c r.2 r.1.1.1) 0 (c + 2) with _ | v <;> dsimp only
  · rfl
  · rfl
  · rfl
  · split
    · rw [serve_map]
      erw [serve_handed, twice_map]
      rfl
    · rfl
/-- A pair that counts when it is named counts at the end, or a check passed on another instance than the one pair. -/
theorem flat_counts (J strong) (A : Adversary B) : Leaves (fun r => r.1.2 → Counts c J (r.1.1, True) (r.2.2.map (·.note)) ∨
    Nunatak.Engine.Keygen.Bind.Unbound c (r.2.2.map (·.note))) (twice (flat D F c keys e e' h g J strong A)) := by
  letI := EarlyRule.specified
  unfold flat
  rw [twice_up]
  have own : Leaves (fun r => r.1.1 = r.1.2.1) (toBound c D.O.mac A).one := by
    unfold Nunatak.Whole.Forger.one toBound
    dsimp only
    rw [serve_map]
    exact Nunatak.Whole.leaves_map _ (Nunatak.Whole.leaves_all (fun _ => rfl) _)
  refine Nunatak.Whole.leaves_bind (Nunatak.Engine.Keygen.Bind.leaves_and (Code.leaves_serve own _ _)
    (Nunatak.Engine.Keygen.Bind.play_inv c _ _ _ F expandA _ _ _)) fun r ⟨o, I⟩ => ?_
  rw [twice_map]
  refine Nunatak.Whole.leaves_map _ ?_
  have q := keeps_serve F c keys g r.1.1.1 (Nunatak.Whole.after_calls c e e' D.Fw H expandA (crateCode h) (X := Pairs B c)
    ⟨fun _ _ => .call_zero rfl 0, fun _ _ _ _ => .call_zero rfl 0, fun _ _ => Prog.Calls.map (.call_zero rfl 0)⟩ strong r.1.1.1
    fun pk b => Nunatak.Whole.two_calls (toBound c D.O.mac A) r.1.1.1 r.1.1.2 pk b
      (Nunatak.Whole.Bound.guarded_paired c _ _) (o ▸ (second_unnamed c D.O.mac r.1.1.2.1 _ _ pk b).map)) I
  erw [after_tail] at q
  generalize twice (tail D F c keys e e' h g strong A r.1.1.1 r.1.1.2 r.2) = p at q
  induction p with
  | ret a => exact fun w => (Keeps.wins c q I w.1).imp_left fun y => ⟨y, w.2⟩
  | draw l k ih => exact fun b => ih b (q b)
  | ask x k ih => exact fun b => ih b (q b)

end Refine.Nunatak.Joined.Bound
