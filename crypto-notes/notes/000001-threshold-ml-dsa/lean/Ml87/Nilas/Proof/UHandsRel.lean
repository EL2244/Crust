import Ml87.Nilas.Proof.UBase
import Ml87.ShortLived.Proof.UntilWin
import Ml87.Nilas.Proof.Steps.LateBase
-- A copy of `Nilas.Proof.UHandsRel` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the relation of the one-run match

Both games run in game `u + 1` of `ShortLived.Many`. On the left run `u` is no target and draws its secrets when it shows them;
on the right it is a target and takes its key and each session's value from signer `u`, which draws its share at its key's
request. The desks agree but for run `u`'s secrets, its key and its slots, and the box is the same on both sides. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-! ## The table of one move -/
/-- The protocol's points and the cells during a move: `H` through the points set so far, the rest from the table. -/
def tableOf (γ : (z : All P I) → All.Ans P I z) (T : Bytes → Option Out) : Table P I
  | .inl (.h y) => (T y).getD (γ (.inr y))
  | .inl (.list L) => γ (.inl (.inl (.list L)))
  | .inl (.share h i op) => γ (.inl (.inl (.share h i op)))
  | .inl (.key h S ds salt terms) => γ (.inl (.inl (.key h S ds salt terms)))
  | .inl (.turn kid) => γ (.inl (.inl (.turn kid)))
  | .inl (.nonce kid i op) => γ (.inl (.inl (.nonce kid i op)))
  | .inl (.spin kid mu salt ds) => γ (.inl (.inl (.spin kid mu salt ds)))
  | .inr c => γ (.inl (.inr c))
/-- Code on the box at a table, with the handles `J` deferred. -/
def leftAt (g : Table P I) (J : Set (Handle P U)) {α : Type} (p : Steps.Boxed P I U α) (b : Box P U) : PMF (α × Box P U) :=
  fixed g (p.serve (under Point.Ans (Veiled.lateHost J)) b)
theorem leftAt_mine (g : Table P I) (u : ℕ) {α : Type} (p : Steps.Boxed P I U α) (b : Box P U) :
    leftAt g (mine P U u) p b = left g u p b := rfl

/-! ## The layer's code on the box, at a fixed table -/
variable (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
  (γ : (z : All P I) → All.Ans P I z) {α β : Type}
/-- The layer's code with the signers `mh` below it, at the table `γ`. -/
def runAt (p : Low P I α) (t : Signers P) : PMF (α × Signers P) := fixed γ (p.serve (under (Local.Ans P I) mh) t)
theorem runAt_pure (a : α) (t) : runAt mh γ (pure a) t = .pure (a, t) := rfl
theorem runAt_bind (p : Low P I α) (f : α → Low P I β) (t) :
    runAt mh γ (p >>= f) t = (runAt mh γ p t).bind fun y => runAt mh γ (f y.1) y.2 :=
  (congrArg (fixed _) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem runAt_map (p : Low P I α) (f : α → β) (t) : runAt mh γ (f <$> p) t = (runAt mh γ p t).map fun y => (f y.1, y.2) :=
  runAt_bind mh γ p _ t
theorem runAt_sample (q : PMF α) (t) : runAt mh γ (sample q : Low P I α) t = q.map (·, t) := rfl
theorem runAt_side (z : Local P I) (t) : runAt mh γ (side P I z) t = .pure (γ (.inl z), t) := rfl
theorem runAt_many (x) (t) : runAt mh γ (many P I x) t = fixed (fun y => γ (.inr y)) (mh x t) :=
  (congrArg (fixed _) (bind_pure _)).trans (fixed_second ..)
/-- Calls of the cells alone, made as the layer's private calls. -/
theorem runAt_cells (q : Prog (Label × Seed ⊕ Label × Dig) (Veiled.Cell Seed Dig (Label.Pd P.b)) α) (t) :
    runAt mh γ (q.via fun z => side P I (.inr z)) t = (fixed (fun z => γ (.inl (.inr z))) q).map (·, t) := by
  induction q with
  | ret a => show PMF.pure (a, t) = (PMF.pure a).map (·, t); rw [PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
variable {mh} in
/-- The layer's code on the box is the box's code at the table of the move, if `H` reads the points set so far. -/
theorem runAt_boxed (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) (J : Set (Handle P U))
    (p : Steps.Boxed P I U α) (b : Box P U) (t : Signers P) :
    runAt mh γ (boxed P I U J p b) t = (leftAt (tableOf γ t.2.table) J p b).map (·, t) := by
  induction p generalizing b with
  | ret a => show PMF.pure ((a, b), t) = (PMF.pure (a, b)).map (·, t); rw [PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext fun x => ih x b)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    rcases y with c | x
    · have e : boxed P I U J (.ask (.inl c) k) b =
          (Veiled.lateHost J c b).via (fun z => side P I (.inr z)) >>= fun r => boxed P I U J (k r.1) r.2 := rfl
      rw [e, runAt_bind, runAt_cells, PMF.bind_map]
      have e' : leftAt (tableOf γ t.2.table) J (.ask (.inl c) k) b =
          (fixed (fun z => γ (.inl (.inr z))) (Veiled.lateHost J c b)).bind fun r =>
            leftAt (tableOf γ t.2.table) J (k r.1) r.2 := by
        show fixed _ (Hop.second (Veiled.lateHost J c b) >>= fun r => (k r.1).serve (Hop.under Point.Ans (Veiled.lateHost J)) r.2) = _
        rw [fixed_bind, fixed_second]
        rfl
      rw [e', PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · have e : boxed P I U J (.ask (.inr x) k) b = point P I x >>= fun r => boxed P I U J (k r) b := by
        show ((fun y => (y, b)) <$> point P I x) >>= (fun r => boxed P I U J (k r.1) r.2) = _
        rw [bind_map_left]
      rw [e, runAt_bind]
      have e' : leftAt (tableOf γ t.2.table) J (.ask (.inr x) k) b = leftAt (tableOf γ t.2.table) J (k (tableOf γ t.2.table (.inl x))) b := rfl
      rw [e']
      have pt : runAt mh γ (point P I x) t = .pure (tableOf γ t.2.table (.inl x), t) := by
        cases x with
        | h y =>
          rw [show point P I (.h y) = many P I (.hash y) from rfl, runAt_many, hh, fixed_map]
          unfold ShortLived.look
          cases h : t.2.table y
          · show PMF.map (·, t) (PMF.pure (γ (.inr y))) = _
            rw [PMF.pure_map]; simp [tableOf, h]
          · show PMF.map (·, t) (PMF.pure _) = _
            rw [PMF.pure_map]; simp [tableOf, h]
        | _ => rfl
      rw [pt, PMF.pure_bind]
      exact ih _ b
end Nilas.U.Hands
