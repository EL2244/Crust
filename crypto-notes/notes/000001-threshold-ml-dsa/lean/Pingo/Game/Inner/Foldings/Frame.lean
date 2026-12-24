import Pingo.Game.Inner.Base

/-! # Pingo: calls other than those of a folding read no hidden mask of a folding -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

/-- The name of a mask of a folding. -/
abbrev Mask (Γ : Family) := Dig × Serial × Party Γ × Option (Fin 9 × Bool)
/-- The hidden cells of one mask. -/
abbrev Col (Γ : Family) := Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ → F
abbrev Moves (Γ : Family) := Mask Γ → Col Γ
abbrev Vecs (Γ : Family) := Dig → Place Γ → (ℕ → F) × (ℕ → F)
abbrev Vals (Γ : Family) := Dig → Place Γ → Option (Relation.Public × Shared ℤ)
/-- The hidden cells, with those of foldings moved by `φ`. -/
def moved (H : Hid Γ) (φ : Moves Γ) : Hid Γ
  | .elem (.fold ct k i m) => fun u => H (.elem (.fold ct k i m)) u + φ (ct, k, i, m) u
  | c => H c
def _root_.Pingo.Game.St.refold (s : St Γ) (φ : Moves Γ) (v : Vecs Γ) (w : Vals Γ → Vals Γ) : St Γ :=
  { s with hid := moved s.hid φ, vecs := v, vals := w s.vals }
/-- The calls of a folding. -/
def Folds : Inner Γ → Prop | .weights .. | .coin .. => True | _ => False
def Proves : Inner Γ → Prop | .prove .. => True | _ => False

variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ)
theorem masks_frame (s : St Γ) (φ v w L n j) : masksAt ((s.refold φ v w).at C L) L n j = masksAt (s.at C L) L n j := rfl
theorem known_frame (s : St Γ) (φ v w L p b k j) : known C ((s.refold φ v w).at C L) L p b k j = known C (s.at C L) L p b k j := rfl
theorem keep_frame (s : St Γ) (φ v w pid b k j a) : (s.refold φ v w).keep pid b k j a = (s.keep pid b k j a).refold φ v w := rfl
theorem stage_ten {x : Inner Γ} (h : ¬ Folds x) : stage C key part 10 l x = stage C key part 11 l x := by
  cases x
  case weights | coin => exact (h trivial).elim
  case prove => funext s; simp [stage, proves]
  all_goals rfl

theorem stage_frame {x : Inner Γ} (h : ¬ Folds x) (s : St Γ) (φ v w) (hw : Proves x → w = id) {σ : Type}
    (g : Bytes → σ → PMF (Out × σ)) (t : σ) : lawWith g (stage C key part 11 l x (s.refold φ v w)) t =
      lawWith g ((fun r => (r.1, r.2.refold φ v w)) <$> stage C key part 11 l x s) t := by
  cases x
  case weights | coin => exact (h trivial).elim
  case read | pool | leaf | tryLeaf | list | tryTurn | toss | commit | trySd | content | bind | gate | tryGate | reply | view => rfl
  case coins pid => simp only [stage, Nat.reduceLT, reduceIte, base, truth, layoutFor]; cases l.layout pid <;> rfl
  case kappa pid n j => simp only [stage, Nat.reduceLT, reduceIte, base, truth, layoutFor]; cases l.layout pid <;> rfl
  case point lst j =>
    simp only [stage, base, truth, layoutFor]; cases (l.listed lst).bind l.layout <;> rfl
  case cells pid b k j y =>
    simp only [stage, Nat.reduceLT, reduceIte, St.commit]
    cases l.layout pid; · rfl
    show lawWith g (sample (Option.elim (s.late pid b k j) _ _) >>= _) t = _
    cases s.late pid b k j
    · simp only [Option.elim_some, Option.elim_none, map_bind, lawWith_sample_seq]
      exact (PMF.pure_bind _ _).trans (Eq.symm ((PMF.pure_bind _ _).trans rfl))
    · simp only [Option.elim_some, map_bind, lawWith_sample_seq, PMF.monad_map_eq_map, PMF.bind_map]
      refine congrArg _ (funext fun y => ?_)
      rw [comp_apply, comp_apply, keep_frame, Functor.map_map]
  case opens ct j y =>
    simp only [stage, Nat.reduceLT, reduceIte, opens]
    cases l.place ct; · rfl
    simp only [Option.elim_some, pure_bind, map_bind]
    cases y <;> rfl
  case score pid b k j c =>
    simp only [stage, Nat.reduceLT, reduceIte, scores]
    show lawWith g (Option.elim ((l.layout pid).bind fun L => (s.late pid b k j).map (L, ·)) _ _) t = _
    cases (l.layout pid).bind fun L => (s.late pid b k j).map (L, ·) <;> rfl
  case prove ct k j =>
    obtain rfl := hw trivial
    simp only [stage, Nat.reduceLT, reduceIte, proves]
    refine congrArg (lawWith g · t) ?_
    rw [show (s.refold φ v id).late = s.late from rfl]
    generalize Option.bind (l.place ct) _ = o
    cases o; · rfl
    simp only [Option.elim_some, map_bind, map_pure]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun y => congrArg _ ?_))
    rw [masks_frame, known_frame]
    split_ifs; · rfl
    generalize Squares.Secrets.entries _ _ _ = e
    cases e; · rfl
    simp only [Option.elim_some]
    split_ifs <;> rfl
  case part vw j p =>
    simp only [stage, Nat.reduceLT, reduceIte, parts]
    refine congrArg (lawWith g · t) ?_
    cases (l.scene vw).bind fun x => (l.place x.ct).map (x, ·); · rfl
    simp only [Option.elim_some]
    rw [show (s.refold φ v w).tapes = s.tapes from rfl, show (s.refold φ v w).locks = s.locks from rfl]
    split_ifs
    all_goals first | rfl | (cases s.locks vw <;> rfl)
  case respond vw j =>
    simp only [stage, Nat.reduceLT, reduceIte, responds]
    cases (l.scene vw).bind fun x => (l.place x.ct).map (x, ·) <;> rfl
  case tryKey => rfl
end Pingo.Game.FoldHop
