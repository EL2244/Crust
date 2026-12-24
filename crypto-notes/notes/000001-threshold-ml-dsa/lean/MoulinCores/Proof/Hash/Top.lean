import MoulinCores.Proof.Hash.Tied

/-! # The blind vault beside the hash is the late signer in the game of `Common/KeyOnly` -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig))

/-- The invariant of the honest signers holds at the start, and each call keeps it with the rules. -/
def InvKept : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts), p.Ok → C.card ≤ p.f →
  Inv C {} {} ∧ ∀ x B s, Inv C B s → Keeps N (fun o s => Inv C o.2 s) (Book.step C N x B) s

/-- The game of the late signer under one key. -/
def lateGame (key : Key) : P Prop := do
  let r ← (Prod.fst <$> around C N A).serve (hostAll (late p N) (lateCaps N) key) ({}, [])
  pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.valid ∧ r.1.1 ∉ r.2.2)

theorem runs_around (kept : InvKept) (ok : p.Ok) (hC : C.card ≤ p.f) (g : Bytes → Out) (k : Public) :
    Runs N g k (fun o s => Inv C o.2 s.1.seen ∧ Tied g k o.2 s) (around C N A) ({}, []) := by
  refine Runs.serve (fun B s => Inv C B s.1.seen ∧ Tied g k B s) _ ?_ A _ _
    ⟨(kept p C N ok hC).1, .inl rfl, fun _ _ _ _ e => (nomatch e), fun _ e => False.elim e, fun _ _ e => (nomatch e),
      fun _ e => (nomatch e)⟩
  rintro (x | x) B s ⟨i, t⟩
  · exact ⟨i, t⟩
  · exact Runs.keeps ((kept p C N ok hC).2 x B _ i) (tied_step i t x)

theorem fixed_le (kept : InvKept) (ok : p.Ok) (hC : C.card ≤ p.f) {key : Key} (good : GoodKey key) (g : Bytes → Out) :
    fixed (V := fun _ => Out) g (beside N C A key.pub.pk (blind N key.pub) ({}, 0)) True ≤
      fixed (V := fun _ => Out) g (lateGame N C A key) True := by
  let W (r : (Bytes × Sig) × Book p) := ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)
  have runs := runs_around N C A kept ok hC g key.pub
  have e1 : (fun x s => fixed (V := fun _ => Out) g (besideHost (blind (p := p) N key.pub) x s)) = withHash g (blind N key.pub) := by
    funext x s; rcases x with x | x
    · rfl
    · exact fixed_sample g _
  have e2 : (fun x s => fixed (V := fun _ => Out) g (hostAll (late p N) (lateCaps N) key x s)) = withHash g (lateHost N g key) := by
    funext x s; rcases x with x | x
    · rfl
    · rfl
  calc _ = mean ((lawWith (blind N key.pub) (shut g (around C N A)) ({}, 0)).map (·.1)) W := by
        rw [← mean_ind_true, beside_host, fixed_bind, mean_bind, fixed_served, e1, lawWith_shut, mean_map]
        simp only [fixed_map, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl), mean_map, mean_pure, W]
    _ = mean (lawWith (withHash g (lateHost N g key)) (around C N A) ({}, [])) fun r => W r.1 := by
        rw [blind_refilled, runs.late good ⟨by simp, Nat.zero_le _, by simp, fun _ e => e.elim, fun _ e => (e rfl).elim⟩, ← lawWith_shut,
          ← lawWith_abs (fun s : Logged p => (s.1.seen, s.1.arc)) (mid_abs N g key.pub) _ ({}, []), mean_map, mean_map]
    _ ≤ mean (lawWith (withHash g (lateHost N g key)) (around C N A) ({}, [])) fun r =>
          ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.2.1.valid ∧ r.1.1.1 ∉ r.2.2) := by
        rw [runs.late good ⟨by simp, Nat.zero_le _, by simp, fun _ e => e.elim, fun _ e => (e rfl).elim⟩]
        refine mean_mono _ fun r hr => ind_mono fun w => ?_
        have t := (runs.ends r hr).2
        exact ⟨w.1, (t.key.resolve_left w.2.1).2, fun m => w.2.2 (t.log _ m)⟩
    _ = _ := by
        rw [← mean_ind_true, lateGame, fixed_bind, mean_bind, fixed_served, e2, lawWith_map, mean_map]
        simp only [fixed_bind, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl), PMF.pure_bind, fixed_pure, mean_pure]

theorem _root_.MoulinCores.stepHash (kept : InvKept) : StepHash := fun p N C A ok hC => by
  rw [show gameAll (late p N) (lateCaps N) (Prod.fst <$> around C N A) = sample (ideal Stock.key) >>= lateGame N C A from rfl, pr_sample]
  refine ENNReal.toReal_mono (mean_ne_top _ fun key => by rw [ofReal_pr]; exact PMF.coe_le_one _ _) (mean_mono _ fun key _ => ?_)
  split_ifs with good
  · have := Whole.lift (fun _ : Bytes => unif Out) (beside N C A key.pub.pk (blind N key.pub) ({}, 0)) (lateGame N C A key)
      (pure False) (pure False) 1 0 fun g => by simpa only [fixed_false, add_zero, one_mul] using fixed_le N C A kept ok hC good g
    rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero,
      add_zero] at this
    rwa [ofReal_pr, ofReal_pr, law_eq_lazy, law_eq_lazy]
  · exact zero_le

end MoulinCores.Hash
