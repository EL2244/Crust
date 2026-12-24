import ExactSeeds.Robust.Proof.Join.Plan
import ExactSeeds.Proof.BatchDraw
import Common.Tools.OracleTable
/-! # The preparation with offers and marks is the preparation -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Hop
open Classical Finset Function Setup
open Common hiding law
open SeedEngine.Setting (User user)
open LowerBounds.Exact (law law_bind law_map law_pure law_sample law_sample_bind law_ret law_draw)
open SlotBatch.Prep (preparing preparation)
open ExactSeeds.Proof.Batch (same_bind same_pure several_same masks_same law_of_same)

theorem law_served {Q σ α : Type} {R : Q → Type} (k : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)) (p : Prog Q R α)
    (s : σ) : law (p.serve k s) = lawWith (fun x s => law (k x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw l f ih => exact (law_draw _ _).trans (congrArg l.bind (funext fun b => ih b s))
  | ask x f ih => exact (law_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem law_fresh (ends : ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (o : J.E.Dg → Option (J.Offer h)) (z : J.E.Hash) :
    (law (fresh (truth J h) ends o z)).map Prod.fst = SeedEngine.Setting.Hash.law J.E z := by
  have plain (z : J.E.Hash) : (law ((·, o) <$> sample (SeedEngine.Setting.Hash.law J.E z))).map Prod.fst = SeedEngine.Setting.Hash.law J.E z := by
    rw [law_map, law_sample, PMF.map_comp]; exact PMF.map_id _
  cases z with
  | chain r g e =>
    simp only [fresh]
    split
    · refine Eq.trans ?_ (unif_prod (α := J.E.Dg) (β := J.E.Coins × J.E.Tail)).symm
      simp only [truth, law_sample_bind, law_pure, PMF.map_bind, PMF.pure_map]
      rfl
    · exact plain _
  | name x => exact plain _
  | coin rid b x => exact plain _
  | link g j i y p => exact plain _

theorem law_answers (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (z : J.E.Hash)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) :
    (law (answers (truth J h) ends z d)).map (fun r => (r.1, r.2.1)) = ro (SeedEngine.Setting.Hash.law J.E) z d.1 := by
  unfold answers
  rcases e : d.1 z with _ | v
  · rw [ro_none _ e]
    simp only [law_map, PMF.map_comp, ← law_fresh (ends d.1) d.2 z]
    rfl
  · rw [ro_some _ e]
    simp only [law_pure, PMF.pure_map]

theorem law_run {α : Type} (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
    (p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) α)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) :
    (law (p.serve (answers (truth J h) ends) d)).map (fun r => (r.1, r.2.1)) = lawWith (ro (SeedEngine.Setting.Hash.law J.E)) p d.1 := by
  rw [law_served]
  exact lawWith_abs Prod.fst (fun z d => law_answers ends z d) p d

/-- A batch that goes on only draws. -/
theorem go_same {N : ℕ} {ρ : Rule} {σ : Slots} {A : Mat} {s : Pair} {b : ℕ} {r : BatchReq N} {z : ρ.Z} {named : ℕ → Vec 6 ℤ}
    {x : Held ρ} {Q : Type} {R : Q → Type} :
    ((trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named x).Same (sample (law ((trueValues N ρ σ A s).go b r z named x))) := by
  have key : ∃ μ, ∀ (Q : Type) (R : Q → Type), ((trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named x).Same (sample μ) :=
    ⟨_, fun _ _ => same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
      same_bind (several_same _ _ _) fun _ => same_bind (.refl _) fun _ => same_bind (masks_same _ _) fun _ => same_pure _⟩
  obtain ⟨μ, e⟩ := key
  rw [law_of_same (e _ _)]; exact e _ _

variable (J h) in
/-- The preparation of the design. -/
abbrev prepared := preparation J.X J.matching J.π.reading J.D.batch J.D.A (J.ρ h)
variable (J h) in
/-- Its code over the oracle. -/
def prepares : (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) → SlotBatch.Prep.State J.E (J.ρ h) →
    Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c × SlotBatch.Prep.State J.E (J.ρ h))
  | .inl c => fun (s, v) => (fun a => (a.1, a.2, v)) <$> user J.X c s
  | .inr c => preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c
theorem prepared_answer : (prepared J h).answer = under (ro (SeedEngine.Setting.Hash.law J.E)) (prepares J h) := by
  funext c u; rcases c with c | c <;> rfl

theorem law_base (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
    (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (d : J.Desk h) :
    (law (base (truth J h) ends want c d)).map (fun r => (r.1, r.2.state, r.2.table)) =
      under (ro (SeedEngine.Setting.Hash.law J.E)) (prepares J h) c (d.state, d.table) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have run {α : Type} (p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) (α × SlotBatch.Prep.State J.E (J.ρ h))) :
      (law ((fun y => (y.1.1, (⟨y.1.2, y.2.1, y.2.2, w⟩ : J.Desk h))) <$> p.serve (answers (truth J h) ends) (T, o))).map
        (fun r => (r.1, r.2.state, r.2.table)) = (lawWith (ro (SeedEngine.Setting.Hash.law J.E)) p T).map fun r => (r.1.1, r.1.2, r.2) := by
    rw [← law_run ends p (T, o), law_map, PMF.map_comp, PMF.map_comp]; rfl
  rcases c with c | c
  · exact run _
  cases c with
  | draw rid z named gives =>
    simp only [base, prepares, under, preparing]
    cases s.records rid with
    | none => simp only [law_pure, PMF.pure_map, lawWith_pure]
    | some B =>
      dsimp only
      split
      · rw [(go_same.map _) _ _ T, lawWith_map, lawWith_sample]
        simp only [law_bind, law_pure, PMF.map_bind, PMF.pure_map, truth, PMF.bind_const, PMF.map_comp]
        rfl
      · simp only [law_pure, PMF.pure_map, lawWith_pure]
  | spoil rid =>
    simp only [base]
    split
    · rename_i B held gives e1 e2
      split
      · have a1 : s.note rid { B with car := B.car } = s := by
          simp only [SeedEngine.Setting.Func.note, ← e1, update_eq_self]
        have a2 : update v rid (some (held, gives)) = v := by rw [← e2, update_eq_self]
        simp only [truth, pure_bind, a1, a2]
        exact run _
      · exact run _
    · exact run _
  | _ => exact run _
end ExactSeeds.Robust.Join.Proof.Hop
