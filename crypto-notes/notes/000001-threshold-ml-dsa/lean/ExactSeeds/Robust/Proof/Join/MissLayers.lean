import ExactSeeds.Robust.Proof.Join.MissDefs
/-! # The order of acts with the simulator of batches, as a program over the layers below it -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (User Both)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J) in
/-- The answers of the functionality of the engine and of the hashes for tallies and locks. -/
abbrev Upper : J.E.Both ⊕ J.extra.Hash → Type := Two (Both.Ans J.E) fun _ => J.E.Dg
/-- A call of the functionality. -/
abbrev up (c : J.E.Both) : Prog (J.E.Both ⊕ J.extra.Hash) (Upper J) (Both.Ans J.E c) := call (R := Upper J) (.inl c)
/-- A call of a hash for tallies or locks. -/
abbrev down (z : J.extra.Hash) : Prog (J.E.Both ⊕ J.extra.Hash) (Upper J) J.E.Dg := call (R := Upper J) (.inr z)
variable (J) in
/-- The simulator of batches on these calls. -/
abbrev core : J.extra.Core (J.E.Both ⊕ J.extra.Hash) (Upper J) J.extra.Sim := Extra.simulator J.X J.matching up
/-- The order of acts over it. -/
def order (c : J.extra.Call) (x : J.extra.Mem × J.extra.Sim) :
    Prog (J.E.Both ⊕ J.extra.Hash) (Upper J) (Extra.Call.Ans J.extra c × J.extra.Mem × J.extra.Sim) :=
  Extra.front J.X (fun z => up (.inr (.hash z))) down (core J) True c x
/-- The simulator of the preparation, beside the table of the hashes for tallies and locks. -/
def beside : (c : J.E.Both ⊕ J.extra.Hash) → J.Pages h × (J.extra.Hash → Option J.E.Dg) →
    Prog (J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans)
      (Upper J c × J.Pages h × (J.extra.Hash → Option J.E.Dg))
  | .inl c, x => (fun y => (y.1, y.2, x.2)) <$> middle c x.1
  | .inr z, x => (fun y => (y.1, x.1, y.2)) <$> keeps (fun _ => unif J.E.Dg) (.inr z) x.2
theorem layers_eq (c : J.extra.Call) (w : J.Inner' h) : layers c w = (order c w.sim).serve beside (w.pages, w.tape) := by
  unfold layers order
  dsimp only
  congr 1
  funext c x
  rcases c with (c | c) | z <;> rfl

/-- If each answer of a host is an answer of a coarser host, then each run is a run under the coarser host. -/
theorem lawWith_sub {Q α σ τ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {g' : (x : Q) → τ → PMF (R x × τ)}
    (abs : σ → τ) (e : ∀ x s, ∀ r ∈ (g x s).support, (r.1, abs r.2) ∈ (g' x (abs s)).support) (p : Prog Q R α) (s : σ) :
    ∀ r ∈ (lawWith g p s).support, (r.1, abs r.2) ∈ (lawWith g' p (abs s)).support := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact mem_lawWith_pure.2 rfl
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b s r hr⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(y.1, abs y.2), e x s y hy, ih y.1 y.2 r hr⟩
end ExactSeeds.Robust.Join.Proof.Miss
