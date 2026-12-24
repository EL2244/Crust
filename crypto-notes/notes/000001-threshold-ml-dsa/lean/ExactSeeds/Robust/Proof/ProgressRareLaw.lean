import ExactSeeds.Robust.Proof.ProgressDefs
import ExactSeeds.Robust.Proof.AccountsCalls
/-! Progress: the game on points is a program over the oracle alone. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Rare
open Classical Finset Function Common Engine Setup
open RobustTools (Checks)
open SlotRuns.Proof.Hop (via_foldlM)
open LowerBounds.Exact (law)
open scoped ENNReal

section Via
variable {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {Γ : Profile} {ρ : Rule} {G : Engine Γ}
  {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out)
  (pk : Online.Key) (side : G.Side ρ Q R τ)
/-- The side whose calls the program `g` answers. -/
def sideVia : G.Side ρ Q' R' τ where
  rules y x := (side.rules y x).via g
  sends m i u l x := (side.sends m i u l x).via g
  commits m i u y x := (side.commits m i u y x).via g
  reveals i d r x := (side.reveals i d r x).via g
  passes i d E x := (side.passes i d E x).via g
  proves m i st S x := (side.proves m i st S x).via g
  answers m i y sm x := (side.answers m i y sm x).via g
theorem via_closes (m i au n x) : (closes side m i au n x).via g = closes (sideVia g side) m i au n x := by
  simp only [closes, via_map, via_ite, via_pure, sideVia]
theorem via_speaks (m i n u l r x) : (speaks pk side m i n u l r x).via g = speaks pk (sideVia g side) m i n u l r x := by
  simp only [speaks, via_bind, via_ite]
  congr 1; funext y; congr 1
  · congr 1; funext z; split
    · rfl
    · exact via_closes ..
  · congr 1
    cases u.check pk.2 <;> rfl
theorem via_takes (m i n u e r x) : (takes oracle hash pk side m i n u e r x).via g =
    takes (fun z => (oracle z).via g) (fun x => (hash x).via g) pk (sideVia g side) m i n u e r x := by
  simp only [takes, via_bind, via_ite, via_closes]
  congr 1; funext y; congr 1
  split
  · simp only [via_ite, via_closes, via_speaks]
  · simp only [via_bind, via_ite, via_closes, via_speaks, Acc.via_challenges, via_foldlM, via_pure]
    rfl
theorem via_front (y st) : (front up oracle hash pk side y st).via g =
    front (fun y => (up y).via g) (fun z => (oracle z).via g) (fun x => (hash x).via g) pk (sideVia g side) y st := by
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact via_map ..
  · exact via_map ..
  cases y <;> simp only [front, via_ite, via_pure, via_map, via_bind, via_sample]
  case plain y => cases y <;> first | rfl | exact via_map ..
  case go =>
    split
    · simp only [via_bind]; congr 1; funext r; split <;> rfl
    · rfl
  case verdict => congr 1; funext r; split <;> rfl
  case start =>
    congr 2; funext r; split
    · simp only [via_bind, via_speaks]
    · rfl
  case audit =>
    split
    · simp only [via_bind]; congr 1; funext r; split
      · simp only [via_bind, via_speaks]
      · rfl
    · rfl
  case reply i au n e root list =>
    split
    · cases list <;> simp only [via_bind, via_ite, via_takes, via_closes, via_pure, Option.elim] <;> rfl
    · rfl
  case account =>
    congr 2; funext st; split
    · rfl
    · simp only [via_bind]; congr 1; funext r; split
      · simp only [via_bind, via_pure]
      · rfl
  case answer => rfl
theorem via_talk {C : Checks} {Dg : Type} (S : C.Statement) (h : ℕ → Dg → C.Part → Prog Q R (Dg × C.Coins))
    (next : C.Talk → Prog Q R C.Part) (n d t) : (Checks.talk S h next n d t).via g =
      Checks.talk S (fun r d e => (h r d e).via g) (fun t => (next t).via g) n d t := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih => simp only [Checks.talk, via_bind, via_ite, via_pure, ih]
theorem via_parties (cap a s hid) : sideVia g (parties ρ cap oracle hash a s hid) =
    parties ρ cap (fun z => (oracle z).via g) (fun x => (hash x).via g) a s hid := by
  simp only [sideVia, parties, via_map, via_ite, via_pure, via_via, Acc.via_memory, Checks.prove]
  congr 1
  funext m i st S x
  exact congrArg _ (congrArg (ite _ · _) (via_talk g ..))
end Via

theorem mean_aside {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (law (aside ν (p.via fun z => call (R := Two (fun _ : Empty => Unit) V) (Sum.inr z)))) φ =
      mean (lawWith (ro ν) p fun _ => none) fun r => φ r.1 := by
  have e := lawWith_abs (h := under Env.closed.answer fun z T => keeps (Z := Empty) (V := fun _ => Unit) ν (.inr z) T) (h' := ro ν)
    Prod.fst (fun z u => ?_) p (fun _ => none, ())
  · rw [LowerBounds.Exact.law, Env.mean_law, aside, serve_via]
    simp only [serve_call]
    erw [mean_pure]
    erw [mean_lawWith_map, mean_lawWith_serve, ← e, mean_map]
  obtain ⟨T, s⟩ := u
  rcases e : T z with _ | v
  · simp only [under, keeps, e, ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, e, ro_some ν e, lawWith_pure, PMF.pure_map]
theorem mean_onPoints (X : Setup) (E : Rho → Mat) {α : Type} (B : X.G.Caller X.ρ (.plain X.H E) α) (F : Ends X.ρ α → ℝ≥0∞) :
    mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s B)) F = mean (unif X.G.Streams) fun μ =>
      mean (lawWith (ro X.G.uniform) (B.serve (real X μ) (realStart X)) fun _ => none) fun r =>
        F (r.1.1, r.1.2.2.1.signed, r.1.2.2.1.given, r.1.2.2.1.values) := by
  let g (z : X.G.Hash) := call (R := Two (fun _ : Empty => Unit) Hash.Ans) (Sum.inr z)
  let B' : X.Caller α := B
  have e (μ x s) : front (fun y : Empty => call (R := Two (fun _ => Unit) (Hash.Ans (G := X.G))) (Sum.inl y)) g (fun y => pure (X.H y)) X.pk
      (parties X.ρ X.cap g (fun y => pure (X.H y)) X.a X.s μ) x s = (real X μ x s).via g := by
    refine Eq.trans ?_ (via_front g _ _ _ _ _ x s).symm
    rw [via_parties]
    simp only [via_call, via_pure]
    congr 1
    exact funext fun y => Empty.elim y
  show mean (Env.closed.law (sample (unif X.G.Streams) >>= fun μ => aside X.G.uniform
    ((fun y => (y.1, y.2.2.1.signed, y.2.2.1.given, y.2.2.1.values)) <$> B'.serve (front (fun y : Empty =>
      call (R := Two (fun _ => Unit) (Hash.Ans (G := X.G))) (Sum.inl y)) g (fun y => pure (X.H y)) X.pk
      (parties X.ρ X.cap g (fun y => pure (X.H y)) X.a X.s μ)) (realStart X)))) F = mean (unif X.G.Streams) fun μ =>
      mean (lawWith (ro X.G.uniform) (B'.serve (real X μ) (realStart X)) fun _ => none) fun r =>
        F (r.1.1, r.1.2.2.1.signed, r.1.2.2.1.given, r.1.2.2.1.values)
  rw [Env.law_sample_seq, mean_bind]
  refine congrArg _ (funext fun μ => ?_)
  rw [funext₂ (e μ), ← via_serve, ← via_map]
  exact (mean_aside _ _ _).trans (mean_lawWith_map ..)
end ExactSeeds.Robust.Proof.Progress.Rare
