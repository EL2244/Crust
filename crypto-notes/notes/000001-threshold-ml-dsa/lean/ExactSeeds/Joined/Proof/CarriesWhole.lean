import ExactSeeds.Joined.Proof.CarriesTop
/-! # Honest parties sign on a carried part: the whole run -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup Shape
open Shares (Engine)
open Shares.Proof (signedOnly)
open SeedEngine.Setting (real)
open ExactSeeds.Proof.Runs (output)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {z : (J a.2).Second} {k' l : ℕ} {e : ℝ≥0∞}
  {F : Completes.Outcome → ℝ≥0∞}

theorem mem_opening {σ : Type} {g : (c : (J a.2).Calls) → σ → PMF ((J a.2).Answers c × σ)} {u r}
    (hr : r ∈ (lawWith g x.opening u).support) : (r.1.2, r.2) ∈ (lawWith g x.prepare u).support := by
  rw [← opening_snd]
  exact mem_lawWith_map.2 ⟨r, hr, rfl⟩

/-- The whole run over the world with true values. -/
theorem whole_le (steps : Steps) (stays : Stays) (runs : Runs) (page : PageLaw) (opens : Opens) (ties : Ties) (first : RunFirst)
    (good : RunSecond) (takes : Takes) (shapes : Shapes) (page' : PageLater) (outputs : Outputs) (S : Set J C a k') (X : x.Fits C 1)
    (Z : z.Fits x l e) (carry : Γ.carry = true) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (one : ∀ y, F y ≤ 1) :
    mean (lawWith (left J h H C a s hid) (whole x z H (a, image a.2 s)) (Left.start J h a))
      (fun r => scored H C s x F r.1.1 r.1.2.1 r.1.2.2 r.2) ≤
    mean (Batch.openings (J a.2).D.batch x.y.r) (fun o => mean (Batch.openings (J a.2).D.batch z.r) fun o' =>
      if o.Gives (J a.2).D.batch 0 x.y.r .low 0 then mean (Completes.expected H a s x.msg fun mu =>
        if o'.Gives (J a.2).D.batch 0 z.r .low 0 then Completes.carried (fixedHash H) Γ.σ Γ.setting.B a.2 s mu 0
        else Completes.cappedPass (fixedHash H) Γ.σ a.2 s mu) F else F (none, ∅, ∅)) + .ofReal G.nodeChance := by
  obtain ⟨drawn, bound⟩ := page Γ G J h H (fun _ => a.2) C 2 a s hid k' S x 1 1 X.lays
  obtain ⟨V, go, law'⟩ := outputs Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry h1 h2 fun o => F (signedOnly x.msg o)
  let V₁ := mean (Batch.openings (J a.2).D.batch z.r) fun o' => mean (Completes.expected H a s x.msg fun mu =>
    if o'.Gives (J a.2).D.batch 0 z.r .low 0 then Completes.carried (fixedHash H) Γ.σ Γ.setting.B a.2 s mu 0
    else Completes.cappedPass (fixedHash H) Γ.σ a.2 s mu) F
  have b := bound (firstWorth H C s x z F V) (F (none, ∅, ∅)) V₁ fun y named range => by
    refine (mean_mono _ fun w hw => ?_).trans ((mean_comm ..).le.trans (mean_mono _ fun o' _ =>
      (law' (o'.Gives (J a.2).D.batch 0 z.r .low 0) y named range).trans (le_of_eq ?_)))
    · obtain ⟨kp, f, m, ω, ζ, e⟩ := Shares.Proof.mem_go hw
      exact (if_pos ⟨named, kp, f, m, ω, ζ, range, e⟩).le
    · rw [ExactSeeds.Proof.Loop.expected_eq, mean_map]
      rfl
  refine le_trans ?_ (add_le_add (b.trans (mean_mono _ fun o _ => ?_)) le_rfl)
  swap
  · by_cases c : o.Gives (J a.2).D.batch 0 x.y.r .low 0
    · simp only [if_pos c]
      exact (if_pos fun i hi => by cases Nat.lt_one_iff.1 hi; exact c).le
    · simp only [if_neg c, mean_const]
      exact (if_neg fun d => c (d 0 one_pos)).le
  let inner (r : ((J a.2).E.Dg × (J a.2).E.Dg) × Left J h a) :=
    mean (lawWith (left J h H C a s hid) (x.firstRun H (a, image a.2 s) r.1.2) r.2) (later H C s hid x z F r.1.1 r.1.2)
  let P (r : ((J a.2).E.Dg × (J a.2).E.Dg) × Left J h a) : Prop := Prepared x r.2.1 ∧ (r.2.2.1 = fun _ => none) ∧
    (∀ j, ∀ B ∈ (r.2.1.party j).books, B.rid = r.1.1) ∧ (Passed x r.1.2 r.2.1 → Holding x r.1.2 r.2) ∧ Tied r.2.1
  have c := runs Γ G J h H (fun _ => a.2) C 2 a s hid k' S _ x.opening (fun r => if P r then inner r else 0)
    (fun r => if Drawn J h H C 2 s x r.2.2.1.2 then worth 1 (firstWorth H C s x z F V) (F (none, ∅, ∅)) r.2 + .ofReal G.nodeChance
      else 1)
    (fun r => by split; exacts [mean_le_one _ fun r => later_le_one one r, zero_le_one]) fun r r' rel => by
      split_ifs with p d
      · exact first_le steps stays S X Z carry one first good takes shapes page' go p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 d
          (rel.imp id (·.2))
      · exact mean_le_one _ fun r => later_le_one one r
      all_goals exact zero_le
  rw [one_mul, add_zero] at c
  rw [← opening_snd, mean_lawWith_map, whole, mean_lawWith_seq, ← mean_add_const]
  refine (mean_mono _ fun r hr => ?_).trans (c.trans (mean_mono _ fun r hr => (if_pos (drawn _ (mem_opening hr))).le))
  have o := opens Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry r hr
  rw [if_pos ⟨left_leaves (u := Left.start J h a) (prepared X.lays) _ (mem_opening hr), left_tape only_prepare _ (mem_opening hr), o.1, o.2,
    left_leaves (u := Left.start J h a) (ties Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry) _ (mem_opening hr)⟩]
  exact (mean_lawWith_seq ..).le

theorem signsCarried_of (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
    (steps : Steps) (stays : Stays) (runs : Runs) (page : PageLaw) (pass : RealCarried) (opens : Opens) (ties : Ties)
    (first : RunFirst) (good : RunSecond) (takes : Takes) (shapes : Shapes) (page' : PageLater) (outputs : Outputs) :
    SignsCarried := by
  intro H Γ G J C a s x z k' l e n f g X e0 Z carry h1 h2 keeps
  rw [← whole_out] at keeps ⊢
  have keeps' : Keeps (whole x z H (a, image a.2 s)) n := ⟨calls_of_map keeps.1, calls_of_map keeps.2, calls_of_map keeps.3,
    calls_of_map keeps.4, few_of_map keeps.5, calls_of_map keeps.6, calls_of_map keeps.7, calls_of_map keeps.8, calls_of_map keeps.9⟩
  have t0 := term_nonneg J n k'
  have n0 : 0 ≤ G.nodeChance := by unfold Engine.nodeChance; positivity
  have top : (Prep.Design.program x.y).nodeChance ≠ ⊤ := ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (by
      have := Finite.of_surjective _ (IsLocalRing.residue_surjective (R := (J.E.ring c).Λ))
      exact Nat.card_pos.ne')))
  unfold Session.loss
  refine Coupled.statDist_le (by positivity) fun F F' one dom => ?_
  have S : Set (fun _ => J) C a k' := ⟨f, g⟩
  have play_map : play H C a s ((·.2.2) <$> whole x z H (a, image a.2 s)) =
      (fun r => (r.1.2.2, r.2)) <$> play H C a s (whole x z H (a, image a.2 s)) := by
    simp only [play, map_bind, aside, serve_map, Functor.map_map]
  have r := real_le (J := fun _ => J) (h := fun _ => Prep.deals _ _ f.design) h₁ h₂ h₃ h₄ h₅ h₆ S keeps'
    (F := fun r => if Fine x r.1.1 r.1.2.1 r.2 then F (result H C a s r.1.2.2 r.2) else 0)
    (fun r => by split; exacts [one _, zero_le_one])
    fun hid => whole_le (hid := hid) steps stays runs page opens ties first good takes shapes page' outputs S X Z carry h1 h2 one
  have card : (0 : ℝ) < Fintype.card J.E.Dg := Nat.cast_pos.2 Fintype.card_pos
  rw [outcome, play_map, Env.law_map, mean_map, mean_map, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) e0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add t0 (by positivity), ENNReal.ofReal_toReal top, Nat.cast_one, one_mul, ENNReal.ofReal_div_of_pos card,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine (mean_le_add_bad _ (B := fun r => ¬ Fine x r.1.1 r.1.2.1 r.2) (fun _ => one _) fun r _ p => (if_pos (not_not.1 p)).ge).trans
    ((add_le_add r (pass H Γ G J C a s x z k' l _ f g X Z)).trans ?_)
  have sum {A B t n m e d : ℝ≥0∞} (le : A ≤ B) : A + m + t + (n + e + d) ≤ B + (t + n + m + e + d) := calc
    _ ≤ B + m + t + (n + e + d) := by gcongr
    _ = _ := by ring
  refine sum (le_of_le_of_eq (mean_mono _ fun o _ => le_of_le_of_eq (mean_mono _ fun o' _ => ?_) (mean_bind _ _ _).symm)
    (mean_bind _ _ _).symm)
  split_ifs
  all_goals first | exact mean_mono _ fun y _ => dom y y rfl | exact (dom _ _ rfl).trans_eq (mean_pure _ _).symm
end ExactSeeds.Joined.Proof.Carry
