import Flurry.Model.Proof.Bridge.Tables
/-! # The bound carries over on random oracles, from the bound at fixed tables and the rare equal lives -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function MeasureTheory
open scoped ENNReal
variable {W : Scene} {Z α β : Type} {V : Z → Type}

theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem fixed_of_noDraw (g : (z : Z) → V z) {p : Prog Z V α} (hp : NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw q k ih => exact hp.elim
  | ask x k ih => exact ih _ (hp _)
theorem noDraw_call (x : Z) : NoDraw (call x : Prog Z V (V x)) := fun _ => trivial
theorem noDraw_map {p : Prog Z V α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
theorem noDraw_atOne [Zero α] (i : ℕ) (k : Seat W → Below W α) (hk : ∀ j, NoDraw (k j)) : NoDraw (atOne i k) := by
  unfold atOne; cases seat W i with
  | none => trivial
  | some j => exact hk j
theorem noDraw_read (lh : Dig) (x : Point) : NoDraw (read lh W x) := by
  cases x with
  | h y => exact noDraw_call _
  | share h i op => exact noDraw_atOne _ _ fun _ => noDraw_map _ (noDraw_call _)
  | deal K h i j d => exact noDraw_atOne _ _ fun _ => noDraw_atOne _ _ fun _ => noDraw_call _
  | key h D ds salt τ => exact noDraw_call _
  | turn kid => exact noDraw_map _ (noDraw_call _)
  | agree K kid i j sum => exact noDraw_atOne _ _ fun _ => noDraw_atOne _ _ fun _ => noDraw_call _
  | keep K i v ds F => exact noDraw_atOne _ _ fun _ => noDraw_call _
  | gift K kid i j nu γ => exact noDraw_atOne _ _ fun _ => noDraw_atOne _ _ fun _ => noDraw_call _
  | nonce b kid i label op =>
    show NoDraw (if label = [] then _ else _); split
    · exact noDraw_atOne _ _ fun _ => noDraw_map _ (noDraw_call _)
    · trivial
  | spin kid mu S ds salt => exact noDraw_map _ (noDraw_call _)
  | bind b kid mu label S ds salt sum ct =>
    show NoDraw (if label = [] then _ else _); split
    · exact noDraw_call _
    · trivial
  | mask K kid β i j => exact noDraw_atOne _ _ fun _ => noDraw_atOne _ _ fun _ => noDraw_call _
  | pairKey s h i j => exact noDraw_atOne _ _ fun _ => noDraw_atOne _ _ fun _ => noDraw_call _
  | label kid S lives ns => trivial
  | cover K l lo hi => trivial
  | content b kid mu l S ds salt sum => trivial
  | gate K c lo hi n => trivial
  | confirm K c s r => trivial

/-- The model's tables that the game's tables give through read. -/
def fOf (lh : Dig) (g : GameTables W) : Tables := fun x => Classical.choose (fixed_of_noDraw g (noDraw_read (W := W) lh x))
theorem fixed_read (lh : Dig) (g : GameTables W) (x : Point) : fixed g (read lh W x) = .pure (fOf lh g x) :=
  Classical.choose_spec (fixed_of_noDraw g (noDraw_read (W := W) lh x))
theorem pure_eq {γ : Type} {a b : γ} (h : PMF.pure a = PMF.pure b) : a = b := by
  simpa using congrArg PMF.support h
theorem cut_wide (w : Seat W → ZMod 512) : (fun k : Fin 128 => if k.val < W.L.n then wide w k else 0) = wide w := by
  funext k
  split_ifs with hk
  · rfl
  · simp only [wide, pick, seat]
    rw [dif_neg (fun e => hk (by have := e.2; omega))]; rfl
theorem agree_fOf (lh : Dig) (g : GameTables W) : Agree lh (fOf lh g) g := by
  intro x _
  rw [fixed_read]
  congr 1
  cases x with
  | turn kid =>
    have e : fOf lh g (.turn kid) = wide (g (.inr (.turn kid))) := pure_eq ((fixed_read lh g _).symm.trans rfl)
    rw [e]; exact (cut_wide _).symm
  | spin kid mu S ds salt =>
    have e : fOf lh g (.spin kid mu S ds salt) = wide (g (.inr (.spin kid mu (.ofFn salt) (seats W S) (byParty W S ds)))) :=
      pure_eq ((fixed_read lh g _).symm.trans rfl)
    rw [e]; exact (cut_wide _).symm
  | _ => rfl

instance lowMS (z : Bytes ⊕ GIn W.G) : MeasurableSpace (Flurry.Low W.G z) := ⊤
instance lowDiscrete (z : Bytes ⊕ GIn W.G) : DiscreteMeasurableSpace (Flurry.Low W.G z) := ⟨fun _ => trivial⟩
instance lowCountable (z : Bytes ⊕ GIn W.G) : Countable (Flurry.Low W.G z) := by
  rcases z with y | x
  · show Countable Out; infer_instance
  · show Countable x.Ans
    cases x with
    | commit st sd => show Countable (Dig × Cover); infer_instance
    | key k => show Countable Dig; infer_instance
    | turn kid => show Countable (Fin W.G.N → ZMod 512); infer_instance
    | spin kid mu salt S L => show Countable (Fin W.G.N → ZMod 512); infer_instance
    | bind b q c => show Countable Dig; infer_instance
    | pair K y => cases y <;> (show Countable _; infer_instance)

theorem fixed_bindM {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind_eq g p f
theorem lower_fixed (lh : Dig) (g : GameTables W) {γ : Type} (X : Prog (Point ⊕ GIn W.G) (High W) γ) :
    fixed g (X.via (lower lh)) = fixed (both (fOf lh g) g) X := by
  refine fixed_via_of g (lower lh) (both (fOf lh g) g) (fun q => ?_) X
  rcases q with x | x
  · exact fixed_read lh g x
  · rfl

theorem pure_true_le {P Q R : Prop} (h : P → Q ∨ R) : PMF.pure P True ≤ PMF.pure Q True + PMF.pure R True := by
  simp only [PMF.pure_apply]
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

theorem bind_true_le {γ : Type} (μ : PMF γ) (k k' k'' : γ → PMF Prop) (h : ∀ a, k a True ≤ k' a True + k'' a True) :
    (μ.bind k) True ≤ (μ.bind k') True + (μ.bind k'') True := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

theorem played_split (lh : Dig) (g : (x : Point ⊕ GIn W.G) → High W x) (a : Rho × Mat) (p : Seat W → Seat W → Tag)
    {w : ℕ} (ℬ : Attacker W w) {E E' E'' : Prop → Table W → Prop} (h : ∀ won T, E won T → E' won T ∨ E'' won T) :
    fixed g (played lh E a p ℬ) True ≤ fixed g (played lh E' a p ℬ) True + fixed g (played lh E'' a p ℬ) True := by
  simp only [played, fixed_bindM]
  refine bind_true_le _ _ _ _ fun r => ?_
  refine bind_true_le _ _ _ _ fun ok => ?_
  exact pure_true_le (h _ _)

theorem fixed_sample_bind {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (μ : PMF β) (f : β → Prog Z V α) :
    fixed g (sample μ >>= f) = μ.bind fun a => fixed g (f a) := by
  rw [fixed_bindM]; congr 1; exact PMF.bind_pure μ

/-- On random oracles the attacker wins at most as often as its lift, plus the chance of two equal lives. -/
theorem carries_of (_ : W.Ok) (hc : CarriesAt W) (hr : Rare W) : Carries W := by
  intro lh w ℬ qS qD v hA
  have hR := hr lh w ℬ qS qD v hA
  suffices h : chance lh ℬ ≤ Strong.odds (lift lh ℬ) Strong.Beyond +
      overall lh (fun a p => played lh (fun _ T => T.Clash) a p ℬ) by linarith
  unfold chance overall Strong.odds
  refine pr_aside_le GIn.law _ _ _ fun g => ?_
  simp only [fixed_sample_bind]
  refine bind_true_le _ _ _ _ fun A => ?_
  refine bind_true_le _ _ _ _ fun p => ?_
  simp only [play, fixed_sample_bind]
  refine bind_true_le _ _ _ _ fun rho => ?_
  rw [lower_fixed, lower_fixed]
  refine (played_split lh _ (rho, A) p ℬ (E' := fun won T => won ∧ ¬ T.Clash) (E'' := fun _ T => T.Clash)
    fun won T h => ?_).trans (add_le_add ?_ le_rfl)
  · by_cases c : T.Clash
    · exact .inr c
    · exact .inl ⟨h, c⟩
  · exact hc lh (fOf lh g) g (agree_fOf lh g) (rho, A) p w ℬ
end Flurry.Model.Bridge
