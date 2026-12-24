import Quantum.Lift.Proof.Prf
import Quantum.Proof.BuiltTableOwn
import Quantum.Lift.Proof.Degree
import Quantum.Lift.Proof.Mixture
import Common.OracleGames.Proof.Move
/-! # Values from blocks of one type: the proof -/
noncomputable section
namespace Quantum.Lifting.Prf
open Classical Common
variable {G Z Z' I α β : Type} {RG : G → Type} {W : Z → Type} {W' : Z' → Type} (e : Z → Z') (m : (z : Z) → W' (e z) → W z)

theorem serve_reading (p : Prog (G ⊕ Z) (Two RG W) β) :
    p.serve (reading (I := I) (α := α) e m).host () = (·, ()) <$> thru (toNew e m) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask _) (funext ih), congrArg (Prog.ask _) (funext fun v => ih _)]
theorem fix_thru (g : (z : Z') → W' z) (p : Prog (G ⊕ Z) (Two RG W) β) :
    fixSide g (thru (toNew e m) p) = fixSide (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask _) (funext ih), ih _]
theorem plain_thru {a : G → Bool} {p : Prog (G ⊕ Z) (Two RG W) β} {j} (u : Law.Plain (Sum.elim a fun _ => true) p j) :
    Law.Plain (Sum.elim a fun _ => true) (thru (toNew e m) p) j := by
  induction p generalizing j with
  | ret _ => trivial
  | draw l k ih => exact u.elim
  | ask x k ih => rcases x with x | z; exacts [⟨u.1, u.2.1, fun v => ih _ (u.2.2 v)⟩, ⟨rfl, u.2.1, fun v => ih _ (u.2.2 _)⟩]
theorem caps_reading {a : G → Bool} {S : Regs} {t : Tree S (G ⊕ Z) (Two RG W) α} {j q d n}
    (u : t.Caps (Sum.elim a fun _ => true) (Law.Plain (Sum.elim a fun _ => true) · j) q d n) :
    (t.serve (reading (I := I) (α := α) e m).host (reading (I := I) (RG := RG) e m).last ()).Caps (Sum.elim a fun _ => true)
      (Law.Plain (Sum.elim a fun _ => true) · j) q d n := by
  induction t generalizing q d n with
  | ret _ => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => rcases x with x | z; exacts [⟨u.1, fun r => ih r (u.2 r)⟩, ⟨u.1, fun r => ih _ (u.2 _)⟩]
  | act _ op k ih => exact ⟨u.1, fun i => ih i (u.2 i)⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, u.2.1, u.2.2.1, ih u.2.2.2⟩
    exact (plain_map _).2 ((congrArg (Law.Plain _ · j) (serve_reading (I := I) (α := α) e m (f x))).mpr
      ((plain_map _).2 (plain_thru e m (u.1 x))))
theorem blocks : Blocks := by
  intro G Z Z' RG W W' F e m ν ν' E D a j q d n he hm u D'
  have s : Prog.Same (thru (toNew e m) (D.shadow ())) (D'.shadow ()) := by
    refine same_of_alike (Alike.trans ?_ (shadow_serve (h := (reading (I := Unit) (α := Prop) e m).host)
      (reading (I := Unit) (RG := RG) e m).last (u.2 ()) (fun f _ => stays_unit f) D.start ()))
    refine (congrArg (Alike _) ?_).mp (.refl _)
    refine .symm ((congrArg (Prog.bind · _) (serve_reading e m _)).trans ((Law.map_bind ..).trans ?_))
    exact bind_pure (m := Prog _ (Two RG W')) _
  refine ⟨⟨u.1, fun i => caps_reading e m (u.2 i)⟩, ?_⟩
  refine congrArg₂ (· - ·) (Prog.Same.pr (Prog.Same.trans (Prog.Same.of_alike (aside_new ν he hm _)).symm (Same.aside _ s)) E)
    (Prog.Same.pr (Prog.Same.right _ fun k => ?_) E)
  exact Prog.Same.trans (.of_eq (fix_thru e m (F.value k) _).symm) (same_fix _ s)
theorem pr_aside (μ : (y : G) → PMF (RG y)) (ν : (z : Z) → PMF (W z)) (p : Prog (G ⊕ Z) (Two RG W) Prop) :
    (Env.random μ).Pr (aside ν p) = (Env.random (R := Two RG W) fun | .inl y => μ y | .inr z => ν z).Pr p := by
  unfold Env.Pr
  rw [Env.law_random, Env.law_random, aside, moved]
  exact congrArg (fun T => (lazy _ p T True).toReal) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem closed_random (μ) (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (Env.random μ).Pr p := by
  have e (s t) : (lawWith Env.closed.answer p s).map Prod.fst = (lawWith (Env.random μ).answer p t).map Prod.fst := by
    induction p with
    | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map Prod.fst (a, t)).symm
    | draw l k ih => exact (PMF.map_bind ..).trans ((congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm)
    | ask x => exact x.elim
  exact congrArg (fun l : PMF Prop => (l True).toReal) ((PMF.pure_bind ..).trans ((e _ _).trans (PMF.pure_bind _ fun s =>
    (lawWith (Env.random μ).answer p s).map Prod.fst).symm))
theorem close : Close := by
  refine ⟨?_, closed_random⟩
  intro G Z RG W _ _ μ F ν ν' A j q d n u D moved
  letI : ∀ y, Fintype (Two RG W y) := fun | .inl y => inferInstanceAs (Fintype (RG y)) | .inr z => inferInstanceAs (Fintype (W z))
  have e : moved = |(Env.random (R := Two RG W) fun | .inl y => μ y | .inr z => ν' z).Pr (A.shadow ()) -
      (Env.random (R := Two RG W) fun | .inl y => μ y | .inr z => ν z).Pr (A.shadow ())| := by
    simp only [moved, Family.gap, pr_aside, sub_sub_sub_cancel_right]
  rw [e]
  refine ⟨fun δ z h => Weights.tilted _ _ A j q d n u _ _ δ z ?_, fun ε z h => Weights.mixed _ _ A j q d n u _ _ ε z ?_⟩
  · rintro (y | y) v
    · rw [sub_self, abs_zero]; positivity
    · exact h y v
  · rintro (y | y) v
    · exact mul_le_of_le_one_left ENNReal.toReal_nonneg (sub_le_self _ z)
    · exact h y v
theorem tie {K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env G RG) (f : K → X → Y) (D) :
    (⟨K, unif K, f⟩ : Family fun _ : X => Y).gap E (fun _ => unif Y) D = - prf E (fun k x => pure (f k x)) D := by
  have e (k : K) (D : Prog (G ⊕ X) (Two RG fun _ => Y) Prop) : fixSide (f k) D =
      D.via fun | .inl y => call y | .inr x => (pure (f k x) : Prog G RG Y) := by
    induction D with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x c ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
  simp only [Family.gap, prf, neg_sub, e]
  rfl
theorem fromPrf : FromPrf := by
  intro I J Q G H α β K X Y _ _ _ _ R RG RH _ μ E L _ f e m c D₀ a k q d n hE ha he u F D off
  let e' : L.Z ⊕ Empty → X := Sum.elim e Empty.elim
  let m' := samplers m
  have he' : Function.Injective e' := by
    rintro (x | x) (y | y) h
    exacts [congrArg _ (he h), y.elim, x.elim, x.elim]
  obtain ⟨b₁, b₂⟩ := blocks H _ X RH _ (fun _ => Y) F e' m' (fun y => (unif Y).map (m' y)) (fun _ => unif Y) E D₀ a k q d n he' (fun _ => rfl) u
  have chain : (F.mapped e m).inCode = F.mapped e' m' := by
    unfold Family.inCode Family.mapped
    congr
    funext k y
    rcases y with y | y
    exacts [rfl, y.elim]
  letI : ∀ y, Fintype (Two L.V (fun _ : Empty => Unit) y) := fun | .inl y => inferInstanceAs (Fintype (L.V y)) | .inr y => y.elim
  have all : (Sum.elim a fun _ => true : H ⊕ (L.comp c.layer).Z → Bool) = fun _ => true := funext fun | .inl y => ha y | .inr _ => rfl
  have w := close.1 H _ RH _ μ (F.mapped e' m') (L.comp c.layer).ν (fun y => (unif Y).map (m' y)) D₀ k q d n (all ▸ u)
  rw [tie] at b₂
  have o : off = |(F.mapped e' m').gap E (fun y => (unif Y).map (m' y)) (D₀.shadow ()) -
      (F.mapped e' m').gap E (L.comp c.layer).ν (D₀.shadow ())| := by
    refine (congrArg (fun x : Family (Two L.V fun _ : Empty => Unit) => |x.gap E (L.comp c.layer).ν (D₀.shadow ()) +
      prf E (fun k x => pure (f k x)) (D.shadow ())|) chain).trans ?_
    refine Eq.trans ?_ (congrArg (fun t : ℝ => |t - (F.mapped e' m').gap E (L.comp c.layer).ν (D₀.shadow ())|) b₂.symm)
    exact (congrArg abs (sub_neg_eq_add _ _).symm).trans (abs_sub_comm _ _)
  have g (ν) : (F.mapped e' m').gap E ν (D₀.shadow ()) = (F.mapped e' m').gap (.random μ) ν (D₀.shadow ()) := congrArg₂ (· - ·) (hE _) (hE _)
  have o' := o.trans (congrArg abs (congrArg₂ (· - ·) (g _) (g _)))
  have w' := close.1 H _ RH _ μ (F.mapped e' m') (fun y => (unif Y).map (m' y)) (L.comp c.layer).ν D₀ k q d n (all ▸ u)
  exact ⟨b₁, fun δ z near => o'.trans_le (w.1 δ z fun | .inl y => near y | .inr y => y.elim),
    fun ε z near => o'.trans_le (w.2 ε z fun | .inl y => near y | .inr y => y.elim),
    fun ε z near => (o'.trans (abs_sub_comm _ _)).trans_le (w'.2 ε z fun | .inl y => near y | .inr y => y.elim)⟩
theorem inSingles : InSingles := by
  intro G Z V RG W _ _ F ν E D a enc j q d n mark tab hi u D'
  obtain ⟨b, s⟩ := unrolls _ _ _ _ _ D mark mark enc j q d n hi u
  refine ⟨b, congrArg₂ (· - ·) ?_ ?_⟩
  · have := replace G Unit Unit Prop Prop RG E a (fun _ => aside ν (D.shadow ())) (fun _ => aside ν (D'.shadow ())) (pure ()) id
      (fun _ => pure) tab fun _ => same_aside ν (s ())
    simp only [pure_bind, bind_pure] at this
    exact congrArg (fun l : PMF Prop => (l True).toReal) this
  · have := replace G F.κ F.κ Prop Prop RG E a (fun k => fixSide (F.value k) (D.shadow ())) (fun k => fixSide (F.value k) (D'.shadow ()))
      (sample F.key) id (fun _ => pure) tab fun k σ h t hs => by rw [law_fixSide, law_fixSide, s () _ _ t (still_beside hs _)]
    simp only [bind_pure] at this
    exact congrArg (fun l : PMF Prop => (l True).toReal) this
end Quantum.Lifting.Prf
