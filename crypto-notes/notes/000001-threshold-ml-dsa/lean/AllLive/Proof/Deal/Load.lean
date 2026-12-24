import AllLive.Proof.Deal.LoadBase
import AllLive.Proof.Sessions.Start
import AllLive.Proof.Facts.Pack
/-! # The proof of Loads, one honest party at a time -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
open scoped ENNReal
variable {G : Setting} {α : Type} (g : (z : Ora G.r G.κ ⊕ Use G.r) → Apart G z)

instance (z : Ora G.r G.κ ⊕ Use G.r) : Countable (Apart G z) := by
  rcases z with (y | x) | u
  · exact countable_low (G := G) (.f y)
  · exact countable_low (.s x)
  · exact countable_low (G := G) (.s (.deal 0 u))
/-- The tables that honest code reads. -/
def gA (z : Ora G.r G.κ) : z.Ans := eval g (apart z)
theorem fix_apart (p : G.Code α) : fixed g (p.via apart) = fixed (gA g) p :=
  fix_via g apart (gA g) (fun z => by rcases z with _ | x <;> [rfl; cases x <;> rfl]) p
theorem noDraw_first (i l) : NoDraw (firstPiece (own (G := G)) i l) := by
  induction l with
  | nil => trivial
  | cons n l ih =>
    refine noDraw_bind ?_ fun x => by split_ifs <;> [trivial; exact ih]
    unfold drawPiece; split
    · exact noDraw_map _ (noDraw_call _)
    · exact noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_call _)
theorem first_passes (t : (z : Ora G.r G.κ) → z.Ans) (i l) : ∀ y ∈ eval t (firstPiece (own (G := G)) i l), G.r.Passes y := by
  induction l with
  | nil => nofun
  | cons n l ih =>
    rw [firstPiece, eval_bind]; split_ifs with h
    · rintro _ ⟨⟩; exact h
    · exact ih
theorem noDraw_parcel (ek i hd s) : NoDraw (encapsulate (own (G := G)) ek i >>= wrap hd i s) := fun _ _ _ => trivial
theorem noDraw_honest (seeds j) : NoDraw (honestParcel (G := G) seeds j) := noDraw_bind (noDraw_call _) fun _ =>
  noDraw_bind (noDraw_each fun _ => noDraw_first ..) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => noDraw_call _)
    fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_parcel _ _ _ _
theorem noDraw_dealer (ek) : NoDraw (dealer₀ (G := G) ek) := by
  unfold dealer₀ deal; split_ifs
  · refine noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_first ..) fun _ => ?_
    split_ifs
    · exact noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
        noDraw_bind (noDraw_each fun _ => noDraw_parcel _ _ _ _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => trivial
    · trivial
  · trivial
variable (seeds : G.Party → Dig) (j : G.Party)
/-- What the dealer made for party `j`. -/
structure Sealed (d : Dealt G.r G.κ) : Prop where
  honest : d.parcels j = eval (gA g) (honestParcel seeds j)
  wrapped : d.parcels j = eval (gA g) (wrap d.record.toHead j (pack (d.x j), d.keys j) (G.κ.enc (eks seeds j) (g (.inr (.coins j)))))
  digest : d.record.digests j = g (.inl (.inr (.parcel (d.parcels j))))
  passes : G.r.Passes (d.x j)
variable {seeds j}
theorem sealed_deal {ek : G.Party → G.κ.EK} (e : ek j = eks seeds j) : ∀ d ∈ eval (gA g) (dealer₀ ek), Sealed g seeds j d := by
  unfold dealer₀ deal
  split_ifs
  · simp only [eval_bind, eval_each]
    split_ifs with h
    · simp only [eval_bind, eval_each, eval_pure, encapsulate, eval_map]
      rintro _ ⟨⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [honestParcel, eval_bind, eval_each, encapsulate, eval_map, e]
      · simp only [e]; rfl
      · dsimp only; rw [eval_each]; simp only [eval_bind, eval_map]; rfl
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h j)
        simp only [hy, Option.getD_some]; exact first_passes _ _ _ y hy
    · nofun
  · nofun
theorem mix_back (a b : Share G.r) : (a.mix b).mix b = a := by
  have x {n : ℕ} (a b : Rime.B n) : Rime.xor (Rime.xor a b) b = a := funext fun i => Fin.ext (Nat.xor_xor_cancel_right ..)
  exact Prod.ext (x ..) (funext fun _ => x ..)
theorem load_dealt (ok : G.r.Ok) {d} (s : Sealed g seeds j d) (f : ¬ Fails (G := G) (seeds j) (g (.inr (.coins j)))) :
    fixed (gA g) (load d.record j (G.κ.gen (seeds j)).2 (d.parcels j)) = fixed (gA g) (loadDealt d j (d.parcels j)) := by
  have c : G.κ.dec (G.κ.gen (seeds j)).2 (d.parcels j).1 = (G.κ.enc (eks seeds j) (g (.inr (.coins j)))).2 := by
    rw [s.wrapped]; exact not_not.1 f
  have e : (d.parcels j).2.1 = Share.mix (pack (d.x j), d.keys j) (gA g (.inr (.parcelPad (G.κ.enc (eks seeds j) (g (.inr (.coins j)))).2))) :=
    congrArg (·.2.1) s.wrapped
  have t : gA g (.inr (.parcelTag (G.κ.enc (eks seeds j) (g (.inr (.coins j)))).2 j d.record.toHead (d.parcels j).2.1)) =
      (d.parcels j).2.2 := by rw [e]; exact (congrArg (·.2.2) s.wrapped).symm
  rw [load, loadDealt, if_pos rfl]
  refine (fix_then _ rfl _).trans ?_
  rw [if_pos (show gA g (.inr (.parcel (d.parcels j))) = _ from s.digest.symm)]
  dsimp only
  rw [c]
  refine (fix_then _ rfl _).trans ?_
  rw [if_pos t]
  refine (fix_then _ rfl _).trans ?_
  rw [e]
  erw [mix_back]
  rw [packs _ _ ok s.passes, if_pos s.passes]
theorem answer_dealt (ek d l) (x : Req G) (s : State G) (h : ∀ e, x ≠ .deal e) :
    Leaves (fun r : x.Rep × State G => r.2.dealt = s.dealt) (answer ek d l x s) := by
  cases x <;> rw [answer]
  · exact absurd rfl (h _)
  · split <;> [split_ifs <;> [exact leaves_map' _ fun _ => rfl; exact rfl]; exact rfl]
  · split <;> [split_ifs <;> [exact leaves_bind' fun _ => leaves_bind' fun _ => rfl; exact rfl]; exact rfl]
  · split <;> [split_ifs <;> [exact leaves_map' _ fun o => (by cases o <;> rfl); exact rfl]; exact rfl]
  · split <;> [exact leaves_map' _ fun _ => rfl; exact rfl]
  · split <;> [exact leaves_map' _ fun _ => rfl; exact rfl]
theorem step_le (ok : G.r.Ok) (A : Adversary G) {F : Finset G.Party} (hj : j ∉ G.C) (hF : j ∉ F) :
    fixed g (runL A (mixed F)) true ≤ fixed g (runL A (mixed (insert j F))) true + fixed g (failRun j) true +
      fixed g (searchRun A (insert j F) j) true := by
  simp only [runL, failRun, searchRun, fix_bind, fix_sample, bind_true, Hop.avg_eq_mean, ← mean_add]
  refine mean_mono _ fun seeds _ => ?_
  rw [fix_apart, fixed_eval _ (noDraw_honest seeds j)]
  simp only [fix_call, mean_pure, fix_pure]
  by_cases f : Fails (G := G) (seeds j) (g (.inr (.coins j)))
  · refine (mean_le _ fun _ _ => PMF.coe_le_one _ _).trans (le_add_right (le_add_left ?_))
    simp [f]
  set P := eval (gA g) (honestParcel seeds j)
  have key := val_le_found (o := isOra) (watch := watchAt P) (rare := rareAt (g (.inl (.inr (.parcel P))))) g
    (h := loadHost (eks seeds) (mixed F seeds)) (h' := loadHost (eks seeds) (mixed (insert j F) seeds)) (l := lastL)
    (fun s => ∀ d ∈ s.dealt, Sealed g seeds j d) (fun x s i r hr => ?_) (fun x s i => ?_) (A (shown (eks seeds))) .start [] nofun
  · simp only [fix_bind, bind_true, Hop.avg_eq_mean] at key
    exact key.trans (add_le_add_left le_self_add _)
  · rcases x with z | x
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact i
    · rw [loadHost, fix_apart] at hr
      by_cases t : ∃ e, x = .deal e
      · obtain ⟨e, rfl⟩ := t
        rw [answer] at hr; split_ifs at hr
        · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact i
        · rw [fix_map, fixed_eval _ (noDraw_dealer _), PMF.pure_map] at hr
          rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact sealed_deal g (if_neg hj)
      · rw [leaves_at_table (answer_dealt _ _ _ x s fun e h => t ⟨e, h⟩) _ r hr]; exact i
  · rcases x with z | x
    · exact .inl rfl
    cases x with
    | load k p =>
      by_cases e : k = j
      swap
      · left; simp only [loadHost, answer, mixed, mem_insert, e, false_or]
      subst e
      simp only [loadHost, answer]
      cases hd : s.dealt with
      | none => exact .inl rfl
      | some d =>
        have sd := i d hd
        dsimp only
        split_ifs
        swap
        · exact .inl rfl
        simp only [mixed, if_neg hF, if_pos (mem_insert_self k F)]
        by_cases q : p = d.parcels k
        · left; rw [fix_apart, fix_apart, fix_map, fix_map, q, load_dealt g ok sd f]; rfl
        by_cases dg : g (.inl (.inr (.parcel p))) = d.record.digests k
        · refine .inr ⟨nofun, fun t r hr => ?_⟩
          refine (fix_logger g (Prog.via apart (_ <$> loadDealt d k p)) (if watchAt P (.inl (.inr (.parcel p))) then
            ⟨.inl (.inr (.parcel p)), g _⟩ :: t else t)).2 r hr ⟨⟨.inl (.inr (.parcel p)), g _⟩, ?_, ?_⟩
          · have w : watchAt P (.inl (.inr (.parcel p))) = true := decide_eq_true fun h => q (h.trans sd.honest.symm)
            rw [if_pos w]; exact List.mem_cons_self
          · exact dg.trans (sd.digest.trans (by rw [sd.honest]))
        · left
          rw [fix_apart, fix_apart, fix_map, fix_map, load, loadDealt, if_neg q]
          exact congrArg _ ((fix_then _ rfl _).trans (by rw [if_neg (show ¬ gA g (.inr (.parcel p)) = _ from dg)]; rfl))
    | _ => exact .inl rfl
theorem mixed_le (A : Adversary G) : fixed g (runL A (mixed G.Cᶜ)) true ≤ fixed g (runL A fun _ => loadDealt) true := by
  refine (bind_true ..).trans_le ((avg_le_avg fun seeds _ => le_of_eq ?_).trans_eq (bind_true ..).symm)
  refine (fixed_run ..).trans ((congrArg (val · _ _ _) (funext fun x => funext fun s => ?_)).trans (fixed_run ..).symm)
  rcases x with z | x
  · rfl
  cases x with
  | load k p =>
    simp only [loadHost, answer]
    cases s.dealt with
    | none => rfl
    | some d =>
      dsimp only
      split_ifs with c
      · simp only [mixed, if_pos (mem_compl.2 c.1)]; rfl
      · rfl
  | _ => rfl
theorem loads : Loads := fun G A ok _ v M hv hs => by
  set e := G.κ.fails + max 0 (v.search 1 (mine G M) (1 / 2 ^ 256))
  have f0 : 0 ≤ G.κ.fails := ENNReal.toReal_nonneg
  have main (F : Finset G.Party) (hF : F ⊆ G.Cᶜ) : (opening (G := G)).chance A ≤
      (aparted (encapsulate own) (mixed F)).chance A + #F * e := by
    induction F using Finset.induction_on with
    | empty =>
      rw [show mixed (G := G) ∅ = fun seeds d i => load d.record i (G.κ.gen (seeds i)).2 by funext _ _ _ _; simp [mixed]]
      simp [opening]
    | insert j F hj ih =>
      have a := lazy_le₃ apartLaw _ _ _ _ fun g => step_le g ok A (mem_compl.1 (hF (mem_insert_self j F))) hj
      replace a := a.trans (add_le_add (add_le_add_right (fail_le j).le _) (search_bound hv hs _ j))
      rw [← runL_chance, ← runL_chance, ← ENNReal.ofReal_add (chance_nonneg _ _) f0,
        ← ENNReal.ofReal_add (add_nonneg (chance_nonneg _ _) f0) (le_max_left ..),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (chance_nonneg _ _) f0) (le_max_left ..))] at a
      have := ih ((subset_insert j F).trans hF)
      rw [card_insert_of_notMem hj]; push_cast; unfold e at *; linarith
  have last : (aparted (encapsulate own) (mixed G.Cᶜ)).chance A ≤ (faked ∅).chance A := by
    rw [show faked (G := G) ∅ = aparted (encapsulate own) fun _ => loadDealt by simp [faked],
      ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), runL_chance, runL_chance]
    simpa [lazy_pure] using lazy_le apartLaw _ (runL A fun _ => loadDealt) (pure false) 1 0 fun g =>
      (mixed_le g A).trans (by rw [one_mul, add_zero]; exact le_self_add)
  have := main _ Subset.rfl
  unfold e honest at *; linarith
end AllLive.Proof
