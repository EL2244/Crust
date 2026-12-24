import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
/-! # Part (b) on real messages: one cell lies inside the run on dummy secrets -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Gather
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Made Draw Point Padded Halves Public Stream lead handed)
open Graupel.Keygen.Whole.Early (mean_indep_update)
open Graupel.Keygen.Links (Tools guesses)
open Graupel.Keygen.Program (reduce)
open Net (Seat Base rivals)
open Wire (Spare)
open Back (exact publics offset moved)
open Back.Gather (Low low inCell choice choice_fallen worth_aside offset_check)
open scoped ENNReal
attribute [local irreducible] exact publics offset
variable {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} (U : Back.Under T N F)

/-! ## The tables below the code of h -/
section
variable {Λ : Tools} {h : Party}
section
variable {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → σ → Prog Q' R' (R x × σ))
def beneath : (x : Q ⊕ Wire.Note Λ) → Wire.Notes Λ → Prog Q R (Two R (Wire.Note.Ans Λ) x × Wire.Notes Λ)
  | .inl x, t => (·, t) <$> call x | .inr x, t => Wire.noting Λ x t
def above : (x : Q ⊕ Wire.Note Λ) → σ → Wire.Over Λ R' (Two R (Wire.Note.Ans Λ) x × σ)
  | .inl z, l => (H z l).via fun x => call (Sum.inl x) | .inr n, l => (·, l) <$> Wire.note n
theorem tabled_eq (p : Wire.Over Λ R α) : tabled p = Prod.fst <$> p.serve beneath fun _ => none :=
  congrArg (fun g => Prod.fst <$> p.serve g fun _ => none) (funext₂ fun x _ => by cases x <;> rfl)
theorem serve_noting (x t s) : (Wire.noting Λ x t).serve H s = (·, s) <$> Wire.noting Λ x t := by
  rcases x with z | _ | _ | _ <;> simp only [Wire.noting]
  · cases t z
    · simp only [Option.elim_none, serve_map, serve_sample, Functor.map_map]
    · rfl
  all_goals rfl
theorem beneath_via (p : Prog Q R α) (t : Wire.Notes Λ) : (p.via fun x => call (Sum.inl x) : Wire.Over Λ R α).serve beneath t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- The tables may answer above a host or below it. -/
theorem swap (p : Wire.Over Λ R α) (s : σ) (t : Wire.Notes Λ) :
    (Prod.fst <$> p.serve beneath t).serve H s = Prod.fst <$> (p.serve (above H) s).serve beneath t := by
  induction p generalizing s t with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun a => ih a ..)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind, serve_seq, serve_seq, _root_.map_bind]
    rcases x with x | x
    · rw [beneath, above, beneath_via, serve_map, serve_call, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 ..)
    · rw [beneath, above, serve_noting, serve_map, Wire.note, serve_call, beneath, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 ..)
end
theorem sheets_eq : sheets (Λ := Λ) U = under (low U) beneath := congrArg (under (low U)) (funext₂ fun x _ => by cases x <;> rfl)
theorem mean_tabled {α : Type} (p : Lower Λ T N F α) (l : Low U) (φ : α × Low U → ℝ≥0∞) :
    mean (lawWith (low U) (tabled p) l) φ = mean (lawWith (sheets U) p (fun _ => none, l)) fun r => φ (r.1, r.2.2) := by
  rw [tabled_eq, sheets_eq]
  exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
theorem posed_eq (e y x u) : posed (Λ := Λ) h loads P d b o e y x u = (fun r => (r.1.1, r.1.2, r.2)) <$>
    (priming T N loads F Λ h e y x u.1).serve (above (Back.alone T N h F P d.made b d.whole o (Back.totalOf d))) u.2 := by
  unfold posed
  exact congrArg _ (congrArg (Prog.serve · _ u.2) (funext₂ fun x _ => by cases x <;> rfl))
attribute [local irreducible] priming Back.alone tabled in
theorem wired_served (X : Wire.Adversary Λ T N F) (s : Back.Lone) (l : Low U) :
    (mean (lawWith (low U) ((wired T N loads F c Λ h X ()).serve (Back.alone T N h F P d.made b d.whole o (Back.totalOf d)) s) l)
      fun r => U.wins r.1.1 r.2.2) = mean Spare.law fun e => mean tapes fun y =>
        mean (lawWith (under (sheets U) (posed h loads P d b o e y)) (X ()) ((.start Λ, s), fun _ => none, l)) fun r =>
          U.wins (kept N h r.2.1.1.fallen r.1) r.2.2.2.2 := by
  have e₀ : wired T N loads F c Λ h X () = (sample Spare.law >>= fun e => sample tapes >>= fun y => (fun r => kept N h r.2.fallen r.1) <$>
      tabled ((X ()).serve (priming T N loads F Λ h e y) (.start Λ)) : Solo.Caller T N F (Forgery types)) := rfl
  rw [e₀, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun e => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_map, tabled_eq, swap, ← tabled_eq, mean_lawWith_map]
  have e₁ := serve_serve_pair (priming T N loads F Λ h e y) (above (Back.alone T N h F P d.made b d.whole o (Back.totalOf d))) (X ()) (.start Λ) s
  rw [mean_tabled, show posed h loads P d b o e y = _ from funext₂ (posed_eq P d b o e y)]
  refine (congrArg (fun p => mean (lawWith (sheets U) p _) _) e₁).trans ?_
  exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
/-- The layer over the code of h is a host for the later rounds. -/
theorem later (e y) : Later h (under (sheets U) (posed (Λ := Λ) (T := T) (N := N) (F := F) h loads P d b o e y))
    fun f t => U.wins (kept N h t.1.1.fallen f) t.2.2.2 where
  names σ σ' t same := by
    obtain ⟨⟨k, n, s, C⟩, t⟩ := t
    have one (σ) : posed (T := T) (N := N) (F := F) h loads P d b o e y (.inr σ) (k, n, s, C) = pure ((), if k.named then (k, n, s, C) else
        ({ k with named := true, seats := update k.seats h { k.seats h with held := 0, round := 22 } }, true,
          if n then s else { s with held := handed N (others N h) σ d.whole h, round := 22 }, C)) := by
      cases q : k.named <;> simp only [posed, priming, Wire.serving, q] <;> rfl
    simp only [under, one, same]
  safe t r m := by
    obtain ⟨⟨k, n, s, C⟩, t⟩ := t
    have one : posed (T := T) (N := N) (F := F) h loads P d b o e y (.inl (.fall h)) (k, n, s, C) = pure (none, k, n, s, C) := by
      by_cases q : N ≤ h.val
      · simp only [posed, priming, Wire.serving, q, if_true]; rfl
      · simp only [posed, priming, Wire.serving, q, if_false]
        show _ <$> (lower N (Back.alone T N h F P d.made b d.whole o (Back.totalOf d) (.inl (.move (.corrupt h))) (n, s, C)) >>= _) = _
        rw [Back.alone, if_pos rfl]; rfl
    rw [under, one, lawWith_pure, PMF.pure_map] at m
    rw [(PMF.mem_support_pure_iff ..).1 m]
  one _ _ := U.le_one ..
  spoilt f t := by unfold kept; split_ifs <;> exact U.spoilt ..
end

/-! ## One cell -/
variable {J : Rounds.Joint N} {h : Seat N} (κ : Made) (t : Table) (u : U.σ) (A : Rounds.Adversary T J F)
variable (loads h) in
/-- The chance of a win in the cell of h, in the run on dummy secrets from fixed draws. -/
def closing (s : Crs (Base N)) (π : Trapdoor (Base N)) (P : Public) (d : Keygen.Whole.Drawn) (r : Option Halves × Low U) (e : Spare)
    (y : Tapes) : ℝ≥0∞ :=
  mean (lawWith (sheets U) (carried loads P d (r.1.getD 0) (offset P (moved t.A t.t κ.s)) e y s π (· = h) A) (fun _ => none, r.2)) fun r =>
    ind (¬ r.1.2.2.2.2.1) * inCell h.party U r.1.1.1 r.1.2.2.2.2.2.desk.fallen r.2.2.2
theorem dummy_eq (s π) : U.worth (dummy T loads F J s π (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u =
    mean (publics t) fun P => mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' =>
      mean (lawWith (low U) (choice κ) (fun _ => none, u)) fun r => mean Spare.law fun e => mean tapes fun y =>
        closing loads U h κ t A s π P ⟨κ, β, P.coin, k, k'⟩ r e y := by
  refine (worth_aside ..).trans ?_
  iterate 4 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun r => ?_))
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans ((mean_tabled ..).trans (congrArg _ (funext fun r => (mean_lawWith_pure ..).trans ?_)))
  dsimp only [inCell]
  split_ifs with e
  · rw [ind_pos e.1, ind_pos e.2, one_mul, one_mul]
  · rw [U.spoilt, ← mul_assoc, ← ind_and, ind_neg e, zero_mul]
theorem posed_update {Λ : Tools} {h : Party} (P d b o e) (y : Tapes) (a) :
    posed (Λ := Λ) (T := T) (N := N) (F := F) h loads P d b o e (update y h a) = posed h loads P d b o e y := by
  funext x u
  have e' : priming T N loads F Λ h e (update y h a) x u.1 = priming T N loads F Λ h e y x u.1 := by
    rcases x with (x | x | x | ⟨i, r⟩ | x | x | x) | x <;> try rfl
    by_cases q : i = h
    · subst q
      simp only [priming, ne_eq, not_true_eq_false, and_false, if_false]
      refine congrArg _ (funext fun r => ?_)
      rcases r with ⟨_ | m, k⟩
      exacts [rfl, by simp only [if_true]]
    · have p (k : Wire.Desk Λ) : primed (R := Tamper.Named (Solo.Call.Ans T N F) Keygen.Whole.Names) (update y h a) k i r = primed y k i r := by
        unfold primed; rw [update_of_ne q]
      simp only [priming, p]
      split_ifs <;> first | exact congrArg _ (funext fun _ => congrArg _ (funext fun r => by
        rcases r with ⟨_ | m, k⟩; exacts [rfl, by simp only [update_of_ne q]])) | exact congrArg _ (funext fun r => by
        rcases r with ⟨_ | m, k⟩; exacts [rfl, by simp only [update_of_ne q]])
  rw [posed, e', posed]
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.gathers_of (natives : Natives) (tosses : Tosses) (counts : Counts) (masks : Masks)
    (guards : Guards) (carries : Carries) : Gathers := fun T N J loads E F c h A qH q M m κ U u t keeps fit none few => by
  have room : T ≤ N := fit.1
  have most : N ≤ 128 := fit.2.1
  simp only [dummy_eq]
  iterate 4
    rw [mean_comm (NetBack.strings N h), ← mean_add_const]
    refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun _ _ => ?_)
  rename_i P _ β _ k _ k' _
  let d : Keygen.Whole.Drawn := ⟨κ, β, P.coin, k, k'⟩
  let o := offset P (moved t.A t.t κ.s)
  let X := reduce (Rounds.after T J loads F c h) N N (rivals N h) 0 1 (cell T loads F c J h A)
  let ψ (r : Option Halves × Low U) (e y f x) := mean (lawWith (under (sheets U) (posed h.party loads P d (r.1.getD 0) o e y)) (X ())
    ((.start _, false, .start f x 0, ∅), fun _ => .none, r.2)) fun r => U.wins (kept N h.party r.2.1.1.fallen r.1) r.2.2.2.2
  have one (f : Draw) (x : Party → Point) : U.worth (Back.trueRun T N h.party F c (wired T N loads F c J.late h.party X) t P κ d f x) u =
      mean (lawWith (low U) (choice κ) (fun _ => .none, u)) fun r => mean Spare.law fun e => mean tapes fun y => ψ r e y f x := by
    refine (worth_aside ..).trans ((mean_lawWith_seq ..).trans (congrArg _ (funext fun r => (mean_lawWith_map ..).trans ?_)))
    simp only [if_true]
    exact wired_served U P d _ o X _ r.2
  have lift (φ : Draw → ℝ≥0∞) : mean exact φ = mean (exact.bind fun f => (given (unif _) (drawn · = f)).map (f, ·)) fun a => φ a.1 := by
    simp only [mean_bind, mean_map, mean_const]
  have first : (mean exact fun f => mean (unif _) fun x => U.worth (Back.trueRun T N h.party F c (wired T N loads F c J.late h.party X) t P κ d f x) u) =
      mean (lawWith (low U) (choice κ) (fun _ => .none, u)) fun r => mean tapes fun y => mean Spare.law fun e => mean (unif _) fun x =>
        ψ r e y (y h.party).1 x := by
    simp only [one]
    rw [lift]
    simp only [mean_comm _ (lawWith (low U) (choice κ) (fun _ => .none, u))]
    refine congrArg _ (funext fun r => ?_)
    rw [tapes, mean_indep_update _ h.party]
    refine congrArg _ (funext fun a => ?_)
    simp only [update_self, ψ, posed_update]
    rw [mean_comm (unif (Party → Point))]
    simp only [mean_comm (unif (Party → Point))]
    exact mean_comm ..
  refine ((mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun f => mean_lawWith_sample_seq ..))).trans_le (first.trans_le ?_)
  rw [mean_comm (NetBack.strings N h), ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have fell := (choice_fallen U κ u hr).trans none
  simp only [mean_comm Spare.law tapes]
  rw [mean_comm (NetBack.strings N h), ← mean_add_const]
  refine mean_mono _ fun y _ => ?_
  have t0 : 0 ≤ Rounds.tosses q m := by unfold Rounds.tosses; positivity
  have g0 : 0 ≤ guesses q M := by unfold guesses; positivity
  have step (e x) : ψ r e y (y h.party).1 x ≤ (mean (NetBack.strings N h) fun s => mean (lawWith (under (sheets U)
      (middle h.party loads P d (r.1.getD 0) o e y (standing (y h.party).2 x))) (native T J F h true s.1 s.2 A) (.start _, fun _ => .none, r.2))
        fun r => inCell h.party U r.1 r.2.1.fallen r.2.2.2.2) + (.ofReal (Rounds.tosses q m) + .ofReal (2 ^ (-200 : ℝ))) := by
    have L := later (Λ := J.late) (h := h.party) (loads := loads) U P d (r.1.getD 0) o e y
    refine (natives T N J loads E F c h A _ _ _ _ room most L).trans ?_
    rw [← add_assoc, ← mean_add_const _ _ (ENNReal.ofReal (Rounds.tosses q m))]
    refine add_le_add_left (mean_mono _ fun s _ => ?_) _
    exact (tosses T N J E F h A qH q M m _ _ _ _ s.1 s.2 most few L).trans (add_le_add_left
      (masks J.late T N h.party loads E F U P d _ o y r.2 keeps fit (offset_check ..) fell e x _) _)
  refine (mean_mono _ fun e _ => mean_mono _ fun x _ => step e x).trans ?_
  simp only [mean_add_const, mean_comm _ (NetBack.strings N h)]
  rw [ENNReal.ofReal_add (add_nonneg t0 g0) (by positivity), ENNReal.ofReal_add t0 g0, add_comm _ (ENNReal.ofReal (guesses q M)),
    add_assoc (ENNReal.ofReal (guesses q M)), ← add_assoc _ (ENNReal.ofReal (guesses q M)), ← mean_add_const _ _ (ENNReal.ofReal (guesses q M))]
  refine add_le_add_left (mean_mono _ fun s _ => ?_) _
  have v := counts T N J E F h A qH q M m true s.1 s.2 few
  exact (guards J.late T N h.party loads E F U P d _ o y r.2 keeps fit (offset_check ..) fell _ q M v.1 v.2).trans (add_le_add_left
    (mean_mono _ fun e _ => carries T N J loads E F h U P d _ o e y r.2 s.1 s.2 A keeps fit (offset_check ..) fell) _)
end Graupel.Adaptive.Keygen.RoundsBack.Gather
