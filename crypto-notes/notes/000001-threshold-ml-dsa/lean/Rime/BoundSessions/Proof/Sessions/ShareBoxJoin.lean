import Common.Hops.Proof.On
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Mean
import Rime.BoundSessions.Proof.Sessions.ShareBase
import Rime.BoundSessions.Proof.Sessions.ShareBoxRel
import Rime.BoundSessions.Proof.Sessions.ShareInvStep
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type}
abbrev Joint (ρ : Row) (W : World ρ.n) : Low ρ W ⊕ Bytes → Type := Two Low.Ans fun _ => Out
def place : Low ρ W → Low ρ W ⊕ Bytes | .f y => .inr y | z => .inl z
def back : (z : Low ρ W) → Joint ρ W (place z) → z.Ans
  | .f _, v => v | .s _, v => v | .tok _, v => v | .pad .., v => v | .mk .., v => v
def route (z : Low ρ W) : Prog (Low ρ W ⊕ Bytes) (Joint ρ W) z.Ans := back z <$> call (place z)
theorem place_injective : Injective (place (ρ := ρ) (W := W)) := by
  intro a b h; cases a <;> cases b <;> simp_all [place]
instance (z : Low ρ W ⊕ Bytes) : Countable (Joint ρ W z) := by
  rcases z with (x | _ | _ | _ | _) | _
  · cases x <;> (dsimp only [Joint, Two, Low.Ans, Masked.Point.Ans]; infer_instance)
  all_goals dsimp only [Joint, Two, Low.Ans]; infer_instance
variable (t : (z : Low ρ W ⊕ Bytes) → Joint ρ W z)
def pull : Table ρ W := fun z => back z (t (place z))
theorem fixed_route (p : L ρ W α) : fixed t (p.via route) = fixed (pull t) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_second (p : P α) : fixed t (second p) = fixed (pull t).f p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_under (C' : PieceSet (Gs ρ W)) (p : U ρ W α) (b : BS ρ W) :
    fixed t (p.serve (Hop.under Low.Ans (Sums.answer C')) b) = run C' (pull t) (fun y => t (.inl (.f y))) p b := by
  rw [fixed_serve, run]
  congr 1; funext y b
  rcases y with x | z
  · exact fixed_second t _
  · cases z <;> rfl
theorem tie_start (g : Table ρ W) (rho A ks) : Tie g ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩,
    fun _ => ⟨none, none⟩, .empty⟩ ⟨rho, A, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩
    ⟨rho, A, none, none, fun _ => none, false, []⟩ := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl, rfl, List.nodup_nil, ?_, ?_,
    fun _ => rfl, ?_⟩
  · rintro i ct ⟨a, c, m, -⟩; cases m
  · intro ct k i h; cases h
  · intro G h; cases h
theorem final_dead {g : Table ρ W} {s : State ρ W} (h : ¬ s.kept.Apart) (weak o) : fixed g (final flat weak true o s) true = 0 := by
  unfold final
  split_ifs
  · simp [fixed_pure]
  cases s.base.group with
  | none => simp [fixed_pure]
  | some G =>
    simp only [Option.elim, fixed_map]
    rw [fixed_onF g (fun _ => rfl) (noDraw_verdict noDraw_call ..), PMF.pure_map]
    have : ¬ (heard g (verdict (Sg ρ W) (claim weak) call G.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept).Apart :=
      fun a => h ((grown_heard g _ _).apart a)
    simp [this]
theorem val_le {C' : PieceSet (Gs ρ W)} {g : Table ρ W} {j : Bytes → Out} (step : ∀ x, Step C' g j x) (last : Last g) (weak : Bool)
    (p : Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output) {s a b} (h : Inv g s) (x : Tie g s a b) :
    Hop.val (fun x s => fixed g (answer C' flat x s)) (fun o s => fixed g (final flat weak true o s) true) p s ≤
      Hop.val (right C' g j) (fun o s => fixed g.f (ends weak (format o.1 o.2.1, o.2.2.1) s.2) true) p (a, b) := by
  refine val_le_dead (fun s (t : Above ρ W × BS ρ W) => Inv g s ∧ (s.kept.Apart → Tie g s t.1 t.2)) (fun s => ¬ s.kept.Apart)
    (fun o s d => final_dead d ..) (fun x s d r hr a => d (apart_of_answer summed_keeps C' x r hr a)) ?_ ?_ p s (a, b) ⟨h, fun _ => x⟩
  · intro o s t r
    by_cases A : s.kept.Apart
    · exact last weak o s t.1 t.2 r.1 (r.2 A)
    · rw [final_dead A]; exact bot_le
  · intro x s t F F' r dead le
    by_cases A : s.kept.Apart
    swap
    · rw [Share.avg_zero _ fun y hy => dead y.1 y.2 fun a => A (apart_of_answer summed_keeps C' x y hy a)]; exact bot_le
    refine le_trans (Share.avg_le_avg _ (g := fun y => if Live g y.2 then F y else 0) fun y hy => ?_)
      (step x s t.1 t.2 _ F' ⟨r.1, A⟩ (r.2 A) (fun y s' n => if_neg n) fun y s' a' t' tie => ?_)
    · split_ifs with l
      · exact le_rfl
      · exact (dead y.1 y.2 fun a => l ⟨inv_answer summed_keeps C' x r.1 y hy, a⟩).le
    · split_ifs with l
      · exact le y s' (a', t') ⟨l.1, fun _ => tie l⟩
      · exact bot_le
theorem lazy_le_of {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) 1 0 fun g => (h g).trans (by simp only [one_mul, add_zero]; exact le_self_add)
  simpa [lazy_pure] using this
abbrev J (ρ : Row) (W : World ρ.n) := Prog (Low ρ W ⊕ Bytes) (Joint ρ W)
def opening : P ((Key × Mat) × BS ρ W) := sample (unif (Key × Mat)) >>= fun i => pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, []⟩)
def firstJ (C' : PieceSet (Gs ρ W)) : J ρ W (Dealt.Input (Gs ρ W) × Above ρ W × BS ρ W) := second opening >>= fun y =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((toSums C').first y.1).serve (Hop.under Low.Ans (Sums.answer C')) y.2
def hostJ (C' : PieceSet (Gs ρ W)) (x : Dealt.Call (Sg ρ W)) (s : Above ρ W × BS ρ W) : J ρ W (x.Reply × Above ρ W × BS ρ W) :=
  Law.nest (host C') (Hop.under Low.Ans (Sums.answer C')) x s
def lastJ (weak : Bool) (o : Dealt.Output) (s : Above ρ W × BS ρ W) : J ρ W Bool := second (ends weak (format o.1 o.2.1, o.2.2.1) s.2)
theorem chance_joint (C' : PieceSet (Gs ρ W)) (weak : Bool) (B : Player ρ W) : (triesMasked ρ W C' weak).chance ((toSums C').run B) =
    (Game.on (laws (Low.law true) fun _ => unif Out) (firstJ C') (hostJ C') (lastJ weak)).chance B :=
  comp_on (toSums C') (fun _ => unif Out) opening (Sums.answer C') (ends weak) B
theorem fixed_firstJ (C' : PieceSet (Gs ρ W)) : fixed t (firstJ C') = (unif (Key × Mat)).bind fun i => (unif (Fin ρ.n → Key)).map fun ks =>
    ((i.1, i.2, fun j => (W.identity.gen (ks j)).1), ⟨i.1, i.2, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩,
      ⟨i.1, i.2, none, none, fun _ => none, false, []⟩) := rfl
theorem fixed_begin (g : Table ρ W) : fixed g (begin : L ρ W _) = (unif Key).bind fun rho => (unif Mat).bind fun A =>
    (unif (Fin ρ.n → Key)).map fun ks => ((rho, A, fun j => (W.identity.gen (ks j)).1),
      ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩) := rfl
theorem boxes_of (T : Tools) (step : ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) g j x, Step C' g j x)
    (last : ∀ (ρ : Row) (W : World ρ.n) (g : Table ρ W), Last g) : Boxes := by
  intro ρ W C' weak B _ _
  rw [chance_joint, stored, ← on_via (ν' := laws (Low.law true) fun _ => unif Out) route
    (fun p => T.tables.1 _ _ _ _ _ _ _ place back p place_injective fun z => by cases z <;> exact PMF.map_id _), chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_of _ fun t => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run, fixed_route]
  have er : (fun x s => fixed t (hostJ C' x s)) = right C' (pull t) fun y => t (.inl (.f y)) := by
    funext x s; exact (fixed_map ..).trans (congrArg _ (fixed_under t C' _ _))
  have inv := inv_begin (g := pull t)
  rw [fixed_begin] at inv
  simp only [er, lastJ, fixed_second, fixed_firstJ, fixed_begin, avg_bind, avg_map]
  refine le_of_le_of_eq ?_ (mean_unif_prod _).symm
  refine Share.avg_le_avg _ fun rho h₁ => Share.avg_le_avg _ fun A h₂ => Share.avg_le_avg _ fun ks h₃ => ?_
  refine (fixed_run t _ (fun o s => (final flat weak true o s).via route) _ _).trans_le ?_
  simp only [fixed_route]
  refine val_le (step _ _ C' _ _) (last _ _ _) weak _ (inv ((rho, A, fun j => (W.identity.gen (ks j)).1), _) ?_) (tie_start _ rho A ks)
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨rho, h₁, A, h₂, ks, h₃, rfl⟩
end Rime.BoundSessions.Share.Box
