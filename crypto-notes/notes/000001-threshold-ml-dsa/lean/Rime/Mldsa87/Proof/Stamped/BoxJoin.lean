import Common.Hops.Proof.On
import Common.OracleGames.Proof.WholeTop
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.BoxRun
import Rime.Mldsa87.Proof.Stamped.Inv
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type}
abbrev Joint (ρ : Row) (W : World ρ.n) : Low ρ W ⊕ Box.Cell ρ W → Type := Two Low.Ans Box.Cell.Ans
def place : Low ρ W → Low ρ W ⊕ Box.Cell ρ W
  | .f y => .inr (.f y) | .gm h => .inr (.gm h) | .ct n mu => .inr (.ct n mu) | .digits n mu k => .inr (.digits n mu k)
  | .offset n mu k => .inr (.offset n mu k) | z => .inl z
def back : (z : Low ρ W) → Joint ρ W (place z) → z.Ans
  | .f _, v | .gm _, v | .ct .., v | .digits .., v | .offset .., v | .s _, v | .tok _, v | .pad .., v | .mk .., v | .dig _, v
  | .mu .., v => v
def route (z : Low ρ W) : Prog (Low ρ W ⊕ Box.Cell ρ W) (Joint ρ W) z.Ans := back z <$> call (place z)
theorem place_injective : Injective (place (ρ := ρ) (W := W)) := by
  intro a b h; cases a <;> cases b <;> simp_all [place]
instance (z : Low ρ W ⊕ Box.Cell ρ W) : Countable (Joint ρ W z) := by
  rcases z with z | z
  · cases z
    case s x => cases x <;> (dsimp only [Joint, Two, Low.Ans, Stamped.Point.Ans]; infer_instance)
    all_goals dsimp only [Joint, Two, Low.Ans]; infer_instance
  · cases z <;> (dsimp only [Joint, Two, Box.Cell.Ans]; infer_instance)
variable (t : (z : Low ρ W ⊕ Box.Cell ρ W) → Joint ρ W z)
def pull : Table ρ W := fun z => back z (t (place z))
theorem fixed_route (p : L ρ W α) : fixed t (p.via route) = fixed (pull t) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_second (p : Box.X ρ W α) : fixed t (second p) = fixed (boxed (pull t)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
theorem fixed_under (C' : PieceSet (Gs ρ W)) (p : U ρ W α) (b : BS ρ W) :
    fixed t (p.serve (Hop.under Low.Ans (Box.answer C')) b) = run C' (pull t) (fun z => t (.inl z)) p b := by
  rw [fixed_serve, run]
  congr 1; funext y b
  rcases y with x | z
  · exact fixed_second t _
  · cases z <;> rfl
theorem tie_start (g : Table ρ W) (rho A ks) : Tie g ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩,
    fun _ => ⟨none, none⟩, .empty⟩ ⟨rho, A, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], .empty, 0⟩
    ⟨rho, A, none, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩ := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp [Kept.empty, Book.empty, Box.Book.empty]
theorem final_dead {g : Table ρ W} {s : State ρ W} (h : ¬ s.kept.Good) (o) : fixed g (final (active true) true o s) true = 0 := by
  unfold final
  split_ifs
  · simp [fixed_pure]
  cases s.base.group with
  | none => simp [fixed_pure]
  | some G =>
    simp only [Option.elim, fixed_map]
    rw [fixed_onF (noDraw_verdict noDraw_call ..), PMF.pure_map]
    have : ¬ (heard g (verdict (Sg ρ W) .released call G.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept).Good := fun a =>
      h ⟨fun x hx y hy => a.1 x (List.mem_append_right _ hx) y (List.mem_append_right _ hy),
        fun y d m => a.2.1 y d (List.mem_append_right _ m), a.2.2⟩
    simp [this]
theorem leaves_at {Z : Type} {V : Z → Type} {P : α → Prop} {p : Prog Z V α} (g : (z : Z) → V z) (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret b => exact fun a m => (PMF.mem_support_pure_iff _ _).1 m ▸ h
  | draw q k ih => exact fun a m => have ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask z k ih => exact ih _ (h _)
theorem val_le {C' : PieceSet (Gs ρ W)} {g j : Table ρ W} (step : ∀ x, Step C' g j x) (last : Last C' g j)
    (p : Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output) {s a b} (h : Live g true true s) (x : Tie g s a b) :
    Hop.val (fun x s => fixed g (answer C' (active true) x s)) (fun o s => fixed g (final (active true) true o s) true) p s ≤
      Hop.val (right C' g j) (closing C' g j) p (a, b) := by
  have stays (x s r) (hr : r ∈ (fixed g (answer C' (active true) x s)).support) : r.2.kept.Good → s.kept.Good :=
    leaves_at g (good_answer C' (tame_phase keeps_summed true true) x s) r hr
  refine val_le_dead (fun s (t : Above ρ W × BS ρ W) => Live g true true s ∧ Tie g s t.1 t.2) (fun s => ¬ s.kept.Good)
    (fun o s d => final_dead d ..) (fun x s d r hr a => d (stays x s r hr a)) (fun o s t r => last o s t.1 t.2 r.1 r.2) ?_ p s (a, b) ⟨h, x⟩
  intro x s t F F' r dead le
  refine le_trans (Share.avg_le_avg _ (g := fun y => if Live g true true y.2 then F y else 0) fun y hy => ?_)
    (step x s t.1 t.2 _ F' r.1 r.2 (fun y s' n => if_neg n) fun y s' a' t' tie => ?_)
  · split_ifs with l
    · exact le_rfl
    · exact (dead y.1 y.2 fun a => l (live_answer C' keeps_summed x r.1 y hy a)).le
  · split_ifs with l
    · exact le y s' (a', t') ⟨l, tie l⟩
    · exact bot_le
theorem lazy_le_of {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) 1 0 fun g => (h g).trans (by simp only [one_mul, add_zero]; exact le_self_add)
  simpa [lazy_pure] using this
abbrev Both (ρ : Row) (W : World ρ.n) := Prog (Low ρ W ⊕ Box.Cell ρ W) (Joint ρ W)
def opening : Box.X ρ W ((Key × Mat) × BS ρ W) := sample (unif (Key × Mat)) >>= fun i =>
  pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩)
def firstJ (C' : PieceSet (Gs ρ W)) : Both ρ W (Dealt.Input (Gs ρ W) × Above ρ W × BS ρ W) := second opening >>= fun y =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((toBox C').first y.1).serve (Hop.under Low.Ans (Box.answer C')) y.2
def hostJ (C' : PieceSet (Gs ρ W)) (x : Dealt.Call (Sg ρ W)) (s : Above ρ W × BS ρ W) : Both ρ W (x.Reply × Above ρ W × BS ρ W) :=
  Law.nest (host C') (Hop.under Low.Ans (Box.answer C')) x s
def lastJ (C' : PieceSet (Gs ρ W)) (o : Dealt.Output) (s : Above ρ W × BS ρ W) : Both ρ W Bool :=
  ((toBox C').last o s.1).serve (Hop.under Low.Ans (Box.answer C')) s.2 >>= fun r => second (ends r.1 r.2)
theorem chance_joint (C' : PieceSet (Gs ρ W)) (B : Player ρ W) : (Mldsa87.box ρ W C').chance ((toBox C').run B) =
    (Game.on (laws (Low.law true) Box.Cell.law) (firstJ C') (hostJ C') (lastJ C')).chance B :=
  comp_on (toBox C') Box.Cell.law opening (Box.answer C') ends B
theorem fixed_firstJ (C' : PieceSet (Gs ρ W)) : fixed t (firstJ C') = (unif (Key × Mat)).bind fun i => (unif (Fin ρ.n → Key)).map fun ks =>
    ((i.1, i.2, fun j => (W.identity.gen (ks j)).1), ⟨i.1, i.2, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], .empty, 0⟩,
      ⟨i.1, i.2, none, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩) := rfl
theorem fixed_lastJ (C' : PieceSet (Gs ρ W)) (o s) : fixed t (lastJ C' o s) true = closing C' (pull t) (fun z => t (.inl z)) o s := by
  rw [lastJ, fixed_bind, bind_true]; erw [fixed_under]; simp only [fixed_second]; rfl
theorem fixed_begin (g : Table ρ W) : fixed g (begin : L ρ W _) = (unif Key).bind fun rho => (unif Mat).bind fun A =>
    (unif (Fin ρ.n → Key)).map fun ks => ((rho, A, fun j => (W.identity.gen (ks j)).1),
      ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩) := rfl
theorem boxes_of (T : Tools) (step : ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) g j x, Step C' g j x)
    (last : ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) g j, Last C' g j) : Boxes := by
  intro ρ W C' B _
  rw [chance_joint, stored, ← on_via (ν' := laws (Low.law true) Box.Cell.law) route
    (fun p => T.tables.1 _ _ _ _ _ _ _ place back p place_injective fun z => by cases z <;> exact PMF.map_id _), chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_of _ fun t => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run, fixed_route]
  have er : (fun x s => fixed t (hostJ C' x s)) = right C' (pull t) fun z => t (.inl z) := by
    funext x s; exact (fixed_map ..).trans (congrArg _ (fixed_under t C' _ _))
  have inv := live_begin (g := pull t) (act := true) (named := true)
  rw [fixed_begin] at inv
  simp only [er, fixed_lastJ, fixed_firstJ, fixed_begin, avg_bind, avg_map]
  refine le_of_le_of_eq ?_ (mean_unif_prod _).symm
  refine Share.avg_le_avg _ fun rho h₁ => Share.avg_le_avg _ fun A h₂ => Share.avg_le_avg _ fun ks h₃ => ?_
  refine (fixed_run t _ (fun o s => (final (active true) true o s).via route) _ _).trans_le ?_
  simp only [fixed_route]
  refine val_le (step _ _ C' _ _) (last _ _ C' _ _) _ (inv ((rho, A, fun j => (W.identity.gen (ks j)).1), _) ?_) (tie_start _ rho A ks)
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨rho, h₁, A, h₂, ks, h₃, rfl⟩
end Rime.Mldsa87.Share.Over
