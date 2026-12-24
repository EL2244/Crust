import Graupel.Keygen.Quantum.Joins.Proof.Hops.Counts
import Graupel.Keygen.Quantum.Joins.Proof.Hops.Table
import Graupel.Keygen.Quantum.Proof.Early.Top
/-! # The run with its log acts on G alone -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Hush
open Classical Finset Function Common Whole Links Links.Counts _root_.Graupel.Keygen.Joins
open Late (Log onSteps)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {O α β : Type} {RO : O → Type}

/-- The layer that makes the oracles of signing and the streams private. -/
@[reducible] def hush (Λ : Tools) (β : Type) : Layer Unit (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) β Unit (Prim.Ans Λ) β :=
  ⟨Unit, _, _, Whole.dist, fun _ => pure ((), ()), fun x s => (·, s) <$> turn x, fun a _ => pure a⟩
theorem run_hush (Z : Steps Λ β) : (hush Λ β).run (fun _ => Z) () = quiet Z := by
  rw [quiet_eq]
  refine congrArg (aside _) ((pure_bind ..).trans ?_)
  rw [serve_still, bind_map_left]; exact bind_pure _
theorem passes_hush : Passes (hush Λ β) onSteps onG 1 0 1 := by
  refine ⟨?_, ⟨fun _ => True, fun _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ => True, fun _ => trivial, ?_, fun _ _ _ => trivial⟩
  · rintro (z | x) s hx
    exacts [⟨turn (.inl z), ⟨one_pos, fun _ => trivial⟩, rfl⟩, ⟨turn (.inr x), ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩]
  all_goals
    rintro (z | x) s hx -
    · exact absurd rfl hx
    · exact ⟨by cases x <;> first | exact le_rfl | exact absurd rfl hx, fun _ => trivial⟩
/-- A routine behind this layer makes the calls of G that it made before. -/
theorem calls_hush {Z : Type} {V : Z → Type} {p : Prog (((Oracle ⊕ Stream) ⊕ Prim Λ) ⊕ Z) (Two (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) V) β} {γ n}
    (u : Law.Calls (onBelow (Sum.elim (fun _ => false) onG)) p n) (s) : Law.Calls (onBelow onG) (p.serve ((hush Λ γ).inner V) s) n :=
  MoulinUnaided.Joined.serve_calls (by rintro ((z | x) | z) s <;> exact ⟨le_rfl, fun _ => trivial⟩) u s

variable (F : Later O RO Λ.Hist α) (ρ : Routing O RO)
abbrev Kept := (Bool × Links.Joins.Floor Λ (F.over ρ)) × Log
def put (t : Kept F ρ) (U : Tab ρ.V) : Kept F ρ := ((t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, U), t.2)
def routed (p : Prog O RO β) : Prog (((Oracle ⊕ Stream) ⊕ Prim Λ) ⊕ ρ.Z) (Two (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) ρ.V) β :=
  (p.via ρ.route).via fun | .inl z => up (.ask (.inl (.inl z)) fun y => .ret y) | .inr z => .ask (.inr z) .ret
theorem routed_keeps (p : Prog O RO β) (U) : onOracles Λ ((p.via ρ.route).serve (keeps ρ.ν) U) = (routed ρ p).serve (keeps ρ.ν) U := by
  rw [onOracles, via_keeps, routed]
  congr 2; funext y; cases y <;> rfl
theorem routed_calls (p : Prog O RO β) : Law.Calls (onBelow (Sum.elim (fun _ => false) onG)) (routed (Λ := Λ) ρ p) 0 :=
  Hop.calls_via (k := 0) (c := fun _ => false) (n := 0) (calls_none _) (by rintro (z | z) <;> exact ⟨le_rfl, fun _ => trivial⟩)
variable (T N C loads) in
/-- The run with its log, where the later game calls its further oracles. -/
@[reducible] def opening : Layer Unit (Tamper.Named (Links.Joins.Call.Ans Λ (F.over ρ)) Names) α
    Unit (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (Prop × Log) where
  σ := Kept F ρ
  Z := ρ.Z
  V := ρ.V
  ν := ρ.ν
  first _ := pure ((), (false, Seat.blank, fun _ => none, (F.over ρ).init), [])
  host
    | .inl (.inl x), t => (fun r => (r.1, (t.1.1, t.1.2.1, t.1.2.2.1, r.2, t.1.2.2.2.2), t.2)) <$> routed ρ (F.answer x t.1.2.2.2.1)
    | x, t => up (logging T N C loads (F.over ρ) x t)
  last a t := (fun b => ((∃ i, (t.1.2.1 i).round = 32) ∧ b, t.2)) <$> routed ρ (F.last a t.1.2.2.2.1)
variable {F ρ}
theorem upper_put (x : Links.Joins.Call Λ (F.over ρ) ⊕ Names) (hx : ∀ y, x ≠ .inl (.inl y)) (t : Kept F ρ) (U) :
    Links.Joins.upper Λ T N C loads (F.over ρ) x (put F ρ t U).1 =
      (fun r => (r.1, (put F ρ (r.2, []) U).1)) <$> Links.Joins.upper Λ T N C loads (F.over ρ) x t.1 := by
  obtain ⟨⟨b, s, f, g, V⟩, l⟩ := t
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · exact absurd rfl (hx x)
  · rfl
  · rfl
  · simp only [Links.Joins.upper, Links.Joins.front, put]
    split_ifs
    · simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun y => ?_)
      rcases y with ⟨m, _ | p, b⟩ <;> rfl
    · rfl
  · cases b <;> rfl
theorem run_opening (A : Links.Joins.Adversary Λ T N C loads (F.over ρ)) : (opening T N C loads F ρ).run A () = logged A := by
  refine .symm ((aside_table ρ.ν (put F ρ) (h := logging T N C loads (F.over ρ)) (g := (opening T N C loads F ρ).host)
    (l := fun a u => (·, u.2) <$> Links.Joins.closing Λ _ a u.1.2) (l' := (opening T N C loads F ρ).last) (fun x t U => ?_) (fun a t U => ?_) (A ())
    ((false, Seat.blank, fun _ => none, (F.over ρ).init), [])).trans rfl)
  · have other (hx : ∀ y, x ≠ .inl (.inl y)) : logging T N C loads (F.over ρ) x (put F ρ t U) =
        (fun r => (r.1, put F ρ r.2 U)) <$> logging T N C loads (F.over ρ) x t := by
      rcases x with (x | z | x | ⟨i, _ | ⟨p, sealed, tags⟩⟩) | σ
      · exact absurd rfl (hx x)
      rotate_left 3
      · rw [logging, logging, _root_.map_bind]
        exact congrArg _ (funext fun l => by rw [upper_put _ hx, Functor.map_map, Functor.map_map]; rfl)
      all_goals
        show (fun r => (r.1, r.2, t.2)) <$> Links.Joins.upper Λ T N C loads (F.over ρ) _ (put F ρ t U).1 =
          (fun r => (r.1, put F ρ r.2 U)) <$> (fun r => (r.1, r.2, t.2)) <$> Links.Joins.upper Λ T N C loads (F.over ρ) _ t.1
        rw [upper_put _ hx, Functor.map_map, Functor.map_map]; rfl
    rcases x with (x | z | x | y) | σ
    rotate_left
    iterate 4 exact step_up ρ.ν (put F ρ) (other nofun)
    refine .trans ?_ (congrArg _ (serve_map ..).symm)
    rw [← routed_keeps]
    simp only [logging, Links.Joins.upper, Links.Joins.front, Later.over, onOracles, via_map, Functor.map_map]; rfl
  · refine .trans ?_ (congrArg _ (serve_map ..).symm)
    rw [← routed_keeps]
    simp only [Links.Joins.closing, Later.over, onOracles, via_map, Functor.map_map]; rfl
theorem replies {F : After Λ.Hist α} (x : Links.Joins.Call Λ F ⊕ Names) : Nonempty (Tamper.Named (Links.Joins.Call.Ans Λ F) Names x) := by
  rcases x with (x | (z | z) | _ | _) | _ <;> try infer_instance
  exact (Early.nonempty_out (fun _ => inferInstance) (F.answer x F.init)).map Prod.fst
theorem _root_.Graupel.Keygen.Quantum.Joins.logs : Logs := fun Λ T N C loads O α RO F ρ answers A q d h M u s => by
  have := replies (F := F.over ρ)
  have := u.run (R := Tamper.Named (Links.Joins.Call.Ans Λ (F.over ρ)) Names) (o' := onG) ((opening T N C loads F ρ).comp (hush Λ _)) (k := 1 + 1)
    (w₁ := 0) (w := 256) (w₃ := 0) (B := fun _ => True) (fun x t hx => ?_) (fun _ => s) (fun _ => trivial) (fun x t hx _ => ?_) fun a t _ => ?_
  · refine (this.mono (by omega)).same fun _ => Prog.Same.of_eq ?_
    erw [Hop.composes, ← run_opening, ← run_hush]; rfl
  · obtain ⟨f, a, e⟩ : ∃ f, Leans onSteps f 1 ∧ (opening T N C loads F ρ).host x t.1 = (·, t.1) <$> f := by
      rcases x with (x | z | x | y) | σ <;> try cases hx
      · obtain ⟨f, a, e⟩ := answers.leans (R' := Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (o' := onSteps) (fun z => .inl (.inl z))
          (fun _ y => y) (fun _ => rfl) x t.1.1.2.2.2.1 ((Bool.or_false _).symm.trans hx)
        refine ⟨f, a, (congrArg _ (Eq.trans ?_ e)).trans (Functor.map_map ..)⟩
        exact congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
      · exact ⟨.ask (.inl (.inl z)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
      · exact ⟨.ask (.inl (.inr (.G x))) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
    obtain ⟨f', a', e'⟩ := leans_inner passes_hush a t.2
    refine ⟨f', a', ?_⟩
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((opening T N C loads F ρ).host x t.1).serve ((hush Λ _).inner _) t.2 = _
    rw [e, serve_map, e', Functor.map_map, Functor.map_map]; rfl
  · refine Law.calls_iff.1 (Law.calls_map.2 (calls_hush ?_ _))
    have w (y : (Oracle ⊕ Stream) ⊕ Prim Λ) : (Sum.elim (fun _ => false) onG y).toNat ≤ (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ : Rates).weight y := by
      rcases y with y | y; · exact le_rfl
      cases y <;> exact le_rfl
    have c := (weighs_logging (T := T) (N := N) (C := C) (loads := loads) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ (k := 0) (n := 128) (by simp [Rates.Fits]) rfl x t.1).calls w
    rcases x with (x | z | x | y) | σ
    · exact Law.calls_map.2 (routed_calls ..)
    · exact absurd rfl hx
    · exact absurd rfl hx
    all_goals exact calls_lift (fun _ => rfl) c
  · exact Hop.calls_le (m := 0) (calls_hush (Law.calls_map.2 (routed_calls ..)) _) (fun _ => trivial) le_rfl
end Graupel.Keygen.Quantum.Joins.Hush
