import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.Centred.Game.Proof.Sessions.Filled
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftEndsFilled` at the constants of ML-DSA-87.
/-! # Under a shifted key, more parties may count as corrupt -/
noncomputable section
namespace Glaze.Game.Generated.Ending
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Sess
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {M : Model S} {C U : Finset (Party Γ.ρ)}

/-- After the shift, the moves reach the game. -/
theorem serve_after (start) (p : Prog (Move S) Move.Reply α) (c : Config S) :
    (p.via fun z => call (R := Late.Reply S) (.inl z)).serve (shifting M U start) (some c) =
      (fun r => (r.1, some r.2)) <$> p.serve M.answer c := by
  rw [serve_via]
  exact (serve_abs some (fun x s => by rw [serve_call]; rfl) p c).symm
/-- Both games wait for the shift, or their states are tied after it. -/
inductive Tied (C U : Finset (Party Γ.ρ)) :
    Option (Config S) → Option (Input S) × Log S × (Party Γ.ρ → Option S.State) → Option (Config S) → Prop
  | early t : Tied C U none (none, t) none
  | late {s y t c} : FillState C U s t c → Tied C U (some s) (some y, t) (some c)
theorem filled_late (h : Fillable M) (sub : C ⊆ U) (start) (p : Prog (Late S) (Late.Reply S) α) {s t c} (F : Tied C U s t c) {f f'}
    (e : ∀ a s t c, Tied C U s t c → (f (a, s)).Below (f' ((a, t), c))) :
    (p.serve (shifting M C start) s >>= f).Below ((p.serve (carry (fun _ => filling M C)
      (fun y => (y.1, fun i => if i ∈ C then y.2 i else none)) fun y _ => (⟨y.1, C.toList.map .corrupt⟩, y.2)) t).serve
        (shifting M U start) c >>= f') := by
  induction p using Prog.induction_do generalizing s t c with
  | hp a => exact e _ _ _ _ F
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, serve_map, bind_map_left, bind_assoc]
    exact Prog.Below.right _ fun b => ih b F
  | hc x k ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    rcases F with t | F <;> rcases x with x | w
    · cases x with
      | oracle z => exact Prog.Below.right (call z) fun a => ih a (.early t)
      | _ => exact ih _ (.early t)
    · have a : (fun i => if i ∈ C then if i ∈ U then some ((start w).2.1 i) else none else none) =
          fun i => if i ∈ C then some ((start w).2.1 i) else none := funext fun i => by by_cases b : i ∈ C; simp [b, sub b]; simp [b]
      simp only [shifting, carry, serve_map, serve_call, map_pure, pure_bind, Option.map_some, Option.elim_some, a]
      refine ih _ (.late ⟨rfl, rfl, fun i => ?_, ?_, ?_, fun i => ?_, rfl, ?_, ?_⟩)
      · dsimp only; split_ifs <;> rfl
      all_goals simp [Log.Corrupt]
    · simp only [shifting, carry, serve_map, serve_after, bind_map_left]
      exact filling_below h sub x F fun a s t c F => ih a (.late F)
    · exact ih _ (.late F)
theorem fill_late (h : Fillable M) (sub : C ⊆ U) (start) (p : Prog (Late S) (Late.Reply S) α) (t) {f f'}
    (e : ∀ a s t c, Tied C U s t c → (f (a, s)).Below (f' (a, c))) :
    (p.serve (shifting M C start) none >>= f).Below ((Prod.fst <$> p.serve (carry (fun _ => filling M C)
      (fun y => (y.1, fun i => if i ∈ C then y.2 i else none)) fun y _ => (⟨y.1, C.toList.map .corrupt⟩, y.2)) (none, t)).serve
        (shifting M U start) none >>= f') := by
  rw [serve_map, bind_map_left]
  exact filled_late h sub start p (.early t) e
theorem below_and {p p' : Prog O RO Prop} (e : p.Below p') (P : Prop) :
    (p >>= fun v => pure (v ∧ P)).Below (p' >>= fun v => pure (v ∧ P)) := by
  by_cases h : P
  · simpa only [h, and_true, bind_pure] using e
  · exact below_never ((Runs.all _).bind fun _ _ => Runs.pure fun a => h a.2)
/-- A forgery in the game with `C` corrupt is a plain win in the game of the filled adversary. -/
theorem won {Qa Qs : ℕ} (f) {s t c} (F : FillState (S := scheme Γ) C U s t c) :
    ((model Γ Qa Qs).unapproved 0 f s).Below (plainWin f c) := by
  simp only [Model.unapproved, Model.forged, Model.valid, plainWin, bind_assoc, pure_bind]
  by_cases o : f.origin = holding s.log.pub.1
  · rw [F.pub, ← F.log, o]
    refine Prog.Below.right _ fun v => Prog.Below.pure fun a => ⟨a.1.1, fun i run r ⟨out, nt, st⟩ hr hm => a.2 _ .first ?_⟩
    exact ⟨r, ⟨hr.trans o.symm, hm⟩, i, o ▸ mem_univ i, i, rfl, run, out, nt, F.log ▸ F.sub _ _ _ _ _ st⟩
  · refine below_never ((Runs.all _).bind fun v _ => Runs.pure fun a => a.1.2.1.elim o ?_)
    rintro ⟨_, -, i, -, run, aux, -, x, out, nt, st, hn⟩
    rw [F.log] at st; rw [F.quiet _ _ _ _ _ st] at hn; cases hn
theorem filled : FilledLate := fun Γ pass n C U _ A _ sub _ => by
  refine Prog.Below.pr (Prog.Below.right _ fun x => ?_) _
  have a : ((early U.1 U.1 x).1, (early U.1 U.1 x).2.1, fun i => ((early U.1 U.1 x).2.2 i).map fun p => (p.1, if i ∈ C then p.2 else 0)) =
      early U.1 C x := Prod.ext rfl (Prod.ext rfl (funext fun i => by
    by_cases b : i ∈ U.1 <;> by_cases c : i ∈ C <;> simp [early, b, c] <;> rfl))
  simp only [fill', a]
  refine fill_late (fillable ..) sub _ _ _ ?_
  rintro f _ _ _ (t | F)
  · exact .refl (pure False)
  · exact below_and (won f F) _

end Glaze.Game.Generated.Ending
