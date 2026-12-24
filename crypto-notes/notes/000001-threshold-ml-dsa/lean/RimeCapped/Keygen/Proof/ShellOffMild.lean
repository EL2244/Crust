import RimeCapped.Keygen.Proof.ShellCalm
import RimeCapped.Keygen.Proof.ShellEufPlan
import RimeCapped.Keygen.Proof.ShellInvStep
import RimeCapped.Keygen.Proof.ShellText
open Common.Hop
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace RimeCapped.Keygen.Hops.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {ok : Ora T → Prop}
def Bare : Ora T → Prop | .h (.draw ..) | .h (.dealDraw ..) | .h (.run ..) | .h (.mac ..) | .h (.box ..) => False | _ => True
def Mild : Ora T → Prop | .h (.dealDraw _ .coin) | .h (.run ..) | .h (.mac ..) | .h (.box ..) => False | _ => True
theorem Bare.mild {z : Ora T} (h : Bare z) : Mild z := by unfold Mild; split <;> first | exact h | trivial
theorem calm_mono {ok' : Ora T → Prop} {p : X T α} (h : Calm ok p) (e : ∀ z, ok z → ok' z) : Calm ok' p := by
  induction p with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem calm_asked (o : (z : Ora T) → z.Ans) {p : X T α} (h : Calm ok p) : ∀ z ∈ asked o p, ok z := by
  induction p with
  | ret a => exact fun _ h => nomatch h
  | draw => exact h.elim
  | ask x k ih =>
    intro z hz
    rcases List.mem_append.1 (show z ∈ asked o (k (o x)) ++ [x] from hz) with a | a
    · exact ih _ (h.2 _) z a
    · rw [List.mem_singleton.1 a]; exact h.1
theorem ok_H {x : Point G} (h : ok (.h x)) : CalmO ok (H (T := T) x) := calmO_lift (calm_call h)
theorem ok_expand {x : Key} (h : ok (.a x)) : CalmO ok (expandA (T := T) x) := calmO_lift (calm_call h)
theorem ok_test (p : Prop) : CalmO ok (test (T := T) p) := by unfold test; split <;> trivial
theorem ok_need (o : Option α) : CalmO ok (need (T := T) o) := trivial
theorem ok_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, CalmO ok (f i)) : CalmO ok (all l f) := calmO_forM h
theorem bare_tries (k sid C l seen) : CalmO Bare (pieceTries (T := T) k sid C l seen) := by
  induction l generalizing seen with
  | nil => trivial
  | cons r l ih =>
    unfold pieceTries
    refine calmO_bind (ok_H trivial) fun _ => calmO_bind (ok_need _) fun _ => calmO_bind (ok_H trivial) fun _ => ?_
    dsimp only
    split; exacts [trivial, ih _]
theorem bare_tries' (k sid C l) : CalmO Bare (H (T := T) (.pieceKey k sid C) >>= fun x => pieceTries x sid C l []) :=
  calmO_bind (ok_H trivial) fun x => bare_tries x sid C l []
theorem bare_at (k sid C b) : CalmO Bare (pieceAt (T := T) k sid C b) :=
  calmO_bind (ok_need _) fun _ => calmO_bind (ok_H trivial) fun _ => calmO_bind (ok_H trivial) fun _ => ok_need _
theorem bare_piece (k sid C) : CalmO Bare (piece (T := T) k sid C) := by
  have := bare_tries' (T := T) k sid C (List.finRange 64)
  with_reducible (unfold piece; exact this)
theorem bare_keyId (k sid) (i j : Party G) : CalmO Bare (keyId (T := T) k sid i j) := calmO_bind (ok_H trivial) fun _ => trivial
theorem bare_view (V k) (e : Party G → Entry G) : CalmO Bare (view (T := T) V k e) :=
  calmO_bind (calmO_mapM fun _ => ok_H trivial) fun _ => ok_H trivial
theorem bare_hostSign (s c m r) : CalmO Bare (identitySign (T := T) s c m r) :=
  calmO_bind (ok_H trivial) fun _ => calmO_bind (ok_need _) fun _ => calmO_bind (ok_test _) fun _ => trivial
theorem bare_load (P i x) : CalmO Bare (load (T := T) P i x) := by
  unfold load
  repeat' first
    | (with_reducible
      first
      | exact ok_test _ | exact ok_need _ | apply ok_all | exact bare_at .. | exact bare_keyId ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each | apply calmO_elim)
    | ((with_reducible apply ok_H); trivial) | ((with_reducible apply ok_expand); trivial) | split | dsimp only
theorem mild_piece (k sid C) : CalmO Mild (piece (T := T) k sid C) := calm_mono (bare_piece k sid C) fun _ => Bare.mild
theorem mild_keyId (k sid) (i j : Party G) : CalmO Mild (keyId (T := T) k sid i j) := calm_mono (bare_keyId k sid i j) fun _ => Bare.mild
theorem mild_view (V k) (e : Party G → Entry G) : CalmO Mild (view (T := T) V k e) := calm_mono (bare_view V k e) fun _ => Bare.mild
theorem mild_payload (s) (i j : Party G) : CalmO Mild (dealSeeds (T := T) s i j) := calmO_mapM fun _ => ok_H trivial
theorem mild_two (p i σ rs V e x) (y) : CalmO Mild (Run.step (T := T) p 0 i (.two σ rs V e x) (.two y)) := by
  simp only [Run.step]
  repeat' first
    | (with_reducible
      first
      | exact ok_test _ | exact ok_need _ | apply ok_all | exact mild_piece .. | exact mild_keyId .. | exact mild_view .. | exact mild_payload ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each | apply calmO_elim)
    | ((with_reducible apply ok_H); trivial) | ((with_reducible apply ok_expand); trivial) | split | dsimp only
theorem mild_reach (p i rs V V' rho sid e s got x y) : CalmO Mild (reach (T := T) p i rs V V' rho sid e s got x y) := by
  unfold reach
  repeat' first
    | (with_reducible
      first
      | exact ok_test _ | exact ok_need _ | apply ok_all | exact mild_view .. | exact mild_piece ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each | apply calmO_elim)
    | ((with_reducible apply ok_H); trivial) | ((with_reducible apply ok_expand); trivial) | split | dsimp only

variable (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (σ rs : Dig)
theorem shifted_bare {z : Ora T} (h : Bare z) : shifted g i σ rs z = reads g i z := by
  unfold shifted; split <;> first | exact h.elim | rfl
theorem eval_bare {p : X T α} (h : Calm Bare p) : Hop.eval (shifted g i σ rs) p = Hop.eval (reads g i) p := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => rw [eval_ask, eval_ask, shifted_bare g i σ rs h.1]; exact ih _ (h.2 _)
def zero : _root_.RimeCapped.Keygen.Run G → _root_.RimeCapped.Keygen.Run G
  | .one _ _ x => .one 0 0 x | .two _ _ V e x => .two 0 0 V e x
  | .three _ _ V V' e rho sid k x => .three 0 0 V V' e rho sid k x
  | .four _ _ V V' rho sid e k got x => .four 0 0 V V' rho sid e k got x
theorem blank_zero {keep : Party G → Prop} (h : ∀ j, keep j) (rest) (a : _root_.RimeCapped.Keygen.Run G) : blank keep rest a = zero a := by
  cases a <;> simp [blank, zero, h]
theorem shift_two (p V e x y) : Hop.eval (shifted g i σ rs) (Run.step (T := T) p 0 i (.two 0 0 V e x) (.two y)).run =
    (Hop.eval (reads g i) (Run.step (T := T) p 0 i (.two σ rs V e x) (.two y)).run).map fun z => (z.1, z.2.map zero) := by
  have q (sid) : piecesOf (shifted g i σ rs) i 0 sid = piecesOf (reads g i) i rs sid :=
    congrArg (List.mapM · (dealtBy i)) (funext fun C => eval_bare g i σ rs (bare_piece ..))
  rw [step_two, step_two]
  by_cases h : Test₂ (reads g i) p i V e x y
  · rw [if_pos h, if_pos (show Test₂ (shifted g i σ rs) p i V e x y from h)]
    dsimp only
    by_cases h' : Should₂ (reads g i) i σ rs (view₂ (reads g i) V fun j => (y j).1) fun j => (y j).1
    · rw [if_pos h', if_pos (show Should₂ (shifted g i σ rs) i 0 0 (view₂ (shifted g i σ rs) V fun j => (y j).1) fun j => (y j).1 from h')]
      simp only [q, Option.map_map]; rfl
    · rw [if_neg h', if_neg (show ¬ Should₂ (shifted g i σ rs) i 0 0 (view₂ (shifted g i σ rs) V fun j => (y j).1) fun j => (y j).1 from h')]; rfl
  · rw [if_neg h, if_neg (show ¬ Test₂ (shifted g i σ rs) p i V e x y from h)]; rfl
theorem shift_reach (p V V' rho sid e s got x y) : Hop.eval (shifted g i σ rs) (reach (T := T) p i 0 V V' rho sid e s got x y).run =
    Hop.eval (reads g i) (reach (T := T) p i rs V V' rho sid e s got x y).run := by
  have q (k C) : Hop.eval (shifted g i σ rs) (piece (T := T) k sid C).run = Hop.eval (reads g i) (piece k sid C).run :=
    eval_bare g i σ rs (bare_piece ..)
  have a : Found (shifted g i σ rs) i 0 sid got = Found (reads g i) i rs sid got := by simp only [Found, q]; rfl
  have b : secretOf (shifted g i σ rs) i 0 sid s got = secretOf (reads g i) i rs sid s got := by
    simp only [secretOf, heldOf, numberOf, q]; rfl
  rw [eval_reach, eval_reach, a, b]; rfl
theorem shift_four (p V V' rho sid e s got x y) :
    Hop.eval (shifted g i σ rs) (Run.step (T := T) p 0 i (.four 0 0 V V' rho sid e s got x) (.four y)).run =
    (Hop.eval (reads g i) (Run.step (T := T) p 0 i (.four σ rs V V' rho sid e s got x) (.four y)).run).map fun z => (z.1, z.2.map zero) := by
  have q (P k) : Hop.eval (shifted g i σ rs) (load (T := T) P i k).run = Hop.eval (reads g i) (load P i k).run := eval_bare g i σ rs (bare_load ..)
  rw [step_four, step_four, shift_reach]
  simp only [q, eval_unbox, Option.map_bind, Function.comp_def, Option.map_map, apply_ite (Option.map _), Option.map_none]; rfl
theorem asked_four (o : (z : Ora T) → z.Ans) (p σ rs V V' rho sid e s got x y) :
    ∀ z ∈ asked o (Run.step (T := T) p 0 i (.four σ rs V V' rho sid e s got x) (.four y)).run, Mild z ∨
      ∃ w, Hop.eval o (reach (T := T) p i rs V V' rho sid e s got x y).run = some w ∧
        ((∃ k, z = .h (.mac 0 w.2.2.1 (number i) k)) ∨ z = .h (.box 0 (o (.h (.mac 0 w.2.2.1 (number i) w.2.2.2))))) := by
  have e₁ : Run.step (T := T) p 0 i (.four σ rs V V' rho sid e s got x) (.four y) = reach p i rs V V' rho sid e s got x y >>=
      fun w : Dig × Public G × Dig × Bytes => H (.mac 0 w.2.2.1 (number i) w.2.2.2) >>= fun mac => H (.box 0 mac) >>= fun pad =>
      H (.box 0 mac) >>= fun pad' => H (.mac 0 w.2.2.1 (number i) (xorBytes (xorBytes w.2.2.2 pad.bytes) pad'.bytes)) >>= fun mac' =>
      (do test (mac' = mac); discard (load w.2.1 i (xorBytes (xorBytes w.2.2.2 pad.bytes) pad'.bytes))
          test (xorBytes w.2.2.2 pad.bytes ≠ w.2.2.2)
          let d ← H (.certify w.2.2.1 (number i) (xorBytes w.2.2.2 pad.bytes, mac)); let n ← H (.draw σ w.1 .sig)
          let z ← identitySign 0 "certify" d n
          pure (.certification w.1 w.2.1 ((xorBytes w.2.2.2 pad.bytes, mac), z), none)) := by
    rw [step_plan]
    simp only [plan, unbox, Job.text, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind]
  have hash {α : Type} {P : Ora T → Prop} {x : Point G} {f : x.Ans → Y T α} (h : P (.h x)) (h' : ∀ z ∈ asked o (f (o (.h x))).run, P z) :
      ∀ z ∈ asked o (H x >>= f).run, P z := by
    intro z hz
    rw [asked_optionBind] at hz
    rcases List.mem_append.1 hz with a | a
    · exact h' z a
    · rw [List.mem_singleton.1 a]; exact h
  intro z hz
  rw [e₁, asked_optionBind] at hz
  rcases List.mem_append.1 hz with a | a
  swap
  · exact .inl (calm_asked o (mild_reach ..) z a)
  cases w : Hop.eval o (reach (T := T) p i rs V V' rho sid e s got x y).run with
  | none => rw [w] at a; exact nomatch a
  | some w' =>
    rw [w] at a
    refine hash (P := fun z => Mild z ∨ ∃ w, some w' = some w ∧ ((∃ k, z = .h (.mac 0 w.2.2.1 (number i) k)) ∨
      z = .h (.box 0 (o (.h (.mac 0 w.2.2.1 (number i) w.2.2.2)))))) (.inr ⟨w', rfl, .inl ⟨_, rfl⟩⟩) (hash (.inr ⟨w', rfl, .inr rfl⟩)
      (hash (.inr ⟨w', rfl, .inr rfl⟩) (hash (.inr ⟨w', rfl, .inl ⟨_, rfl⟩⟩) fun z hz => .inl (calm_asked o ?_ z hz)))) z a
    exact calmO_bind (ok_test _) fun _ => calmO_bind (calmO_discard (calm_mono (bare_load ..) fun _ => Bare.mild)) fun _ => calmO_bind (ok_test _) fun _ =>
      calmO_bind (ok_H trivial) fun _ => calmO_bind (ok_H trivial) fun _ =>
      calmO_bind (calm_mono (bare_hostSign ..) fun _ => Bare.mild) fun _ => trivial
end RimeCapped.Keygen.Hops.Shell.Off
