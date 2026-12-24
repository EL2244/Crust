import Cost.Proof.FastNtt
import Cost.Proof.ShapeVec
/-! # The code of the transform, and of A v through it -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost.Steps.Fast
open Classical Common Val Finset
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

abbrev row (α : Type) [Data α] : Rep (α → Fq) := table (sized (wd q))
abbrev grid (α β : Type) [Data α] [Data β] : Rep (α → β → Fq) := table (row β)
abbrev twiddles : Rep Twiddles := both (grid (Fin 16) (Fin 16)) (grid (Fin 256) (Fin 16))
theorem dot_made : Made 100 fun c => ∀ E (u w : Fin 16 → Fq) a b, row _ u a → row _ w b → Ev E (pair a b) (dot u w) (sized (wd q)) c 13400 :=
  ⟨_, fun E u w a b p p' => have : Has _ u a := ⟨p⟩; have : Has _ w b := ⟨p'⟩
    Ev.le (by unfold dot; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {u w : Fin 16 → Fq} {r r'} [h : Ev E v u r c m] [h' : Ev E v w r' c' m'] [s : Sub r (row _)] [s' : Sub r' (row _)] :
    Ev E v (dot u w) (sized (wd q)) (.comp dot_made.code (.pair c c')) (m + m' + 1 + 13400 + 1) :=
  h.via h' fun a b p p' => dot_made.spec E u w a b (s.out _ _ p) (s'.out _ _ p')
theorem transform_made : Made 700 fun c => ∀ E (T : Twiddles) (f : Fin 256 → Fq) a b, twiddles T a → row _ f b →
    Ev E (pair a b) (transform T f) (row _) c 7010000 :=
  ⟨_, fun E T f a b p p' => by
    have : Has _ T a := ⟨p⟩; have : Has _ f b := ⟨p'⟩
    have h1 := Ev.once (E := E) (v := pair a b) (x := f) (f := columns) (r' := grid _ _) inferInstance fun _ => by unfold columns; infer_instance
    have h2 := Ev.once (E := E) (v := pair a b) (x := (T.1, columns f)) (f := fun z => firstRound z.1 z.2) (r' := grid _ _)
      inferInstance fun _ => by unfold firstRound; infer_instance
    have h3 := Ev.once (E := E) (v := pair a b) (x := (T.2, firstRound T.1 (columns f))) (f := fun z => secondRound z.1 z.2) (r' := row _)
      inferInstance fun _ => by unfold secondRound; infer_instance
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {T : Twiddles} {f : Fin 256 → Fq} {r r'} [h : Ev E v T r c m] [h' : Ev E v f r' c' m'] [s : Sub r twiddles] [s' : Sub r' (row _)] :
    Ev E v (transform T f) (row _) (.comp transform_made.code (.pair c c')) (m + m' + 1 + 7010000 + 1) :=
  h.via h' fun a b p p' => transform_made.spec E T f a b (s.out _ _ p) (s'.out _ _ p')
/-- One round keeps the next power beside the table. -/
abbrev powerRound : Code := .pair (ap .mod (ap .mul (.comp .fst .snd) (.num 1753)) (.num q))
  (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd)))
theorem powers_made : Made 120 fun c => ∀ E v, Ev E v powers (row _) c 1050000 :=
  ⟨.comp .snd (upTo 512 (.pair (.num 1) (.num 0)) powerRound), fun E v => by
    have loop := Ev.upTo (E := E) (v := v) (n := 512) (x := ()) (e := ()) (r := fun _ s => s = pair (num 1) (num 0))
      (r' := fun _ s => row _ powers s.snd) (c := powerRound) (c' := .pair (.num 1) (.num 0)) (m := 2000) (m' := 4)
      (fun i s => s.fst = code ((1753 : Fq) ^ i) ∧ ∀ j : Fin 512, j.val < i → s.snd.get (code j).path = code (powers j))
      ⟨_, _, rfl, rfl, by decide⟩ (fun s e => ⟨by rw [e, pow_zero]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun i hi s ⟨p, p'⟩ => by
        have X : Ev E (pair (pair v (num i)) s) ((1753 : Fq) ^ i) (sized (wd q)) (.comp .fst .snd) 3 :=
          ⟨_, _, rfl, ⟨p, p ▸ Small.out _⟩, le_rfl⟩
        have Y := (inferInstance : Ev E (pair (pair v (num i)) s) (((1753 : Fq) ^ i).val * lit 1753 % lit q) _ _ _)
        have := Nat.size_le_size hi.le
        have Z : Ev E (pair (pair v (num i)) s) () (fun _ w => w = s.snd.put (num i).path s.fst)
            (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd))) 40 :=
          ⟨_, _, rfl, rfl, by simp only [Val.fst, Val.snd, Val.size, show Nat.size 512 = 10 by decide +kernel] at *; omega⟩
        refine ((Y.two Z).le (by decide +kernel)).as fun _ ⟨a, b, e, g, g'⟩ => ?_
        subst e g'
        refine ⟨g.1.trans (congrArg num ?_), fun j hj => ?_⟩
        · rw [pow_succ, ZMod.val_mul]; rfl
        · change (s.snd.put _ _).get _ = _
          rw [get_put]; split_ifs with e
          · rw [p, powers, show j.val = i from Val.num.inj e]
          · exact p' j (lt_of_le_of_ne (by omega) fun e' => e (congrArg num e')))
      fun s ⟨_, p⟩ j => ⟨p j j.isLt, p j j.isLt ▸ Small.out _⟩
    exact (loop.comp fun w p => ⟨_, _, rfl, p, le_rfl⟩).le (by decide +kernel), by decide +kernel⟩
theorem twiddles_made : Made 900 fun c => ∀ E v, Ev E v (forward powers, backward powers) (both twiddles twiddles) c 6920000 :=
  ⟨_, fun E v => ((powers_made.spec E v).once (f := fun P => (forward P, backward P)) (r' := both twiddles twiddles)
    fun _ => by unfold forward backward; infer_instance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem app_fast : Made 4000 fun c => ∀ (E : Library) (A : Mat) (x : Vec 5 Fq) (u w : Val), mat A u → vec 5 x w →
    Ev E (pair u w) (A.app x) (vec 6) c 304000000 :=
  ⟨_, fun E A x u w p p' => by
    have : Has _ A u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    have T := twiddles_made.spec E (pair u w)
    have h := Ev.once (E := E) (v := pair u w) (x := ((forward powers, backward powers), A, x))
      (f := fun z => flat (returned z.1.2 (products (valuesA z.1.1 z.2.1) (valuesV z.1.1 z.2.2)))) (r' := vec 6) inferInstance fun z => by
        have a := Ev.once (E := E) (v := z.w) (x := (z.a.1.1, z.a.2.1)) (f := fun y => valuesA y.1 y.2) (r' := table (grid _ _))
          inferInstance fun _ => by unfold valuesA; infer_instance
        have b := Ev.once (E := E) (v := z.w) (x := (z.a.1.1, z.a.2.2)) (f := fun y => valuesV y.1 y.2) (r' := grid _ _)
          inferInstance fun _ => by unfold valuesV; infer_instance
        have d := Ev.once (E := E) (v := z.w) (x := (valuesA z.a.1.1 z.a.2.1, valuesV z.a.1.1 z.a.2.2)) (f := fun y => products y.1 y.2)
          (r' := grid _ _) inferInstance fun _ => by unfold products; infer_instance
        have e := Ev.once (E := E) (v := z.w) (x := (z.a.1.2, products (valuesA z.a.1.1 z.a.2.1) (valuesV z.a.1.1 z.a.2.2)))
          (f := fun y => returned y.1 y.2) (r' := grid _ _) inferInstance fun _ => by unfold returned; infer_instance
        exact e.once (f := flat) fun _ => by unfold flat; infer_instance
    dsimp only at h
    rw [app_eq] at h
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Cost.Steps.Fast
