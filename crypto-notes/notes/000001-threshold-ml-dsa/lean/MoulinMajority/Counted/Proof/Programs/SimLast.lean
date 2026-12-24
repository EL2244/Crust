import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.GameLists
import MoulinMajority.Counted.Proof.Programs.SimCall
import MoulinMajority.Counted.Proof.Programs.SimLastPure
open Cost Moulin Moulin.Proof.Box
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option exponentiation.threshold 400
open MoulinMajority.IdealSigner (Call)
open Moulin.Proof.Box (Ora Output)
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {m m' b β π : ℕ}

abbrev guessCode (c c' : Code) : Code := .pair (.num 0) (.pair (.pair c (.comp pairsOf_made.code c')) (.num 0))
theorem ev_guess {of : ℕ} {s : Pair} (h : Ev E v of cnt c m) (h' : Ev E v s (Cost.both (table (sized b)) (table (sized b))) c' m') (e : b ≤ β) :
    Ev E v (⟨none, [(of, s)]⟩ : Box.Output) (output β) (guessCode c c') (m + m' + 2 ^ 19 + 6) :=
  (((evTag 0).two ((h.two (h'.comp fun w g => pairsOf_made.spec E β s w (tables_le e g))).two evEnd)).as
    fun _ ⟨_, _, e, g, _, _, e1, ⟨_, _, e2, g1, g2⟩, g3⟩ => by
      subst e; subst e1; subst e2; subst g; subst g3
      exact ⟨rfl, many.cons ⟨sized_le (by decide) g1, g2⟩ (many_nil.2 rfl)⟩).le (by simp only [Nat.size_zero]; omega)
theorem zOf_made : Made (2 ^ 13) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (y : Held (stored (G := G))),
    Ev E y.w (vanishing y.a.2.1.committee y.a.1) twin g (2 ^ 31 + 2 ^ 11 * π) := by
  apply Exists.intro; refine ⟨fun G k E β π _ y => ?_, ?_⟩
  · exact (call2 (f := zAt G) (zAt_made.spec G k E β π) (inferInstance : Ev E y.w y.a.2.1.committee (sized (2 ^ 16)) _ _)
      (inferInstance : Ev E y.w (G.point y.a.1) (upto 128) _ _)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def named : Win → ℕ | .forged n .. | .key n _ | .shareModP n _ | .shareModQ n _ => n
def lastAt : Win → Party G × KeyInfo × Vals → OverIdeal Box.Output
  | .forged _ x σ, y => pure ⟨some (y.2.1.keyNo, x, σ), []⟩
  | .key _ s, y => pure ⟨none, [(y.2.1.keyNo, s)]⟩
  | .shareModP _ x, y => pure ⟨none, [(y.2.1.keyNo, keyP (vanishing y.2.1.committee y.1).1⁻¹ x y.2.2)]⟩
  | .shareModQ _ x, y => (fun A => ⟨none, [(y.2.1.keyNo, keyQ (vanishing y.2.1.committee y.1).2⁻¹ x y.2.2 y.2.1.t A)]⟩) <$> call (IdealSigner.Call.ora (.a y.2.1.rho))
theorem last_eq (o : Win) (s : State G) : Sim.last o s = s.stored[named o]?.elim (pure ⟨none, []⟩) (lastAt o) := by
  cases o <;> simp only [Sim.last, named] <;> (generalize s.stored[(_ : ℕ)]? = y; cases y <;> rfl)
theorem forged_made : Made 100 fun g => ∀ (G : Setup) E β (x : Bytes × Sig) u (y : Held (stored (G := G))), sized β x u →
    Ev E (pair u y.w) (⟨some (y.a.2.1.keyNo, x.1, x.2), []⟩ : Box.Output) (output β) g 100 := by
  apply Exists.intro; refine ⟨fun G E β x u y h => ?_, ?_⟩
  · refine ((((evTag 1).two ((inferInstance : Ev E (pair u y.w) y.a.2.1.keyNo cnt _ _).two (ev_fst' (r := sized β) h))).two evEnd).as ?_).le
      (by decide +kernel)
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, rfl, _, _, rfl, g, g'⟩, rfl⟩
    exact ⟨⟨rfl, sized_le (by decide) g, parts_sized g'⟩, many_nil.2 rfl⟩
  · exact Sized.out.trans (by decide +kernel)
theorem found_made : Made 1000 fun g => ∀ (G : Setup) E β (x : Pair) u (y : Held (stored (G := G))), sized β x u →
    Ev E (pair u y.w) (⟨none, [(y.a.2.1.keyNo, x)]⟩ : Box.Output) (output β) g (2 ^ 21) := by
  apply Exists.intro; refine ⟨fun G E β x u y h => ?_, ?_⟩
  · have p := parts_sized h
    exact (ev_guess inferInstance ((ev_fst' (r := fun _ w => w = u) (x := ()) rfl).comp fun w e =>
      loadBoth_made.spec E β ℤ (sized β) x w (e ▸ p.1.1) (e ▸ p.2.1) (e ▸ p.1.2) (e ▸ p.2.2) fun _ g => ⟨rfl, g⟩) le_rfl).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem modP_made : Made (2 ^ 14) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (x : Both Fp) u (y : Held (stored (G := G))), sized β x u →
    Ev E (pair u y.w) (⟨none, [(y.a.2.1.keyNo, keyP (vanishing y.a.2.1.committee y.a.1).1⁻¹ x y.a.2.2)]⟩ : Box.Output) (output β) g (2 ^ 32 + 2 ^ 11 * π) := by
  apply Exists.intro; refine ⟨fun G k E β π l x u y h => ?_, ?_⟩
  · have p := parts_sized h
    have X : Ev E (pair u y.w) x (Cost.both (table fp) (table fp)) _ _ := (ev_fst' (r := fun _ w => w = u) (x := ()) rfl).comp fun w e =>
      loadBoth_made.spec E β Fp fp x w (e ▸ p.1.1) (e ▸ p.2.1) (e ▸ p.1.2) (e ▸ p.2.2) fun y _ => ⟨rfl, size_fp y⟩
    have z : Ev E (pair u y.w) (vanishing y.a.2.1.committee y.a.1).1 fp _ _ := (call1 (f := fun y : Party G × KeyInfo × Vals => vanishing y.2.1.committee y.1)
      (zOf_made.spec G k E β π) (ev_snd y.ok)).comp fun w g => ev_fst' g.1
    exact (ev_guess inferInstance (call1 (f := fun z : Fp × Both Fp × Vals => keyP z.1 z.2.1 z.2.2) (keyP_made.spec E)
      (ev_pair (call1 (f := (·⁻¹)) (invP_made.spec E) z) (ev_pair X (inferInstance : Ev E (pair u y.w) y.a.2.2 vals _ _))))
      (lends_low l (by norm_num))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem modQ_made : Made (2 ^ 15) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] δ φ no (x : Vec 5 Fq) u (y : Held (stored (G := G))),
    sized β x u → Cost.Ex E δ (boxPort β φ) (pair u y.w) (lastAt (.shareModQ no x) y.a) (output β) g (2 ^ 35 + 2 ^ 12 * π + φ.ora) := by
  apply Exists.intro; refine ⟨fun G k E β π l δ φ no x u y h => ?_, ?_⟩
  · have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have X : Ev E (pair u y.w) x (vec 5) _ _ := (ev_fst' (v := pair u y.w) (listed_ofFn (w := u) (f := x) h.1 h.2 fun y _ => one y)).load fun z => ev_id z.ok
    have T : Ev E (pair u y.w) y.a.2.1.t (vec 6) _ _ := ((inferInstance : Ev E (pair u y.w) y.a.2.1.t (sized (2 ^ 16)) _ _).as
      fun _ g => listed_ofFn g.1 g.2 fun y _ => one y).load fun z => ev_id z.ok
    have z : Ev E (pair u y.w) (vanishing y.a.2.1.committee y.a.1).2 fq _ _ := (call1 (f := fun y : Party G × KeyInfo × Vals => vanishing y.2.1.committee y.1)
      (zOf_made.spec G k E β π) (ev_snd y.ok)).comp fun w g => ev_snd'' g.2
    have P := ev_pair (inferInstance : Ev E (pair u y.w) y.a.2.1.keyNo cnt _ _) (ev_pair (ev_pair (call1 (f := (·⁻¹)) (invQ_made.spec E) z)
      (ev_pair X (ev_pair (inferInstance : Ev E (pair u y.w) y.a.2.2 vals _ _) T))) (inferInstance : Ev E (pair u y.w) y.a.2.1.rho (sized 258) _ _))
    have := l.large.2.1
    refine (Ex.from P fun w g => ((ex_ora (z := .a y.a.2.1.rho) (w := pair (num 0) (pair (num 1) w.snd.snd)) ⟨rfl, by rw [g.2.2.1]; rfl, ?_⟩).after
      (v := w) (c' := .pair (.num 0) (.pair (.num 1) (.comp .snd .snd))) rfl).mapThrough' fun A =>
      ev_guess (c := .comp .fst .fst) (m := 3) ⟨_, _, rfl, g.1, le_rfl⟩ (call2 (f := fun (z : Fq × Vec 5 Fq × Vals × Vec 6 Fq) A => keyQ z.1 z.2.1 z.2.2.1 z.2.2.2 A)
        (keyQ_made.spec E) (c := .comp .fst (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, g.2.1, le_rfl⟩
        ((ev_snd A.ok).comp fun w g => loadMat_made.spec E _ w g.1)) (lends_low l (by norm_num))).mono (fun _ _ => id) ?_
    · have := g.2.2.2; simp only [Val.snd, Val.size, big, Nat.size_one] at *; omega
    · simp only [big, wd_eq, sz, Nat.reduceMul, show Nat.size 5 = 3 from rfl, show Nat.size 6 = 3 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev rest (c : Code) : Code := .comp c (.pair (.comp .snd (.comp .snd (.comp .fst .fst))) .snd)
theorem ex_rest {δ φ} {p : OverIdeal Box.Output} {u w y : Val} {cs : List Code} (j : ℕ) (hj : j ≤ 3) (h : u.fst = num j) (hc : cs[j]? = some (rest c))
    (H : Cost.Ex E δ (boxPort β φ) (pair u.snd.snd y) p (output β) c m) :
    Cost.Ex E δ (boxPort β φ) (pair (pair u w) y) p (output β) (Cost.pick (.comp .fst (.comp .fst .fst)) cs 0) (m + 200) := by
  have s : j.size ≤ 2 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (show j + 1 ≤ 4 by omega) (show 5 + 3 * j.size + 6 ≤ 17 by omega)
  exact (Ex.pick (k := j) (m := 5) (by rw [← h]; rfl) hc (H.after rfl)).mono (fun _ _ => id) (by omega)
theorem last_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] δ φ n (o : Win) (s : State G) wo ws, n < 2 ^ 299 →
    sized β o wo → state β n s ws → Cost.Ex E δ (boxPort β φ) (pair wo ws) (Sim.last o s) (output β) c (2 ^ 36 + 2 ^ 13 * π + φ.ora) := by
  refine ⟨orElse (.comp (recAt_made G).code (.pair (.comp (placeCode 2) .snd) (.comp (placeCode 1) .fst)))
    (Cost.pick (.comp .fst (.comp .fst .fst)) [rest forged_made.code, rest found_made.code, rest modP_made.code, rest modQ_made.code] 0)
    (.pair (.num 0) (.num 0)), fun E β π l δ φ n o s wo ws hn ho hs => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨rfl, ho⟩ := ho
  have := l.large.2.1; have := sizes
  have N : sized β (named o) (place 1 (code o)) ∧ (place 1 (code o)).size + (code o).snd.snd.size ≤ β := by
    cases o <;> (simp only [code, Val.size] at ho; exact ⟨⟨rfl, by simp only [code, place, Val.fst, Val.snd, Val.size]; omega⟩,
      by simp only [code, place, Val.fst, Val.snd, Val.size]; omega⟩)
  have Y : Ev E (pair (code o) ws) s.stored[named o]? (maybe stored) _ (7 + 5 + 1 + (2 ^ 12 + 4 * β) + 1) :=
    Ev.comp (e := ()) (r := fun _ w => w = pair (place 2 ws) (place 1 (code o))) (c := .pair (.comp (placeCode 2) .snd) (.comp (placeCode 1) .fst))
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ (recAt_made G).spec E β _ _ _ _ hs.2.2.2.1 N.1 (by have := hs.1.2; omega)
  rw [last_eq]
  refine (Ex.caseOption (fun y => y.elim (pure ⟨none, []⟩) (lastAt o)) Y (n' := 3) (n'' := 2 ^ 35 + 2 ^ 12 * π + φ.ora + 200)
    (Ex.pure (e := (⟨none, []⟩ : Box.Output)) (r := output β) (c := .pair (.num 0) (.num 0)) (h := ⟨_, _, rfl, ⟨rfl, many_nil.2 rfl⟩, le_rfl⟩)) fun y => ?_).mono (fun _ _ => id) ?_
  swap
  · omega
  have R : (code o).snd.snd.size ≤ β := by omega
  clear ho N Y
  change Cost.Ex E δ _ _ (lastAt o y.a) _ _ _
  cases o with
  | forged no x σ => exact ex_rest 0 (by omega) rfl rfl (Ex.pure (h := (forged_made.spec G E β (x, σ) _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | key no x => exact ex_rest 1 (by omega) rfl rfl (Ex.pure (h := (found_made.spec G E β x _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | shareModP no x =>
    rw [lastAt]
    exact ex_rest 2 (by omega) rfl rfl (Ex.pure (h := (modP_made.spec G k E β π x _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | shareModQ no x => exact ex_rest 3 (by omega) rfl rfl (modQ_made.spec G k E β π δ φ no x _ y ⟨rfl, R⟩)
end MoulinMajority.Counted.Programs.Simulator
