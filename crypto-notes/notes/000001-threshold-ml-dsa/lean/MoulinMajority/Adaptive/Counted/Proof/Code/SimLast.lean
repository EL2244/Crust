-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimLast`.
import Cost.Proof.StepPick
import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
import MoulinMajority.Adaptive.Counted.Proof.Code.SimCall
import MoulinMajority.Adaptive.Counted.Proof.Code.SimLastPure
open Cost Moulin Moulin.Proof.Box
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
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
theorem zOf_made : Made (2 ^ 13) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] [Bad] (y : Held (stored (G := G))) wF, flags G.corrupt wF →
    Ev E (pair wF y.w) (y.a, vanishing y.a.2.1.committee y.a.1) (Cost.both stored twin) g (2 ^ 31 + 2 ^ 11 * π) := by
  apply Exists.intro; refine ⟨fun G k E β π _ _ y wF h => ?_, ?_⟩
  · exact (ev_pair (ev_snd y.ok) ((((inferInstance : Ev E (pair wF y.w) y.a.2.1.committee (sized (2 ^ 16)) _ _).two
      (inferInstance : Ev E (pair wF y.w) (G.point y.a.1) (upto 128) _ _)).two (ev_fst' h)).comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ =>
        e ▸ e' ▸ zAt_made.spec G k E β π _ _ _ _ _ (sized_le (by decide) p) p' p'')).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The last step on a stored share, with the value of the vanishing polynomial at its holder. -/
def lastAt : Win → (Party G × KeyInfo × Vals) × Twin → OverIdeal Box.Output
  | .forged _ x σ, y => pure ⟨some (y.1.2.1.keyNo, x, σ), []⟩
  | .key _ s, y => pure ⟨none, [(y.1.2.1.keyNo, s)]⟩
  | .shareModP _ x, y => pure ⟨none, [(y.1.2.1.keyNo, keyP y.2.1⁻¹ x y.1.2.2)]⟩
  | .shareModQ _ x, y => (fun A => ⟨none, [(y.1.2.1.keyNo, keyQ y.2.2⁻¹ x y.1.2.2 y.1.2.1.t A)]⟩) <$> call (IdealSigner.Call.ora (.a y.1.2.1.rho))
theorem last_eq [Bad] (o : Win) (s : State G) :
    Sim.last o s = s.stored[o.place]?.elim (pure ⟨none, []⟩) fun y => lastAt o (y, vanishing y.2.1.committee y.1) := by
  cases o <;> simp only [Sim.last, Win.place] <;> (generalize s.stored[(_ : ℕ)]? = y; cases y <;> rfl)
abbrev holder (G : Setup) := Held (Cost.both (stored (G := G)) twin)
theorem forged_made : Made 100 fun g => ∀ (G : Setup) E β (x : Bytes × Sig) u (y : holder G), sized β x u →
    Ev E (pair u y.w) (⟨some (y.a.1.2.1.keyNo, x.1, x.2), []⟩ : Box.Output) (output β) g 100 := by
  apply Exists.intro; refine ⟨fun G E β x u y h => ?_, ?_⟩
  · refine ((((evTag 1).two ((inferInstance : Ev E (pair u y.w) y.a.1.2.1.keyNo cnt _ _).two (ev_fst' (r := sized β) h))).two evEnd).as ?_).le
      (by decide +kernel)
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, rfl, _, _, rfl, g, g'⟩, rfl⟩
    exact ⟨⟨rfl, sized_le (by decide) g, parts_sized g'⟩, many_nil.2 rfl⟩
  · exact Sized.out.trans (by decide +kernel)
theorem found_made : Made 1000 fun g => ∀ (G : Setup) E β (x : Pair) u (y : holder G), sized β x u →
    Ev E (pair u y.w) (⟨none, [(y.a.1.2.1.keyNo, x)]⟩ : Box.Output) (output β) g (2 ^ 21) := by
  apply Exists.intro; refine ⟨fun G E β x u y h => ?_, ?_⟩
  · have p := parts_sized h
    exact (ev_guess inferInstance ((ev_fst' (r := fun _ w => w = u) (x := ()) rfl).comp fun w e =>
      loadBoth_made.spec E β ℤ (sized β) x w (e ▸ p.1.1) (e ▸ p.2.1) (e ▸ p.1.2) (e ▸ p.2.2) fun _ g => ⟨rfl, g⟩) le_rfl).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem modP_made : Made (2 ^ 14) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (x : Both Fp) u (y : holder G), sized β x u →
    Ev E (pair u y.w) (⟨none, [(y.a.1.2.1.keyNo, keyP y.a.2.1⁻¹ x y.a.1.2.2)]⟩ : Box.Output) (output β) g (2 ^ 29) := by
  apply Exists.intro; refine ⟨fun G k E β π l x u y h => ?_, ?_⟩
  · have p := parts_sized h
    have X : Ev E (pair u y.w) x (Cost.both (table fp) (table fp)) _ _ := (ev_fst' (r := fun _ w => w = u) (x := ()) rfl).comp fun w e =>
      loadBoth_made.spec E β Fp fp x w (e ▸ p.1.1) (e ▸ p.2.1) (e ▸ p.1.2) (e ▸ p.2.2) fun y _ => ⟨rfl, size_fp y⟩
    have z : Ev E (pair u y.w) y.a.2.1 fp _ _ := inferInstance
    exact (ev_guess inferInstance (call1 (f := fun z : Fp × Both Fp × Vals => keyP z.1 z.2.1 z.2.2) (keyP_made.spec E)
      (ev_pair (call1 (f := (·⁻¹)) (invP_made.spec E) z) (ev_pair X (inferInstance : Ev E (pair u y.w) y.a.1.2.2 vals _ _))))
      (lends_low l (by norm_num))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem modQ_made : Made (2 ^ 15) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] δ φ no (x : Vec 5 Fq) u (y : holder G),
    sized β x u → Cost.Ex E δ (boxPort β φ) (pair u y.w) (lastAt (.shareModQ no x) y.a) (output β) g (2 ^ 35 + 8 * π + φ.ora) := by
  apply Exists.intro; refine ⟨fun G k E β π l δ φ no x u y h => ?_, ?_⟩
  · have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have X : Ev E (pair u y.w) x (vec 5) _ _ := (ev_fst' (v := pair u y.w) (listed_ofFn (w := u) (f := x) h.1 h.2 fun y _ => one y)).load fun z => ev_id z.ok
    have T : Ev E (pair u y.w) y.a.1.2.1.t (vec 6) _ _ := ((inferInstance : Ev E (pair u y.w) y.a.1.2.1.t (sized (2 ^ 16)) _ _).as
      fun _ g => listed_ofFn g.1 g.2 fun y _ => one y).load fun z => ev_id z.ok
    have z : Ev E (pair u y.w) y.a.2.2 fq _ _ := inferInstance
    have P := ev_pair (inferInstance : Ev E (pair u y.w) y.a.1.2.1.keyNo cnt _ _) (ev_pair (ev_pair (call1 (f := (·⁻¹)) (invQ_made.spec E) z)
      (ev_pair X (ev_pair (inferInstance : Ev E (pair u y.w) y.a.1.2.2 vals _ _) T))) (inferInstance : Ev E (pair u y.w) y.a.1.2.1.rho (sized 258) _ _))
    have := l.large.2.1
    refine (Ex.from P fun w g => ((ex_ora (z := .a y.a.1.2.1.rho) (w := pair (num 0) (pair (num 1) w.snd.snd)) ⟨rfl, by rw [g.2.2.1]; rfl, ?_⟩).after
      (v := w) (c' := .pair (.num 0) (.pair (.num 1) (.comp .snd .snd))) rfl).mapThrough' fun A =>
      ev_guess (c := .comp .fst .fst) (m := 3) ⟨_, _, rfl, g.1, le_rfl⟩ (call2 (f := fun (z : Fq × Vec 5 Fq × Vals × Vec 6 Fq) A => keyQ z.1 z.2.1 z.2.2.1 z.2.2.2 A)
        (keyQ_made.spec E) (c := .comp .fst (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, g.2.1, le_rfl⟩
        ((ev_snd A.ok).comp fun w g => loadMat_made.spec E _ w g.1)) (lends_low l (by norm_num))).mono (fun _ _ => id) ?_
    · have := g.2.2.2; simp only [Val.snd, Val.size, big, Nat.size_one] at *; omega
    · simp only [big, wd_eq, sz, Nat.reduceMul, show Nat.size 5 = 3 from rfl, show Nat.size 6 = 3 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev rest (c : Code) : Code := .comp c (.pair (.comp .snd (.comp .snd .fst)) .snd)
theorem ex_rest {δ φ} {p : OverIdeal Box.Output} {u y : Val} {cs : List Code} (j : ℕ) (hj : j ≤ 3) (h : u.fst = num j) (hc : cs[j]? = some (rest c))
    (H : Cost.Ex E δ (boxPort β φ) (pair u.snd.snd y) p (output β) c m) :
    Cost.Ex E δ (boxPort β φ) (pair u y) p (output β) (Cost.pick (.comp .fst .fst) cs 0) (m + 200) := by
  have s : j.size ≤ 2 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (show j + 1 ≤ 4 by omega) (show 3 + 3 * j.size + 6 ≤ 17 by omega)
  exact (Ex.pick (k := j) (m := 3) (by rw [← h]; rfl) hc (H.after rfl)).mono (fun _ _ => id) (by omega)
theorem lastAt_made : Made (2 ^ 16) fun c => ∀ (G : Setup) k E β π [Lends E G k β π] δ φ (o : Win) wo (y : holder G), sized β o wo →
    Cost.Ex E δ (boxPort β φ) (pair wo y.w) (lastAt o y.a) (output β) c (2 ^ 36 + 8 * π + φ.ora) := by
  refine ⟨Cost.pick (.comp .fst .fst) [rest forged_made.code, rest found_made.code, rest modP_made.code, rest modQ_made.code] 0,
    fun G k E β π l δ φ o wo y ho => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨rfl, ho⟩ := ho
  have R : (code o).snd.snd.size ≤ β := by cases o <;> (simp only [code, Val.snd, Val.size] at ho ⊢; omega)
  refine Ex.mono (n := 2 ^ 35 + 8 * π + φ.ora + 200) ?_ (fun _ _ => id) (by omega)
  clear ho
  cases o with
  | forged no x σ => exact ex_rest 0 (by omega) rfl rfl (Ex.pure (h := (forged_made.spec G E β (x, σ) _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | key no x => exact ex_rest 1 (by omega) rfl rfl (Ex.pure (h := (found_made.spec G E β x _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | shareModP no x =>
    rw [lastAt]
    exact ex_rest 2 (by omega) rfl rfl (Ex.pure (h := (modP_made.spec G k E β π x _ y ⟨rfl, R⟩).le (by clear R; omega)))
  | shareModQ no x => exact ex_rest 3 (by omega) rfl rfl (modQ_made.spec G k E β π δ φ no x _ y ⟨rfl, R⟩)
end MoulinMajority.Adaptive.Code.Simulator
