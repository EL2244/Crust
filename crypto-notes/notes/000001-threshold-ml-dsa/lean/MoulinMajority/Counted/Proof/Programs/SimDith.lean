import Cost.Proof.StepCase
import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Counted.Proof.Programs.SimDraw
open Cost Moulin.Sampler MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c : Code} {n : ℕ}

theorem Ex.next {p : Prog Q R α} {k : α → Prog Q R β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {c' : Code} {n' : ℕ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (k z.a) r' c' n') : _root_.Cost.Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.bind (f := fun _ => r') (h := h) (h' := h')
def thinChains (f : ℕ) : List ℕ × List ℕ := let r := thinRow f; (weights r.d1.1 r.d1.2, weights r.d2.1 r.d2.2)
theorem chained : ∀ f < 64, Chained (thinRow f).d1 ∧ Chained (thinRow f).d2 := by decide +kernel
theorem size_chains : (canon 64 thinChains).size ≤ 153000 :=
  (size_laid (N := 64) (k := 8) (s := 2355) (by decide +kernel) le_rfl fun f e => by
    have h := chained f e; have a := (many_heavy h.1.2).2; have b := (many_heavy h.2.2).2; have := h.1.1; have := h.2.1
    change (pair _ _).size ≤ _; simp only [Val.size, thinChains]; omega).trans (by decide)
theorem dither_proved : Made (2 ^ 18) fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) (r : Row) w,
    thin r w → _root_.Cost.Ex E δ J w (sample (dither r)) (pairs 70) g (2 ^ 34) := by
  have : Sized (quote (canon 64 thinChains)) 153000 := ⟨(size_quote _).trans_le size_chains⟩
  refine ⟨.comp (halvesCode chain_made.code) (ap .get (quote (canon 64 thinChains)) .id), ?_, Sized.out.trans (by decide +kernel)⟩
  rintro E _ Q R δ J _ _ ⟨f, -, e, rfl, rfl⟩
  have h := chained f (by omega)
  have T : Ev E (num f) () (fun _ w => w = code (thinChains f)) (ap .get (quote (canon 64 thinChains)) .id) (153000 + 1 + 1 + 14 + 1) :=
    Ev.op (x := ()) (y := ()) (r := fun _ w => w = canon 64 thinChains) (r' := fun _ w => w = num f) (z := ()) (r'' := fun _ w => w = code (thinChains f))
      (m' := 1) (k := 14) .get      ⟨_, _, run_quote E _ _, rfl, size_chains⟩ ⟨_, _, rfl, rfl, le_rfl⟩ (by
        rintro _ _ rfl rfl
        have := Nat.size_le.2 (show f < 2 ^ 6 by omega)
        exact ⟨by change Val.get _ _ = _; rw [canon_eq, get_laid, if_pos (by omega)], by simp only [Op.run, Val.size] at *; omega⟩)
  have X : _root_.Cost.Ex E δ J (code (thinChains f)) (sample (dither (thinRow f))) _ _ _ := ex_halves
    (chain_made.spec E Q R δ J _ _ ((many_heavy h.1.2).1.le h.1.1)) (chain_made.spec E Q R δ J _ _ ((many_heavy h.2.2).1.le h.2.1))
  exact (Ex.from T fun _ g => g ▸ X).mono (fun _ _ => id) (by omega)
theorem diths_proved : Made (2 ^ 18 + 2 ^ 8) fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) (r : Row) w,
    thin r w → _root_.Cost.Ex E δ J w (sample (each 64 fun _ => dither r)) (fun d => diths (nth d)) g (2 ^ 40 + 2 ^ 15) := by
  refine ⟨.comp (refitCode 64) (times (.num 64) (.num 0) (eachBody (.comp dither_proved.code .fst))), fun E _ Q R δ J r w h => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have H : _root_.Cost.Ex E δ J w (each 64 fun _ => sample (dither r)) (table (pairs 70)) _ _ :=
    Ex.each (s := fun _ => pairs 70) (h := fun i => (dither_proved.spec E Q R δ J r w h).after (v := pair w i.w) (c' := .fst) rfl)
  exact ((H.alike (alike_each _ _)).recode fun z => (ev_refit z.ok fun _ _ g => g.2).as fun w g =>
    ⟨g.1.trans (by decide +kernel), g.2.1⟩).mono (fun _ _ => id) (by decide +kernel)
abbrev cell : _root_.Cost.Rep Twin := fits 70 twin
theorem upTill.vals {g : Vals} {b : ℕ} {w : Val} (h : upTill n b cell g w) (hb : b ≤ 2 ^ 30) (hn : n ≤ long) (hg : ∀ i, n ≤ i → g i = 0) :
    Programs.vals g w := by
  have := (show upTill n b twin g w from ⟨h.1, fun i e => (h.2.1 i e).1, h.2.2⟩).nat ⟨⟨rfl, by decide⟩, rfl, by decide⟩ hg
  exact ⟨⟨this.1, this.2.trans hb⟩, fun i e => hg i (hn.trans e)⟩
theorem ev_twin {x : Moulin.Fp} {y : Fq} {a b m m' c'} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x, y) cell (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨u, u', e, g, g'⟩ => by
  have p : fp x u := ⟨g.1, g.1 ▸ (Small.out x).trans (by decide +kernel)⟩
  have p' : fq y u' := ⟨g'.1, g'.1 ▸ (Small.out y).trans (by decide +kernel)⟩
  subst e; exact ⟨⟨p, p'⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩
theorem cast_made : Made 400 fun g => ∀ (E : Library) (z : ℤ) w, sized 70 z w → Ev E w (z : Twin) cell g 20000 :=
  ⟨_, fun E z w h => by
    have : Has _ z w := ⟨h⟩
    exact (ev_twin (x := z) (y := z) inferInstance inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_casts {f : Fin n → ℤ} {w : Val} (h : table (sized 70) f w) (hn : n ≤ 2 ^ 12) :
    Ev E w (fun k => ((nth f k : ℤ) : Twin)) vals (tabCode (.num n) (.comp cast_made.code (.op .get))) (2 ^ 27) := by
  have s : n.size ≤ 13 := Nat.size_le.2 (by omega)
  refine ((Ev.tabulate (N := n) (r := cell) (s := 70) (m := 2 * wd n + 20000 + 1) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq n).ge⟩
    (fun i hi => (ev_cell (y := nth f i) (by rw [nth, dif_pos hi]; exact h ⟨i, hi⟩) hi.le).comp fun _ g => cast_made.spec E _ _ g)
    fun _ _ g => g.2).as fun w g => g.vals ?_ (by unfold long; omega) fun i e => by simp [nth, e.not_gt]).le ?_
  · have := Nat.mul_le_mul hn (show 4 * wd n + 70 ≤ 126 by rw [wd_eq]; omega); omega
  · have := Nat.mul_le_mul hn (show 2 * wd n + 20000 + 1 + 4 * n.size + 28 ≤ 20200 by rw [wd_eq]; omega); rw [wd_eq] at *; omega
theorem wide_proved : Made (2 ^ 17) fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) w,
    _root_.Cost.Ex E δ J w ((fun v k => (nth v k : ℤ)) <$> sample (each 1301 fun _ => Moulin.Sampler.wide (13, 0)) : Prog Q R Vals) vals g (2 ^ 33) := by
  have A := gas_made (13, 0) (by decide +kernel) 1301 (by omega)
  exact ⟨_, fun E _ Q R δ J u => ((A.spec E Q R δ J u).mapThrough' fun z => evAfter (c' := .snd) (ev_casts z.ok.1 (by omega)) rfl).mono
    (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
abbrev tagsCode (a : ℕ) : Code := .comp (.pair (.pair .id (.pair (.num 0) (.num 0))) (.pair (ap .add .id (.num 1)) (.pair (.num 0) (.num 0))))
  (ap .add (.num a) (ap .add .id .id))
theorem ev_tags {a x : ℕ} (ha : a < 8) (hx : x < 64) : Ev E (num x) ()
    (fun _ w => w = pair (code (a + 2 * x + false.toNat, (0 : ℤ))) (code (a + 2 * x + true.toNat, (0 : ℤ)))) (tagsCode a) 100 := by
  have := Nat.size_le.2 (show a < 2 ^ 3 by omega); have := Nat.size_le.2 (show x < 2 ^ 6 by omega)
  have := Nat.size_le.2 (show x + x < 2 ^ 7 by omega); have := Nat.size_le.2 (show a + (x + x) < 2 ^ 8 by omega)
  refine ⟨_, _, rfl, by rw [two_mul]; rfl, ?_⟩
  simp only [Val.nat, Val.fst, Val.snd, Nat.size_zero, Nat.size_one]; omega
theorem normal_made : Made 400 fun g => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) (r : Row) w, row r w →
    _root_.Cost.Ex E δ J w (sample (normal (dev r.d1) (dev r.d2))) (pairs 70) g (2816 * π + 2 ^ 19) := by
  refine ⟨.comp (halvesCode (.draw 4)) (tagsCode 5), ?_, by decide +kernel⟩
  rintro E δ π L Q R J _ _ ⟨c, rfl, rfl⟩
  have T : Ev E (code c) () (fun _ w => w = pair (code (5 + 2 * (code c).nat + false.toNat, (0 : ℤ)))
    (code (5 + 2 * (code c).nat + true.toNat, (0 : ℤ)))) (tagsCode 5) 100 := by cases c <;> exact ev_tags (by decide) (by decide)
  exact (Ex.from T fun _ g => g ▸ ex_halves (L.full Q R J c false) (L.full Q R J c true)).mono (fun _ _ => id) (by omega)
theorem excess_made : Made 500 fun g => ∀ (G : Setup) (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) (t : Task G),
    1 ≤ t.f → t.f ≤ 63 → G.params t.committee = .c32 →
    _root_.Cost.Ex E δ J (num t.f) (sample (each 32 fun _ => t.excess)) (table (pairs 70)) g (90112 * π + 2 ^ 24) := by
  refine ⟨.comp (times (.num 32) (.num 0) (eachBody (.comp (halvesCode (.draw 4)) .fst))) (tagsCode 7), ?_, by decide +kernel⟩
  intro G E δ π L Q R J t h h' e
  have X := ex_halves (L.excess Q R J t.f false h h') (L.excess Q R J t.f true h h')
  have q : t.excess = normal
      √((t.f + 1) * dev (narrowChain t.f Class.c32.row.d1) ^ 2 - dev Class.c32.row.d1 ^ 2)
      √((t.f + 1) * dev (narrowChain t.f Class.c32.row.d2) ^ 2 - dev Class.c32.row.d2 ^ 2) := by
    simp only [Task.excess, Task.row, Task.roundingRow, Setup.roundingRow, e]; rfl
  rw [q]
  refine (Ex.from (ev_tags (a := 7) (by decide) (by omega)) fun u g => ?_).mono (n := 100 + (32 * (2816 * (π + 180) + 300 + 54) + 20) + 1)
    (fun _ _ => id) (by omega)
  subst g
  have : Up E (pair (code (7 + 2 * t.f + false.toNat, (0 : ℤ))) (code (7 + 2 * t.f + true.toNat, (0 : ℤ)))) 32 32 (.num 32) 7 :=
    ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩
  exact ((Ex.each (s := fun _ => pairs 70) (h := fun i => X.after (c' := .fst) rfl)).alike (alike_each _ _)).mono (fun _ _ => id)
    (by simp only [show Nat.size 32 = 6 by decide +kernel]; omega)
end MoulinMajority.Counted.Programs.Simulator
