import Rime.Counted.Proof.KeyBox.Plan
import Rime.Counted.Proof.KeyBox.Step
import Rime.Counted.Proof.Library.BlocksPad
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

theorem code_map_of : ∀ l : List (Vec 6 Fq), code (l.map Wide.of) = code l
  | [] => rfl | y :: l => congrArg₂ pair (code_of y) (code_map_of l)
theorem zeroWide : Ev E v (0 : Rime.Wide) wides (zeroVec_made 6).code 140000 := ((zeroVec_made 6).spec le_rfl E v).as (fun _ g =>
  tight (y := (0 : Rime.Wide)) (g.1.trans (zeros _ (0 : Fq) (0 : Fin (2 ^ 23)) rfl))) |>.le (by decide)
theorem bare_made : Made 1500 fun c => ∀ E n (l y : List Rime.Wide) u w, n ≤ 10 → many wides 10 l u → many wides 10 y w →
    Ev E (pair (pair (num n) u) w) (fun i : Fin n => Wide.xor (y.getD i 0) (l.getD i 0)) (sized 384021) c 125000000 := by
  apply Exists.intro; refine ⟨fun E n l y u w h g g' => ?_, ?_⟩
  · have : Has _ l u := ⟨g⟩; have : Has _ y w := ⟨g'⟩; have : Has (upto 10) n (num n) := ⟨rfl, h⟩
    exact (Ev.beside (f := fun z => fun i : Fin n => Wide.xor (y.getD i z) (l.getD i z)) zeroWide fun z => Ev.written (r := wides)
      (evTable (s := fun _ => wides) (h := fun i => Ev.onTwo (inferInstance : Ev _ _ (y.getD i.a z.a) _ _ _) (inferInstance : Ev _ _ (l.getD i.a z.a) _ _ _)
        (wideXor_made.spec E _ _)))).mono (fun _ e => sized_le (by decide +kernel) e) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_bare [Lends E x φ] {i : Party x.G} {l : List (Vec 6 Fq)} {y : List Rime.Wide} {c'' n''} (h : Ev E v (dealtBy i).length (upto b) c n)
    (h' : Ev E v l (many six 10) c' n') (h'' : Ev E v y (many wides 10) c'' n'') :
    Ev E v (fun k : Fin (dealtBy i).length => Wide.xor (y.getD k 0) ((l.map Wide.of).getD k 0)) (sized 384021)
      (.comp bare_made.code (.pair (.pair c c') c'')) (n + n' + 1 + n'' + 1 + 125000000 + 1) := have := rowed E
  ((h.two h').two h'').comp (by
    rintro _ ⟨_, _, rfl, ⟨_, u, rfl, ⟨rfl, -⟩, e⟩, e'⟩
    refine bare_made.spec E _ (l.map Wide.of) y _ _ (led_le i) ?_ e'
    rw [(code_of_many e).1, ← code_map_of]; exact many_tight (by simpa using e.1))
def bared (i : Party x.G) (z : Dig × List (Vec 6 Fq) × Dig × List Rime.Wide) : Dig × (Fin (dealtBy i).length → Rime.Wide) :=
  (z.2.2.1, fun n => Wide.xor (z.2.2.2.getD n 0) ((z.2.1.map Wide.of).getD n 0))
theorem bared_made (x : Caps) : Made 2000 fun c => ∀ E φ [Lends E x φ] (i : Party x.G) z u w, party i u → imageRep z w →
    Ev E (pair u w) (bared i z) (both dig (sized 384021)) c 125001000 := by
  apply Exists.intro; refine ⟨fun E φ _ i z u w h g => ?_, ?_⟩
  · have : Has _ i u := ⟨h⟩; have : Has _ z w := ⟨g⟩
    exact (ev_both inferInstance (ev_bare inferInstance inferInstance inferInstance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] {i : Party x.G} {z} [h : Ev E v i (sized b) c n] [h' : Ev E v z imageRep c' n'] :
    Ev E v (bared i z) (both dig (sized 384021)) (.comp (bared_made x).code (.pair c c')) (n + n' + 1 + 125001000 + 1) := have := rowed E
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ (bared_made x).spec E φ i z _ _ (tight g.1) g'
theorem padded_made (x : Caps) : Made 400 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ (z : Dig × Party x.G × Seed),
    _root_.Cost.Ex E δ (lowPort θ φ) (code z) (readImage (T := x.T) 13 z.1 z.2.1 z.2.2) (both dig (sized 384021)) c (3000 + 2 * φ.big + 915 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ z => ?_, ?_⟩
  · have := rowed E; have : Has (both dig (both party (sized 386))) z (code z) := ⟨tight rfl, tight rfl, tight rfl⟩
    simp only [readImage, Nat.reduceLeDiff, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    exact (ex_seq (r' := both dig (sized 384021)) inferInstance fun r => by
      exact ex_seq inferInstance fun p => by exact Ex.pure (h := ev_both inferInstance (ev_snd p.ok))).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem read_image (V) (j : Party x.G) (y) : Keygen.read (T := x.T) x.U x.dl lv s (.image V j y) = s.image.elim (readImage lv V j y) fun z =>
    if 9 ≤ lv ∧ j = x.dl ∧ s.si = some y then if V = z.1 then pure (bared j z) else Keygen.cell (.image V j) else readImage lv V j y := by
  cases h : s.image <;> simp only [Keygen.read, h] <;> rfl
theorem low_image (V) (j : Party x.G) (y) : readImage (T := x.T) 3 V j y = base (.h (.image V j y)) ∧ readImage (T := x.T) 10 V j y = base (.h (.image V j y)) :=
  ⟨rfl, rfl⟩
def imagePrice (lv : ℕ) : Price := { a := pick3 lv 2000 126000000 126000000, big := pick3 lv 1 1 2, bit := 915 }
theorem image_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 4000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ j (s : Box' x.T)
    (y : Dig × Party x.G × Seed) t, True → dataAt j s.data t → _root_.Cost.Ex E δ (lowPort θ φ) (pair (code y) t)
      (Keygen.read (T := x.T) x.U x.dl lv s (.image y.1 y.2.1 y.2.2)) exact c ((imagePrice lv).at φ) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s z t _ g => ?_, ?_⟩
    · have := rowed E; have : Has _ s.data t := ⟨g⟩; have : Has (both dig (both party (sized 386))) z (code z) := ⟨tight rfl, tight rfl, tight rfl⟩
      have (v : Val) {c n} [h : Var v z (both dig (both party (sized 386))) c n] : _root_.Cost.Ex E δ (lowPort θ φ) v (readImage (T := x.T) 13 z.1 z.2.1 z.2.2) _ _ _ :=
        Ex.from (h.out E).encoded fun _ e => e.1 ▸ (padded_made x).spec E φ θ δ z
      simp only [read_image, low_image, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact (Ex.recode inferInstance fun z => (ev_id z.ok).encoded).mono (fun _ _ e => e.1) (by simp only [wd_eq, sizes, imagePrice, pick3_eq, Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
