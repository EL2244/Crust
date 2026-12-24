import Rime.Counted.Proof.KeyBox.Call
import Rime.Counted.Proof.KeyBox.Plan
import Rime.Counted.Proof.KeyBox.Rep
import Rime.Counted.Proof.Protocol.Opt
open Cost Rime.Keygen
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
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

abbrev Helps (x : Caps) (p : Box' x.T → β → Act x.T α) (r₀ : _root_.Cost.Rep β) (r : _root_.Cost.Rep α) (n : Fees → ℕ) (c : Code) : Prop :=
  ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s y u t, r₀ y u → boxAt a j s t → _root_.Cost.Ex E δ (lowPort θ φ) (pair u t) (p s y).run (maybe r) c (n φ)
theorem Helps.use [Lends E x φ] {p : Box' x.T → β → Act x.T α} {r₀ r' r f d y} (H : Helps x p r₀ r f d) (h : Ev E v y r' c n)
    (h' : Ev E v s (boxAt a j) c' n') (u : ∀ w, r' y w → r₀ y w) : _root_.Cost.Ex E δ (lowPort θ φ) v (p s y).run (maybe r) (.comp d (.pair c c')) (n + n' + 1 + f φ + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ H E φ θ δ a j s y _ _ (u _ g) g'
variable {i e : Party x.G} {V : Dig} {J : Port (Ora x.T ⊕ Cell x.G) (Below x.T)}
theorem star_made (x : Caps) : Made 400 (Helps x starOf party cnt fun _ => 1000) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
  · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
    simp only [starOf]
    exact Ex.mono inferInstance Sub.out (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
section
variable [Lends E x φ] [h : Ev E v i (sized b) c n] [h' : Ev E v s (boxAt a j) c' n']
instance : _root_.Cost.Ex E δ (lowPort θ φ) v (starOf s i).run (maybe cnt) (.comp (star_made x).code (.pair c c')) (n + n' + 1 + 1000 + 1) :=
  have := rowed E; (star_made x).spec.use h h' fun _ g => tight g.1
end
theorem drawOf_eq [h : Level lv] (y) : drawOf lv s m V y = got (s.made m) >>= fun _ => up (typed y.Ans (call (Sum.inr (Cell.draw m V y)))) := by
  simp only [drawOf, if_pos (show 2 ≤ lv by have := h.le; omega)]; rfl
theorem dealOf_eq [h : Level lv] (y) : dealOf lv s m y = discard (got (s.made m)) >>= fun _ => up (typed y.Ans (call (Sum.inr (Cell.deal m y)))) := if_pos h.le
instance [Level lv] {y S} [h : _root_.Cost.Ex E δ J v (got (s.made m) >>= fun _ => up (typed y.Ans (call (Sum.inr (Cell.draw m V y))))).run S c n] :
    _root_.Cost.Ex E δ J v (drawOf lv s m V y).run S c n := drawOf_eq (lv := lv) y ▸ h
instance (priority := 900) [Level lv] {y S} [h : _root_.Cost.Ex E δ J v (discard (got (s.made m)) >>= fun _ => up (typed y.Ans (call (Sum.inr (Cell.deal m y))))).run S c n] :
    _root_.Cost.Ex E δ J v (dealOf lv s m y).run S c n := dealOf_eq (lv := lv) y ▸ h
theorem seed_made (x : Caps) : Made 400 fun c => ∀ lv [Level lv], Helps x (fun s m => dealOf lv s m (.seed x.U)) cnt key (fun φ => 2000 + 40 * φ.cell) c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
  · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
    dsimp only; rw [dealOf_eq]
    refine Ex.mono (ex_bind inferInstance fun _ => inferInstance) ?_ (by omega)
    exact maybe_mono fun _ _ => tight
  · exact Sized.out.trans (by decide +kernel)
theorem kem_made (x : Caps) : Made 400 fun c => ∀ lv [Level lv], Helps x (kemOf lv) cnt (both (sized 12546) (sized 25346))
    (fun φ => 1300 + 40 * φ.cell + φ.μ) c := by
  apply Exists.intro; refine ⟨fun lv L E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
  · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
    simp only [kemOf, if_pos L.le, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    open scoped Rime.Counted.Kem in
    exact Ex.mono inferInstance (maybe_mono fun _ _ e => e.1 ▸ ⟨tight rfl, rfl, (Witness.b_size _).le⟩) (by omega)
  · exact Sized.out.trans (by decide +kernel)
section
variable [Lends E x φ] [Level lv] [h : Ev E v m cnt c n] [h' : Ev E v s (boxAt a j) c' n']
instance : _root_.Cost.Ex E δ (lowPort θ φ) v (dealOf lv s m (.seed x.U)).run (maybe key) (.comp (seed_made x).code (.pair c c'))
    (n + n' + 1 + (2000 + 40 * φ.cell) + 1) := ((seed_made x).spec lv).use h h' fun _ => id
instance : _root_.Cost.Ex E δ (lowPort θ φ) v (kemOf lv s m).run (maybe (both (sized 12546) (sized 25346))) (.comp (kem_made x).code (.pair c c'))
    (n + n' + 1 + (1300 + 40 * φ.cell + φ.μ) + 1) := ((kem_made x).spec lv).use h h' fun _ => id
end
abbrev keyFee (lv : ℕ) (φ : Fees) : ℕ := 2000 + 40 * φ.cell + pick3 lv 1 0 0 * φ.call + pick3 lv 267 0 0 * φ.bit
theorem key_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 700 (Helps x (Keygen.keyOf lv) party (both key key) (keyFee lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
    · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
      simp only [Keygen.keyOf, rootOf, Nat.reduceLeDiff, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [keyFee, pick3_eq]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem si_made (x : Caps) : Made 700 fun c => ∀ lv [Level lv], Helps x (siOf x.dl lv) any (sized 386) (fun φ => 1200 + 40 * φ.cell) c := by
  apply Exists.intro; refine ⟨fun lv L E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g'⟩
    simp only [siOf, if_pos L.le, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    exact Ex.mono inferInstance Sub.out (by omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev pairFee (lv : ℕ) (φ : Fees) : ℕ := 14000 + pick3 lv 0 40 40 * φ.cell + pick3 lv 1 0 0 * φ.call + pick3 lv 13339 0 0 * φ.bit
theorem pairOf_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 700 (Helps x (β := Party x.G × Party x.G × Dig × Party x.G) (fun s y => Keygen.pairOf lv s y.1 y.2.1 y.2.2.1 (number y.2.2.2))
    (both party (both party (both dig party))) dig (pairFee lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
    · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
      simp only [Keygen.pairOf, Nat.reduceLeDiff, ↓reduceIte, pure_bind, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [pairFee, pick3_eq]; omega)
    · exact Sized.out.trans (by decide +kernel)
section
variable [Lends E x φ] [Level lv] [h' : Ev E v s (boxAt a j) c' n']
instance [h : Ev E v i (sized b) c n] : _root_.Cost.Ex E δ (lowPort θ φ) v (Keygen.keyOf lv s i).run (maybe (both key key)) (.comp (Level.code (@key_made x lv)) (.pair c c'))
    (n + n' + 1 + keyFee lv φ + 1) := have := rowed E; (Level.spec (@key_made x lv)).use h h' fun _ g => tight g.1
instance : _root_.Cost.Ex E δ (lowPort θ φ) v (siOf x.dl lv s V).run (maybe (sized 386)) (.comp (si_made x).code (.pair .id c'))
    (1 + n' + 1 + (1200 + 40 * φ.cell) + 1) := ((si_made x).spec lv).use (ev_id (r := any) trivial) h' fun _ => id
instance {o : Party x.G} {b₁ b₂ b₃} [h : Ev E v (i, e, V, o) (both (sized b) (both (sized b₁) (both (sized b₂) (sized b₃)))) c n] :
    _root_.Cost.Ex E δ (lowPort θ φ) v (Keygen.pairOf lv s i e V (number o)).run (maybe dig) (.comp (Level.code (@pairOf_made x lv)) (.pair c c')) (n + n' + 1 + pairFee lv φ + 1) :=
  have := rowed E; (Level.spec (@pairOf_made x lv)).use h h' fun _ g => ⟨tight g.1.1, tight g.2.1.1, tight g.2.2.1.1, tight g.2.2.2.1⟩
end

theorem pairKey_made (x : Caps) : Made 1000 (Helps x (fun s y => pairKeyOf 3 s y.1 y.2) (both party party) key fun φ => 16000 + 3 * φ.call + 14385 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
  · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
    simp only [pairKeyOf, Nat.reduceLeDiff, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    refine Ex.mono (ex_bind inferInstance fun z => ex_bind inferInstance fun p => inferInstance) Sub.out (by simp only [pairFee, pick3_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] {b'} [h : Ev E v (i, e) (both (sized b) (sized b')) c n] [h' : Ev E v s (boxAt a j) c' n'] :
    _root_.Cost.Ex E δ (lowPort θ φ) v (pairKeyOf 3 s i e).run (maybe key) (.comp (pairKey_made x).code (.pair c c'))
                  (n + n' + 1 + (16000 + 3 * φ.call + 14385 * φ.bit) + 1) := have := rowed E; (pairKey_made x).spec.use h h' fun _ g => ⟨tight g.1.1, tight g.2.1⟩
abbrev kidFee (lv : ℕ) (φ : Fees) : ℕ :=
  pick3 lv 12000 5000 5000 + pick3 lv 40 1 1 * φ.cell + pick3 lv 2 1 1 * φ.call + pick3 lv 790 523 523 * φ.bit + pick3 lv 1 0 0 * φ.ψ
theorem kid_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 5000 (Helps x (kidOf lv) party dig (kidFee lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y u t g g' => ?_, ?_⟩
    · have := rowed E; have : Has _ y u := ⟨g⟩; have : Has _ s t := ⟨g'⟩
      simp only [kidOf, ownF, Nat.reduceLeDiff, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans, Use.Ans, use_id]
      exact Ex.mono inferInstance Sub.out (by simp only [kidFee, keyFee, blockSteps, pick3_eq]; omega)
    · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] [Level lv] [h : Ev E v i (sized b) c n] [h' : Ev E v s (boxAt a j) c' n'] : _root_.Cost.Ex E δ (lowPort θ φ) v (kidOf lv s i).run (maybe dig)
    (.comp (Level.code (@kid_made x lv)) (.pair c c')) (n + n' + 1 + kidFee lv φ + 1) := have := rowed E; (Level.spec (@kid_made x lv)).use h h' fun _ g => tight g.1
end Rime.Counted.KeyBox
