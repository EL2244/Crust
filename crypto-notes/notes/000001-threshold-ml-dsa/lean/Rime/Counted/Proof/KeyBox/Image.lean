import Rime.Counted.Proof.Bytes.Stub
import Rime.Counted.Proof.KeyBox.Read
import Rime.Counted.Proof.KeyBox.ReadImage
open Cost Rime.Counted.Protocol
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
variable {Q : Type} {R : Q → Type} {J : Port Q R}
theorem wide_made : Made 300 fun c => ∀ E [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v, _root_.Cost.Ex E δ J v (sample (unif Rime.Wide)) wides c 570000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · exact ((inferInstance : _root_.Cost.Ex E δ J v (sample (unif (Fin (6 * 256) → Fin (2 ^ 23)))) _ _ _).recode fun z => (ev_id z.ok).encoded).mono
      (fun _ _ e => tight e.1) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) [Dice E] {_ : Fintype Rime.Wide} {_ : Nonempty Rime.Wide} : _root_.Cost.Ex E δ J v (sample (unif Rime.Wide)) wides wide_made.code 570000 := by
  convert wide_made.spec E δ Q R J v
def imaged : _root_.Cost.Rep (Dig × List (Vec 6 Fq) × Dig × List Rime.Wide) := fun z w => imageRep z w ∧
  z.2.1.length = (dealtBy (G := x.G) x.dl).length ∧ z.2.2.2.length = (dealtBy (G := x.G) x.dl).length
theorem put_made (x : Caps) : Made 20000 fun c => ∀ E φ [Lends E x φ] a j (s : Box' x.T) z u t, imaged (x := x) z u → boxAt a j s t →
    Ev E (pair u t) { s with image := some z } (boxAt a j) c 162000000 := by
  apply Exists.intro; refine ⟨fun E φ L a j s z u t h g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has _ z u := ⟨h.1⟩
    have A := (inferInstance : Ev E (pair u t) (bared x.dl z) _ _ _).encoded
    have B : Ev E (pair u t) (imageBytes x z) _ _ _ := A.comp fun _ e => e.1 ▸ (Counted.image_made x).spec E L.row z.1 x.dl 0 _
    have C := (inferInstance : Ev E (pair u t) z _ _ _).encoded
    exact (set_image inferInstance (Ev.codes (codeSome (h := C)) (codeSome (h := B))) h.2).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem put_image [Lends E x φ] {z} (h : Ev E v z (imaged (x := x)) c n) (h' : Ev E v s (boxAt a j) c' n') :
    Ev E v { s with image := some z } (boxAt a j) (.comp (put_made x).code (.pair c c')) (n + n' + 1 + 162000000 + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ (put_made x).spec E φ a j s z _ _ g g'

theorem imageAt_made (x : Caps) : Made 3000 fun c => ∀ E φ [Lends E x φ] (l : Listing x.G) (p : Party x.G → List Rime.Wide) (C : PieceSet x.G) u w y,
    sized (2 ^ 21) l u → table (many wides 10) p w → sized 6 C y → Ev E (pair (pair u w) y) (imageAt l p C) (maybe six) c 12700000 := by
  apply Exists.intro; refine ⟨fun E φ L l p C u w y h h' h'' => ?_, ?_⟩
  · have := rowed E; have : Has _ l u := ⟨h⟩; have : Has _ p w := ⟨h'⟩; have : Has _ C y := ⟨h''⟩
    have := hold_le (x := x); have : (hold x).size ≤ 3 := Nat.size_le_size this
    refine Ev.le (Ev.caseOption (r' := maybe six) (fun o : Option (Party x.G) => o.bind fun j => (l j).bind fun o => o.2[(dealtBy j).idxOf C]?.bind fun a =>
      (p j)[(dealtBy j).idxOf C]?.bind fun b => Wide.read (Wide.xor a b)) (inferInstance : Ev _ _ (dealer C) _ _ _) evNone fun j => Ev.beside
        (f := fun k : ℕ => (l j.a).bind fun o => o.2[k]?.bind fun a => (p j.a)[k]?.bind fun b => Wide.read (Wide.xor a b)) (r := upto 15)
        (Ev.into (inferInstance : Ev _ _ ((dealtBy j.a).idxOf C) _ _ _)) fun k => Ev.into inferInstance) ?_
    simp only [sizes, wd_eq]; generalize hold x = k at *; interval_cases k <;> decide +kernel
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] {l : Listing x.G} {p C c'' n''} [h : Ev E v l (sized (2 ^ 21)) c n] [h' : Ev E v p (table (many wides 10)) c' n']
    [h'' : Ev E v C (sized b) c'' n''] : Ev E v (imageAt l p C) (maybe six) (.comp (imageAt_made x).code (.pair (.pair c c') c''))
      (n + n' + 1 + n'' + 1 + 12700000 + 1) :=
  ((h.two h').two h'').comp (by rintro _ ⟨_, _, rfl, ⟨_, _, rfl, e, e'⟩, e''⟩; exact (imageAt_made x).spec E φ l p C _ _ _ e e' (tight e''.1))
theorem unmask_made (x : Caps) : Made 7000 fun c => ∀ E φ [Lends E x φ] (l : Listing x.G) (p : Party x.G → List Rime.Wide) u w,
    sized (2 ^ 21) l u → table (many wides 10) p w → Ev E (pair u w) (unmask l p) (maybe (sized 384021)) c 256000000 := by
  apply Exists.intro; refine ⟨fun E φ L l p u w h h' => ?_, ?_⟩
  · have := rowed E; have : Has _ l u := ⟨h⟩; have : Has _ p w := ⟨h'⟩
    change Ev _ _ (if ∀ C, (imageAt l p C).isSome then some fun C => (imageAt l p C).getD 0 else none) _ _ _
    have T : Ev E (pair u w) (∀ C, (imageAt l p C).isSome) _ _ _ := inferInstance
    have F : Ev E (pair u w) (fun C => (imageAt l p C).getD 0) (bySets six) _ _ := evBySets (h := Ev.into inferInstance)
    exact (T.branch (fun _ => test_zero) (fun q => by rw [if_pos q]; exact F.tag 1 fun _ e => holds_some (tight (Sub.out (r' := exact) _ _ e)))
      fun q => by rw [if_neg q]; exact evNone).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] {l : Listing x.G} {p} [h : Ev E v l (sized (2 ^ 21)) c n] [h' : Ev E v p (table (many wides 10)) c' n'] :
    Ev E v (unmask l p) (maybe (sized 384021)) (.comp (unmask_made x).code (.pair c c')) (n + n' + 1 + 256000000 + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ (unmask_made x).spec E φ l p _ _ g g'

theorem Reading.use [Lends E x φ] [_root_.Cost.Data β] {p : Box' x.T → β → Keygen.Low x.T α} {ok r q d y} (H : Reading x p ok r q d) (h : Ev E v y (sized b) c n)
    (h' : Ev E v s.data (dataAt j) c' n') (o : ok y) : _root_.Cost.Ex E δ (lowPort θ φ) v (p s y) r (.comp d (.pair c c')) (n + n' + 1 + q.at φ + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ g.1 ▸ H E φ θ δ j s y _ o g'
instance [Lends E x φ] [Level lv] {V y} [h : Ev E v (V, y) (sized b) c n] [h' : Ev E v s.data (dataAt j) c' n'] :
    _root_.Cost.Ex E δ (lowPort θ φ) v (Keygen.read (T := x.T) x.U x.dl lv s (.rho V y)) (both key dig) (.comp (Level.code (@rho_made x lv)) (.pair c c'))
                  (n + n' + 1 + (rhoPrice lv).at φ + 1) := (Level.spec (@rho_made x lv)).use h h' trivial
instance [Lends E x φ] [Level lv] {V i y ct} [h : Ev E v (V, i, y) (sized b) c n] [h' : Ev E v s.data (dataAt j) c' n'] [h'' : Ev E v (dealtBy i = []) (sized 2) ct k] :
    _root_.Cost.Ex E δ (lowPort θ φ) v ((fun r => (r.1, List.ofFn r.2)) <$> if dealtBy i = [] then pure 0 else Keygen.read (T := x.T) x.U x.dl lv s (.image V i y))
                  (both dig (many wides 10)) (.ite ct (.pair (word (List.replicate 64 0)) (.num 0)) (.comp (Level.code (@image_made x lv)) (.pair c c')))
                  (k + (n + n' + 1 + (imagePrice lv).at φ + 600) + 1) := by
  have := rowed E
  refine ⟨Sim.test h'' (fun m hm q => ?_) fun m hm q => ?_⟩
  · rw [if_pos q]
    have : Ev E v ((0 : Dig), ([] : List Rime.Wide)) (both dig (many wides 10)) _ _ := Ev.want
    refine (Ex.pure (δ := δ) (J := lowPort θ φ) (h := this.as (e' := ((0 : Dig), List.ofFn (0 : Fin (dealtBy i).length → Rime.Wide))) fun _ e => ?_)).out.mono
      fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩
    rwa [List.ofFn_eq_nil_iff.2 (by rw [q]; rfl)]
  · rw [if_neg q]
    have A : _root_.Cost.Ex E δ (lowPort θ φ) v (Keygen.read (T := x.T) x.U x.dl lv s (.image V i y)) exact _ _ :=
      Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ g.1 ▸ Level.spec (@image_made x lv) E φ θ δ j s (V, i, y) _ trivial g'
    refine A.out.left _ fun r u _ g => ⟨?_, by have := g.2; simp only; omega⟩
    rw [show u.1 = code r from g.1]; exact ⟨tight rfl, many_tight (by simpa using led_le i)⟩
end Rime.Counted.KeyBox
