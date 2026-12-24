import Rime.Counted.Proof.KeyBox.Fee
import Rime.Counted.Proof.KeyBox.Image
import Rime.Counted.Proof.KeyBox.Keys
import Rime.Counted.Proof.Library.Run.Loop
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
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

def padded : _root_.Cost.Rep (Dig × List Rime.Wide) := fun r w => both dig (many wides 10) r w ∧ r.2.length = (dealtBy (G := x.G) x.dl).length
def certifiedBy (lv : ℕ) (s : Box' x.T) (V : Dig) (l : List (Vec 6 Fq)) : Act x.T (Dig × List Rime.Wide) :=
  (if 9 ≤ lv then (fun r => (r.1, List.ofFn r.2)) <$> up (sample (unif (Dig × (Fin (dealtBy (G := x.G) x.dl).length → Rime.Wide))))
      else siOf (T := x.T) x.dl lv s V >>= fun y => up (base (.h (.image V x.dl y))) >>= fun r =>
        pure (r.1, List.zipWith Wide.xor (l.map Wide.of) (List.ofFn r.2)))
theorem mix_made : Made 1500 fun c => ∀ E (l y : List Rime.Wide) u w, many wides 10 l u → many wides 10 y w →
    Ev E (pair u w) (List.zipWith Wide.xor l y) (many wides 10) c 123000000 := by
  apply Exists.intro; refine ⟨fun E l y u w h g => ?_, ?_⟩
  · have : Has _ l u := ⟨h⟩; have : Has _ y w := ⟨g⟩
    exact (Ev.want : Ev _ _ (List.zipWith Wide.xor l y) (many wides 10) _ _).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev certifiedFee (lv : ℕ) (φ : Fees) : ℕ :=
  pick3 lv 124000000 6000000 6000000 + pick3 lv 40 0 0 * φ.cell + pick3 lv 1 0 0 * φ.big + pick3 lv 915 0 0 * φ.bit
theorem certified_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 3000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) (V : Dig)
    (l : List (Vec 6 Fq)) u w t, dig V u → many six 10 l w → l.length = (dealtBy (G := x.G) x.dl).length → boxAt a j s t →
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair u w) t) (certifiedBy lv s V l).run (maybe (padded (x := x))) c (certifiedFee lv φ) := by
  rcases h.out with rfl | rfl | rfl
  · apply Exists.intro; refine ⟨fun E φ _ θ δ a j s V l u w t h h' e g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has _ V u := ⟨h⟩
      have : Has (many wides 10) (l.map Wide.of) w := ⟨by rw [(code_of_many h').1, ← code_map_of]; exact many_tight (by simpa using h'.1)⟩
      have e' : (l.map Wide.of).length = (dealtBy (G := x.G) x.dl).length := by simpa using e
      simp only [certifiedBy, Nat.reduceLeDiff, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      generalize l.map Wide.of = l' at *
      exact (ex_bind inferInstance fun y => by exact ex_bind inferInstance fun r => by exact ex_pure (r := padded (x := x)) ((ev_both (y := r.a.1) inferInstance
        (((inferInstance : Ev _ _ l' _ _ _).two (show Ev E _ (List.ofFn r.a.2) (many wides 10) (.comp .snd .snd) 3 from
          ⟨_, _, rfl, r.ok.2.1 ▸ many_tight (by simpa using led_le _), le_rfl⟩)).comp fun _ ⟨_, _, q, p, p'⟩ => q ▸ mix_made.spec E _ _ _ _ p p')).as
        fun _ g => ⟨g, by simp [e']⟩)).mono (fun _ _ => id) (by simp only [certifiedFee, pick3_eq]; omega)
    · exact Sized.out.trans (by decide +kernel)
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s V l u w t h h' e g => ?_, ?_⟩
    · have := rowed E
      have (v : Val) : _root_.Cost.Up E v (dealtBy (G := x.G) x.dl).length 10 (fixed 5 (num (dealtBy (G := x.G) x.dl).length)) 5 := ⟨(ev_fixed _ (ten (led_le _))).upto (led_le _)⟩
      simp only [certifiedBy, Nat.reduceLeDiff, ↓reduceIte]
      exact (Protocol.optMap (h := ex_bind inferInstance fun r => by exact ex_pure (r := padded (x := x)) ((Ev.into (r' := both dig (many wides 10))
        (inferInstance : Ev _ _ (r.a.1, List.ofFn r.a.2) _ _ _)).as fun _ g => ⟨g, List.length_ofFn⟩))).mono (fun _ _ => id)
        (by simp only [certifiedFee, pick3_eq, sizes, wd_eq]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem act_image (V ims) : act (T := x.T) x.U x.dl lv s (.image V ims) = must (s.image = none ∧ ims.length = (dealtBy (G := x.G) x.dl).length) >>= fun _ =>
    got s.piece >>= fun o => got o >>= fun p => got s.seen >>= fun q => once (ims.set ((dealtBy (G := x.G) x.dl).idxOf x.U) (image q.2.2.2 p.2)) fun l =>
      certifiedBy lv s V l >>= fun r => pure (r, { s with image := some (V, l, r) }) := by
  by_cases h : 9 ≤ lv <;> simp only [act, once, certifiedBy, images, h, ↓reduceIte, LawfulMonad.bind_assoc, pure_bind]
theorem set_length {l l' : List α} {i : ℕ} {y : α} (e : l = l'.set i y) (h : l'.length = k) : l.length = k := by rw [e, List.length_set, h]
theorem image_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 52000 (Step x (β := Dig × List (Vec 6 Fq)) (fun s y => act (T := x.T) x.U x.dl lv s (.image y.1 y.2))
    (fun _ y => y.2.length ≤ 10) (fun _ r => r.2.length ≤ 10) (opening lv)) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both dig (many six 10)) z (code z) := ⟨tight rfl, many_tight ok⟩
    simp only [act_image]
    refine ex_cert (r := both dig (many wides 10)) (S := boxAt a j) (ex_must inferInstance fun e => by
      exact ex_bind inferInstance fun o => by
       exact ex_bind inferInstance fun p => by
        exact ex_bind inferInstance fun q => by
         exact ex_once (r' := many six 10) inferInstance fun l e' => by
          exact ex_bind (Ex.from (((inferInstance : Ev _ _ z.1 _ _ _).two (ev_snd l.ok)).two (inferInstance : Ev _ _ s _ _ _)) (by
            rintro _ ⟨_, _, rfl, ⟨_, _, rfl, g₁, g₂⟩, g₃⟩
            exact (certified_made x lv).spec E φ θ δ a j s z.1 l.a _ _ _ g₁ g₂ (set_length e' e.2) g₃)) fun r => by
           exact ex_pure (ev_both (ev_snd r.ok.1) (put_image ((ev_both (y := z.1) inferInstance (ev_both (y := l.a) inferInstance (ev_snd r.ok.1))).as
             fun _ g => ⟨g, set_length e' e.2, r.ok.2⟩) inferInstance))) ?_ fun _ _ e => e.2.1
    rcases h.out with rfl | rfl | rfl <;> simp only [opening, certifiedFee, imageSteps, Price.at, sizes, wd_eq, pick3_eq] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
