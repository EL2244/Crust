import Rime.Counted.Proof.KeyBox.Fee
import Rime.Counted.Proof.KeyBox.Step
import Rime.Counted.Proof.Signing.Stub
open Cost Rime.Counted.Steering
noncomputable section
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

theorem field_blank (d : Keygen.Data x.G) (h : d.shown = []) (i : ℕ) : field x j i (d.box x.T) (num 0) := by
  unfold field; split <;> simp only [Data.box, h, List.map_nil]
  case h_2 => exact ⟨Blank.out, nofun⟩
  case h_12 => exact ⟨Blank.out, List.nodup_nil, nofun⟩
  case h_18 => exact ⟨Blank.out, List.nodup_nil⟩
  case h_22 => exact ⟨rfl, by decide⟩
  case h_23 => exact ⟨rfl, by decide⟩
  all_goals exact Blank.out
abbrev fresh (y : Key × Dig × Mat) : Box' x.T := (⟨y.1, y.2.1, y.2.2, none, none, [], none, none⟩ : Keygen.Data x.G).box x.T
abbrev freshCode (c : Code) : Code :=
  .pair (.pair c (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.num 0)))))))) (.num 0)
theorem ev_fresh {y : Key × Dig × Mat} (h : Ev E v y (sized b) c n) : Ev E v (fresh y : Box' x.T) (boxAt (num 0) 0) (freshCode c) (n + 20) := by
  obtain ⟨_, m, e, ⟨rfl, -⟩, l⟩ := h.out
  refine ⟨pair (Library.Programs.tuple [code y, num 0, num 0, num 0, num 0, num 0, num 0]) (num 0), m + 13 + 1 + 1 + 1, ?_,
    ⟨⟨⟨num 0, rfl, ⟨.empty rfl rfl, fun _ => get_zero _⟩, Nat.zero_le _, nofun⟩, Library.Tables.Since.refl .., le_rfl⟩,
      fun i => by rw [show (pair _ (num 0)).snd = num 0 from rfl, get_zero]; exact field_blank _ rfl i⟩, by omega⟩
  change Prog.bind (Prog.bind (run E c v) _) _ = _
  rw [e]; rfl
theorem matDraw_made : Made 800 fun c => ∀ E [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v, _root_.Cost.Ex E δ J v (sample (unif Mat)) matrix c 3000000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · exact ((inferInstance : _root_.Cost.Ex E δ J v (sample (unif Mat)) _ _ _).recode fun z => (ev_id z.ok).encoded).mono (fun _ _ e => tight e.1) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem boxFirst_eq : boxFirst x.T = (fun y => ((), fresh y)) <$> sample (unif (Key × Dig × Mat)) := rfl
theorem begin_made (x : Caps) : Made 2000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ v,
    _root_.Cost.Ex E δ (lowPort θ φ) v (boxFirst x.T) (both any (boxAt (num 0) 0)) c (firstPrice.at φ) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ v => ?_, ?_⟩
  · have (v : Val) {_ : Fintype Mat} {_ : Nonempty Mat} : _root_.Cost.Ex E δ (lowPort θ φ) v (sample (unif Mat)) matrix matDraw_made.code 3000000 := by
      convert matDraw_made.spec E δ _ _ (lowPort θ φ) v
    have A : _root_.Cost.Ex E δ (lowPort θ φ) v (sample (unif (Key × Dig × Mat))) (both key (both dig matrix)) _ _ := Ex.mono inferInstance Sub.out le_rfl
    rw [boxFirst_eq]
    exact (ex_map A (r' := both any (boxAt (num 0) 0)) fun y => ev_unit (ev_fresh (ev_snd y.ok).encoded)).mono
      (fun _ _ => id) (by simp only [firstPrice, Price.at, sizes, wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem boxLast_eq (w o) : boxLast w o s = if s.won then pure true else if s.lost then pure false else o.elim (pure false) fun o =>
    s.group.elim (pure false) fun g => verdict x.T w (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2 := by
  unfold boxLast; cases o <;> cases s.group <;> rfl
theorem end_made (x : Caps) : Made 430000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) o w t, j < 2 ^ 290 →
    maybe (strings φ) o w → boxAt a j s t → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t) (boxLast (Model.claim x.weak) o s) (sized 2) c
      (lastPrice.at φ + 354000 * j) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s o w t hj h g => ?_, ?_⟩
  · have : Has _ s t := ⟨g⟩; have : Has _ o w := ⟨h⟩; have : Fact (2 * j < 2 ^ 300) := ⟨by omega⟩
    have : Le 15618 (φ.β + 2 ^ 21) := ⟨by omega⟩; have : Le (φ.β + 600) (φ.β + 2 ^ 21) := ⟨by omega⟩
    have (v : Val) : Via E δ (lowPort θ φ) v (fun y => base (T := x.T) (.f y)) (hashAt (φ.β + 2 ^ 21) (φ.call + 4 * φ.bit + 30) (φ.bit + 1))
        (.num 0) (askAt 0 (.pair (.num 3) .snd)) 1 := via_hash (x := ()) (r := any) ⟨_, _, rfl, trivial, le_rfl⟩ fun t _ y l =>
      have z : (code (.f y : Ora x.T)).size = (code y).size + 4 := by change Nat.size 3 + 1 + _ + 1 = _; simp only [sizes]; omega
      ⟨_, ex_base (y := (.f y : Ora x.T)) (r := exact) (n := 5) (b := (code y).size + 4) ⟨_, _, rfl, rfl, by simp only [sizes]; omega⟩
        (by rintro _ rfl; exact ⟨⟨⟨rfl, z ▸ by omega⟩, nofun, trivial⟩, z.le⟩), by
        change _ + (φ.call + φ.bit * (code (.f y : Ora x.T)).size) + _ + _ ≤ _; rw [z]; ring_nf; omega⟩
    rw [boxLast_eq]
    refine Ex.mono inferInstance Sub.out ?_
    have := L.long.1
    simp only [lastPrice, Price.at, verdictSteps, pointSteps, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
