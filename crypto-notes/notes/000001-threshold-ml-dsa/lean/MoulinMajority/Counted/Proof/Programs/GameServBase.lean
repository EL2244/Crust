import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.GameTab
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {β π f : ℕ} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

theorem size_place : ∀ (i : ℕ) (w : Val), (place i w).size ≤ w.size
  | 0, num _ => Nat.le_add_left 1 _ | 0, pair a b => by simp only [place, Val.fst, Val.size]; omega
  | i + 1, num _ => (size_place i (num 0)).trans (Nat.le_add_left 1 _)
  | i + 1, pair a b => (size_place i b).trans (by simp only [Val.size]; omega)
section
variable {x : KeyInfo} (h : Ev E v x record c m)
include h
theorem ev_recOf : Ev E v x.keyNo cnt (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.1.1 ▸ cnt_of u.2.2
theorem ev_recHome : Ev E v x.committee (sized (2 ^ 16)) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun w u => ⟨by rw [u.1.1]; rfl, (size_place 2 w).trans u.1.2⟩
theorem ev_recRho : Ev E v x.rho bytes32 (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.1.1 ▸ ⟨rfl, Small.out x.rho⟩
end
theorem recT_made : Made 256 fun g => ∀ E (x : KeyInfo) w, record x w → Ev E w x.t (vec 6) g (2 ^ 18) :=
  ⟨_, fun E x w h => by
    have e : Ev E w x.t (sized (2 ^ 16)) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨by rw [h.1.1]; rfl, by
        have := h.1.2; rw [h.1.1] at this ⊢
        exact (le_pair (le_pair (le_pair (le_pair this).2).2).2).2⟩, le_rfl⟩
    exact (Ev.want (r := vec 6)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem matrix_mat {A : Mat} (h : matrix A w) : mat A w := fun i j l => ⟨(h.1 i j l).1, (h.1 i j l).1 ▸ Small.out _⟩
theorem pk_made : Made (2 ^ 11) fun g => ∀ E (x : KeyInfo) A u w, record x u → mat A w → Ev E (pair u w) (x.pk A) pkey g (2 ^ 24) :=
  ⟨_, fun E x A u w h h' => by
    have f₁ : Ev E (pair u w) x record .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have e := ev_pair (ev_recRho f₁) (ev_pair (ev_snd h') ((f₁.comp (recT_made.spec E x)).comp (high_made.spec E _)))
    exact (e.as (e' := x.pk A) (r' := pkey) fun _ p => p).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem loaded {γ : Type} [Data γ] [Fixed n] {g : Fin n → γ} {r : _root_.Cost.Rep γ} (h : Ev E v g (sized a) c m)
    (h' : ∀ z : Held (sized a : _root_.Cost.Rep γ), Ev E z.w z.a r c' m') :
    Ev E v g (table r) (.comp .snd (upToBy (.num n) (.pair c (.num 0)) (loadRound c')))
      (n * (m' + 2 * n.size + 23 + 2 * n.size + 17) + (m + 1 + 1) + wd n + 9 + 1 + 1) :=
  (h.as fun _ p => listed_of_code p fun _ e => ⟨rfl, e⟩).load (hn := ⟨evFixedUpto⟩) h'
theorem loadMat_made : Made (2 ^ 11) fun g => ∀ E (A : Mat) w, sized (2 ^ 18) A w → Ev E w A matrix g (2 ^ 24) :=
  ⟨_, fun E A w h => by
    have e := loaded (ev_id (E := E) h) fun z => loaded (ev_id z.ok) fun y => loaded (ev_id y.ok) fun x => ev_id x.ok
    exact ((Box.refitBy e fun z => Box.refitBy (ev_id z.ok) fun y => Box.refitBy (r' := fq) (ev_id y.ok) fun x =>
      ev_id (Sub.out _ _ x.ok)).mono (fun _ p => ⟨fun i j => (p.1 i).1 j |>.1, p.2.trans (by decide +kernel)⟩) (by decide +kernel)),
  Sized.out.trans (by decide +kernel)⟩
theorem loadRow_made : Made (2 ^ 8) fun g => ∀ E (z : Held (sized (2 ^ 18) : _root_.Cost.Rep (Vec 5 (Fin 256)))), Ev E z.w z.a (table (sized 9)) g (2 ^ 26) :=
  ⟨_, fun E z => by
    have : Has (sized (8 * (5 * 256) + 2)) z.a z.w := ⟨⟨z.ok.1, z.ok.1 ▸ Small.out _⟩⟩
    have e : Ev E z.w (fun j => asIs (z.a j)) (table (sized _)) _ _ := evTable
    exact e.mono (fun _ q j => ⟨(q j).1, (q j).1 ▸ size_le_of_lt (d := 8) (z.a j).isLt⟩) (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
theorem loadWeights_made : Made (2 ^ 11) fun g => ∀ E (x : Weights) w, sized (2 ^ 18) x w → Ev E w x (table (table (sized 9))) g (2 ^ 32) :=
  ⟨_, fun E x w h => (loaded (ev_id h) (loadRow_made.spec E)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem ex_ora {z : Ora} (h : Ev E v z (sized b) c m) (e : b ≤ big β) :
    _root_.Cost.Ex E δ (oraPort β f) v (call z) (oraReply z) (.comp .ask c) (m + b + f + 1) :=
  Ex.call (h := h) (a := ⟨fun _ p => ⟨⟨by rw [p.1], p.1 ▸ p.2.trans e⟩, p.2, le_rfl⟩⟩)
theorem ex_matrix' {rho : Shared.Gauss.Key} (h : Ev E v rho bytes32 c m) : _root_.Cost.Ex E δ (oraPort β f) v (call (Ora.a rho)) matrix
    (.comp loadMat_made.code (.comp .ask (.pair (.num 1) c))) (m + 2 ^ 25 + f) :=
  ((ex_ora (b := 261) (m := m + 3) ((h.tag 1 fun _ p => ⟨by rw [p.1]; rfl, size_tag le_rfl p.2⟩).le (by simp; omega))
    (by unfold big; omega)).recode fun z => loadMat_made.spec E z.a z.w z.ok).mono (fun _ _ => id) (by omega)
theorem via_ora (B : ℕ) (e : B + 3 ≤ big β) :
    Via E δ (oraPort β f) v hash (Box.hashPort B (B + f + 16)) .id (.comp .ask (.pair (.num 0) .snd)) 1 :=
  Box.via_hash (r := any) (x := ()) (n := B + f + 9) (ev_id trivial) (by omega) fun t _ y g =>
    (ex_ora (b := B + 3) (m := 3) ((ev_snd (r := sized B) ⟨rfl, g⟩).tag 0 fun _ p => ⟨by rw [p.1]; rfl, size_tag zero_le_one p.2⟩) e).mono
      (fun o _ p => ⟨p.1, p.1 ▸ Small.out (α := Out) o⟩) (by omega)
theorem ex_digest {x : PK} {y : Bytes} (h : Ev E v x pkey c m) (h' : Ev E v y (sized β) c' m') : _root_.Cost.Ex E δ (oraPort β f) v
    (Common.digest hash x y) (sized 514) (viaCode (.comp Box.digest_made.code (.pair c c')) .id (.comp .ask (.pair (.num 0) .snd)))
    (m + m' + 2 ^ 30 + 2 ^ 7 * β + 2 * f) :=
  (Box.exDigest (H := via_ora (β + 2 ^ 14) (by unfold big; omega)) (h := h) (h' := h') (l := ⟨le_rfl⟩)).mono (fun _ _ => id) (by omega)
end MoulinMajority.Counted.Programs
