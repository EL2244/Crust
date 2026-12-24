-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateTry`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LatePure
open Common Cost Shared.Gauss
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

abbrev tried : _root_.Cost.Rep (List ℕ) := many (upto 31) 32
theorem tried_lt {l : List ℕ} : ∀ {n w}, many (upto 31) n l w → ∀ τ ∈ l, τ < 32 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro n w h τ e
    obtain ⟨_, _, -, g, g'⟩ := h.split
    rcases List.mem_cons.1 e with rfl | e
    exacts [Nat.lt_succ_of_le g.2, ih g' τ e]
theorem idxOf?_eq (l : List ℕ) (x : ℕ) : l.idxOf? x = if x ∈ l then some (l.idxOf x) else none := by
  split_ifs with e
  · exact List.idxOf?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem e, List.getElem_idxOf _, fun j l' e' => by
      have := List.not_of_lt_findIdx (p := (· == x)) l'; simp_all⟩
  · exact List.idxOf?_eq_none_iff.2 e
scoped instance {l : List ℕ} {x : ℕ} {r} [h : Ev E v (if x ∈ l then some (l.idxOf x) else none) r c m] : Ev E v (l.idxOf? x) r c m :=
  idxOf?_eq l x ▸ h
theorem ev_tries {f : ℕ → γ} {r : _root_.Cost.Rep γ} [t : Narrow' r a] (h : ∀ i : _root_.Cost.Held (upto 32), Ev E (pair v i.w) (f i.a) r c m)
    (h0 : ∀ i, 32 ≤ i → r (f i) (Val.num 0)) (e : 32 * (4 * 7 + a) + 1 ≤ b := by decide) :
    Ev E v f (fits b (table r)) (fill (.num 32) c) (32 * (m + 52) + 17) :=
  ((ev_table_fits (N := 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ (fun i _ => h i) h0).as fun _ u => ⟨u.1, u.2.trans e⟩).le
    (by rw [show Nat.size 32 = 6 by decide])
theorem ev_low32 {f : ℕ → γ} {r : _root_.Cost.Rep γ} (h : ∀ i : _root_.Cost.Held (upto 31), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (lower 32 r) (fill (.num 32) c) (32 * (m + 52) + 17) :=
  (ev_lower (N := 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ fun i e => h ⟨i.a, i.w, i.ok.1, Nat.le_of_lt_succ e⟩).le (by rw [show Nat.size 32 = 6 by decide])
theorem noChal_made : Made (2 ^ 8) fun c => ∀ E w, Ev E w (0 : Chal) (table (sized 5)) c (2 ^ 16) :=
  ⟨_, fun E w => (wider Tab.out).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev chals : _root_.Cost.Rep (ℕ → Option Chal) := table (maybe (table (sized 5)))
theorem chosen_made : Made (2 ^ 10) fun c => ∀ E (x : ℕ → Option Chal) (τ : ℕ) w,
    _root_.Cost.both chals (_root_.Cost.both (sized 8) any) (x, τ, ()) w →
    Ev E w ((x τ).getD 0) (table (sized 5)) c (2 ^ 17) := by
  apply Exists.intro
  refine ⟨fun E x τ  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · have := noChal_made.spec E w
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem rows5_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : ℕ → Vec 5 Fq) w,
    _root_.Cost.both tried (_root_.Cost.both (lower 32 (table fq)) any) (l, x, ()) w →
    Ev E w (ofQ (byAttempt l 1280 fun τ => nth (x τ))) vals c (2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_valsTo most
      · intro j
        unfold byAttempt
        exact ev_cell
      · intro j e
        have : l.length ≤ 32 := h.1.1
        have : l[j / 1280]? = none := List.getElem?_eq_none (by unfold most at e; omega)
        simp only [ofQ, byAttempt, this]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem rows6_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : ℕ → Vec 6 Fq) w,
    _root_.Cost.both tried (_root_.Cost.both (lower 32 (table fq)) any) (l, x, ()) w →
    Ev E w (ofQ (byAttempt l 1536 fun τ => nth (x τ))) vals c (2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_valsTo most
      · intro j
        unfold byAttempt
        exact ev_cell
      · intro j e
        have : l.length ≤ 32 := h.1.1
        have : l[j / 1536]? = none := List.getElem?_eq_none (by unfold most at e; omega)
        simp only [ofQ, byAttempt, this]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem cut_rows (l : List ℕ) (x : ℕ → ℕ → Fq) :
    cut (0, 1536 * l.length) (ofQ (byAttempt l 1536 x)) = ofQ (byAttempt l 1536 x) := funext fun j => by
  simp only [cut, ofQ, Nat.not_lt_zero, if_false]
  split_ifs with e
  · rfl
  · rw [byAttempt, List.getElem?_eq_none (by omega)]; rfl
theorem single_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : ℕ → Moulin.Fp) w,
    _root_.Cost.both tried (_root_.Cost.both (lower 32 fp) any) (l, x, ()) w →
    Ev E w (ofP (byAttempt l 1 fun τ _ => x τ)) vals c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_valsTo 32
      · intro j
        unfold byAttempt
        exact ev_cell
      · intro j e
        have : l.length ≤ 32 := h.1.1
        have : l[j / 1]? = none := List.getElem?_eq_none (by omega)
        simp only [ofP, byAttempt, this]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem images_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : ℕ → Option (Vec 6 Fq)) w,
    _root_.Cost.both tried (_root_.Cost.both (table (maybe vecQ)) any) (l, x, ()) w →
    Ev E w (fun τ => if τ ∈ l then (x τ).getD 0 else 0) (fits (2 ^ 24) (table vecQ)) c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_tries
      · intro j
        have : Ev E (pair w j.w) (0 : Vec 6 Fq) vecQ _ _ := Ev.blank
        exact Ev.want
      · intro j e
        rw [if_neg fun g => absurd (tried_lt h.1 j g) (by omega)]; exact Blank.out
      · decide
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem nonces_made : Made (2 ^ 12) fun c => ∀ E (A : Mat) (o : OutputShares) w,
    _root_.Cost.both mat (_root_.Cost.both keep any) (A, o, ()) w →
    Ev E w (fun τ => imageOf A fun k => (o (.nonce τ) k).2) (lower 32 (table fq)) c (2 ^ 39) := by
  apply Exists.intro
  refine ⟨fun E A o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_low32; intro j
      unfold imageOf both
      exact tight Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem answers_made : Made (2 ^ 13) fun c => ∀ E (x : ℕ → Option Chal) (o : OutputShares) w,
    _root_.Cost.both chals (_root_.Cost.both keep any) (x, o, ()) w →
    Ev E w (fun τ => (fun k => (o (.nonce τ) k).2 + scale ((x τ).getD 0) (fun k => (o .key k).2) k : Vec 5 Fq)) (lower 32 (table fq)) c (2 ^ 37) := by
  apply Exists.intro
  refine ⟨fun E x o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_low32; intro j
      apply evHave (calls (chosen_made.spec E x j.a)); intro _
      apply Ev.keep (x := (scale ((x j.a).getD 0) (fun k => (o .key k).2) : Vec 5 Fq)) inferInstance; intro u p
      generalize (scale ((x j.a).getD 0) (fun k => (o .key k).2) : Vec 5 Fq) = y at p
      have : Has _ y u := ⟨p⟩
      exact tight Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
