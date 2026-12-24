-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateGate`.
import Moulin.Counted.MathPad
import MoulinMajority.Adaptive.Counted.Proof.Code.LateTry
import MoulinMajority.Counted.Proof.Programs.AlgMaj
open Common Cost Shared.Gauss Moulin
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
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

scoped instance {p : Pick} [h : Ev E v p pick c m] : Ev E v p.c chal (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, e, _, g⟩ => e ▸ g
theorem digits_made : Made (2 ^ 12) fun c => ∀ E (x : Vec 6 Fq) w, table fq x w → Ev E w (enc' 14 x) (table (sized 15)) c (2 ^ 24) :=
  ⟨_, fun E x w h => by
    refine Ev.as ((enc_math 14 (hb := ⟨by decide⟩)).spec E x w (Sub.out _ _ h)) ?_
    exact fun _ u i => ⟨(u i).1, (u i).1 ▸ size_le_of_lt (d := 14) (ZMod.val_lt _)⟩, Sized.out⟩
theorem tilde_made : Made (2 ^ 13) fun c => ∀ E (l : List ℕ) (x : Vals) (y : ℕ → Vec 6 Fq) w,
    _root_.Cost.both tried (_root_.Cost.both vals (_root_.Cost.both (table (table fq)) any)) (l, x, y, ()) w →
    Ev E w (fun τ => (l.idxOf? τ).map fun n => enc' 14 fun k => (x (1536 * n + k)).2 + y τ k) (table (maybe (table (sized 15)))) c (2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun E l x y  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · apply ev_table (N := 32) (n := 32) Ev.want
      · intro j _
        apply Ev.caseOption (fun o : Option ℕ => o.map fun n => enc' 14 fun k => (x (1536 * n + k)).2 + y j.a k) (r := upto 32) Ev.want evNone
        intro n
        apply evHave (x := fun k : Fin (6 * 256) => (x (1536 * n.a + k)).2 + y j.a k) (tight (n := 24) Tab.out); intro _
        apply evHave (calls (digits_made.spec E fun k => (x (1536 * n.a + k)).2 + y j.a k)); intro g
        exact g.tag 1 fun _ u => ⟨rfl, u⟩
      · intro j e
        rw [idxOf?_eq, if_neg fun g => absurd (tried_lt h.1 j g) (by omega)]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem challenges_made : Made (2 ^ 10) fun c => ∀ E (x : ℕ → Option Pick), (∀ τ, 32 ≤ τ → x τ = none) → ∀ w,
    _root_.Cost.both (table (maybe pick)) any (x, ()) w →
    Ev E w (fun τ => (x τ).map (·.c)) (fits (2 ^ 24) (table (maybe chal))) c (2 ^ 14) := by
  apply Exists.intro
  refine ⟨fun E x e0 w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · apply ev_tries
      · exact fun _ => Ev.want
      · intro j e; rw [e0 j e]; rfl
      · decide
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem live_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : ℕ → Option Chal) w,
    _root_.Cost.both tried (_root_.Cost.both chals any) (l, x, ()) w →
    Ev E w (l.filter (x · ≠ none)) tried c (2 ^ 14) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem gated_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : Vals) w,
    _root_.Cost.both tried (_root_.Cost.both vals any) (l, x, ()) w →
    Ev E w (fun τ => (l.idxOf? τ).map fun n => (x n).1) (fits (2 ^ 24) (table (maybe fp))) c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply ev_tries
      · exact fun _ => Ev.want
      · intro j e; rw [idxOf?_eq, if_neg fun g => absurd (tried_lt h.1 j g) (by omega)]; rfl
      · decide
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem kept_made : Made (2 ^ 10) fun c => ∀ E (l : List ℕ) (x : Vals) w,
    _root_.Cost.both tried (_root_.Cost.both vals any) (l, x, ()) w →
    Ev E w (l.filter fun τ => (x (l.idxOf τ)).1 = 1) tried c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E l x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
scoped instance {r : Row} {x : Fp} [h : Ev E v (r, x, j, ()) (_root_.Cost.both row (_root_.Cost.both (sized a) (_root_.Cost.both (upto 120) any))) c m] :
    Ev E v (Admitted r x j) (sized 2) (.comp admitted_made.code c) (m + 2 ^ 17 + 1) := calls (admitted_made.spec E r x j)
theorem accs_made : Made (2 ^ 13) fun c => ∀ E (r : Row) (x : ℕ → Option Fp) (o : OutputShares) w,
    _root_.Cost.both row (_root_.Cost.both (table (maybe fp)) (_root_.Cost.both keep any)) (r, x, o, ()) w →
    Ev E w (fun τ => ∑ j ∈ range 120 with Admitted r ((x τ).getD 0) j, (o (.noise τ) (1 + j)).1) (lower 32 fp) c (2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E r x o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · exact ev_low32 fun _ => ev_fp Ev.wantCode
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
scoped instance {x : ℕ → Fp} {s} [h : Ev E v (x, j, n, ()) s c m] [_root_.Cost.Sub s (_root_.Cost.both cellsP (_root_.Cost.both (sized 5) (_root_.Cost.both (sized 10) any)))] :
    Ev E v (slot x j n) fp (.comp slot_made.code c) (m + (6 * 2 ^ 20 + 16) + 1) := calls (slot_made.spec E x j n)
theorem slotT_made : Made (2 ^ 12) fun c => ∀ E (x : Vals) (b k : ℕ) w,
    _root_.Cost.both cellsT (_root_.Cost.both (sized 5) (_root_.Cost.both (sized 10) any)) (x, b, k, ()) w →
    Ev E w (slot (fun g => (x g).1) b k) fp c (6 * 2 ^ 20 + 2 ^ 16) := by
  apply Exists.intro
  refine ⟨fun E x b k  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · rw [show slot (fun g => (x g).1) b k = slot (fun i => (x (256 * b + i)).1) 0 k by simp [slot]]
      exact ((ev_lower (f := fun i => (x (256 * b + i)).1) (r := fp) (ev_upto (N := 256) (by decide)) fun _ _ => Ev.want).two
        (Ev.want (e := ((0 : ℕ), k)) (r := _root_.Cost.both (sized 1) (sized 10)))).comp (by
        rintro _ ⟨u, u', rfl, p, p'⟩
        exact slotAt_made.spec E 256 ⟨(_, 0, k), pair u u', p, sized_le (by decide) p'.1, sized_le (by decide) p'.2⟩ le_rfl)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
scoped instance {x : Vals} {s} [h : Ev E v (x, j, n, ()) s c m] [_root_.Cost.Sub s (_root_.Cost.both cellsT (_root_.Cost.both (sized 5) (_root_.Cost.both (sized 10) any)))] :
    Ev E v (slot (fun g => (x g).1) j n) fp (.comp slotT_made.code c) (m + (6 * 2 ^ 20 + 2 ^ 16) + 1) := calls (slotT_made.spec E x j n)
def gvAt (r : Row) (d x : ℕ → Fp) (y : Chal) (nx u coin key : Vals) : Fp :=
  ∑ k ∈ range 256, -12 * (256 : Fp)⁻¹ * slot x 0 (255 - k) * ((u k).1 +
      ∑ b ∈ range 11, (if b < 5 then (r.sc1 : Fp) else r.sc2) * slot d b (255 - k) * slot (fun g => (nx g).1) b k) +
    ∑ k ∈ range 128, (-12 * (if k = 0 then 1 else 2) * nth y k : ℤ) * (key (2816 + k)).1 + (coin 0).1
theorem gvPoint_eq (t : Task G) (d : ℕ → Fp) (x : Chal) (τ : ℕ) (o : OutputShares) : testShare t d x τ o =
    gvAt t.row d (nth fun j => (x j : Fp)) (Shared.Gauss.times x (conj x)) (o (.nonce τ)) (o (.cross τ)) (o (.noise τ)) (o .key) := rfl
theorem gvAt_made : Made (2 ^ 15) fun c => ∀ E (r : Row) (d x : ℕ → Fp) (y : ℕ → Fp) (nx u coin key : Vals) w,
    _root_.Cost.both row (_root_.Cost.both cellsP (_root_.Cost.both cellsP (_root_.Cost.both cellsP (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both cellsT any))))))) (r, d, x, y, nx, u, coin, key, ()) w →
    Ev E w (∑ k ∈ range 256, -12 * (256 : Fp)⁻¹ * slot x 0 (255 - k) * ((u k).1 +
      ∑ b ∈ range 11, (if b < 5 then (r.sc1 : Fp) else r.sc2) * slot d b (255 - k) * slot (fun g => (nx g).1) b k) +
    ∑ k ∈ range 128, -12 * (if k = 0 then 1 else 2) * y k * (key (2816 + k)).1 + (coin 0).1) fp c (9 * 2 ^ 32) := by
  apply Exists.intro
  refine ⟨fun E r d x y nx u coin key  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; have h7 := var 7 h.2.2.2.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    apply Ev.le
    · exact ev_fp Ev.wantCode
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem gvAt_eq (r : Row) (d x : ℕ → Fp) (y : Chal) (nx u coin key : Vals) : gvAt r d x y nx u coin key =
    ∑ k ∈ range 256, -12 * (256 : Fp)⁻¹ * slot x 0 (255 - k) * ((u k).1 +
      ∑ b ∈ range 11, (if b < 5 then (r.sc1 : Fp) else r.sc2) * slot d b (255 - k) * slot (fun g => (nx g).1) b k) +
    ∑ k ∈ range 128, -12 * (if k = 0 then 1 else 2) * nth (fun j => (y j : Fp)) k * (key (2816 + k)).1 + (coin 0).1 := by
  unfold gvAt
  refine congrArg (· + _) (congrArg (_ + ·) (sum_congr rfl fun k l => ?_))
  have : k < 256 := by have := mem_range.1 l; omega
  simp only [nth, dif_pos this]; split_ifs <;> push_cast <;> ring
theorem lifted_made : Made (2 ^ 10) fun c => ∀ E (x : Chal) w, table (sized 24) x w → Ev E w (nth fun j => (x j : Fp)) cellsP c (2 ^ 22) :=
  ⟨_, fun E x w h => by
    have : Has _ x w := ⟨h⟩
    exact (ev_table (N := 256) (n := 256) Ev.want (fun _ _ => ev_fp Ev.wantCode) fun i e => by
      rw [nth, dif_neg (by omega)]; exact Blank.out).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gvs_made : Made (2 ^ 16) fun c => ∀ E (G : Setup) (t : Task G) (d : ℕ → Fp) (x : ℕ → Option Chal) (o : OutputShares) w,
    _root_.Cost.both row (_root_.Cost.both cellsP (_root_.Cost.both chals (_root_.Cost.both keep any))) (t.row, d, x, o, ()) w →
    Ev E w (fun τ => testShare t d ((x τ).getD 0) τ o) (lower 32 fp) c (10 * 2 ^ 37) := by
  apply Exists.intro
  refine ⟨fun E G t d x o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    simp only [gvPoint_eq, gvAt_eq]
    generalize t.row = r at h0
    apply Ev.le
    · apply ev_low32; intro j
      apply Ev.keep (calls (chosen_made.spec E x j.a)); intro u p
      generalize (x j.a).getD 0 = y at p
      have : Has _ y u := ⟨p⟩
      apply evHave (calls (square_made.spec E y)); intro _
      apply evHave (calls (lifted_made.spec E y)); intro _
      apply evHave (calls (lifted_made.spec E (Shared.Gauss.times y (conj y)))); intro _
      exact calls (gvAt_made.spec E _ _ _ _ _ _ _ _)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
