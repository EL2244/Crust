-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowPad`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckFit
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckRound
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowLoop
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatSet
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
abbrev Signed := ℕ × (Fin (2 ^ 21) → Twin)
abbrev signed : _root_.Cost.Rep Signed := _root_.Cost.both (sized 3) (table twin)
def termOf {p : ℕ} (e : ℕ) (x : ZMod p) : ℕ := if e = 1 then x.val else if e = 2 then lit p - x.val else 0
theorem termOf_cast {p : ℕ} [NeZero p] (e : ℕ) (x : ZMod p) : (termOf e x : ZMod p) = if e = 1 then x else if e = 2 then -x else 0 := by
  unfold termOf lit; split_ifs <;> simp [Nat.cast_sub (ZMod.val_lt x).le]
def padCell (T : ℕ → Signed) (g n : ℕ) : Twin :=
  ((∑ j ∈ range g, termOf (T j).1 (nth (T j).2 n).1 : ℕ), (∑ j ∈ range g, termOf (T j).1 (nth (T j).2 n).2 : ℕ))
theorem ev_natSum {f : ℕ → ℕ} (hn : Ev E v n (upto N) d j) (hN : N < 2 ^ 13) (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) (sized b) c m) :
    Ev E v (∑ i ∈ range n, f i) (sized (14 + b)) (upToBy d (.num 0) (.comp (.op .add) (.pair .snd (.comp c .fst)))) (N * (m + 2 * b + 62) + (j + 10)) := by
  have hs : N.size ≤ 13 := Nat.size_le.2 hN
  have := wd_eq N
  rw [sum_range]
  refine (evSumNat (f := fun i : Fin n => f i) (hn := ⟨hn⟩) (h := onFin hn.most h)).mono (fun _ => sized_le (by omega)) ?_
  simp only [Nat.add_assoc]; exact sum_le (by omega) (by omega)
theorem padCell_made : Made 800 fun c => ∀ E (T : ℕ → Signed) (g n : ℕ) u₁ u₂ u₃, Has (table signed) T u₁ → Has (upto 256) g u₂ →
    Has (upto (2 ^ 22)) n u₃ → Ev E (pair (pair u₁ u₂) u₃) (padCell T g n) twin c (g * 1030 + 3710) := by
  apply Exists.intro; refine ⟨fun E T g n u₁ u₂ u₃ _ hg _ => ?_, ?_⟩
  · have e := hg.out.2
    have h1 := fun j : Held (upto 256) => Ev.le (n := 416) (hold (fun y : Twin => termOf (T j.a).1 y.1)
      (seekAs E (pair (pair (pair u₁ u₂) u₃) j.w) (nth (T j.a).2 n) twin) fun y => by unfold termOf; exact seekAs E _ _ (sized 45)) (by decide +kernel)
    have h2 := fun j : Held (upto 256) => Ev.le (n := 352) (hold (fun y : Twin => termOf (T j.a).1 y.2)
      (seekAs E (pair (pair (pair u₁ u₂) u₃) j.w) (nth (T j.a).2 n) twin) fun y => by unfold termOf; exact seekAs E _ _ (sized 24)) (by decide +kernel)
    have hn : Ev E (pair (pair u₁ u₂) u₃) g (upto g) (.comp .snd .fst) 3 := ⟨_, 3, rfl, ⟨hg.out.1, le_rfl⟩, le_rfl⟩
    have h3 := fun z : Held (sized 59 : _root_.Cost.Rep ℕ) => Ev.le (n := 2710) (seekAs E z.w (z.a : Fp) fp) (by decide +kernel)
    have h4 := fun z : Held (sized 38 : _root_.Cost.Rep ℕ) => Ev.le (n := 950) (seekAs E z.w (z.a : Fq) fq) (by decide +kernel)
    exact (ev_pair (call1 (f := fun a : ℕ => (a : Fp)) h3 (ev_natSum (f := fun j => termOf (T j).1 (nth (T j).2 n).1) hn (by omega)
        fun j _ => h1 ⟨j.a, j.w, j.ok.1, j.ok.2.trans e⟩))
      (call1 (f := fun a : ℕ => (a : Fq)) h4 (ev_natSum (f := fun j => termOf (T j).1 (nth (T j).2 n).2) hn (by omega)
        fun j _ => h2 ⟨j.a, j.w, j.ok.1, j.ok.2.trans e⟩))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def signedOf (i : Party G) (l : List (Party G)) (keys : Party G → PairStreams × PairStreams) (u : Use) : List Signed :=
  if i ∈ l then l.map fun j => (if j = i then 0 else if i < j then 1 else 2, if i < j then (keys j).1 u else (keys j).2 u) else []
theorem padOver_signed {i : Party G} {l : List (Party G)} (e : l.Nodup) (keys : Party G → PairStreams × PairStreams) (u : Use) (n : ℕ) :
    padOver i l.toFinset keys u n = padCell (fun j => (signedOf i l keys u).getD j 0) (signedOf i l keys u).length n := by
  have h : padCell (fun j => (signedOf i l keys u).getD j 0) (signedOf i l keys u).length n = ((signedOf i l keys u).map fun z =>
      if z.1 = 1 then nth z.2 n else if z.1 = 2 then -nth z.2 n else 0).sum := by
    rw [sum_getD _ 0]
    refine Prod.ext ?_ ?_ <;> simp only [padCell, Nat.cast_sum, termOf_cast, Prod.fst_sum, Prod.snd_sum] <;>
      exact sum_congr rfl fun j _ => by split_ifs <;> rfl
  rw [h, padOver_cell, signedOf]; simp only [List.mem_toFinset]; split_ifs
  · rw [List.sum_toFinset _ e, List.map_map]; congr 2; funext j; simp only [Function.comp]; split_ifs <;> simp_all
  · rfl
theorem padTo_made : Made 2000 fun g => ∀ (G : Setup) E N A (t : Task G) S (i : Party G) keys (u : Use) (n : ℕ) u₀ u₁ u₂ u₃ u₄,
    Has (band t A) S u₀ → Has (sized 257) i u₁ → Has (atSeats t arcs) keys u₂ → Has (sized 11) u u₃ → Has (upto N) n u₄ → A ≤ 256 → N ≤ 2 ^ 22 →
    Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) (padOver i S keys u) (lower n twin) g (N * (A * 1030 + 3900) + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun G E N A t S i keys u n u₀ u₁ u₂ u₃ u₄ hS _ _ _ hn e e' => ?_, ?_⟩
  · obtain ⟨l, nd, rfl, p⟩ := hS.out
    have len : (signedOf i l keys u).length ≤ A := by have := p.1; unfold signedOf; split_ifs <;> simp; omega
    have : Has (many (seatOf t) 256) l u₀ := ⟨p.le (p.1.trans e)⟩
    have h0 := Ev.le (n := 2 ^ 20 - 2 ^ 16) (show Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) (signedOf i l keys u) (many signed 256) _ _ by
      unfold signedOf; exact seekAs E _ _ _) (by decide +kernel)
    have h1 := fun z : Held (many signed 256) => Ev.le (n := 2 ^ 15 + 2 ^ 14) (ev_pair (ev_load (x := 0)
      (ev_snd (E := E) (v := pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) z.ok)) (seekUp E _ z.a.length 256)) (by decide +kernel)
    have : N.size ≤ 23 := Nat.size_le.2 (by omega)
    refine (h0.keep fun w q => (h1 ⟨_, w, q⟩).keep fun w' q' => Ev.le (n := N * (A * 1030 + 3900) + 15) (ev_lower (m := A * 1030 + 3730)
      (⟨_, 5, rfl, hn.out, le_rfl⟩ : Ev E _ n _ (.comp .snd (.comp .fst .fst)) 5) fun k _ => ((use3
        (⟨_, 5, rfl, q'.1, le_rfl⟩ : Ev E _ _ _ (.comp .fst (.comp .snd .fst)) 5) (⟨_, 5, rfl, q'.2, le_rfl⟩ : Ev E _ _ _ (.comp .snd (.comp .snd .fst)) 5)
        (ev_snd (r := upto (2 ^ 22)) ⟨k.ok.1, k.ok.2.trans e'⟩) fun _ _ _ p₁ p₂ p₃ => padCell_made.spec E _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).as
          fun _ g => by rw [padOver_signed nd]; exact g).le (by dsimp only; omega)) (by
      rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl)).le ?_
    exact (show ∀ X, 1 + (2 ^ 20 - 2 ^ 16) + 1 + (1 + (2 ^ 15 + 2 ^ 14) + 1 + (X + 15) + 1) + 1 ≤ X + 2 ^ 20 by intro; omega) _
  · exact Sized.out.trans (by decide +kernel)
theorem ev_padTo {t : Task G} {S : Finset (Party G)} {i : Party G} {keys : Party G → PairStreams × PairStreams} {u : Use} (h₀ : Ev E v S (band t a) c m)
    (h₁ : Ev E v i (sized 257) c₁ m₁) (h₂ : Ev E v keys (atSeats t arcs) c₂ m₂) (h₃ : Ev E v u (sized b) c₃ m₃) (h₄ : Ev E v n (upto N) c₄ m₄)
    (e : a ≤ 256 := by decide) (e' : N ≤ 2 ^ 22 := by decide) : Ev E v (padOver i S keys u) (lower n twin)
      (.comp padTo_made.code (.pair (.pair (.pair (.pair c c₁) c₂) c₃) c₄)) (m + m₁ + 1 + m₂ + m₃ + m₄ + (N * (a * 1030 + 3900) + 2 ^ 20) + 4) :=
  use4 (h₀.two h₁) h₂ h₃ h₄ fun _ _ _ _ ⟨_, _, q, p₀, p₁⟩ p₂ p₃ p₄ => q ▸ padTo_made.spec G E N a t S i keys u n _ _ _ _ _
    ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃.1, p₃.1 ▸ Small.out u⟩ ⟨p₄⟩ e e'
theorem paddedTo_made : Made 8000 fun g => ∀ (G : Setup) E N (x : Ctx G) (a n : ℕ) (f : ℕ → Fp) u₁ u₂ u₃ u₄, Has ctx0 x u₁ →
    Has (upto 63) a u₂ → Has (upto N) n u₃ → Has (lower n fp) f u₄ → N ≤ 2 ^ 21 →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (x.o.padded x.t x.i a n f) vals g (N * 145200 + (2 ^ 29 + 2 ^ 21)) := by
  apply Exists.intro; refine ⟨fun _ E N x a n f u₁ u₂ u₃ u₄ _ _ p _ e => ?_, ?_⟩
  · have h1 := fun (z : Held (_root_.Cost.both twin (lower n twin))) (i : Held (upto (2 ^ 21))) (l : i.a < n) =>
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) (f := f) (r := fp) (x := i.a) Ev.want Ev.wantCode l
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) (f := z.a.2) (r := twin) (x := i.a) Ev.want Ev.wantCode l
      Ev.le (n := 9300) (seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) (z.a.1.1 * f i.a + (z.a.2 i.a).1, (0 : Fq)) twin) (by decide +kernel)
    have h2 := ev_padTo (Ev.le (n := 30) (seek E (pair (pair (pair u₁ u₂) u₃) u₄) x.t.dealers.toFinset).into' (by decide +kernel))
      (Ev.le (n := 30) (seekAs E _ x.i (sized 257)) (by decide +kernel)) (Ev.le (n := 30) (seek E _ x.o.streams) (by decide +kernel))
      (Ev.le (n := 200) (seek E _ (Use.opening (.ofNat 32 a))) (by decide +kernel))
      (⟨_, 3, rfl, p.out, le_rfl⟩ : Ev E _ n _ (.comp .snd .fst) 3) (by decide : 128 ≤ 256) (e.trans (by decide))
    exact Ev.le ((ev_pair (Ev.le (n := 2 ^ 29 + 2 ^ 19) (seekAs E _ (weightIn x.t.dealers.toFinset x.i) twin) (by decide +kernel)) h2).keep fun w q =>
      ev_vals (N := N) (n := n) (⟨_, 5, rfl, p.out, le_rfl⟩ : Ev E _ n _ (.comp .snd (.comp .fst .fst)) 5) (e.trans (by decide))
        (fun i l => (h1 ⟨_, w, q⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans e⟩ l).as fun _ u => by simpa [PartyState.padded, cut, l, ofP] using u)
        fun i l => cut_zero l (Nat.zero_le _)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_paddedTo {x : Ctx G} {f : ℕ → Fp} (h₁ : Ev E v x ctx0 c₁ m₁) (h₂ : Ev E v a (upto 63) c₂ m₂) (h₃ : Ev E v n (upto N) c₃ m₃)
    (h₄ : Ev E v f (lower n fp) c₄ m₄) (e : N ≤ 2 ^ 21 := by decide) : Ev E v (x.o.padded x.t x.i a n f) vals
      (.comp paddedTo_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + (N * 145200 + (2 ^ 29 + 2 ^ 21)) + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => paddedTo_made.spec G E N x a n f _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ e
end MoulinMajority.Adaptive.Code.Early
