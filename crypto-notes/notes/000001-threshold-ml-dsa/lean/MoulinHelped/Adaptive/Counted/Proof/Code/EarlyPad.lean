-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyPad`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyView
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
open Common Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {δ ε ζ : Type} {r : _root_.Cost.Rep γ} {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}

theorem use2 {x : α} {y : δ} {e : γ} {r₁ r₂} (h₁ : Ev E v x r₁ c₁ m₁) (h₂ : Ev E v y r₂ c₂ m₂)
    (H : ∀ u₁ u₂, r₁ x u₁ → r₂ y u₂ → Ev E (pair u₁ u₂) e r g k) : Ev E v e r (.comp g (.pair c₁ c₂)) (m₁ + m₂ + k + 2) :=
  ((h₁.two h₂).comp fun _ ⟨_, _, e, p, p'⟩ => e ▸ H _ _ p p').le (by omega)
theorem use3 {x : α} {y : δ} {z : ε} {e : γ} {r₁ r₂ r₃} (h₁ : Ev E v x r₁ c₁ m₁) (h₂ : Ev E v y r₂ c₂ m₂) (h₃ : Ev E v z r₃ c₃ m₃)
    (H : ∀ u₁ u₂ u₃, r₁ x u₁ → r₂ y u₂ → r₃ z u₃ → Ev E (pair (pair u₁ u₂) u₃) e r g k) :
    Ev E v e r (.comp g (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + k + 3) :=
  (use2 (h₁.two h₂) h₃ fun _ _ ⟨_, _, e, p, p'⟩ p'' => e ▸ H _ _ _ p p' p'').le (by omega)
theorem use4 {x : α} {y : δ} {z : ε} {z' : ζ} {e : γ} {r₁ r₂ r₃ r₄} (h₁ : Ev E v x r₁ c₁ m₁) (h₂ : Ev E v y r₂ c₂ m₂)
    (h₃ : Ev E v z r₃ c₃ m₃) (h₄ : Ev E v z' r₄ c₄ m₄)
    (H : ∀ u₁ u₂ u₃ u₄, r₁ x u₁ → r₂ y u₂ → r₃ z u₃ → r₄ z' u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) e r g k) :
    Ev E v e r (.comp g (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + k + 4) :=
  (use3 (h₁.two h₂) h₃ h₄ fun _ _ _ ⟨_, _, e, p, p'⟩ p'' p''' => e ▸ H _ _ _ _ p p' p'' p''').le (by omega)

section
variable {t : Task G} {S : Finset (Party G)} {i i' : Party G} {x : Bool}
theorem weight_made : Made 3600 fun g => ∀ (G : Setup) E (t : Task G) S (a : Party G) (e : ℕ) u₁ u₂ u₃ u₄, Has view t u₁ →
    Has (band t 128) S u₂ → Has (seatOf t) a u₃ → Has (upto 128) e u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (MoulinMajority.weight G.point S a e) twin g (5 * 2 ^ 20) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    rw [MoulinMajority.weight, prod_mul_distrib, prod_inv_distrib, prod_erase_ite, prod_erase_ite]; exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {e : ℕ} [h₃ : Ev E v i (seatOf t) c₃ m₃] [h₁ : Ev E v t view c₁ m₁] [h₂ : Ev E v S (band t a) c₂ m₂] [l' : Le a 128]
    [h₄ : Up E v e N c₄ m₄] [l : Le N 128] : Ev E v (MoulinMajority.weight G.point S i e) twin (.comp weight_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄))
      (m₁ + m₂ + m₃ + m₄ + 5 * 2 ^ 20 + 4) :=
  use4 h₁ h₂ h₃ h₄.ev fun _ _ _ _ p₁ p₂ p₃ p₄ => weight_made.spec G E t S i e _ _ _ _ ⟨p₁⟩ ⟨band_le p₂ l'.out⟩ ⟨p₃⟩ ⟨p₄.1, p₄.2.trans l.out⟩
scoped instance [h : Ev E v (if i ∈ S then MoulinMajority.weight G.point S i 0 else 0) twin c m] : Ev E v (weightIn S i) twin c m := h
theorem padOver_cell (keys : Party G → PairStreams × PairStreams) (u : Use) (n : ℕ) : padOver i S keys u n =
    if i ∈ S then ∑ j ∈ S, if j = i then 0 else if i < j then nth ((keys j).1 u) n else -nth ((keys j).2 u) n else 0 := by
  unfold padOver; split_ifs
  · rw [Finset.sum_apply, sum_erase_ite]; refine sum_congr rfl fun j _ => ?_; split_ifs <;> rfl
  · rfl
theorem padOver_far (keys : Party G → PairStreams × PairStreams) (u : Use) (n : ℕ) (e : 2 ^ 21 ≤ n) : padOver i S keys u n = 0 := by
  simp only [padOver_cell, nth, dif_neg (not_lt.2 e)]; simp
theorem padAt_made : Made 2000 fun g => ∀ (G : Setup) E (t : Task G) S (i : Party G) keys (u : Use) (n : ℕ) u₀ u₁ u₂ u₃ u₄,
    Has (band t 256) S u₀ → Has (sized 257) i u₁ → Has (atSeats t arcs) keys u₂ → Has (sized 11) u u₃ → Has (sized 24) n u₄ →
    Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) (padOver i S keys u n) twin g (2 ^ 22) :=
  ⟨_, fun _ E t S i keys u n u₀ u₁ u₂ u₃ u₄ _ _ _ _ _ => by
    rw [padOver_cell]; exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {keys : Party G → PairStreams × PairStreams} {u : Use} [h₂ : Ev E v keys (atSeats t arcs) c₂ m₂] [h₀ : Ev E v S (band t a) c m]
    [l : Le a 256] [h₁ : Ev E v i (sized 257) c₁ m₁] [h₃ : Ev E v u (sized b) c₃ m₃] [h₄ : Up E v n N c₄ m₄] [l' : Le N (2 ^ 22)] :
    Ev E v (padOver i S keys u n) twin (.comp padAt_made.code (.pair (.pair (.pair (.pair c c₁) c₂) c₃) c₄))
      (m + m₁ + 1 + m₂ + m₃ + m₄ + 2 ^ 22 + 4) :=
  use4 (h₀.two h₁) h₂ h₃ h₄.ev fun _ _ _ _ ⟨_, _, e, p₀, p₁⟩ p₂ p₃ p₄ => e ▸ padAt_made.spec G E t S i keys u n _ _ _ _ _
    ⟨band_le p₀ l.out⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃.1, p₃.1 ▸ Small.out u⟩ ⟨Sub.out (r := upto (2 ^ 22)) _ _ ⟨p₄.1, p₄.2.trans l'.out⟩⟩

theorem padded_made : Made 8000 fun g => ∀ (G : Setup) E (x : Ctx G) (a n : ℕ) (f : ℕ → Fp) u₁ u₂ u₃ u₄, Has ctx0 x u₁ →
    Has (upto 63) a u₂ → Has (upto (2 ^ 21)) n u₃ → Has (lower n fp) f u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (x.o.padded x.t x.i a n f) vals g (2 ^ 44) :=
  by
  apply Exists.intro; refine ⟨fun _ E x a n f u₁ u₂ u₃ u₄ _ _ _ _ => ?_, ?_⟩
  · have h1 := fun (z : Held twin) (i : Held (upto (2 ^ 21))) (l : i.a < n) =>
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) (f := f) (r := fp) (x := i.a) Ev.want Ev.wantCode l
      (seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w)
        (z.a.1 * f i.a + (padOver x.i x.t.dealers.toFinset x.o.streams (.opening (.ofNat 32 a)) i.a).1, (0 : Fq)) twin).as (r' := twin) (e' := cut (n, 0) (z.a • ofP f + padOver x.i x.t.dealers.toFinset x.o.streams
          (.opening (.ofNat 32 a))) i.a) fun _ u => by simpa [cut, l, ofP] using u
    exact Ev.le (hold (p := twin) (fun W : Twin => cut (n, 0)
      (W • ofP f + padOver x.i x.t.dealers.toFinset x.o.streams (.opening (.ofNat 32 a)))) Ev.want fun z =>
      ev_vals (N := 2 ^ 21) (n := n) Ev.want (by decide) (h1 z) fun i l => cut_zero l (Nat.zero_le _)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_padded {x : Ctx G} {f : ℕ → Fp} (h₁ : Ev E v x ctx0 c₁ m₁) (h₂ : Ev E v a (upto 63) c₂ m₂) (h₃ : Ev E v n (upto (2 ^ 21)) c₃ m₃)
    (h₄ : Ev E v f (lower n fp) c₄ m₄) : Ev E v (x.o.padded x.t x.i a n f) vals
      (.comp padded_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + 2 ^ 44 + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => padded_made.spec G E x a n f _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩

theorem seeded_eq : t.seeded x i = (fun l : List (Party G) => (l.drop ((t.dealers.findIdx (· = i) + 1) % l.length) ++
    l.take ((t.dealers.findIdx (· = i) + 1) % l.length)).take (t.degree x + 1)) (if i ∈ t.dealtTo x then t.dealers else t.dealtTo x) := by
  simp only [Task.seeded, List.rotate_eq_drop_append_take_mod, List.idxOf]; congr 5
theorem seeded_nodup (t : Task G) (x : Bool) (i : Party G) : (t.seeded x i).Nodup := by
  refine (List.nodup_rotate.2 ?_).sublist (List.take_sublist ..)
  have := dealers_nodup t
  unfold Task.dealtTo; split_ifs <;> first | exact this | exact sort_nodup ..
theorem seeded_made : Made 3000 fun g => ∀ (G : Setup) E (t : Task G) (x : Bool) (i : Party G) u₁ u₂ u₃, Has view t u₁ → Has (sized 2) x u₂ →
    Has (sized 257) i u₃ → Ev E (pair (pair u₁ u₂) u₃) (t.seeded x i) (many (seatOf t) 256) g (2 ^ 20) :=
  ⟨_, fun _ E t x i u₁ u₂ u₃ _ _ _ => by
    rw [seeded_eq]
    exact Ev.le (hold (p := many (seatOf t) 128) (fun l : List (Party _) => (l.drop ((t.dealers.findIdx (· = i) + 1) % l.length) ++
      l.take ((t.dealers.findIdx (· = i) + 1) % l.length)).take (t.degree x + 1)) Ev.want fun z => Ev.into' inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v t view c₁ m₁] [h₂ : Ev E v x (sized 2) c₂ m₂] [h₃ : Ev E v i (sized 257) c₃ m₃] :
    Ev E v (t.seeded x i) (many (seatOf t) 64) (.comp seeded_made.code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + 2 ^ 20 + 3) :=
  use3 h₁ h₂ h₃ fun _ _ _ p₁ p₂ p₃ => (seeded_made.spec G E t x i _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).as fun _ u => u.le (by
    have : t.degree x ≤ 63 := by cases x; exacts [p₁.degree.1.2, p₁.degree.2.1.2]
    rw [Task.seeded, List.length_take]; omega)
scoped instance [h : Ev E v (t.seeded x i) (many (seatOf t) n) c m] : Ev E v (t.seeded x i).toFinset (band t n) c m :=
  ev_band h (seeded_nodup t x i)
scoped instance [h : Ev E v (i ∈ t.dealers ∧ i' ∈ t.dealtTo x ∧ ¬ i' = i ∧ ¬ i' ∈ t.seeded x i) (sized b) c m] :
    Ev E v (t.Unseeded x i i') (sized b) c m := h
end
end MoulinHelped.Adaptive.Code.Early
