-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgHot`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgNum
open Cost Moulin Moulin.Proof.Nonce
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

theorem good_made : Made 6000 fun c => ∀ E (z : Held (_root_.Cost.both (upto 64) (lower 65 fp))),
    Lifted E z.w (revealBits z.a.1 z.a.2) (capped 64 fp) c (2 ^ 18) 64 :=
  ⟨_, fun E z => Lifted.le (Lifted.bind (Lifted.tell (M := 64) (m := 100) (by omega) Ev.want fun i _ => by
      simp only [List.map_nil]
      exact Ev.le (Ev.as (inferInstance : Ev E _ (([] : List (Fp × Fp)), z.a.2 i.a) _ _ _) (Sub.out _)) (by decide +kernel))
    fun y => Lifted.bind (f := fun _ => pure y.a) (Lifted.need Ev.wantCode) fun _ => Lifted.done Ev.want) (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem Lifted.good {x : ℕ → Fp} (hn : Ev E v n (upto 64) c m) (h : ∀ i : Held (upto 65), Ev E (pair v i.w) (x i.a) fp c' m') :
    Lifted E v (revealBits n x) (capped 64 fp) (.comp good_made.code (.pair (.comp (.pair c (fill (.num 65) c')) .fst) .snd))
          (m + 65 * m' + 2 ^ 19) 64 :=
  le (call (hn.two (ev_lower (ev_fixed 65) fun i _ => h i)) fun _ ⟨a, b, e, g, g'⟩ => by
    subst e; exact good_made.spec E ⟨(n, x), pair a b, g, g'⟩) (by rw [show Nat.size 65 = 7 by decide +kernel]; omega) le_rfl

def joinOn (A : List (ℕ × ℕ)) (C : List (Option ℕ)) (x : ℕ → Fp) : Program Fp (ℕ → Fp) :=
  mulShared A.length (fun i => x (A.getD i (0, 0)).1) (fun i => x (A.getD i (0, 0)).2) >>= fun p =>
    pure fun i => (C.getD i none).elim (x i) p
def pairsOf (stage : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let part (a : ℕ) := (List.range 128).filter fun x => 0 < x ∧ x &&& a = x
  stage.flatMap fun s => (part s.1).product (part s.2)
def placesOf (stage : List (ℕ × ℕ)) : List (Option ℕ) :=
  (List.range 128).map fun x => (pairsOf stage).findIdx? fun s => s.1 ||| s.2 = x
def Narrowed (A : List (ℕ × ℕ)) : Prop := A.length ≤ 105 ∧ ∀ s ∈ A, s.1 < 128 ∧ s.2 < 128
scoped instance (A : List (ℕ × ℕ)) : Decidable (Narrowed A) := inferInstanceAs (Decidable (_ ∧ _))
theorem join_eq {stage : List (ℕ × ℕ)} (h : Narrowed (pairsOf stage)) (x : ℕ → Fp) :
    monomials stage x = joinOn (lit (pairsOf stage)) (lit (placesOf stage)) x := by
  refine congrArg₂ bind rfl (funext fun p => congrArg pure (funext fun i => congrArg (Option.elim · (x i) p) ?_))
  show (pairsOf stage).findIdx? (fun s => s.1 ||| s.2 = i) = (placesOf stage).getD i none
  by_cases e : i < 128
  · rw [List.getD_eq_getElem _ _ (by simpa [placesOf] using e)]; simp [placesOf]
  · rw [List.getD_eq_default _ _ (by simpa [placesOf] using e), List.findIdx?_eq_none_iff]
    intro s hs
    have := Nat.or_lt_two_pow (n := 7) (h.2 s hs).1 (h.2 s hs).2
    simp; omega
theorem Narrowed.at {A : List (ℕ × ℕ)} (h : Narrowed A) (i : ℕ) : (A.getD i (0, 0)).1 < 128 ∧ (A.getD i (0, 0)).2 < 128 := by
  by_cases e : i < A.length
  · rw [List.getD_eq_getElem _ _ e]; exact h.2 _ (List.getElem_mem e)
  · rw [List.getD_eq_default _ _ (not_lt.1 e)]; exact ⟨by decide, by decide⟩
theorem join_made : Made 8000 fun c => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (sized 2500) (sized 2500)) (lower 128 fp))), Narrowed z.a.1.1 →
    Lifted E z.w (joinOn z.a.1.1 z.a.1.2 z.a.2) (lower 128 fp) c (2 ^ 24) 105 :=
  ⟨_, fun E z h => Lifted.le (Lifted.bind (Lifted.times (M := 105) (by omega) (Ev.upto Ev.wantCode h.1) fun i _ => by
      have h0 : Ev E (pair z.w i.w) (z.a.1.1.getD i.a (0, 0)) (sized 2500) _ _ := Ev.as Ev.wantCode fun _ => sized_le (by decide +kernel)
      have h1 : Ev E (pair z.w i.w) (z.a.2 (z.a.1.1.getD i.a (0, 0)).1) fp _ _ := ev_at (n := 128) Ev.want Ev.wantCode (h.at _).1
      have h2 : Ev E (pair z.w i.w) (z.a.2 (z.a.1.1.getD i.a (0, 0)).2) fp _ _ := ev_at (n := 128) Ev.want Ev.wantCode (h.at _).2
      exact Ev.want) fun p => Lifted.done (ev_lower (ev_fixed 128) fun i l => by
      have h0 : Ev E (pair (pair z.w p.w) i.w) (z.a.1.2.getD i.a none) (sized 2500) _ _ :=
        Ev.as Ev.wantCode fun _ => sized_le (by decide +kernel)
      have h1 : Ev E (pair (pair z.w p.w) i.w) (z.a.2 i.a) fp _ _ := ev_at (n := 128) Ev.want Ev.wantCode l
      exact Ev.caseOption (·.elim (z.a.2 i.a) p.a) (h0.as (AsMaybe.out _)) h1 fun y => (Ev.want : Ev E _ (p.a y.a) fp _ _)))
    (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem Lifted.join {x : ℕ → Fp} (stage : List (ℕ × ℕ)) (h : Narrowed (pairsOf stage)) (e : (code (pairsOf stage)).size ≤ 2500)
    (e' : (code (placesOf stage)).size ≤ 2500) (hx : Ev E v x (lower 128 fp) c m) :
    Lifted E v (monomials stage x) (lower 128 fp) (.comp join_made.code (.pair (.comp (.pair
          (.pair (quote (code (pairsOf stage))) (quote (code (placesOf stage)))) c) .fst) .snd)) (m + (2 ^ 24 + 2 ^ 13)) 105 := by
  have h1 : Ev E v (lit (pairsOf stage)) _ _ _ := inferInstance
  have h2 : Ev E v (lit (placesOf stage)) _ _ _ := inferInstance
  rw [join_eq h]
  exact le (call ((h1.two h2).two hx) fun _ ⟨_, b, e₀, ⟨a, a', e₁, g₁, g₂⟩, g⟩ => by
    subst e₀; subst e₁
    exact join_made.spec E ⟨((_, _), x), pair (pair a a') b, ⟨sized_le e g₁, sized_le e' g₂⟩, g⟩ h) (by omega) le_rfl
theorem pop_eq : ∀ (k x : ℕ), pop x k = ∑ i ∈ range k, x / 2 ^ i % 2
  | 0, _ => rfl
  | k + 1, x => by
    rw [pop, pop_eq k, sum_range_succ', pow_zero, Nat.div_one, add_comm]
    simp only [pow_succ', Nat.div_div_eq_div_mul]
theorem bit_and (x y i : ℕ) : (x &&& y) / 2 ^ i % 2 = x / 2 ^ i % 2 * (y / 2 ^ i % 2) := by
  simp only [← Nat.toNat_testBit, Nat.testBit_and]; cases x.testBit i <;> cases y.testBit i <;> rfl
theorem bit_xor (x y i : ℕ) : (x ^^^ y) / 2 ^ i % 2 = (x / 2 ^ i % 2 + y / 2 ^ i % 2) % 2 := by
  simp only [← Nat.toNat_testBit, Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> rfl
theorem and_eq {s j : ℕ} (hj : j < 128) : s &&& j = j ↔ ∀ i < 7, j / 2 ^ i % 2 ≤ s / 2 ^ i % 2 := by
  simp only [← Nat.toNat_testBit]
  refine ⟨fun e i _ => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  · rw [← e, Nat.testBit_and]; cases s.testBit i <;> cases j.testBit i <;> decide
  · rw [Nat.testBit_and]
    by_cases l : i < 7
    · have := h i l; revert this; cases s.testBit i <;> cases j.testBit i <;> decide
    · rw [Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 l) : 2 ^ 7 ≤ 2 ^ i)), Bool.and_false]
theorem sign_smul (n : ℕ) (x : Fp) : (-1 : Fp) ^ n • x = if n % 2 = 0 then x else -x := by
  rw [neg_one_pow_eq_pow_mod_two]; rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
theorem spread_made : Made 4000 fun c => ∀ E (z : Held (lower 128 fp)),
    Ev E z.w (fun j => ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 • z.a s) (capped 128 fp) c (2 ^ 27 + 2 ^ 24) :=
  ⟨_, fun E z => Ev.le (ev_capped (ev_fixed 128) (fun j l => by
      simp only [and_eq l, pop_eq, bit_xor, sum_filter, sign_smul]
      exact ev_sum (r := fp) (ev_fixed 128) fun s l' => by
        have h1 : Ev E (pair (pair z.w j.w) s.w) (z.a s.a) fp _ _ := ev_at (n := 128) Ev.want Ev.wantCode l'
        exact ev_fp Ev.wantCode) fun j l => sum_eq_zero fun s h => by
      have := mem_filter.1 h; have := mem_range.1 this.1; have := @Nat.and_le_left s j; omega) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem hot_made : Made (2 ^ 15) fun c => ∀ E (z : Held digits),
    Lifted E z.w (Num.oneHot ⟨z.a.1, z.a.2.1, z.a.2.2⟩) (capped 128 fp) c (2 ^ 27 + 2 ^ 26) 210 :=
  ⟨_, fun E z => Lifted.le (Lifted.bind (Lifted.bind (Lifted.join _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (ev_lower (ev_fixed 128) fun s l => by
        have e := (by decide +kernel : ∀ s < 128, Nat.log2 s = Nat.size s - 1) s.a l
        have : s.a.size ≤ 7 := Nat.size_le.2 l
        have h0 : Ev E (pair z.w s.w) s.a.size _ _ _ := Ev.bits Ev.wantCode
        have h1 : Ev E (pair z.w s.w) (z.a.2.1 (37 + (s.a.size - 1))) fp _ _ := ev_at (n := 46) Ev.want Ev.wantCode (by omega)
        dsimp only; rw [e]; exact ev_fp Ev.wantCode)) fun a => Lifted.join _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (ev_snd a.ok))
      fun b => Lifted.done (Ev.comp (ev_snd b.ok) fun w e => spread_made.spec E ⟨_, w, e⟩)) (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem Lifted.hot {x : Num Fp} (h : Ev E v x number c m) :
    Lifted E v x.oneHot (capped 128 fp) (.comp hot_made.code (.pair (.comp c .fst) .snd)) (m + (2 ^ 27 + 2 ^ 26) + 5) 210 :=
  call h fun w e => hot_made.spec E ⟨_, w, e⟩
end MoulinMajority.Adaptive.Code.Replay
