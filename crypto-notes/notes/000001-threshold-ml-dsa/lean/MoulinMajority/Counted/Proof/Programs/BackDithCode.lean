import Moulin.Counted.BlocksPad
import MoulinMajority.Counted.Proof.Programs.BackDithTab
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin Common Cost.Val MoulinMajority Moulin.Proof
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n t x : ℕ}

theorem Ex.belowUp [C : Dice E] (h : Ev E v a (sized b) c n) : _root_.Cost.Ex E δ J v (sample (below a)) (upto a) (belowCode c) (n + 2 * b + 11) := by
  have H : Ev E v (a - 1) (fun k u => u = pair (num 0) (num k) ∧ k.size < b) (.pair (.num 0) (ap .sub c (.num 1))) _ :=
    ((ev_num 0 1).two (inferInstance : Ev E v (a - 1) (sized b) (ap .sub c (.num 1)) _)).as fun _ ⟨_, _, e, g, g'⟩ =>
      ⟨by rw [e, g.1, g'.1]; rfl, (sized_num.1 g').2⟩
  refine (Ex.drawn (f := b) H Val.nat ?_).mono (fun _ _ => id) (by omega)
  rintro _ ⟨rfl, e⟩
  refine ⟨by rw [(C.below _).1, PMF.map_comp]; rfl, (C.below _).2.trans_le e, fun w hw => ?_⟩
  rw [(C.below _).1] at hw
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ⟨rfl, (Nat.le_of_lt_succ x.isLt).trans (Nat.sub_le a 1)⟩
theorem word_made : Made 200 fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) t u w, edges edge u → upto 312 t w →
    _root_.Cost.Ex E δ J (pair u w) (sample (wordLaw t)) (sized 130) c 3000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J t u w h h' => ?_, ?_⟩
  · have : Has _ edge u := ⟨h⟩; have : Has _ t w := ⟨h'⟩
    apply Ex.mono (hr := fun _ _ => id)
    · apply Ex.mapLaw (Ex.belowUp inferInstance)
      intro y p g
      have e₁ := edge_top (t / 2) (by have := h'.2; omega); have e₂ := edge_top (t / 2 + 1) (by have := h'.2; omega)
      have e₃ : y ≤ edge (t / 2) - edge (t / 2 + 1) := g.2
      have : Has (sized 129) y p := ⟨g.1, g.1 ▸ size_lt.2 (by omega)⟩
      have := half (inferInstance : Ev E (pair (pair u w) p) t (upto 312) _ _)
      exact Ev.tight inferInstance (size_lt.2 (by omega))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
abbrev spot : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (upto 21) (upto top)
theorem row_made : Made 1500 fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) u H L Y s₁ s₂ s₃ w₁ w₂,
    edges edge s₁ → weighs u s₂ → counts H s₃ ∧ (∀ i ≤ L, ways u i = H i) → upto 21 L w₁ → upto top Y w₂ →
    _root_.Cost.Ex E δ J (pair (pair (pair (pair s₁ s₂) s₃) w₁) w₂) (sample (walk (nextWord u) (nextSum u) L (L, Y))) (table (sized 130)) c 4700000 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J u H L Y s₁ s₂ s₃ w₁ w₂ h₁ h₂ h₃ h₄ h₅ => ?_, ?_⟩
  · have : Has _ edge s₁ := ⟨h₁⟩; have : Has _ u s₂ := ⟨h₂⟩; have : Has _ L w₁ := ⟨h₄⟩; have : Has _ Y w₂ := ⟨h₅⟩
    rw [walk_congr _ _ h₃.2]
    have : Has _ H s₃ := ⟨h₃.1⟩
    apply Ex.mono (hr := fun _ _ => id)
    · apply Ex.alike (alike_walk _ _ _ _) (u := .mute _ (mute_walk _ _ _ _))
      apply Ex.walk (S := spot) (N := 21) Ev.want Ev.want
      · intro z
        apply Ex.bindLaw (s := upto 312) inferInstance
        intro t p g
        exact (word_made.spec E δ Q R J t s₁ p h₁ g).after
          (c' := .pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) .snd) (k := 13) rfl
      · intro z y
        unfold nextSum; exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem str_made : Made 2500 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) u H L M B Y s₁ s₂ s₃ w₁ w₂ w₃ w₄,
    edges edge s₁ → weighs u s₂ → counts H s₃ ∧ (∀ i ≤ L, ways u i = H i) → upto 21 L w₁ → upto 384 M w₂ → upto 1920 B w₃ → cells 384 (upto top) Y w₄ →
    16 * (M * L) = 64 * B →
    _root_.Cost.Ex E δ J (pair (pair (pair (pair (pair (pair s₁ s₂) s₃) w₁) w₂) w₃) w₄) (sample (strLaw u L M Y)) stream c (2 ^ 32 + 2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J u H L M B Y s₁ s₂ s₃ w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ h₅ h₆ h₇ e => ?_, ?_⟩
  · have : Has _ L w₁ := ⟨h₄⟩; have : Has _ M w₂ := ⟨h₅⟩; have : Has _ B w₃ := ⟨h₆⟩; have : Has _ Y w₄ := ⟨h₇⟩
    set v := pair (pair (pair (pair (pair (pair s₁ s₂) s₃) w₁) w₂) w₃) w₄ with hv
    have row : ∀ i : Held (sized (wd 384) : _root_.Cost.Rep (Fin M)), _root_.Cost.Ex E δ J (pair v i.w) (sample (walk (nextWord u) (nextSum u) L (L, Y i.a)))
        (table (sized 130)) _ (4700000 + 100) := fun i => by
      have I : Ev E (pair v i.w) i.a.val (upto 384) .snd 1 := ⟨_, _, rfl, ⟨i.ok.1, i.a.isLt.le.trans h₅.2⟩, le_rfl⟩
      have T : Ev E (pair v i.w) () (fun _ w => w = pair (pair (pair s₁ s₂) s₃) w₁) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, rfl, le_rfl⟩
      rw [hv] at *
      obtain ⟨_, j, g₁, ⟨_, p, rfl, rfl, g₂⟩, g₄⟩ := (T.two (Ev.want : Ev E _ (Y i.a) (upto top) _ _)).out
      exact ((row_made.spec E δ Q R J u H L _ s₁ s₂ s₃ w₁ p h₁ h₂ h₃ h₄ g₂).after g₁).mono (fun _ _ => id)
        (by have := g₄.trans (show _ ≤ 90 by decide +kernel); omega)
    rw [hv] at *
    apply Ex.mono (hr := fun _ _ => id)
    · apply Ex.bindLaw (s := table (table (sized 130))) ((Ex.each (h := row)).alike (alike_each _ _))
      intro a p g
      apply Ex.lay evFixedUpto (N := 1920) Ev.want e (by decide)
      intro n hn
      have l : n < 2 ^ 13 := hn.trans_le ((Nat.mul_le_mul h₅.2 h₄.2).trans (by decide))
      have : Has _ a p := ⟨g⟩; have : Has (sized 14) n (num n) := ⟨rfl, size_lt.2 l⟩
      rw [rowsOf, dif_pos (row_at hn)]
      have A : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₁ s₂) s₃) w₁) w₂) w₃) w₄) p) (num n)) (⟨n / L, (row_at hn).1⟩ : Fin M) (sized 14) _ _ :=
        Ev.fin Ev.want rfl
      have B : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₁ s₂) s₃) w₁) w₂) w₃) w₄) p) (num n)) (⟨L - 1 - n % L, (row_at hn).2⟩ : Fin L) (sized 14) _ _ :=
        Ev.fin (Ev.tight Ev.wantCode (size_lt.2 (by have := h₄.2; omega))) rfl
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

theorem aim_made : Made 700 fun c => ∀ (E : Library) a (y : ℤ) (s : ℕ) u w, sized a y u → sized 64 s w →
    Ev E (pair u w) (aim y s) (upto top) c (100 * a + 8000) := by
  apply Exists.intro; refine ⟨fun E a y s u w h h' => ?_, ?_⟩
  · have : Has _ y u := ⟨h⟩; have : Has _ s w := ⟨h'⟩
    have A := (Ev.wantCode : Ev E (pair u w) (if y + s < 0 then top else min (y + s).toNat top) _ _ _)
    refine (A.upto (by split_ifs <;> omega)).le ?_
    rw [show wd top = 64 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {y : ℤ} [h : Ev E v y (sized a) c m] [h' : Ev E v x (sized 64) c' m'] :
    Ev E v (aim y x) (upto top) (.comp aim_made.code (.pair c c')) (m + m' + 1 + (100 * a + 8000) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ aim_made.spec E a y x u w g g'
instance {f : Fin n → ℤ} [Fixed n] [h : Ev E v f (table (sized 70)) c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (nth f x) (sized 70) (.ite (ap .sub (.num n) c') (ap .get c c') (.pair (.num 0) (.num 0)))
      (wd n + m' + 1 + (wd n + b) + 1 + max (m + m' + 1 + 2 * b + 1) 3 + 1) :=
  (inferInstance : Ev E v (n - x) (sized (wd n)) (ap .sub (.num n) c') _).branch (p := x < n)
    (fun _ u => by rw [(sized_num.1 u).1]; simp; omega)
    (fun e => h.op .get h' fun _ _ hu hu' => ⟨by rw [nth, dif_pos e, hu'.1]; exact hu ⟨x, e⟩, Nat.mul_le_mul_left 2 hu'.2⟩)
    fun e => ⟨_, _, rfl, by rw [nth, dif_neg e]; exact ⟨rfl, by decide⟩, le_rfl⟩
instance {d : Pair} {j i : ℕ} [h : Ev E v (if j < 4 then nth d.1 (4 * i + j) else nth d.2 (4 * i + j - 4)) (sized b) c m] :
    Ev E v (goal d j i) (sized b) c m := h
instance (priority := 1100) {j : ℕ} [h : Ev E v a (upto 62) c m] [h' : Ev E v j (upto 8) c' m'] :
    Ev E v (2 * a + j / 4) (upto 126) (ap .add (ap .mul (.num 2) c) (ap .div c' (.num 4))) (m + m' + 100) :=
  ((Ev.wantCode : Ev E v (2 * a + j / 4) (sized _) (ap .add (ap .mul (.num 2) c) (ap .div c' (.num 4))) _).upto (by
    have := h.most; have := h'.most; omega)).le (by
    simp only [show wd 2 = 3 by decide +kernel, show wd 62 = 7 by decide +kernel, show wd 4 = 4 by decide +kernel,
      show wd 8 = 5 by decide +kernel]; omega)
abbrev halves : _root_.Cost.Rep Pair := _root_.Cost.both (table (sized 70)) (table (sized 70))
theorem sums_made : Made 1000 fun c => ∀ (E : Library) d a j i s u w p q, cells 126 (sized 64) shift s → upto 62 a u → halves d w →
    upto 8 j p → upto 384 i q → Ev E (pair (pair (pair (pair s u) w) p) q) (sums d a j i) (upto top) c 16000 := by
  apply Exists.intro; refine ⟨fun E d a j i s u w p q h₁ h₂ h₃ h₄ h₅ => ?_, ?_⟩
  · have : Has _ shift s := ⟨h₁⟩; have : Has _ a u := ⟨h₂⟩; have : Has _ d w := ⟨h₃⟩; have : Has _ j p := ⟨h₄⟩; have : Has _ i q := ⟨h₅⟩
    have A := (Ev.wantCode : Ev E (pair (pair (pair (pair s u) w) p) q) (goal d j i) _ _ _)
    have B := (Ev.want : Ev E (pair (pair (pair (pair s u) w) p) q) (shift (2 * a + j / 4)) (sized 64) _ _)
    unfold sums
    exact Ev.le Ev.want (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {d : Pair} {j i : ℕ} {c₁ c₂ c₃ c₄ c₅ m₁ m₂ m₃ m₄ m₅} [h₁ : Ev E v shift (cells 126 (sized 64)) c₁ m₁] [h₂ : Ev E v a (upto 62) c₂ m₂]
    [h₃ : Ev E v d halves c₃ m₃] [h₄ : Ev E v j (upto 8) c₄ m₄] [h₅ : Ev E v i (upto 384) c₅ m₅] :
    Ev E v (sums d a j i) (upto top) (.comp sums_made.code (.pair (.pair (.pair (.pair c₁ c₂) c₃) c₄) c₅))
      (m₁ + m₂ + 1 + m₃ + 1 + m₄ + 1 + m₅ + 1 + 16000 + 1) :=
  ((((h₁.two h₂).two h₃).two h₄).two h₅).comp fun _ ⟨_, q, e₅, ⟨_, p, e₄, ⟨_, w, e₃, ⟨s, u, e₂, g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩ => by
    subst e₅ e₄ e₃ e₂; exact sums_made.spec E d a j i s u w p q g₁ g₂ g₃ g₄ g₅
theorem odd (h : Ev E v n (upto 126) c m) : Ev E v (n % 2) (sized 8) (ap .low c (.num 1)) (m + 14) :=
  (((h.as (r' := sized 8) fun _ g => ⟨g.1, (upto_sized g).2.trans (by decide +kernel)⟩).low (ev_num 1 2)).as fun _ g => g).le (by omega)
theorem line (h : Ev E v n (upto 126) c m) (x y : ℕ) (hx : x < 2 ^ 11) (hy : y < 2 ^ 11) :
    Ev E v (x + y * (n % 2)) (upto (x + y)) (ap .add (.num x) (ap .mul (.num y) (ap .low c (.num 1)))) (m + 200) :=
  have := odd h; have := ev_num (E := E) (v := v) x 12 (size_lt.2 hx); have := ev_num (E := E) (v := v) y 12 (size_lt.2 hy)
  ((Ev.wantCode : Ev E v (x + y * (n % 2)) (sized _) _ _).upto (by
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e] <;> omega)).le (by omega)
instance [h : Ev E v n (upto 126) c m] : Ev E v (height n) (upto 384) (ap .add (.num 320) (ap .mul (.num 64) (ap .low c (.num 1)))) (m + 200) :=
  line h 320 64 (by decide) (by decide)
theorem eight_made : Made 9000 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) d a s₀ s₁ s₂ s₃ s₄ u w,
    lens len s₀ → edges edge s₁ → cells 126 weighs wt s₂ → cells 126 (sized 64) shift s₃ → cells 126 counts tally s₄ → upto 62 a u →
    halves d w →
    _root_.Cost.Ex E δ J (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) (sample (dithLaw d a)) (table stream) c (2 ^ 35 + 3 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J d a s₀ s₁ s₂ s₃ s₄ u w h₀ h₁ h₂ h₃ h₄ h₅ h₆ => ?_, ?_⟩
  · have : Has _ edge s₁ := ⟨h₁⟩; have : Has _ wt s₂ := ⟨h₂⟩; have : Has _ shift s₃ := ⟨h₃⟩; have : Has _ a u := ⟨h₅⟩
    have : Has _ d w := ⟨h₆⟩; have : Has _ len s₀ := ⟨h₀⟩; have : Has _ tally s₄ := ⟨h₄⟩
    have test : Ev E (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) (Solved d a) (sized 2) _ _ :=
      (evAllBelow (n := 8) (N := 8) (h := fun j => evAllBelow (N := 384) (h := fun i =>
        have A : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w) i.w) (tally (2 * a + j.a / 4)) counts _ _ := Ev.want
        have B : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w) i.w) (len (2 * a + j.a / 4)) (upto 21) _ _ := Ev.want
        have C : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w) i.w) (sums d a j.a i.a) (upto top) _ _ := Ev.want
        have D : Ev E (pair (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w) i.w)
          (tally (2 * a + j.a / 4) (len (2 * a + j.a / 4)) (sums d a j.a i.a) 312) (sized 2858) _ _ := Ev.want
        (Ev.wantCode : Ev E _ (0 < tally (2 * a + j.a / 4) (len (2 * a + j.a / 4)) (sums d a j.a i.a) 312) _ _ _))
        (n := height (2 * a + j.a / 4)) (f := fun i => 0 < tally (2 * a + j.a / 4) (len (2 * a + j.a / 4)) (sums d a j.a i) 312))
        (f := fun j => ∀ i < height (2 * a + j / 4), 0 < tally (2 * a + j / 4) (len (2 * a + j / 4)) (sums d a j i) 312)).test
        (by simp only [Solved, tally_eq _ _ le_rfl])
    have one : ∀ j : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), _root_.Cost.Ex E δ J (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w)
        (sample (strLaw (wt (2 * a + j.a / 4)) (len (2 * a + j.a / 4)) (height (2 * a + j.a / 4)) (sums d a j.a))) stream _
        (2 ^ 32 + 2 ^ 28 + 2 ^ 25) := fun j => by
      have Y : Ev E (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w) (sums d a j.a) (cells 384 (upto top)) _ _ :=
        Ev.cells fun i hi => have : Has (upto 384) i (num i) := ⟨rfl, hi⟩; Ev.want
      have A := area (2 * a + j.a / 4) (by have := h₅.2; omega)
      obtain ⟨_, k, g₁, ⟨_, p₇, rfl, ⟨_, p₆, rfl, ⟨_, p₅, rfl, ⟨_, p₄, rfl, ⟨_, p₃, rfl, ⟨p₁, p₂, rfl, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩, e₇⟩, g₂⟩ :=
        (((((((Ev.want : Ev E _ edge edges _ _).two (Ev.want : Ev E _ (wt (2 * a + j.a / 4)) weighs _ _)).two
          (Ev.want : Ev E _ (tally (2 * a + j.a / 4)) counts _ _)).two (Ev.want : Ev E _ (len (2 * a + j.a / 4)) (upto 21) _ _)).two
          (Ev.want : Ev E _ (height (2 * a + j.a / 4)) (upto 384) _ _)).two
          ((Ev.wantCode (e := height (2 * a + j.a / 4) / 4 * len (2 * a + j.a / 4))).upto A.2)).two Y).out
      exact ((str_made.spec E δ Q R J _ _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ p₆ p₇ e₁ e₂ ⟨e₃, tally_eq _⟩ e₄ e₅ e₆ e₇ A.1).after g₁).mono (fun _ _ => id)
        (by have := g₂.trans (show _ ≤ 2 ^ 24 by decide +kernel); omega)
    have flat : ∀ j : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), _root_.Cost.Ex E δ J (pair (pair (pair (pair (pair (pair (pair s₀ s₁) s₂) s₃) s₄) u) w) j.w)
        (sample (unif Stream)) stream _ _ := fun j => (unif_made.spec E δ Q R J _).mono thin_stream le_rfl
    rw [dithLaw, apply_ite sample]
    exact (Ex.ite (h := test) (h' := (Ex.each (h := one)).alike (alike_each _ _))
      (h'' := (Ex.each (h := flat)).alike (alike_each _ _))).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem dithBack_made : Made 10000 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) y r d t u w,
    dithTabs t → Programs.thin r u → pairs 70 d w →
    _root_.Cost.Ex E δ J (pair t (pair u w)) (sample (Cell.law (.dither y r d))) (fits (2 ^ 34) (table stream)) c (2 ^ 35 + 2 ^ 32) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J y r d t u w h h' h'' => ?_, ?_⟩
  · obtain ⟨f, l, l', rfl, rfl⟩ := h'
    obtain ⟨a, rfl⟩ : ∃ a, f = a + 1 := ⟨f - 1, by omega⟩
    rw [dith_law y (by omega)]
    have s : (a + 1).size ≤ 6 := Nat.size_le.2 (by omega)
    have A := ((eight_made.spec E δ Q R J d a _ _ _ _ _ (num a) w h.1.2.1.1 h.1.1 h.2.1 h.1.2.2.1 h.2.2 ⟨rfl, by omega⟩ h''.1).after
      (v := pair t (pair (num (a + 1)) w)) (c' := .pair (.pair (.pair (.pair (.pair (.pair
        (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd .fst)))
        (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd (.comp .snd .fst))) (ap .sub (.comp .fst .snd) (.num 1)))
        (.comp .snd .snd)) rfl).mono (n' := 2 ^ 35 + 3 * 2 ^ 30 + 100) (r₁ := table stream) (fun _ _ => id) (by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one]; omega)
    apply Ex.mono (hr := fun _ _ => id)
    · apply A.recode
      intro z
      apply Ev.as
      · apply Ev.over (P := fun j p => ∀ e : j < 8, stream (z.a ⟨j, e⟩) p) (K := 8) (a := 1) (b := 2 ^ 30) (B := 8) evFixedUpto
          (c' := .num 0) ⟨_, 1, rfl, ⟨le_rfl, fun j e e' => by omega⟩, le_rfl⟩ (c := .op .get) (m := 10)
        intro j e
        exact ⟨_, _, rfl, ⟨fun _ => z.ok ⟨j, e⟩, (z.ok ⟨j, e⟩).1⟩, Nat.mul_le_mul_left 2 (show j.size + 1 ≤ 5 from size_lt.2 (by omega))⟩
      · exact fun p g => ⟨fun j => g.2 j j.isLt j.isLt, g.1.trans (by decide +kernel)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Back
