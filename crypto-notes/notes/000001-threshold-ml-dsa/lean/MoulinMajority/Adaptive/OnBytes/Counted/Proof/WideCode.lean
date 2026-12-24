import Cost.Proof.StepCase
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WideLaw
/-! # Code that draws four streams for stated wide masks, from the tables that serve dithers -/
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Adaptive.OnBytes.Code.Wide
open Classical Finset Common Cost.Val MoulinMajority MoulinMajority.Counted.Programs.Back
open MoulinMajority.Counted.Programs (twin vals stream fits)
variable {E : Library} {v t : Val} {c : Code} {m : ℕ}

theorem need_made : Made 200 fun c => ∀ (E : Library) x w, twin x w → Ev E w (need x) (upto top) c 10000 :=
  ⟨_, fun E x w h => have : Has _ x w := ⟨h⟩
    Ev.le (Ev.upto (b := _) (by unfold need; infer_instance) ((Nat.mod_lt _ (by decide)).le.trans (by decide))) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {x : Twin} [h : Ev E v x twin c m] : Ev E v (need x) (upto top) (.comp need_made.code c) (m + 10000 + 1) :=
  h.comp (need_made.spec E x)
theorem tally_zero : ∀ i ≤ 13, ways rung i = tally 0 i := fun _ e => (if_neg fun g => by rw [g] at e; exact absurd e (by decide)).symm
theorem tally_cell (h : dithTabs t) : counts (tally 0) (t.snd.snd.get (num 0).path) := h.2.2 0 (by decide)
theorem solved_made : Made 1500 fun c => ∀ (E : Library) x t w, dithTabs t → table twin x w → Ev E (pair t w) (Solved x) (sized 2) c (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun E x t w h h' => ?_, ?_⟩
  · have : Has _ x w := ⟨h'⟩
    have T : Ev E (pair t w) (tally 0 13) level (ap .get (ap .get (.comp .snd (.comp .snd .fst)) (.num 0)) (.num 13)) 40 :=
      ⟨_, _, rfl, tally_cell h 13 (by decide), by simp only [Val.snd, Val.size]; decide +kernel⟩
    rw [Solved, tally_zero 13 le_rfl]
    generalize tally 0 13 = H at *
    have A := evAllBelow (E := E) (v := pair t w) (n := 1301) (N := 1301) (hn := ⟨evFixedUpto⟩)
      (f := fun n => 0 < H (need (x n)) 312 ∧ need (x n) % q = ((x n).2.val + mid) % q) (h := fun i =>
        have := T.inRound (s := i.w)
        have : Ev E (pair (pair t w) i.w) (H (need (x i.a)) 312) (sized 2858) _ _ := Ev.want
        Ev.wantCode)
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rowLaw_made : Made 4000 fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) b Y t u w, dithTabs t → sized 2 b u → upto top Y w →
    Cost.Ex E δ J (pair (pair t u) w) (sample (rowLaw b Y)) (table (sized 130)) c 4700200 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J b Y t u w h h' h'' => ?_, ?_⟩
  · have A := (row_made.spec E δ Q R J rung _ 13 Y _ _ _ (num 13) w h.1.1 h.1.2.2.2 ⟨tally_cell h, tally_zero⟩ ⟨rfl, by decide⟩ h'').after
      (v := pair (pair t u) w) (c' := .pair (.pair (.pair (.pair (.comp .fst (.comp .fst (.comp .fst .fst)))
        (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) (.num 0))) (.num 13)) .snd) rfl
    have B := (Ex.each (E := E) (δ := δ) (J := J) (v := pair (pair t u) w) (k := 13) (hk := ⟨evFixedUpto⟩)
      (h := fun _ => exBelow (h := ev_num (2 ^ 128) 130 (by decide +kernel)))).alike (alike_each 13 fun _ => Counted.Programs.Back.below (2 ^ 128))
    have : Has _ b u := ⟨h'⟩
    rw [rowLaw, apply_ite sample]
    exact (Ex.ite (h' := A) (h'' := B)).mono (fun _ _ => id) (by simp only [Val.snd, Val.size]; decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem strLaw_made : Made 6000 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) b x j t u w p, dithTabs t →
    table twin x w → sized 2 b u → sized 4 j p → Cost.Ex E δ J (pair (pair (pair t w) u) p) (sample (strLaw b x j)) stream c (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J b x j t u w p h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have : Has _ x w := ⟨h₂⟩; have : Has _ b u := ⟨h₃⟩; have : Has _ j p := ⟨h₄⟩
    have row : ∀ i : Cost.Held (sized (wd 328) : Cost.Rep (Fin 328)), Cost.Ex E δ J (pair (pair (pair (pair t w) u) p) i.w)
        (sample (rowLaw (b ∧ 4 * i.a + j < 1301) (need (x (4 * i.a + j))))) (table (sized 130)) _ _ := fun i =>
      have T : Ev E (pair (pair (pair (pair t w) u) p) i.w) () (fun _ s => s = t) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
      Ex.from ((T.two (inferInstance : Ev E _ (b ∧ 4 * i.a + j < 1301) _ _ _)).two (Ev.want : Ev E _ (need (x (4 * i.a + j))) (upto top) _ _))
        fun _ ⟨_, _, e, ⟨_, _, e', g₁, g₂⟩, g₃⟩ => e ▸ e' ▸ g₁ ▸ rowLaw_made.spec E δ Q R J _ _ t _ _ h₁ g₂ g₃
    apply Ex.mono (hr := fun _ _ => id)
    · apply Ex.bindLaw (s := table (table (sized 130))) (Ex.alike (alike_each 328 fun i => rowLaw (b ∧ 4 * i + j < 1301) (need (x (4 * i + j)))) (Ex.each (h := row)))
      intro a s g
      apply Ex.lay evFixedUpto (B := 1066) (N := 1066) evFixedUpto (by norm_num) (by norm_num)
      intro n hn
      have : Has _ a s := ⟨g⟩; have : Has (sized 14) n (num n) := ⟨rfl, size_lt.2 (by omega)⟩
      rw [rowsOf, dif_pos (row_at hn)]
      have A : Ev E (pair (pair (pair (pair (pair t w) u) p) s) (num n)) (⟨n / 13, (row_at hn).1⟩ : Fin 328) (sized 14) _ _ := Ev.fin Ev.want rfl
      have B : Ev E (pair (pair (pair (pair (pair t w) u) p) s) (num n)) (⟨13 - 1 - n % 13, (row_at hn).2⟩ : Fin 13) (sized 14) _ _ :=
        Ev.fin (Ev.tight Ev.wantCode (size_lt.2 (by omega))) rfl
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem wide_made : Made 10000 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) n x t w, dithTabs t → vals x w →
    Cost.Ex E δ J (pair t w) (sample (Cell.law (.wide n x))) (fits (2 ^ 33) (table stream)) c (2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J n x t w h h' => ?_, ?_⟩
  · have A := Ex.once (fun b => sample (each 4 fun j : Fin 4 => strLaw b x j)) (solved_made.spec E x t w h h'.1.1) fun b =>
      (Ex.each (δ := δ) (J := J) (hk := ⟨evFixedUpto⟩) (h := fun j : Cost.Held (sized (wd 4) : Cost.Rep (Fin 4)) =>
        strLaw_made.spec E δ Q R J b.a x j.a t b.w w j.w h h'.1.1 b.ok ⟨j.ok.1, j.ok.2.trans (by decide +kernel)⟩)).alike (alike_each _ _)
    rw [wide_law n h'.2]
    apply Ex.mono (hr := fun _ _ => id)
    · apply A.recode
      intro z
      apply Ev.as
      · apply Ev.over (P := fun j p => ∀ e : j < 4, stream (z.a ⟨j, e⟩) p) (K := 4) (a := 1) (b := 2 ^ 30) (B := 4) evFixedUpto
          (c' := .num 0) ⟨_, 1, rfl, ⟨le_rfl, fun j e e' => by omega⟩, le_rfl⟩ (c := .op .get) (m := 10)
        intro j e
        exact ⟨_, _, rfl, ⟨fun _ => z.ok ⟨j, e⟩, (z.ok ⟨j, e⟩).1⟩, Nat.mul_le_mul_left 2 (show j.size + 1 ≤ 5 from size_lt.2 (by omega))⟩
      · exact fun p g => ⟨fun j => g.2 j j.isLt j.isLt, g.1.trans (by decide +kernel)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wide
