import GyreHelped.Engine.Witness.Relay.Forges
/-! # The engine at the sizes of the cost tables

At nine sizes for which the note gives a price, at the listed lanes and with `h` corrupt helpers and `T - 1` corrupt holders, the rules
on sizes hold. With all helpers as senders, the relay of `Relay.Signs` signs for any `T` signers on any lane, at the rates proved
there (`1/21` under its premise on the hash and ExpandA, `1/20` in the mean over tables), in one run with one group. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common

/-- `T` of `N` holders, `M` helpers and `κ` lanes at one level of `κ` lanes; the first `h` helpers and `T - 1` holders are corrupt. -/
abbrev sized (T N M h κ : ℕ) (A : Bool) : Setup :=
  { M := M, h := h, κ := κ, N := N, T := T, levels := [κ], settingA := A, Ch := {j | j.val < h}, Cs := {i | i.val < T - 1},
    runs := 1, procs := M + N, groups := 1, len := 2 ^ 60 }
/-- `(T, N, M, h, κ)` and the setting: five sizes at which the holders are the helpers, and four committees of helpers for 17 of 25. -/
def sizes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) :=
  [(7, 13, 13, 6, 1, true), (13, 25, 25, 12, 1, true), (9, 25, 25, 8, 5, true), (34, 100, 100, 33, 17, true),
    (43, 128, 128, 42, 22, true), (17, 25, 13, 4, 3, false), (17, 25, 25, 8, 5, false), (17, 25, 49, 16, 9, false),
    (17, 25, 100, 33, 17, false)]
/-- What holds at one size. -/
def SignsAt (T N M h κ : ℕ) (A : Bool) : Prop :=
  let p := sized T N M h κ A
  p.Ok ∧ #p.Ch = h ∧ #p.Cs = T - 1 ∧ ∀ (H : Bytes → Out) (w : Own p GyreHelped.Witness.designLock) (S : Finset (Fin N)), #S = T →
    ∀ (l : Fin κ) (msg : Bytes), SignsOverTable H Key.designSlots w (0 : Fin 1) (1 : Fin 2) S κ univ l msg ∧
      ∀ E, SignsAtRate H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S κ univ l msg

theorem signsAt {T N M h κ : ℕ} {A : Bool} (a : 1 ≤ T ∧ T ≤ N ∧ N ≤ 1024 ∧ 1 ≤ κ ∧ κ ≤ h + 1 ∧ 2 * (h + κ - 1) < M ∧ M ≤ 1024)
    (b : A = true → M = N ∧ h = T - 1) : SignsAt T N M h κ A := by
  have c1 : #(sized T N M h κ A).Ch = h := by rw [Fin.card_filter_val_lt]; omega
  have c2 : #(sized T N M h κ A).Cs = T - 1 := by rw [Fin.card_filter_val_lt]; omega
  have ok : (sized T N M h κ A).Ok := by
    refine ⟨⟨a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2⟩, a.1, a.2.1, a.2.2.1, c1.le, by rw [c2]; dsimp only; omega,
      fun l hl => ?_, List.nodup_singleton _, fun e => ⟨(b e).1, (b e).2, fun j i hj => ?_⟩, le_rfl⟩
    · obtain rfl := List.mem_singleton.1 hl
      dsimp only; omega
    · simp only [mem_filter, mem_univ, true_and, hj, (b e).2]
  have s1 : (sized T N M h κ A).D₀ + h + κ - 1 < #(univ : Finset (Fin M)) := by
    rw [card_univ, Fintype.card_fin]; simp only [Geometry.D₀]; omega
  have s2 : M + h < 2 * #(univ : Finset (Fin M)) := by rw [card_univ, Fintype.card_fin]; omega
  exact ⟨ok, c1, c2, fun H w S hS l msg =>
    ⟨relay_signs_table H Key.designSlots w ok le_rfl (by decide) _ rfl hS (List.mem_singleton_self _) s1 s2 l msg, fun E =>
      relay_signs_rate H E Key.designSlots w ok le_rfl (by decide) _ rfl _ hS (List.mem_singleton_self _) s1 s2 l msg⟩⟩

/-- **The relay signs at each of these sizes.** -/
theorem signs_at_sizes : ∀ x ∈ sizes, SignsAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := fun x hx =>
  signsAt (by revert x; decide) (by revert x; decide)
end GyreHelped.Engine.Witness
