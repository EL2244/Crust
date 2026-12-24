import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Orders
/-! # From the game over three parts to the game over the tables: whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Common.Hop (leaves_bind leaves_true)
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Coins Exact Hosting)
open scoped ENNReal

/-! ## A run with two budgets -/
section
variable {Q α σ τ : Type} {R : Q → Type} {H : Hosting R σ} {H' : Hosting R τ} {Inv : ℕ → ℕ → σ → τ → Prop} {c c' : Q → Bool} {δ δ' : ℝ≥0∞}
theorem run_two (step : ∀ x s t m m', (c x).toNat ≤ m → (c' x).toNat ≤ m' → Inv m m' s t → Coupled (fun r r' => r.1 = r'.1 ∧
      Inv (m - (c x).toNat) (m' - (c' x).toNat) r.2 r'.2) 1 ((c x).toNat * δ + (c' x).toNat * δ') (H x s) (H' x t))
    {p : Prog Q R α} {m m' : ℕ} (u : Law.Calls c p m) (u' : Law.Calls c' p m') {s t} (i : Inv m m' s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ m m', Inv m m' r.2 r'.2) 1 (m * δ + m' * δ') (lawWith H p s) (lawWith H' p t) := by
  induction p generalizing m m' s t with
  | ret a => exact (Coupled.pure ⟨rfl, m, m', i⟩).mono (fun _ _ => id) le_rfl zero_le
  | draw l k ih =>
    intro φ φ' one le
    rw [lawWith, lawWith, mean_bind, mean_bind, one_mul, ← mean_add_const]
    exact mean_mono _ fun b hb => (ih b (u b hb) (u' b hb) i φ φ' one le).trans_eq (by rw [one_mul])
  | ask x k ih =>
    refine (bind_on (step x s t m m' u.1 u'.1 i) fun r r' e => by rw [← e.1]; exact ih r.1 (u.2 _) (u'.2 _) e.2).mono (fun _ _ => id) le_rfl (le_of_eq ?_)
    rw [add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' u.1, Nat.add_sub_cancel' u'.1]
end
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {whole : Bool}

/-! ## The parties wait for the naming -/
theorem step_waits {s : Seat Λ} (r : s.round = 21) (o : Order Λ) : s.step T N loads o = pure (none, none, s) := by
  rcases o with _ | ⟨p, sealed, tags⟩
  · rw [Seat.step, if_pos (by omega)]
  · exact Keygen.Links.Counts.step_none _ _ (by rw [r]; cases p <;> rfl)
/-- The same property on the state over the parts. -/
def Waiting (h : Party) (whole : Bool) (u : Laid Λ T N F) : Prop := u.2.1 = false → ∀ j, whole ∨ j = h → (u.2.2.1 j).round = 21
theorem laid_waits (z : Call Λ T N F ⊕ Names) {u : Laid Λ T N F} (w : Waiting h whole u) :
    Leaves (fun r => Waiting h whole r.2) (laid Λ T N h loads F whole z u) := by
  obtain ⟨B, n, s, v, g, l⟩ := u
  have keep {β γ : Type} {p : Pieces Λ β} {f : β → γ × Laid Λ T N F} (m : ∀ y, (f y).2.2.1 = n ∧ (f y).2.2.2.1 = s) :
      Leaves (fun r => Waiting h whole r.2) (f <$> p) := leaves_bind (leaves_true _) fun y _ => fun c => (m y).2 ▸ w ((m y).1 ▸ c)
  rcases z with (x | x | x | ⟨i, o⟩ | i | (x | x) | ⟨j, x⟩) | σ <;> rw [laid]
  · split_ifs; exacts [keep fun _ => ⟨rfl, rfl⟩, w]
  · exact keep fun _ => ⟨rfl, rfl⟩
  · exact keep fun _ => ⟨rfl, rfl⟩
  · split_ifs
    swap
    · exact w
    by_cases r : (s i).round = 21
    · rw [step_waits r]
      exact fun c j m => by dsimp only; rw [update_eq_self]; exact w c j m
    · refine leaves_bind (leaves_true _) fun y _ c j m => ?_
      have := w c j m
      have ne : j ≠ i := by rintro rfl; exact r this
      exact (congrArg Seat.round (update_of_ne ne ..)).trans this
  · split_ifs; exacts [w, keep fun _ => ⟨rfl, rfl⟩]
  · split_ifs; exacts [keep fun _ => ⟨rfl, rfl⟩, w]
  · split_ifs; exacts [keep fun _ => ⟨rfl, rfl⟩, w]
  · intro c i m
    dsimp only [seated]
    split_ifs with q
    · have ne : i ≠ j := by rintro rfl; exact m.elim q.1 q.2.2.1
      exact (congrArg Seat.round (update_of_ne ne ..)).trans (w c i m)
    · exact w c i m
  · split_ifs
    exacts [w, fun _ _ => nofun, fun _ => nofun]

/-! ## The start and the end -/
theorem tie_first : Tie T N h F e P a b 0 ((none, false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅), first T N F, []),
    fun _ => none, (fun _ => none, fun _ => none), fun _ => none, fun _ => False)
    ((Desk.start Λ, first T N F, []), fun _ => none, fun _ => none) := by
  refine ⟨rfl, One.fallen_first.symm, rfl, fun _ => rfl, by simp, ⟨notMem_empty h, fun _ => rfl, fun _ => .inr ⟨le_rfl, show 21 ≤ 32 by omega⟩,
    fun _ _ => rfl, fun _ => Subset.rfl, nofun, fun _ m => absurd m (show ¬ 23 ≤ 21 by omega), Iff.rfl, Iff.rfl, nofun, nofun,
    fun _ _ => nofun, nofun⟩, fun _ _ _ _ _ _ _ m => (m rfl).elim, ⟨nofun, nofun, fun _ => rfl, nofun, nofun⟩, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ => ⟨id, fun _ => rfl⟩, fun _ => ⟨id, fun _ _ => rfl⟩, fun _ _ => ⟨fun _ => id, fun _ _ => (if_neg fun m => nomatch m.1).symm⟩,
    fun _ _ => ⟨fun _ => id, fun _ _ => (if_neg fun m => nomatch m.1).symm⟩, nofun, fun _ _ _ => rfl, fun _ _ => ⟨id, id⟩, fun _ _ => nofun⟩
theorem code_same {α : Type} (p : Keygen.Code α) {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) :
    Exact (fun r r' => r.1 = r'.1) (lawWith (pieces T N h e P a b) (onPieces p) x) (lawWith tables (onOver Λ p) y) := by
  induction p generalizing x y with
  | ret u => exact .pure rfl
  | draw l k ih => exact .same fun u _ => ih u o
  | ask z k ih => exact (ask_same (S := fun _ => False) z o).bind fun r _ r' _ u => u.1 ▸ ih r.1 u.2.1.gains.answers.1
theorem guards_of (others : Others) (orders : Orders fun _ => True) : Guards := by
  intro Λ T N h loads E F c whole A fit qH q M e P a b count keep point
  obtain ⟨move, stream, hash, fall, look, seat, name⟩ := others Λ T N h loads E F e P a b fit keep point whole
  let δ : ℝ≥0∞ := (q + 256 * M : ℕ) / 2 ^ 512
  have run := run_two (H := left T N h loads F e P a b whole) (H' := right T N h loads F e P whole) (δ := δ) (δ' := 256 * δ + 128 / 2 ^ 256)
    (Inv := fun m m' x y => ∃ n, n + m + 256 * m' ≤ q + 256 * M ∧ Tie T N h F e P a b n x y ∧ Waiting h whole x.1) ?_ count.2.1 count.2.2
    ⟨0, by omega, tie_first, fun _ _ _ => rfl⟩
  · refine le_trans (le_of_eq ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))) (le_trans (run _ (fun r => win tables
      (onOver Λ (verdict Λ T N h F c r.1 r.2.1.1.seats r.2.1.2.1 r.2.1.2.2)) r.2.2) (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_) ?_)
    · rintro ⟨f, ⟨B, u⟩, x⟩ ⟨_, ⟨k, g, l⟩, y⟩ ⟨rfl, _, _, _, -, ⟨eq, -, core⟩, -⟩
      dsimp only at eq core ⊢
      subst eq
      exact (code_same _ core.answers _ _ (fun _ => ind_le_one _) fun _ _ m => (congrArg ind m).le).trans_eq (by rw [one_mul, add_zero]; rfl)
    · rw [one_mul]
      refine add_le_add (le_of_eq (Eq.symm ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..)))) (le_of_eq ?_)
      simp only [δ, div_eq_mul_inv]
      push_cast
      ring
  rintro z x y m m' u u' ⟨n, le, tie, waits⟩
  have waits' : Waits h whole y.1.1 := by
    have := tie.1
    rw [Waiting, this] at waits
    exact waits
  have go {s s' : ℕ} (k : Coupled (fun r r' => r.1 = r'.1 ∧ Tie T N h F e P a b (n + s) r.2 r'.2) 1 (s * ((n + s : ℕ) / 2 ^ 512) + s' / 2 ^ 256)
      (left T N h loads F e P a b whole z x) (right T N h loads F e P whole z y))
      (l : s ≤ (isHash Λ T N F z).toNat + 256 * (isMessage Λ T N F z).toNat) (l' : s' ≤ 128 * (isMessage Λ T N F z).toNat) :
      Coupled (fun r r' => r.1 = r'.1 ∧ ∃ n, n + (m - (isHash Λ T N F z).toNat) + 256 * (m' - (isMessage Λ T N F z).toNat) ≤ q + 256 * M ∧
        Tie T N h F e P a b n r.2 r'.2 ∧ Waiting h whole r.2.1) 1
        ((isHash Λ T N F z).toNat * δ + (isMessage Λ T N F z).toNat * (256 * δ + 128 / 2 ^ 256))
        (left T N h loads F e P a b whole z x) (right T N h loads F e P whole z y) := by
    intro φ φ' one rel
    refine le_trans (mean_mono _ fun r hr => ?_) ((k (fun r => if Waiting h whole r.2.1 then φ r else 0) φ' (fun r => ?_) fun r r' v => ?_).trans ?_)
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [if_pos (lawWith_leaves (laid_waits z waits) _ v hv)]
    · split_ifs; exacts [one r, zero_le_one]
    · split_ifs with w
      exacts [rel r r' ⟨v.1, n + s, by omega, v.2, w⟩, zero_le]
    · refine add_le_add_right ?_ _
      rw [mul_add, ← add_assoc, ← mul_assoc, ← add_mul, ← mul_div_assoc _ (128 : ℝ≥0∞)]
      have small : n + s ≤ q + 256 * M := by omega
      refine add_le_add (mul_le_mul' ?_ (ENNReal.div_le_div_right (Nat.cast_le.2 small) _)) (ENNReal.div_le_div_right ?_ _)
      · exact_mod_cast l.trans_eq (by rw [mul_comm])
      · exact_mod_cast l'.trans_eq (mul_comm ..)
  rcases z with (z | z | z | ⟨i, o⟩ | i | z | ⟨j, z⟩) | σ
  exacts [go (move z n x y tie waits') (Nat.zero_le _) (Nat.zero_le _), go (stream z n x y tie waits') (Nat.zero_le _) (Nat.zero_le _),
    go (hash z n x y tie waits') le_rfl (Nat.zero_le _),
    go (s := 256) (s' := 128) (orders Λ T N h loads E F e P a b fit keep point whole i o n x y tie trivial) le_rfl le_rfl,
    go (fall i n x y tie waits') (Nat.zero_le _) (Nat.zero_le _), go (look z n x y tie waits') (Nat.zero_le _) (Nat.zero_le _),
    go (seat j z n x y tie waits') (Nat.zero_le _) (Nat.zero_le _), go (name σ n x y tie waits') (Nat.zero_le _) (Nat.zero_le _)]
end Graupel.Adaptive.Keygen.Wire.Guard
