import Pingo.Game.Wire.CostMirror

/-! # Pingo: the counts in the mirror -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {v : Dues} {C : Finset (Party Γ)}

/-- What the moves pay. -/
def Dues.price (v : Dues) : Price := ⟨v.o, 10 * v.o + 17 * v.note, v.bytes, 3263 * v.o + 17 * v.note, 0, 0⟩
theorem due_le (p : Public Γ.X) {i n} {d : Desk Γ} {x L j code} (e : d.step p i n x = .inr (L, j, code)) :
    17 * v.note + fee v.rates L x ≤ v.price.of (.step i n x) := by
  rcases step_inr e with ⟨rfl, h, -⟩ | ⟨y, z, rfl, -, -⟩
  · obtain ⟨S, e⟩ : ∃ S, L.size.val = S + 1 := ⟨L.size - 1, by have := Nat.pos_of_mul_pos_left h; omega⟩
    simp only [fee, Dues.rates, Rates.begun, Rates.started, Rates.listed, Rates.tossed, Rates.top, Rates.rooted, Rates.committed,
      Rates.bound, Rates.scored, Rates.last, e, Price.of, Dues.price]
    ring_nf; omega
  · cases y <;> simp only [fee, Rates.paid, Dues.rates, Price.of, Dues.price] <;> omega
variable (s : Small Γ) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part)
include s
theorem m_stepping (i : Party Γ) (n : ℕ) (x) :
    Pays v.of (owing v (desks v.rates)) (M.stepping C p part i n x) (v.price.of (.step i n x)) := .intro fun b => by
  unfold M.stepping
  show worst v.of ((match (b.book.desk i).step p i n x with | .inl d' => _ | .inr (L, j, code) => _ : M Γ _) b) _ ≤ _
  rcases e : (b.book.desk i).step p i n x with d' | ⟨L, j, code⟩
  · refine le_trans (le_of_eq ?_) le_add_self
    show desks v.rates (update b.book.desk i d') + _ = desks v.rates b.book.desk + _
    rw [desks_same _ _ _ _ (step_inl e)]
  let E (d : Party Γ → Desk Γ) : ℝ≥0∞ := if d = b.book.desk then beside v.rates b.book.desk i n else ⊤
  have fin (z : Stage Γ) (b' : Mir Γ) : desks v.rates (update b'.book.desk i ((b.book.desk i).after n L j z)) +
      (130 * v.o : ℕ) * owed b'.ledger ≤ ((v.rates L).stage L z : ℕ) + owing v E b' := by
    refine le_trans (add_le_add ?_ le_rfl) (add_assoc ..).le
    by_cases a : b'.book.desk = b.book.desk
    · rw [a, desks_after]; exact add_le_add le_rfl (if_pos rfl).ge
    · simp only [E, if_neg a, add_top, le_top]
  have main {h : (c : Ora Γ ⊕ Act Γ) → M Γ (Two Ora.Ans Act.Ans c)} {z msg} (h1 : ∀ c, h (.inl c) = M.oracle C p.key part c)
      (h2 : ∀ a, h (.inr a) = M.vault C p.key part L j x.getRight? z msg a) {K : _ → M Γ (Option (Said Γ))}
      (hK : ∀ r b', worst v.of (K r b') (fun r => owing v (desks v.rates) r.2) ≤ ((v.rates L).stage L r.2 : ℕ) + owing v E b') :
      worst v.of (((fun s => code.serve h s : M Γ _) >>= K) b) (fun r => owing v (desks v.rates) r.2) ≤
        (fee v.rates L x : ℕ) + owing v (desks v.rates) b := by
    refine (worst_bind ..).le.trans (le_trans (worst_mono _ fun r => hK r.1 r.2)
      ((worst_serve (w := (v.rates L).w x.getRight?) (fun c => ?_) code (fun r => ((v.rates L).stage L r.2 : ℕ)) b).trans
        ((add_le_add (step_ends v.rates s e).out le_rfl).trans (le_of_eq ?_))))
    · cases c
      exacts [h1 _ ▸ (m_oracle s ..).out, h2 _ ▸ (m_vault s ..).out]
    · simp only [reads, E, if_true, desks_eq _ b.book.desk i n]
      push_cast; ring
  refine le_trans (b := (17 * v.note : ℕ) + ((fee v.rates L x : ℕ) + owing v (desks v.rates) b)) ?_
    (by rw [← add_assoc, ← Nat.cast_add]; exact add_le_add (Nat.cast_le.2 (due_le p e)) le_rfl)
  by_cases c : ∃ m b cm sum, x = .inr (.reveal m b cm sum)
  · obtain ⟨m, b', cm, sum, rfl⟩ := c
    refine add_le_add (Nat.cast_le.2 ?_) (iSup_le fun _ => main (fun _ => rfl) (fun _ => rfl) fun ⟨o, z⟩ b' => by cases z <;> exact fin _ _)
    rw [mul_comm]; exact Nat.mul_le_mul_left _ ((List.length_ofFn ..).trans_le s.active)
  · refine le_trans ?_ le_add_self
    rcases x with t | y
    · exact main (fun _ => rfl) (fun _ => rfl) fun ⟨o, z⟩ b' => by cases z <;> exact fin _ _
    · cases y
      case reveal => exact (c ⟨_, _, _, _, rfl⟩).elim
      all_goals exact main (fun _ => rfl) (fun _ => rfl) fun ⟨o, z⟩ b' => by cases z <;> exact fin _ _
theorem m_move (x : Move (scheme Γ)) : Pays v.of (owing v (desks v.rates)) (M.move C p part x) (v.price.of x) := by
  cases x <;> unfold M.move
  · exact m_oracle s ..
  · exact .free m_book fun _ => .ite (fun _ => .map (m_stepping s ..)) fun _ => .pure
  · exact .pure
  · rename_i who x
    refine .ite (fun _ => .map ?_) fun _ => .pure
    cases x <;> unfold M.resource
    · exact .ite (fun _ => m_inner s C p.key part (.read ..)) fun _ => .pure
    · exact .pure
    · exact .free m_book fun _ => .elim .pure fun _ => .map (m_inner s C p.key part (.coins ..))
    · exact .free m_book fun _ => .ite (fun _ => .map (m_inner s C p.key part (.coins ..))) fun _ => .pure
    · exact m_change _ fun _ => by split <;> rfl
omit p part in
theorem mirror_costs (v : Dues) (C : Finset (Party Γ)) {A : Adversary (scheme Γ) (Forgery (types Γ))} {N : Budget} (hA : N.Holds A) :
    Costs v.of (mirror C A) (v.price.total N + 4 * v.o) := by
  unfold mirror
  refine .seq (a := 0) (.sample _) (Nat.zero_le _) fun a => .seq (a := 0) (.sample _) (Nat.zero_le _) fun d =>
    .seq (a := 0) (.sample _) (Nat.zero_le _) fun T => .seq (a := 0) (.sample _) (Nat.zero_le _) fun E => .bind (.intro ?_) fun r => ?_
  · refine le_trans (worst_mono _ fun _ => by simp) ((worst_serve (fun x => (m_move (v := v) s _ _ x).out) _ (fun _ => (0 : ℕ)) _).trans
      (add_le_add (Price.costs _ hA _).out (le_of_eq (b := 0) ?_) |>.trans (by simp)))
    show desks v.rates (fun _ => ⟨fun _ => none, fun _ => none⟩) + _ * owed [] = 0
    rw [desks_start, owed_nil, mul_zero, add_zero]
  · refine .bind (a := 4 * 1 * v.o) (b := 0) ?_ fun _ => .zero
    have := Ends.via (R := fun _ => Out) (R' := Cal.Ans) (w := fun _ => v.o) (w' := v.of) (fun y => .call (Cal.fips (Γ := Γ) y) le_rfl)
      (.all (Prog.Calls.accepts (hash := call) (k := 1) (fun _ => .call_one _) 55 (⟨(a, image a.2 d.1), d.2.1⟩ : Public Γ.X).key.pk
        (format r.1.msg) r.1.sig) fun _ => le_rfl)
    simpa only [via_accepts', via_call] using this

omit s p part in
theorem _root_.Pingo.Game.mirrorCounts : MirrorCounts := fun Γ C A N hr hA => by
  have k (v : Dues) {w : Cal Γ → ℕ} {n : ℕ} (e : ∀ x, w x ≤ 1 * v.of x) (l : v.price.total N + 4 * v.o ≤ n) : Weighs w (mirror C A) n :=
    (costs_iff ..).1 (.mono (.scale (mirror_costs (small hr) v C hA) e) (by omega))
  refine ⟨(calls_iff ..).2 (k ⟨1, 0, 0⟩ ?_ ?_), (calls_iff ..).2 (k ⟨0, 1, 0⟩ ?_ ?_), k ⟨0, 0, 1⟩ ?_ ?_⟩
  any_goals (simp only [Price.total, Dues.price, Budget.calls]; omega)
  all_goals intro x; cases x <;> simp [Dues.of]
end Pingo.Game.Cost
