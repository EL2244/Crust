import Sylvanite.Proof.Math.Protocol.Bytes.Strings
import Sylvanite.Proof.Math.Protocol.Bytes.Seeds
import Sylvanite.Proof.Math.Protocol.Bytes.KidClient
/-!
One-more unforgeability of the seeded protocol over one random oracle on strings, bounded by the typed game plus the
key-generation loss `keyErr`, and the loss `blindErr` for seeded runs of Blind.
-/
open PMF ENNReal
namespace Sylvanite.Seeding
open Suite Bridge _root_.Sylvanite.Comp Privacy Seeds
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq]
  (β : Bridge Bq A Z.Q Z.R) {Dcl Dpk} {ε : ℝ≥0∞} {α : Type}

theorem wAdv_le {Q : Type} (w : Q → ℕ) (q : Q ⊕ Z.XQ) : wAdv q ≤ Sum.elim w (fun _ => 1) q := by
  rcases q with q | x
  · exact Nat.zero_le _
  · simp only [wAdv, wS]; split_ifs <;> simp

theorem wStart_eq : wStart (Z := Z) = Sum.elim CQ.wS fun _ => 0 := by
  funext q; cases q <;> rfl

/-! ### One-more unforgeability -/

theorem raiseOmu_bounded {Adv : ByteOmuAdv Z Bq A} {qH qE qV} (h : Adv.Bounded qH qE qV) :
    (raiseOmu β Adv).Bounded qH qE qV := fun pk π =>
  ⟨(cost_raiseStr β toOmu (by rintro (q | q) <;> exact Cost.ask _) (fun _ => rfl) (fun _ => rfl)
      (h pk π).1 _).map _,
    (cost_raiseStr_zero β toOmu (by rintro (q | q) <;> exact Cost.ask _) (fun _ => rfl)
      (h pk π).2.1 _).map _,
    (cost_raiseStr_zero β toOmu (by rintro (q | q) <;> exact Cost.ask _) (fun _ => rfl)
      (h pk π).2.2 _).map _⟩

/-- The typed forger makes as many queries of each kind. -/
theorem typed_bounded {Adv : ByteOmuAdv Z Bq A} {qH qE qV} (h : Adv.Bounded qH qE qV) :
    (Z.typedOmu (raiseOmu β Adv)).Bounded qH qE qV := typedOmu_bounded (raiseOmu_bounded β h)

/-- The loss for a seeded KeyGen and the two-level key id. -/
noncomputable def keyErr (Z : Seeding S) (ε : ℝ≥0∞) (qH : ℕ) : ℝ≥0∞ :=
  2 * Z.kidErr (qH + 3 * S.P.keyTries) +
    (((S.P.keyTries + 1) * (S.P.keyTries + qH) : ℕ) / Fintype.card Z.Sd + S.P.keyTries * ε)

/-- **One-more unforgeability over strings.** -/
theorem byte_omu_le (hZ : Z.Faithful Dcl Dpk ε) {Adv : ByteOmuAdv Z Bq A} {qH qE qV}
    (h : Adv.Bounded qH qE qV) :
    byteOmuAdv β Adv ≤ S.omuAdv (Z.typedOmu (raiseOmu β Adv)) + Z.keyErr ε qH := by
  have b := raiseOmu_bounded β h
  rw [byteOmuAdv_eq, keyErr, ← add_assoc]
  exact (omu_seeded hZ fun pk π => (b pk π).1.mono_weight (wAdv_le _)).trans
    (add_le_add (midOmu_le b) le_rfl)

/-! ### Clients -/

/-- The loss for `qS` seeded runs of Blind. -/
noncomputable def blindErr (Z : Seeding S) (ε : ℝ≥0∞) (qH qS : ℕ) : ℝ≥0∞ :=
  qS * (((S.P.blindTries + 2) * (2 * (qH + (2 * S.P.blindTries + 1) * qS)
    + 2 * S.P.blindTries) : ℕ) / Fintype.card Z.Sd + S.P.blindTries * ε)

theorem sim_unit {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : ∀ q, Comp Q' R' (R q))
    (c : Comp Q R α) : Prod.fst <$> c.sim (fun q (u : Unit) => (·, u) <$> g q) () = c.subst g := by
  induction c with
  | pure a => rfl
  | query q f ih => simp only [sim_query, subst_query, _root_.map_bind, bind_map_left, ih]
  | sample p f ih => exact congrArg _ (funext ih)

end Sylvanite.Seeding
