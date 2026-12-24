import Graupel.Outside.Proof.CountBase
/-! The calls of B, and the calls of G and for vouchers of the forger of vouchers -/
noncomputable section
namespace Graupel.Outside.Counts
open Classical Finset Function Common Common.Threshold Common.Hop Form
variable {Λ : Form} {D : Finset Member} {Z α : Type} {R : Z → Type} {c : Z → Bool} {n : ℕ}
  {ora : (z : Oracle) → Prog Z R z.Ans} {box : (u : Λ.W.Use) → Prog Z R u.Ans} {test : Λ.Test → Prog Z R Prop}

theorem calls_one_each (ho : ∀ z, Law.Calls c (ora z) 1) (ht : ∀ u, Law.Calls c (test u) 0) (x keys) (u) :
    Law.Calls c (Λ.calls ora test x keys u) (oracles u).toNat := by
  rcases u with (z | y | ⟨j, y⟩) | u
  · exact (congrArg (Law.Calls c · 1) (via_call ora z)).mpr (ho z)
  · trivial
  · trivial
  · exact ht u
theorem calls_no (ho : ∀ z, Law.Calls c (ora z) 0) (x keys) (u) (h : ∀ v, u = .inr v → Law.Calls c (test v) n) :
    Law.Calls c (Λ.calls ora test x keys u) n := by
  rcases u with (z | y | ⟨j, y⟩) | u
  · exact (congrArg (Law.Calls c · n) (via_call ora z)).mpr (Law.calls_mono (ho z) (Nat.zero_le _))
  · trivial
  · trivial
  · exact h u rfl
theorem calls_resource {k a : ℕ} (ho : ∀ z, Law.Calls c (ora z) k) (hv : ∀ e s, Law.Calls c (box (.vouch e s)) a)
    {bad : Party → Prop} {caller : Option Party} (ht : ∀ i ∈ caller, ¬ bad i → ∀ e s w, Law.Calls c (box (.test e i s w)) 0)
    (seen x l) : Law.Calls c (Λ.serve D ora box seen bad caller x l) (20 * k + a) := by
  rcases x with _ | ⟨e, γ, x⟩ | u
  · trivial
  · simp only [serve]
    refine calls_ite (calls_add (Law.calls_mono (calls_via (calls_evaluate γ x) fun z => by simpa using ho z) (by omega)) ?_) trivial
    rintro ⟨h, _ | y⟩
    exacts [trivial, calls_map _ (hv ..)]
  · refine calls_map _ ?_
    cases caller with
    | none => trivial
    | some i =>
      simp only [Option.elim]
      split_ifs with b
      exacts [trivial, Law.calls_mono (ht i rfl b ..) (Nat.zero_le _)]
variable (C : Finset Party)
theorem box_quiet (k : Λ.W.Dealt) (o : Move (Graupel.scheme (Λ.named k.1) Λ.T Λ.N) → Bool) (u : Λ.W.Use) :
    Law.Calls (Sum.elim o fun _ => false) ((Λ.W.answer k u).via fun z => call (Sum.inr z) : Λ.Below k.1 u.Ans) 0 :=
  calls_via_zero _ (r := fun z => (call (Sum.inr z) : Λ.Below k.1 _)) (fun _ => calls_call _ le_rfl) 0
theorem lifting_oracles (k table x u) : Law.Calls (Sum.elim Move.isOracle fun _ => false) (Λ.lifting D C k table x u)
    (1 * x.isOracle.toNat + 9000 * (!x.isOracle && !isRequest Λ D x).toNat + 20 * (isRequest Λ D x).toNat) := by
  rcases x with (z | z) | ⟨i, r, x | ⟨x, y⟩⟩ | i | ⟨i, x⟩
  · exact calls_map _ (calls_call _ (by simp [Move.isOracle]))
  · exact calls_map _ (calls_call _ (Nat.zero_le _))
  · exact calls_map _ (calls_call _ (Nat.zero_le _))
  · refine Law.calls_mono (n := 9000) ?_ (by simp [Move.isOracle, isRequest])
    simp only [lifting]
    refine calls_ite (calls_le (m := 0) (calls_via_one (check_oracles ..) (calls_one_each (fun _ => by exact calls_one _)
      (fun _ => box_quiet k _ _) _ _)) (fun _ => calls_map _ (calls_call _ le_rfl)) (by omega)) (calls_map _ (calls_call _ (Nat.zero_le _)))
  · trivial
  · refine Law.calls_mono (n := 20 * 1 + 0) ?_ (by simp [Move.isOracle, isRequest])
    simp only [lifting]
    exact calls_ite (calls_map _ (calls_resource (fun _ => by exact calls_one _)
      (fun _ _ => box_quiet k _ _) (fun _ _ _ _ _ _ => box_quiet k _ _) ..)) trivial
theorem lifting_moves (k table x u) : Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (Λ.lifting D C k table x u)
    (!x.isOracle && !isRequest Λ D x).toNat := by
  rcases x with (z | z) | ⟨i, r, x | ⟨x, y⟩⟩ | i | ⟨i, x⟩
  · exact calls_map _ (calls_call _ le_rfl)
  · exact calls_map _ (calls_call _ le_rfl)
  · exact calls_map _ (calls_one _)
  · simp only [lifting]
    refine calls_ite (calls_add (n := 0) (m := 1) (calls_via_zero _ (fun v => calls_no (fun _ => by exact calls_call _ le_rfl) _ _ v
      fun _ _ => box_quiet k _ _) 0) fun _ => calls_map _ (calls_one _)) (calls_map _ (calls_one _))
  · trivial
  · simp only [lifting]
    refine calls_ite (calls_map _ (Law.calls_mono (calls_resource (k := 0) (a := 0) (fun _ => by exact calls_call _ le_rfl)
      (fun _ _ => box_quiet k _ _) (fun _ _ _ _ _ _ => box_quiet k _ _) ..) (Nat.zero_le _))) trivial

/-- The calls below the forger of vouchers. -/
abbrev Under (Λ : Form) := Prog (Λ.W.Use ⊕ Oracle) (Two Vouchers.Use.Ans Oracle.Ans)
def down (z : Oracle) : Under Λ z.Ans := call (Sum.inr z)
def boxed (u : Λ.W.Use) : Under Λ u.Ans := call (Sum.inl u)
variable {o : Λ.W.Use → Bool}
theorem down_quiet (z) : Law.Calls (Sum.elim o fun _ => false) (down (Λ := Λ) z) 0 := calls_call _ le_rfl
theorem boxed_calls (u) : Law.Calls (Sum.elim o fun _ => false) (boxed (Λ := Λ) u) (o u).toNat := calls_call _ le_rfl
theorem hosting_labels (seen x g) : Law.Calls (Sum.elim Vouchers.Use.isLabel fun _ => false)
    (Λ.hosting D down boxed seen x g) x.isOracle.toNat := by
  obtain ⟨w, s, l⟩ := g
  rcases x with (z | z) | ⟨i, r, x⟩ | i | ⟨i, x⟩
  · exact calls_map _ (calls_one _)
  · exact calls_map _ (calls_one _)
  · simp only [Form.hosting]
    exact calls_ite (calls_map _ (calls_via_zero _ (fun v => calls_no down_quiet _ _ v fun _ _ => boxed_calls _) _)) trivial
  · trivial
  · simp only [Form.hosting]
    exact calls_ite (calls_map _ (calls_resource (k := 0) (a := 0) down_quiet (fun _ _ => boxed_calls _)
      (fun _ _ _ _ _ _ => boxed_calls _) ..)) trivial
theorem hosting_vouches (seen x g) : Law.Calls (Sum.elim Vouchers.Use.isVouch fun _ => false)
    (Λ.hosting D down boxed seen x g) (isRequest Λ D x).toNat := by
  obtain ⟨w, s, l⟩ := g
  rcases x with (z | z) | ⟨i, r, x⟩ | i | ⟨i, x⟩
  · exact calls_map _ (down_quiet _)
  · exact calls_map _ (boxed_calls _)
  · simp only [Form.hosting]
    exact calls_ite (calls_map _ (calls_via_zero _ (fun v => calls_no down_quiet _ _ v fun _ _ => boxed_calls _) _)) trivial
  · trivial
  · simp only [Form.hosting]
    exact calls_ite (calls_map _ (calls_resource (k := 0) (a := 1) down_quiet (fun _ _ => boxed_calls _)
      (fun _ _ _ _ _ _ => boxed_calls _) ..)) trivial
/-- A count for the run of the adversary is a count for the forger of vouchers. -/
theorem toVouchers_calls (A : Λ.Adversary D) (seen) (h : ∀ d : Table × (Party → Graupel.State Λ.E),
    (∀ i, (∀ r, (d.2 i).run r = .idle) ∧ ∀ rid, (d.2 i).batch rid = none) → ∀ y,
    Law.Calls (Sum.elim o fun _ => false) ((A y).serve (Λ.hosting D down boxed seen)
      (⟨d.1, C.toList.map .corrupt⟩, fun i => State.first Λ seen.1 (d.2 i), [])) n) :
    Law.Calls o (Λ.toVouchers D C A seen) n := by
  refine calls_map _ (calls_keeps _ (Law.calls_bind.2 (spends_of_both (k := 0) (calls_via_zero _ (r := down) down_quiet 0)
    (leaves_via _ (P := fun d : Table × (Party → Graupel.State Λ.E) =>
      ∀ i, (∀ r, (d.2 i).run r = .idle) ∧ ∀ rid, (d.2 i).batch rid = none) ?_) (Nat.zero_le _) fun d m u l => ?_)) _)
  · unfold deal
    exact leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  · exact calls_le (m := 0) (h d u _) (fun _ => trivial) (by simpa using l)
end Graupel.Outside.Counts
namespace Graupel.Outside
open Common Common.Threshold Counts
theorem lifting_counts : ∀ (Λ : Form) D C (A : Λ.Adversary D) qH M Qe (ω : Λ.Stage), Bounded Λ D A qH M Qe →
    Graupel.Bounded (Λ.named ω.1.1) Λ.T Λ.N (Λ.lift D C ω A) (qH + 9000 * M + 20 * Qe) M := fun Λ D C A qH M Qe ω b y =>
  ⟨calls_map _ (calls_keeps _ (calls_map _ (Law.calls_mono
      (calls_serve_three (lifting_oracles C ω.1 y.1) (b _).1 (b _).2.1 (b _).2.2 _) (by omega))) _),
    calls_map _ (calls_keeps _ (calls_map _ (calls_serve_one (lifting_moves C ω.1 y.1) (b _).2.1 _)) _)⟩
end Graupel.Outside
