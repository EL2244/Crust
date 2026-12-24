import Common.Tools.Law
/-! # Labels of a uniform table may be exchanged along a map that grows during a run -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Function Common
open scoped ENNReal

variable {L V Q α σ : Type} {R : Q → Type} [Fintype L] [Fintype V] [Nonempty V]

/-- The table `w` on the labels in `D`, and `M` elsewhere. -/
def piece (D : L → Prop) (w M : L → V) : L → V := fun l => if D l then w l else M l

/-- Two uniform tables, cut along a set of labels, give a uniform table. -/
theorem mean_piece (D : L → Prop) (g : (L → V) → ℝ≥0∞) :
    mean (unif (L → V)) (fun N => mean (unif (L → V)) fun M => g (piece D N M)) = mean (unif (L → V)) g := by
  let e : (L → V) × (L → V) ≃ (L → V) × (L → V) := Involutive.toPerm (fun x => (piece D x.1 x.2, piece D x.2 x.1)) fun x => by
    ext l <;> simp only [piece] <;> split_ifs <;> rfl
  calc _ = mean (unif ((L → V) × (L → V))) fun x => g (e x).1 := (mean_unif_prod fun x => g (e x).1).symm
    _ = mean (unif ((L → V) × (L → V))) fun x => g x.1 := mean_unif_equiv e fun x => g x.1
    _ = _ := by simp only [mean_unif_prod, mean_const]

/-- Part of a table may be drawn first. -/
theorem mean_piece_grow {D D' : L → Prop} (sub : ∀ l, D l → D' l) (w : L → V) (g : (L → V) → ℝ≥0∞) :
    mean (unif (L → V)) (fun M => g (piece D w M)) =
      mean (unif (L → V)) fun N => mean (unif (L → V)) fun M => g (piece D' (piece D w N) M) := by
  rw [← mean_piece D' fun M => g (piece D w M)]
  congr 1; funext N; congr 1; funext M; congr 1; funext l
  simp only [piece]
  by_cases a : D l
  · simp [a, sub l a]
  · simp [a]

/-- A relation that is one to one. -/
structure OneToOne (link : L → L → Prop) : Prop where
  right : ∀ a b b', link a b → link a b' → b = b'
  left : ∀ a a' b, link a b → link a' b → a = a'

omit [Fintype V] [Nonempty V] in
theorem OneToOne.perm {link : L → L → Prop} (o : OneToOne link) : ∃ π : Equiv.Perm L, ∀ a b, link a b → π b = a := by
  obtain ⟨π, e⟩ := Equiv.Perm.exists_extending_pair (α := {x : L × L // link x.1 x.2}) (fun x => x.1.2) (fun x => x.1.1)
    (fun x y h => Subtype.ext (Prod.ext (o.left _ _ _ x.2 (by simpa only [show x.1.2 = y.1.2 from h] using y.2)) h))
    (fun x y h => Subtype.ext (Prod.ext h (o.right _ _ _ x.2 (by simpa only [show x.1.1 = y.1.1 from h] using y.2))))
  exact ⟨π, fun a b r => e ⟨(a, b), r⟩⟩

/-- Two hosts read a table. On each state of an invariant they give the same answer if the tables agree along a one to one
relation, which only grows. -/
structure Relabels (h h' : (L → V) → (x : Q) → σ → PMF (R x × σ)) (Inv : σ → Prop) (link : σ → L → L → Prop) : Prop where
  one : ∀ s, Inv s → OneToOne (link s)
  keeps : ∀ M x s, Inv s → ∀ r ∈ (h M x s).support, Inv r.2 ∧ ∀ a b, link s a b → link r.2 a b
  same : ∀ M M' x s, Inv s → (∀ a b, link s a b → M a = M' b) → h M x s = h' M' x s

variable {h h' : (L → V) → (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop} {link : σ → L → L → Prop}

theorem Relabels.from (c : Relabels h h' Inv link) (F : α × σ → ℝ≥0∞) (p : Prog Q R α) : ∀ s, Inv s → ∀ w w' : L → V,
    (∀ a b, link s a b → w a = w' b) →
    mean (unif (L → V)) (fun M => mean (lawWith (h (piece (fun a => ∃ b, link s a b) w M)) p s) F) =
      mean (unif (L → V)) fun M => mean (lawWith (h' (piece (fun b => ∃ a, link s a b) w' M)) p s) F := by
  induction p with
  | ret a => intro s _ w w' _; rfl
  | draw l k ih =>
    intro s i w w' e
    simp only [lawWith, mean_bind]
    rw [mean_comm, mean_comm (unif (L → V))]
    exact congrArg _ (funext fun b => ih b s i w w' e)
  | ask x k ih =>
    intro s i w w' e
    have agree (M M' : L → V) (a b) (r : link s a b) :
        piece (fun a => ∃ b, link s a b) w M a = piece (fun b => ∃ a, link s a b) w' M' b := by
      simp only [piece]; rw [if_pos ⟨b, r⟩, if_pos ⟨a, r⟩, e a b r]
    let μ := h (piece (fun a => ∃ b, link s a b) w w) x s
    have right (M') : h' (piece (fun b => ∃ a, link s a b) w' M') x s = μ := (c.same _ _ x s i (agree w M')).symm
    have left (M) : h (piece (fun a => ∃ b, link s a b) w M) x s = μ := (c.same _ _ x s i (agree M w')).trans (right w')
    simp only [lawWith, mean_bind, left, right]
    rw [mean_comm, mean_comm (unif (L → V))]
    refine mean_congr μ fun r hr => ?_
    obtain ⟨i', grow⟩ := c.keeps _ x s i r hr
    have o := c.one _ i'
    obtain ⟨π, hπ⟩ := o.perm
    rw [mean_piece_grow (D' := fun a => ∃ b, link r.2 a b) (fun a ⟨b, q⟩ => ⟨b, grow a b q⟩) w
        fun M => mean (lawWith (h M) (k r.1) r.2) F,
      mean_piece_grow (D' := fun b => ∃ a, link r.2 a b) (fun b ⟨a, q⟩ => ⟨a, grow a b q⟩) w'
        fun M => mean (lawWith (h' M) (k r.1) r.2) F,
      ← mean_unif_equiv (π.symm.arrowCongr (Equiv.refl V)) fun N => mean (unif (L → V)) fun M =>
        mean (lawWith (h' (piece (fun b => ∃ a, link r.2 a b) (piece (fun b => ∃ a, link s a b) w' N) M)) (k r.1) r.2) F]
    refine congrArg _ (funext fun N => ih r.1 r.2 i' _ _ fun a b q => ?_)
    simp only [piece]
    by_cases d : ∃ b, link s a b
    · obtain ⟨b', q'⟩ := d
      obtain rfl := o.right _ _ _ q (grow _ _ q')
      rw [if_pos ⟨b, q'⟩, if_pos ⟨a, q'⟩, e a b q']
    · rw [if_neg d, if_neg fun ⟨a', q'⟩ => d ⟨b, o.left _ _ _ (grow _ _ q') q ▸ q'⟩]
      simp [hπ a b q]

/-- From a state with no link, the two hosts give the same run on a uniform table. -/
theorem Relabels.run (c : Relabels h h' Inv link) (F : α × σ → ℝ≥0∞) (p : Prog Q R α) {s : σ} (i : Inv s)
    (n : ∀ a b, ¬ link s a b) :
    mean (unif (L → V)) (fun M => mean (lawWith (h M) p s) F) = mean (unif (L → V)) fun M => mean (lawWith (h' M) p s) F := by
  have e := c.from F p s i (Classical.arbitrary _) (Classical.arbitrary _) fun a b q => (n a b q).elim
  have l (w M : L → V) : piece (fun a => ∃ b, link s a b) w M = M := funext fun a => if_neg fun ⟨b, q⟩ => n a b q
  have r (w M : L → V) : piece (fun b => ∃ a, link s a b) w M = M := funext fun b => if_neg fun ⟨a, q⟩ => n a b q
  simpa only [l, r] using e
end ExactSeeds.SlotBatch.Joined.Proof.Label
