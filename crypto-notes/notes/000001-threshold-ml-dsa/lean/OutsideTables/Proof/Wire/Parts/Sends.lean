import OutsideTables.Proof.Wire.Parts.Fixed

/-! # The sums under the labels of signers -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Parts
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder)

/-- The sums of the two forms. -/
def rowTotal (l : Label R) (_ : l.Msg) (B : Board R) : Work R l.Msg := do
  let S := l.listing.signers; let x := l.position
  let lock ← tab .locks; let g ← tab (.guards x.kit); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
  pure (term (B.held l lock g) (honest C (.attempt x.attempt) fun a => ∑ j ∈ S \ Cs, π a j)
    (honest C (.coin l.listing.coin) fun a => ∑ j ∈ S \ Cs, e a j) l - (← rest C B.desk l))
def partTotal (l : Label R) (_ : l.Msg) (B : Board R) : Work R l.Msg := match l with
  | .list l => honest C (.coin l.coin) <$> hidden (.seeds l.coin)
  | .respond l i π v => B.responded C l i π v
  | l => do
    let x := l.position; let lock ← tab .locks; let g ← tab (.guards x.kit); let κ ← hidden (.tokens x.attempt)
    let w ← match l with | .answer .. => B.wraps C x.attempt | _ => pure 0
    pure (term (B.held l lock g) (fun t => (0, w t, honest C (.attempt x.attempt) κ t)) 0 l - (← rest C B.desk l))
theorem row_send : (rowForm (R := R) C Cs).send = sendBy Cs (rowTotal C Cs) := rfl
theorem part_send : (partForm (R := R) C Cs).send = sendBy Cs (partTotal C) := rfl
/-- At List only the streams of the coin are read. -/
def cleanTotal : (l : Label R) → l.Msg → Board R → Work R l.Msg
  | .list l, _, _ => (fun e : p.Helper → p.Holder → Word => honest C (.coin l.coin) fun a => ∑ j ∈ l.signers \ Cs, e a j) <$> tab (.seeds l.coin)
  | l, u, B => rowTotal C Cs l u B
theorem blur_total (l : Label R) (u : l.Msg) (B : Board R) : Blur (Cell.law R) (rowTotal C Cs l u B) (cleanTotal C Cs l u B) := by
  cases l
  case list l =>
    simp only [rowTotal, cleanTotal, rest, bind_assoc, pure_bind, term, sub_zero, map_eq_pure_bind]
    exact (Blur.drop _ _).trans ((Blur.drop _ _).trans ((Blur.drop _ _).trans (Blur.right _ fun e => Blur.drop _ _)))
  all_goals exact Blur.refl _

theorem rest_pure (f : Fn R) (W : Desk R) (l : Label R) : ∃ r, fixed f (rest C W l : Work R _) = .pure r := by
  have (z : Fin 3 → Home p) : fixed f (each 3 fun g => (mine (.rows (z g)) : Work R (p.Helper → Rows R))) = .pure fun g => f (.inr (.rows (z g))) :=
    (fixed_each ..).trans (each_pure' _)
  exact ⟨_, by rw [rest, fixed_bind, this, PMF.pure_bind]; rfl⟩
theorem sum_keepers {β : Type} [AddCommMonoid β] (ok : p.Ok) (n : Name) (φ : p.Helper → β) :
    ∑ a ∈ p.wide n \ C, (if Keeps n a then φ a else 0) = ∑ t, honest C (.attempt n) φ t := by
  rw [← sum_filter]
  simp only [honest, ← ite_not (p.keeper (.attempt n) _ ∈ C)]
  rw [← sum_filter]
  refine (sum_bij (fun t _ => p.keeper (.attempt n) t) (fun t ht => ?_) (fun _ _ _ _ h => ok.keepers.1 _ h) (fun a ha => ?_) fun _ _ => rfl).symm
  · simp only [mem_filter, mem_univ, true_and, not_not, mem_sdiff] at ht ⊢
    exact ⟨⟨ok.keepers.2 _ _, by simpa using ht⟩, t, rfl⟩
  · obtain ⟨ha, t, rfl⟩ := mem_filter.1 ha
    exact ⟨t, by simpa using (mem_sdiff.1 ha).2, rfl⟩

variable {g f f' : Fn R} (e : ∀ c, ¬ Late c → f c = g c) (e' : ∀ c, ¬ Late c → f' c = g c)
theorem list_eq (l : Listing p) (u) (B : Board R) {J : Job R} (hS : J.order.signers = l.signers)
    (h : Linked C Cs g J l.coin (leftOf f l.coin) (rightOf f' l.coin)) :
    fixed f (cleanTotal C Cs (.list l) u B) = fixed f' (partTotal C (.list l) u B) := by
  show PMF.pure (honest C (.coin l.coin) fun a => ∑ j ∈ l.signers \ Cs, (leftOf f l.coin).2 a j) = PMF.pure (honest C (.coin l.coin) (rightOf f' l.coin).2)
  rw [← hS, funext h.2]
include e e'
theorem plain_eq (l : Label R) (hl : (∃ a i π, l = .mask a i π) ∨ ∃ a i π v, l = .open a i π v) (u) (B : Board R) :
    fixed f (cleanTotal C Cs l u B) = fixed f' (partTotal C l u B) := by
  obtain ⟨r, hr⟩ := rest_pure C f B.desk l
  have hr' := (same e e' (shared_rest C B.desk l)).symm.trans hr
  have k : f (ofTable .locks) = f' (ofTable .locks) := (e _ id).trans (e' _ id).symm
  have s : f (ofTable (.guards l.position.kit)) = f' (ofTable (.guards l.position.kit)) := (e _ id).trans (e' _ id).symm
  have a : fixed f (cleanTotal C Cs l u B) = .pure (term (B.held l (f (ofTable .locks)) (f (ofTable (.guards l.position.kit)))) 0 0 l - r) := by
    rcases hl with ⟨a, i, π, rfl⟩ | ⟨a, i, π, v, rfl⟩ <;> exact (fixed_bind f (rest C B.desk _) _).trans (by rw [hr, PMF.pure_bind]; rfl)
  have b : fixed f' (partTotal C l u B) = .pure (term (B.held l (f' (ofTable .locks)) (f' (ofTable (.guards l.position.kit)))) 0 0 l - r) := by
    rcases hl with ⟨a, i, π, rfl⟩ | ⟨a, i, π, v, rfl⟩ <;> exact (fixed_bind f' (rest C B.desk _) _).trans (by rw [hr', PMF.pure_bind]; rfl)
  rw [a, b, k, s]
variable {l : Listing p} {i : ℕ} {B : Board R} {J : Job R} (hJ : B.jobs (l.at i).attempt.unpair.1 = some J) (hS : J.order.signers = l.signers)
  (h : Linked C Cs g J (l.at i).attempt (leftOf f (l.at i).attempt) (rightOf f' (l.at i).attempt))
include hJ hS h
theorem answer_eq (π v y u) : fixed f (cleanTotal C Cs (.answer l i π v y) u B) = fixed f' (partTotal C (.answer l i π v y) u B) := by
  obtain ⟨r, hr⟩ := rest_pure C f B.desk (.answer l i π v y)
  have hr' := (same e e' (shared_rest C B.desk _)).symm.trans hr
  generalize hn : (l.at i).attempt = n at *
  have tok : J.ν.token = (B.desk.naming n.unpair.1).token := by simp [Desk.naming, Board.desk, hJ]
  have k : f (ofTable .locks) = f' (ofTable .locks) := (e _ id).trans (e' _ id).symm
  have s : f (ofTable (.guards (l.at i).kit)) = f' (ofTable (.guards (l.at i).kit)) := (e _ id).trans (e' _ id).symm
  let t := honest C (.attempt n) fun a => ∑ j ∈ l.signers \ Cs, (leftOf f n).1.2 a j
  have w : fixed f' (B.wraps C n) = .pure fun x => (t x).2.1 := by
    refine (fixed_each f' _).trans (Eq.trans (congrArg _ (funext fun x => ?_)) (each_pure' _))
    simp only [t, honest]
    split_ifs
    · rfl
    · show PMF.pure (f' (.inr (.oracle (.wrap n _ ((rightOf f' n).1.1 _ + (B.desk.naming n.unpair.1).token n _).1))) - ((rightOf f' n).1.2 _).2.1) = _
      rw [h.1.wrap, e' _ id, tok, hS, sub_sub_cancel]
  have a : fixed f (cleanTotal C Cs (.answer l i π v y) u B) =
      .pure (term (B.held (.answer l i π v y) (f (ofTable .locks)) (f (ofTable (.guards (l.at i).kit)))) t 0 (.answer l i π v y) - r) := by
    subst hn
    exact (fixed_bind f (rest C B.desk _) _).trans (by rw [hr, PMF.pure_bind]; rfl)
  have b : fixed f' (partTotal C (.answer l i π v y) u B) =
      .pure (term (B.held (.answer l i π v y) (f' (ofTable .locks)) (f' (ofTable (.guards (l.at i).kit))))
        (fun x => (0, (t x).2.1, honest C (.attempt n) (rightOf f' n).1.1 x)) 0 (.answer l i π v y) - r) := by
    subst hn
    refine (fixed_bind f' (B.wraps C (l.at i).attempt) _).trans ?_
    rw [w, PMF.pure_bind]
    exact (fixed_bind f' (rest C B.desk _) _).trans (by rw [hr', PMF.pure_bind]; rfl)
  have c (x) : honest C (.attempt n) (rightOf f' n).1.1 x = (t x).2.2 := by
    simp only [t, honest]
    split_ifs
    · rfl
    · rw [h.1.token, hS]
  rw [a, b, k, s]
  simp only [term, c]
theorem respond_eq (ok : p.Ok) (fine : J.Fine C) (π v u) :
    fixed f (cleanTotal C Cs (.respond l i π v) u B) = fixed f' (partTotal C (.respond l i π v) u B) := by
  obtain ⟨r, hr⟩ := rest_pure C f B.desk (.respond l i π v)
  have hr' := (same e e' (shared_rest C B.desk _)).symm.trans hr
  generalize hn : (l.at i).attempt = n at *
  have tok : J.ν.token = (B.desk.naming n.unpair.1).token := by simp [Desk.naming, Board.desk, hJ]
  let t := fun a => ∑ j ∈ l.signers \ Cs, (leftOf f n).1.2 a j
  let V : p.Helper → Vec 5 Fq := fun a =>
    g (.inr (.oracle (.cover n a ((rightOf f' n).1.1 a + J.ν.token n a).1 (((rightOf f' n).1.1 a + J.ν.token n a).2 true))))
  have a : fixed f (cleanTotal C Cs (.respond l i π v) u B) =
      .pure (scale π.chal (B.values 0 0 0).s₁ + ∑ x, (honest C (.attempt n) t x).1 - r : Vec 5 Fq) := by
    subst hn
    exact (fixed_bind f (rest C B.desk _) _).trans (by rw [hr, PMF.pure_bind]; rfl)
  have b : fixed f' (partTotal C (.respond l i π v) u B) =
      .pure (B.response n π.chal - r - ∑ a ∈ p.wide n \ C, ((rightOf f' n).1.2 a).1 - ∑ x, honest C (.attempt n) V x : Vec 5 Fq) := by
    subst hn
    refine (fixed_bind f' (rest C B.desk _) _).trans ?_
    rw [hr', PMF.pure_bind, fixed_bind, fixed_each]
    refine (congrArg (PMF.bind · _) (Eq.trans (congrArg _ (funext fun x => ?_)) (each_pure' (honest C (.attempt (l.at i).attempt) V)))).trans
      (PMF.pure_bind ..)
    simp only [V, honest]
    split_ifs
    · rfl
    · rw [← e' _ id, tok]; rfl
  have y : ∑ a ∈ p.wide n \ C, ((rightOf f' n).1.2 a).1 =
      modq (∑ a, J.noise n a).1 - (∑ x, (honest C (.attempt n) t x).1 + ∑ x, honest C (.attempt n) V x) := by
    have z : ∑ a ∈ p.wide n \ C, padOf C n (leftOf f n).1.1 a = 0 := by
      simp only [padOf, ← Prod.fst_sum, Proof.Pad.sum_signed, Prod.fst_zero]
    have m : ∑ a ∈ p.wide n \ C, modq (J.noise n a).1 = modq (∑ a, J.noise n a).1 := by
      rw [Prod.fst_sum, modq_sum]
      exact sum_subset (subset_univ _) fun a _ ha => by rw [(fine.2 n a).1 ha, modq_zero]
    have q (x) : (honest C (.attempt n) t x).1 + honest C (.attempt n) V x = honest C (.attempt n) (fun a => (t a).1 + V a) x := by
      simp only [honest]; split_ifs <;> simp
    rw [sum_congr rfl h.1.cover, sum_sub_distrib, sum_add_distrib, z, m, add_zero, ← sum_add_distrib, sum_congr rfl fun x _ => q x, ← sum_keepers C ok, hS]
  have nz : B.noise n = J.noise n := by simp [Board.noise, hJ]
  rw [a, b, y, Board.response, nz]
  exact congrArg _ (by abel)

end OutsideTables.Wire.Parts
