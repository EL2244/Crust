import OutsideTables.Proof.Wire.Parts.Tools
import OutsideTables.Proof.Wire.Parts.Law
import Common.Tools.Ring

/-! # Under fixed cells that are tied, both boards send the same messages -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Parts
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p}

variable (R) in
abbrev Fn := (c : Cell R) → c.Val R
abbrev ofTable (z : Table R) : Cell R := .inl (.inr z)
abbrev ofHidden (z : Hidden) : Cell R := .inl (.inl z)
/-- The cells that only one of the two boards reads. -/
def Late : Cell R → Prop
  | .inl (.inl _) | .inl (.inr (.makers _)) | .inl (.inr (.parts _)) | .inl (.inr (.seeds _)) | .inr (.gifts _) => True
  | _ => False
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (g : Fn R)
/-- The cells of the two boards under one name are tied. -/
def Linked (J : Job R) (n : Name) (l : (Pads p × Strands R) × (p.Helper → p.Holder → Word)) (r : (Tokens R × Gifts R) × (p.Helper → Word)) : Prop :=
  Tied C (J.order.signers \ Cs) n (fun a => modq (J.noise n a).1)
    (fun a κ => g (.inr (.oracle (.cover n a (κ + J.ν.token n a).1 ((κ + J.ν.token n a).2 true)))))
    (fun a κ => g (.inr (.oracle (.wrap n a (κ + J.ν.token n a).1)))) l.1 r.1 ∧ ∀ a, r.2 a = ∑ j ∈ J.order.signers \ Cs, l.2 a j
/-- What a function gives at these cells. -/
def leftOf (f : Fn R) (n : Name) : (Pads p × Strands R) × (p.Helper → p.Holder → Word) :=
  ((f (ofTable (.makers n)), f (ofTable (.parts n))), f (ofTable (.seeds n)))
def rightOf (f : Fn R) (n : Name) : (Tokens R × Gifts R) × (p.Helper → Word) :=
  ((f (ofHidden (.tokens n)), f (.inr (.gifts n))), f (ofHidden (.seeds n)))

theorem shared_rest (W : Desk R) (l : Label R) : Only (¬ Late ·) (rest C W l : Work R _) :=
  only_bind (only_each fun _ => only_call id) fun _ => trivial
theorem shared_rows (z : Home p) (a : p.Helper) : Only (¬ Late ·) (rowsOf z a : Work R _) := only_map _ (only_call id)

variable {g} {f f' : Fn R} (e : ∀ c, ¬ Late c → f c = g c) (e' : ∀ c, ¬ Late c → f' c = g c)
include e e'
theorem same {α : Type} {q : Work R α} (h : Only (¬ Late ·) q) : fixed f q = fixed f' q :=
  fixed_congr (fun c hc => (e c hc).trans (e' c hc).symm) h

/-! ## The hand-off -/
theorem handBy_congr {gift gift' : Name → Work R (Gift R × (Bool → Word))} {commit commit' : Name → Work R Long} (a : p.Helper) (b : Name) (x : Order p)
    (B : Board R) (hg : ∀ i : Fin p.most, ∃ y y', fixed f (gift (nameOf b i)) = .pure y ∧ fixed f' (gift' (nameOf b i)) = .pure y' ∧
      y.1.1 = y'.1.1 ∧ y.1.2.2 = y'.1.2.2 ∧ y.2 = y'.2)
    (hc : ∀ i : Fin p.most, fixed f (commit (nameOf b i)) = fixed f' (commit' (nameOf b i))) :
    fixed f (handBy C Cs gift (fun t => rowsOf (.kits b t) a) commit a b x B) = fixed f' (handBy C Cs gift' (fun t => rowsOf (.kits b t) a) commit' a b x B) := by
  simp only [handBy, fixed_bind]
  refine congrArg₂ PMF.bind ?_ (funext fun _ => congrArg₂ PMF.bind (same e e' (only_each fun _ => only_ite (fun _ => shared_rows ..) fun _ => trivial))
    (funext fun _ => congrArg₂ PMF.bind ?_ (funext fun _ => congrArg₂ PMF.bind
      (same e e' (only_each fun _ => only_ite (fun _ => only_call id) fun _ => trivial)) rfl)))
  · simp only [fixed_each, apply_ite (fixed _), fixed_bind, fixed_pure, fixed_sample]
    refine congrArg _ (funext fun i => ?_)
    obtain ⟨y, y', h₁, h₂, h₃, h₄, h₅⟩ := hg i
    simp only [h₁, h₂, PMF.pure_bind, h₃, h₄, h₅]
  · simp only [fixed_each, apply_ite (fixed _), fixed_pure, hc]
theorem hand_eq (ok : p.Ok) {a : p.Helper} (ha : a ∉ C) (b : Name) (J : Job R) (B : Board R) (hJ : B.jobs b = some J)
    (h : ∀ i : Fin p.most, Linked C Cs g J (nameOf b i) (leftOf f (nameOf b i)) (rightOf f' (nameOf b i))) :
    fixed f ((rowForm C Cs).hand a b J B) = fixed f' ((partForm C Cs).hand a b J B) := by
  have tok : J.ν.token = (B.desk.naming b).token := by simp [Desk.naming, Board.desk, hJ]
  unfold Linked at h
  rw [tok] at h
  have o (z) : f (.inr (.oracle z)) = g (.inr (.oracle z)) := e _ id
  have o' (z) : f' (.inr (.oracle z)) = g (.inr (.oracle z)) := e' _ id
  simp only [rowForm, partForm, partHand]
  refine handBy_congr C Cs e e' a b J.order B (fun i => ?_) fun i => ?_
  · obtain ⟨⟨t, c, w⟩, -⟩ := h i
    generalize hn : nameOf b i = n at *
    have nb : n.unpair.1 = b := by rw [← hn, Nat.unpair_pair]
    have r : f (.inr (.rows (.attempt n))) = f' (.inr (.rows (.attempt n))) := (e _ id).trans (e' _ id).symm
    have t : (rightOf f' n).1.1 a = (∑ j ∈ J.order.signers \ Cs, (leftOf f n).1.2 a j).2.2 := t a
    by_cases k : Keeps n a
    · have wa : a ∈ p.wide n := by obtain ⟨t, rfl⟩ := k; exact ok.keepers.2 _ _
      have c := c a (mem_sdiff.2 ⟨wa, ha⟩)
      simp only [gift, Board.tokens, if_pos k, if_pos wa, nb] at c ⊢
      refine ⟨_, _, rfl, rfl, by simp only [r], Prod.ext ?_ ?_, ?_⟩
      · refine Eq.trans ?_ c.symm
        rw [t, ← o, sub_sub]; rfl
      · refine Eq.trans ?_ (w a).symm
        rw [t, ← o]; rfl
      · funext x
        show (if x = true then f (.inr (.oracle (.show n a true (((∑ j ∈ J.order.signers \ Cs, (leftOf f n).1.2 a j).2.2 + (B.desk.naming b).token n a).2 true)))) else
          f (.inr (.oracle (.show n a false (((∑ j ∈ J.order.signers \ Cs, (leftOf f n).1.2 a j).2.2 + (B.desk.naming b).token n a).2 false))))) =
          (if x = true then f' (.inr (.oracle (.show n a true (((rightOf f' n).1.1 a + (B.desk.naming b).token n a).2 true)))) else
          f' (.inr (.oracle (.show n a false (((rightOf f' n).1.1 a + (B.desk.naming b).token n a).2 false)))) : Word)
        rw [o, o, o', o', t]
    · simp only [gift, if_neg k]
      refine ⟨_, _, rfl, rfl, by simp only [r], Prod.ext ?_ rfl, rfl⟩
      show (if a ∈ p.wide n then modq (J.noise n a).1 + padOf C n (leftOf f n).1.1 a else 0) = if a ∈ p.wide n then ((rightOf f' n).1.2 a).1 else 0
      split_ifs with wa
      · rw [c a (mem_sdiff.2 ⟨wa, ha⟩), if_neg k, sub_zero]
      · rfl
  · unfold sealing
    split_ifs
    · show PMF.pure (f (.inr (.oracle (.commit _ a (∑ j ∈ J.order.signers \ Cs, (leftOf f (nameOf b i)).2 a j + _))))) =
        PMF.pure (f' (.inr (.oracle (.commit _ a ((rightOf f' (nameOf b i)).2 a + _)))))
      rw [o, o', (h i).2 a]
    · rfl

end OutsideTables.Wire.Parts
