import Model.AS.PDefs
import Model.PC.PMid
import Model.AM.SShape
/-! Shifts of the shares of the seed that vanish on a set L. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB
open E2E.PC (sdLaw sd_mass OnSd sdOf)
attribute [local instance] Semiring.natCast
attribute [local irreducible] unifT tab

theorem poly_mul {F : Type} [Field F] {n m : Nat} {g g' : F → F} (a : IsPoly (n + 1) g) (b : IsPoly m g') :
    IsPoly (n + m) fun x => g x * g' x := by
  cases m with
  | succ m => exact a.mul b
  | zero =>
    obtain ⟨c, e⟩ := b.exists_coeffs
    exact (IsPoly.zero _).congr fun x => by rw [e]; simp only [List.range_zero, MM.lsum_nil]; grind
theorem ptP_ne (i : Id) : ptP i ≠ 0 := placePt_ne (by decide) i
theorem ell_less (D : List Id) : ∃ g, IsPoly D.length g ∧ ∀ x, ell ptP D x = 1 + x * g x := by
  induction D with
  | nil => exact ⟨fun _ => 0, IsPoly.zero _, fun x => by simp only [ell, lprod_nil]; grind⟩
  | cons c D ih =>
    obtain ⟨g, a, b⟩ := ih
    refine ⟨_, ((ell_isPoly ptP D).smul (-ptP c)⁻¹).add (a.mono (Nat.le_succ _)), fun x => ?_⟩
    have := ptP_ne c
    have e : ell ptP (c :: D) x = (x - ptP c) * (-ptP c)⁻¹ * ell ptP D x := by simp only [ell, lprod_cons]
    rw [e, b]; grind
theorem rebase {f : Nat} {D L : List Id} (l : (D ++ L).length ≤ f) (y : FP) (c' : Nat → FP) : ∃ c : Nat → FP, ∀ x,
    y * ell ptP L x + zero1 ptP f L c x = y * ell ptP (D ++ L) x + zero1 ptP f (D ++ L) c' x := by
  obtain ⟨g, a, b⟩ := ell_less D
  rw [List.length_append] at l
  obtain ⟨c, e⟩ := (((a.smul y).mono (show _ ≤ f - L.length by omega)).add
    ((poly_mul (ell_isPoly ptP D) (IsPoly.of_coeffs (f - (D ++ L).length) c')).mono (by rw [List.length_append]; omega))).exists_coeffs
  refine ⟨c, fun x => ?_⟩
  have z : ell ptP (D ++ L) x = ell ptP D x * ell ptP L x := lprod_append ..
  unfold zero1; rw [← e, z]
  generalize MM.lsum (List.range (f - (D ++ L).length)) (fun k => c' k * x ^ k) = s
  rw [b]; grind

def Sd (m : Nat) : Prop := 5506 ≤ m ∧ m < 5518
noncomputable def dl (f : Nat) (L : List Id) (sd : Nat → Nat) (u : Raw) (j : Id) : Sec :=
  ⟨fun m => if Sd m then (sd (m - 5506) : FP) * ell ptP L (ptP j) + zero1 ptP f L (fun r => (rawOf u r).p m) (ptP j) else 0, fun _ => 0⟩
def addU (c : Nat → Nat → FP) (u : Raw) : Raw := fun r => (fun n => (u r).1 n + c n r, (u r).2)
noncomputable def Av (f : Nat) (L : List Id) (F : (Id → Sec) → Rat) : Rat := sdLaw.E fun sd => (unifT Raw).E fun u => F (dl f L sd u)
variable {f : Nat} {L D : List Id}
theorem dl_on (sd u j) : OnSd (dl f L sd u j) := ⟨fun n h => if_neg (by unfold Sd; omega), fun _ => rfl⟩
theorem add_dl (o : Sec) (sd u) {j} (m : j ∈ L) : o.add (dl f L sd u j) = o :=
  PB.Tr.Sec.ext' (fun n => by simp only [Sec.add, dl, zero1, ell_pt ptP m]; split <;> grind) fun n => by simp only [Sec.add, dl]; grind
theorem raw_mass : (unifT Raw).mass = 1 := @PF.unifT_mass Raw _ ⟨fun _ => (fun _ => 0, fun _ => 0)⟩
theorem redo (c : Raw → Nat → Nat → FP) (G : Raw → Rat) : (unifT Raw).E G = (unifT Raw).E fun u => (unifT Raw).E fun u' => G (addU (c u') u) := by
  rw [E_comm, E_congr _ fun u' => PF.unifT_inj (addU (c u')) (fun a b e => funext fun r => ?_) G, PF.E_one raw_mass]
  have := congrFun e r
  exact Prod.ext (funext fun n => by have := congrFun (congrArg Prod.fst this) n; simp only [addU] at this; grind) (congrArg (·.2) this :)
theorem raw_q (c u r) : (rawOf (addU c u) r).q = (rawOf u r).q := by unfold rawOf; split <;> rfl
theorem zero_addU (hf : f ≤ 63) (c u) {m : Nat} (hm : m < 673664 ∨ ∀ r, c m r = 0) (x : FP) :
    zero1 ptP f L (fun r => (rawOf (addU c u) r).p m) x = zero1 ptP f L (fun r => (rawOf u r).p m) x + zero1 ptP f L (c m) x := by
  have : MM.lsum (List.range (f - L.length)) (fun r => (rawOf (addU c u) r).p m * x ^ r) =
      MM.lsum (List.range (f - L.length)) (fun r => (rawOf u r).p m * x ^ r) + MM.lsum (List.range (f - L.length)) fun r => c m r * x ^ r := by
    rw [← MM.lsum_add]
    refine MM.lsum_congr fun r hr => ?_
    have := List.mem_range.1 hr
    simp only [rawOf, dif_pos (show r < 63 by omega), ofFin, addU]
    split
    · grind
    · rw [hm.resolve_left ‹_›]; grind
  unfold zero1; rw [this]; grind
theorem av_rebase (l : (D ++ L).length ≤ f) (hf : f ≤ 63) (F : (Id → Sec) → Rat) :
    Av f L F = (unifT Raw).E fun u => Av f (D ++ L) fun Δ => F fun j => (dl f L (fun _ => 0) u j).add (Δ j) := by
  unfold Av
  rw [E_comm (unifT Raw)]
  refine E_congr _ fun sd => ?_
  obtain ⟨c, e⟩ := axiomOfChoice fun x : Raw × Nat => rebase l (sd (x.2 - 5506) : FP) fun r => (rawOf x.1 r).p x.2
  rw [redo fun u' m => c (u', m)]
  refine E_congr _ fun u => E_congr _ fun u' => congrArg F (funext fun j => PB.Tr.Sec.ext' (fun m => ?_) fun m => ?_)
  · simp only [dl, Sec.add]; split
    · rename_i h
      rw [zero_addU hf _ _ (.inl (by have := h.2; omega)), ← e (u', m), Semiring.natCast_zero]; grind
    · grind
  · simp only [dl, Sec.add]; grind
theorem av_le {F : (Id → Sec) → Rat} {x : Rat} (h0 : 0 ≤ x) (h : ∀ Δ, F Δ ≤ x) : Av f L F ≤ x :=
  PC.E_le h0 fun _ _ => PC.E_le h0 fun _ _ => h _
theorem av_comm {β : Type} (d : Dist β) (F : (Id → Sec) → β → Rat) : Av f L (fun Δ => d.E (F Δ)) = d.E fun b => Av f L (F · b) := by
  unfold Av; rw [E_comm d]; exact E_congr _ fun sd => E_comm ..
theorem av_congr {F F' : (Id → Sec) → Rat} (h : ∀ sd u, F (dl f L sd u) = F' (dl f L sd u)) : Av f L F = Av f L F' :=
  E_congr _ fun sd => E_congr _ (h sd)
theorem sd_dl (l : L.length ≤ f) (hf : f ≤ 63) (O : Id → Sec) (sd u) :
    sdOf (secOf olds fun j => (O j).add (dl f L sd u j)) = tab 12 fun m => (secOf olds O).p (5506 + m) + (sd m : FP) :=
  PB.Alg.tab_congr fun m hm => by
    have a := ((PB.Tr.fitS_at l olds ⟨fun _ => (sd m : FP), fun _ => 0⟩).1 0).add (zero1_fit ptP l (fun r => (rawOf u r).p (5506 + m)) olds)
    have b := a.eq_interp (placePt_distinct (by decide) ((List.nodup_finRange 256).sublist List.filter_sublist) (.inl fun _ => mem_olds.1))
      (by show _ ≤ olds.length; rw [olds_len]; omega)
    simp only [secOf, Sec.add, dl, if_pos (show Sd (5506 + m) by unfold Sd; omega), Nat.add_sub_cancel_left]
    rw [interp_add]
    exact congrArg _ (b.symm.trans (Semiring.add_zero _))
/-- The outputs of the first pass of a key generation. -/
theorem first_dl {R : Par} (k : R.kind = .keygen) (hf : R.f ≤ 63) (cs a w) (d : KeyDraw) (u u' : Raw) (e : Sec) (j : Id) :
    (e.add (((newK a w d).sub a).at R.cOld j)).add (zeroS R cs (addU (fun m r => if Sd m then (rawOf u' r).p m else 0) u) j) =
      ((e.add (((newK a w { d with sd := fun _ => 0 }).sub a).at R.cOld j)).add (zeroS R cs u j)).add (dl R.f R.cOld d.sd u' j) := by
  refine PB.Tr.Sec.ext' (fun m => ?_) fun m => by simp only [Sec.add, Sec.sub, Sec.at, zeroS, dl, raw_q, newK]; grind
  simp only [Sec.add, Sec.sub, Sec.at, zeroS, dl]
  by_cases h : Sd m
  · have h' := h; unfold Sd at h'
    have n : ∀ d : KeyDraw, (newK a w d).p m = (d.sd (m - 5506) : FP) := fun d => by
      simp only [newK]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h'.2]
    have o : ¬ offP R cs m := by unfold offP; rw [if_pos k]; omega
    rw [zero_addU hf _ _ (.inl (by omega))]
    simp only [n, if_neg o, if_pos h, Semiring.natCast_zero]; grind
  · have n : (newK a w { d with sd := fun _ => 0 }).p m = (newK a w d).p m := by
      unfold Sd at h; simp only [newK]
      by_cases x : m < 5506
      · by_cases x1 : m < 3840 <;> by_cases x2 : m < 3968 <;> by_cases x3 : m < 5504 <;> simp only [x, x1, x2, x3, if_true, if_false]
      · rw [if_neg (show ¬ m < 5518 by omega), if_neg (show ¬ m < 5518 by omega)]
    have z : zero1 ptP R.f R.cOld (fun _ => 0) (ptP j) = 0 := by
      unfold zero1; rw [MM.lsum_congr (g := fun _ => 0) fun r _ => by grind, MM.lsum_zero]; grind
    rw [zero_addU hf _ _ (.inr fun _ => if_neg h)]
    simp only [n, if_neg h, z]; split <;> grind

end E2E.AS
