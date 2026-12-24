import Faest.Proof.RealG1Defs
import Faest.Proof.Encode
/-! The real signer, split at `chall₁`; its second half against presampled challenges. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem sign_eq (k pk msg rho) :
    C.sign k pk msg rho = (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => C.signPost k pk mu rho := by
  unfold sign signPost phaseA
  simp only [Bind.bind, Pure.pure, Prog.bind_assoc', Prog.pure_bind']
  rfl

private theorem nc_hash (t i n) : NoCoin (C.hash t i n) := (noCoin_ask _).bind fun _ => noCoin_pure _

private theorem nc_grind (ch2 a) : ∀ fuel ctr, NoCoin (C.grind ch2 a fuel ctr)
  | 0, _ => noCoin_pure _
  | fuel + 1, ctr => by
    rw [grind]
    refine (nc_hash _ _ _).bind fun ch3 => ?_
    split
    · exact noCoin_pure _
    · exact nc_grind ch2 a fuel (ctr + 1)

theorem noCoin_phaseA (k pk mu rho) : NoCoin (C.phaseA k pk mu rho) := by
  unfold phaseA
  refine (nc_hash _ _ _).bind fun t => (nc_hash _ _ _).bind fun iv => NoCoin.bind ?_ fun uh => ?_
  · unfold uhash; split
    · exact noCoin_pure _
    · exact nc_hash _ _ _
  · refine NoCoin.bind ((noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _) fun com => ?_
    exact (noCoin_mapList (fun _ => (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ =>
      noCoin_pure _) _).bind fun _ => noCoin_pure _

theorem noCoin_signPost (k pk mu rho) : NoCoin (C.signPost k pk mu rho) := by
  refine (noCoin_phaseA k pk mu rho).bind fun D => ?_
  unfold tail
  refine (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => (nc_grind _ _ _ _).bind fun r => ?_
  split <;> exact noCoin_pure _

theorem wp_sampleUntil (n : Nat) (c : Cache C.P.M) (f) :
    wp (C.sampleUntil (S := C.O) n) c f = (C.sampleUntil (S := Sig.empty) n).expect fun l => f (l, c) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sampleUntil, sampleUntil, wp_bind, wp_bits, expect_bind, expect_bits]
    refine avg_congr fun a => ?_
    dsimp only
    split
    · rfl
    · rw [wp_bind, ih, expect_bind]; rfl

private theorem all_bits {S : Sig} {n : Nat} {β : Type} {P : β → Prop} {g : BitVec n → Prog S β}
    (h : ∀ a, All P (g a)) : All P ((bits n).bind g) :=
  all_bind.2 (all_of_forall h _)

theorem sampleUntil_length (S : Sig) (n : Nat) : All (fun l => l.length ≤ n) (C.sampleUntil (S := S) n) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [sampleUntil]
    refine all_bits fun a => ?_
    split
    · show [a].length ≤ n + 1; simp
    · exact ih.bind fun l hl => by show (a :: l).length ≤ n + 1; simpa using hl

/-- The result of the grinding loop on the answers `l`. -/
def gres (C : Ctx) : Nat → List C.Ans → Option (C.Key × BitVec 32)
  | _, [] => none
  | ctr, a :: l => if C.admissible (a.setWidth _) then some (a.setWidth _, BitVec.ofNat 32 ctr)
    else gres C (ctr + 1) l

def gq (C : Ctx) (ch2 : C.Ch2) (as : List C.K) (ctr : Nat) : Query := ⟨.H23, C.z3 ch2 as (BitVec.ofNat 32 ctr)⟩

theorem wp_grind (ch2 : C.Ch2) (as : List C.K) (f) : ∀ (fuel ctr : Nat) (c : Cache C.P.M),
    ctr + fuel ≤ 2 ^ 32 → (∀ j, ctr ≤ j → j < ctr + fuel → c.lookup (C.gq ch2 as j) = none) →
    wp (C.grind ch2 as fuel ctr) c f = (C.sampleUntil (S := Sig.empty) fuel).expect fun l =>
      f (C.gres ctr l, ((l.zipIdx ctr).map fun p => (C.gq ch2 as p.2, p.1)).reverse ++ c)
  | 0, _, _, _, _ => rfl
  | fuel + 1, ctr, c, hb, hf => by
    rw [grind, sampleUntil, hash, wp_bind, wp_bind,
      wp_ask_miss (q := ⟨.H23, C.z3 ch2 as (BitVec.ofNat 32 ctr)⟩) (hf ctr (Nat.le_refl _) (by omega)),
      expect_bind, expect_bits]
    refine avg_congr fun a => ?_
    simp only [wp_pure]
    split
    · next h => simp [gres, h, gq]
    · next h =>
      rw [expect_bind, wp_grind ch2 as f fuel (ctr + 1) _ (by omega)]
      · simp [gres, h, gq]
      · intro j h1 h2
        rw [lookup_cons_ne, hf j (by omega) (by omega)]
        intro e
        have := (z3_inj rfl (congrArg Query.inp e)).2.2
        have := ofNat32_inj (by omega) (by omega) this
        omega

theorem sampleUntil_gres (S : Sig) (n : Nat) :
    All (fun l => (n ≠ 0 → l ≠ []) ∧ (l ≠ [] → ∀ ctr, C.gres ctr l =
      if C.admissible (C.lastCh l) then some (C.lastCh l, BitVec.ofNat 32 (ctr + l.length - 1)) else none))
      (C.sampleUntil (S := S) n) := by
  induction n with
  | zero => exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | succ n ih =>
    rw [sampleUntil]
    refine all_bits fun a => ?_
    split
    · next h => exact ⟨fun _ => by simp, fun _ ctr => by simp [gres, lastCh, h]⟩
    · next h =>
      refine ih.bind fun l hl => ⟨fun _ => by simp, fun _ ctr => ?_⟩
      cases l with
      | nil => simp [gres, lastCh, h]
      | cons b l =>
        rw [gres, ite_eq_right h, hl.2 (by simp)]
        have : ctr + 1 + (b :: l).length - 1 = ctr + (a :: b :: l).length - 1 := by simp; omega
        rw [this]; rfl

private theorem toList_seven {α : Type} [Inhabited α] (z : α) (a : Vector α 7) :
    a.toList = a[0] :: (Vector.ofFn (n := 6) fun j => a.getD (j + 1) z).toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp
    | succ i =>
      have : i + 1 < 7 := by simpa using h1
      simp [Vector.getD, Array.getD, this]

private theorem one_le_ite {p : Prop} [Decidable p] {x : Rat} (h : p) : 1 ≤ if p then (1 : Rat) else x := by
  rw [ite_eq_left h]; exact Rat.le_refl
private theorem le_ite_neg {p : Prop} [Decidable p] {x y : Rat} (h : ¬ p) (hx : y ≤ x) :
    y ≤ if p then (1 : Rat) else x := by rw [ite_eq_right h]; exact hx

theorem q1Of_trOf (k pk mu D δ c1 c2) :
    C.q1Of mu (C.trOf k pk D δ c1 c2) = C.q1Of mu (C.trOf k pk D 0 0 0) := by simp only [q1Of, trOf]
theorem q2Of_trOf (k pk D δ c1 c2) :
    C.q2Of c1 (C.trOf k pk D δ c1 c2) = C.q2Of c1 (C.trOf k pk D 0 c1 0) := by simp only [q2Of, trOf]
theorem q3Of_trOf (k pk D δ c1 c2 a3) :
    C.q3Of c2 (C.trOf k pk D δ c1 c2) a3 = a3.zipIdx.map fun p =>
      (C.gq c2 (C.owfProve pk (C.ext pk.x k) (C.liftRows D.pre.Y) D.pre.ubar
        (C.maskShares D.pre.Y (C.gateRow (D.hs.map (·.1)))) c2).toList p.2, p.1) := by
  rw [toList_seven 0]; simp only [q3Of, trOf, gq]

open Classical in
theorem tail_le (k pk mu D) (c : Cache C.P.M) (f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    wp (C.tail k pk mu D) c f ≤ avg fun a1 : C.Ans => avg fun a2 : C.Ans =>
      (C.sampleUntil (S := Sig.empty) (2 ^ 32)).expect fun a3 =>
        let t := C.trOf k pk D (C.chalOf a3) (a1.setWidth _) (a2.setWidth _)
        if C.Def mu (a1.setWidth _) (a2.setWidth _) t c then 1 else
        f (C.outOf t a3, (C.q3Of (a2.setWidth _) t a3).reverse ++
          (C.q2Of (a1.setWidth _) t, a2) :: (C.q1Of mu t, a1) :: c) := by
  have hall := sampleUntil_gres (C := C) Sig.empty (2 ^ 32)
  have hpos : (2 ^ 32 : Nat) ≠ 0 := by decide
  have hg := fun ch2 as f c => wp_grind (C := C) ch2 as f (2 ^ 32) 0 c (by omega)
  unfold tail Def
  simp only [q3Of_trOf]
  simp only [q1Of_trOf k pk mu D (C.chalOf _), q2Of_trOf k pk D (C.chalOf _)]
  generalize (2 ^ 32 : Nat) = N at hall hpos hg ⊢
  by_cases h1 : c.lookup (C.q1Of mu (C.trOf k pk D 0 0 0)) = none
  case neg =>
    refine Rat.le_trans (wp_le _ _ fun r => (hf r).2) (le_avg fun a1 => le_avg fun a2 => ?_)
    refine le_expect_on hall fun a3 _ => ?_
    exact one_le_ite (Or.inl h1)
  rw [hash, wp_bind, wp_bind, wp_ask_miss (q := ⟨.H21, (C.q1Of mu (C.trOf k pk D 0 0 0)).inp⟩) h1]
  refine avg_mono fun a1 => ?_
  simp only [wp_pure]
  by_cases h2 : c.lookup (C.q2Of (a1.setWidth _) (C.trOf k pk D 0 (a1.setWidth _) 0)) = none
  case neg =>
    refine Rat.le_trans (wp_le _ _ fun r => (hf r).2) (le_avg fun a2 => ?_)
    refine le_expect_on hall fun a3 _ => ?_
    exact one_le_ite (Or.inr (Or.inl h2))
  rw [hash, wp_bind, wp_bind, wp_ask_miss
    (q := ⟨.H22, (C.q2Of (a1.setWidth _) (C.trOf k pk D 0 (a1.setWidth _) 0)).inp⟩)
    (by rw [lookup_cons_ne (by simp)]; exact h2)]
  refine avg_mono fun a2 => ?_
  simp only [wp_pure]
  by_cases h3 : ∃ q, q.tag = .H23 ∧ (toBits (a2.setWidth _ : C.Ch2)).isPrefixOf q.inp = true ∧ c.lookup q ≠ none
  · refine Rat.le_trans (wp_le _ _ fun r => (hf r).2) ?_
    refine le_expect_on hall fun a3 _ => ?_
    exact one_le_ite (Or.inr (Or.inr h3))
  rw [wp_bind, hg]
  · refine expect_mono_on hall fun a3 ⟨hne, hres⟩ => ?_
    refine le_ite_neg (fun h => h.elim (fun h => h h1) fun h => h.elim (fun h => h h2) h3) ?_
    dsimp only
    rw [hres (hne hpos) 0, Nat.zero_add]
    unfold outOf chalOf
    by_cases ha : C.admissible (C.lastCh a3) = true
    · simp only [ite_eq_left ha, wp_pure]; exact Rat.le_refl
    · simp only [ite_eq_right ha, wp_pure]; exact Rat.le_refl
  · intro j _ _
    rw [lookup_cons_ne (by simp [gq]), lookup_cons_ne (by simp [gq])]
    exact Classical.byContradiction fun h => h3 ⟨_, rfl, (isPrefixOf_z3 _ _ _ _).2 rfl, h⟩

end Ctx
end Faest
