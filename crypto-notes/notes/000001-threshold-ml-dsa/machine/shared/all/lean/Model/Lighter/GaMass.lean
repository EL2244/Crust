import Model.Lighter.GaDef
import Model.Reject.Laws
/-! Masses, and the test with uniform scalars. -/
namespace Lighter
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist
theorem draws_mass {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 := PF.draws_mass h a n
theorem unifNat_mass {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 := PF.unifNat_mass h
theorem iid_mass {α : Type} {d : Dist α} (h : d.mass = 1) : ∀ n, (iid d n).mass = 1
  | 0 => by simp [iid, mass]
  | n + 1 => PF.mass_bind h fun _ => (PF.mass_map _ _).trans (iid_mass h n)
theorem ysLaw_mass : ysLaw.mass = 1 := iid_mass (mass_unif PF.univ_ne) 32
theorem wide_mass : wideN.mass = 1 := (PF.mass_map _ _).trans (PF.draws_mass PF.gaussLaw_mass _ _)
theorem lsum_range (n : Nat) (f : Nat → Rat) : Skel.lsum (List.range n) f = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, Skel.lsum_append, ih]; simp only [Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero]; rfl
/-- A uniform mask makes the opened scalar uniform. -/
theorem unif_shift {m : Nat} (t : Int) (F : Nat → Int → Rat) :
    (unifNat m).E (fun r => F ((t + r) % m).toNat r) = (unifNat m).E fun v => F v ((v - t) % m) := by
  unfold unifNat
  rw [E_unif, E_unif, lsum_range, lsum_range]
  congr 1
  have h := Accept.shift_uniform (R := Rat) m t fun z => F z.toNat ((z - t) % m)
  refine Eq.trans (sumTo_congr fun r hr => ?_) (h.trans (sumTo_congr fun v _ => by rw [Int.toNat_natCast]))
  have e : ((t + r) % m - t) % m = r := by
    rw [Int.emod_sub_emod, show t + (r : Int) - t = r by omega, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e]
theorem unif_shiftP (t : Int) (F : Nat → Int → Rat) :
    (unifNat 𝐩ₙ).E (fun r => F ((t + r) % 𝐩).toNat r) = (unifNat 𝐩ₙ).E fun v => F v ((v - t) % 𝐩) := by
  have h := unif_shift (m := 𝐩ₙ) t F
  have e : ((𝐩ₙ : Nat) : Int) = 𝐩 := rfl
  rw [e] at h
  exact h
namespace Row
variable (R : Row)
theorem eLaw_mass (f : Nat) : (R.eLaw f).mass = 1 :=
  prodF_mass _ (fun _ => (PF.mass_map _ _).trans (draws_mass ((PF.mass_map _ _).trans (draws_mass PF.gaussLaw_mass _ _)) _ _)) _
theorem carry_mass (f : Nat) : (R.carry f).mass = 1 :=
  draws_mass ((PF.mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)) _ _
theorem rounded_mass (f : Nat) (x xa : Nat → Int) : (R.rounded f x xa).mass = 1 :=
  PF.mass_bind (R.eLaw_mass f) fun _ => (PF.mass_map _ _).trans (R.carry_mass f)
theorem fine_mass : R.fine.mass = 1 :=
  PF.mass_bind (unifNat_mass (by decide)) fun _ => (PF.mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)
theorem noiseLaw_mass : R.noiseLaw.mass = 1 :=
  PF.mass_bind (unifNat_mass (by decide)) fun _ => PF.mass_bind R.fine_mass fun _ => (PF.mass_map _ _).trans R.fine_mass
theorem trial_mass (t t' : Int) : (R.trial t t').mass = 1 :=
  PF.mass_bind R.noiseLaw_mass fun _ => PF.mass_bind (unifNat_mass (by decide)) fun _ => (PF.mass_map _ _).trans (unifNat_mass (by decide))
theorem bit_eq (t : Int) (e : Option Nat) (v : Nat) :
    (e.isSome && decide (R.Admits v ((v - (t + (e.getD 0 : Nat))) % 𝐩))) = R.bit t e v := by
  cases e with
  | none => rfl
  | some e =>
    show decide (R.Admits v ((v - (t + e)) % 𝐩)) = decide (R.Admits v ((v - t - e) % 𝐩))
    rw [Int.sub_sub]
/-- The scalars are uniform, and the masks follow from them. -/
theorem trial_eq (t t' : Int) (G : (Nat × Nat) × Option Bool → Rat) : (R.trial t t').E G =
    R.noiseLaw.E fun e => (unifNat 𝐩ₙ).E fun v => (unifNat 𝐩ₙ).E fun v' => G ((v, v'), pick (R.bit t e.1 v) (R.bit t' e.2 v')) := by
  unfold trial
  rw [E_bind]
  refine E_congr _ fun e => ?_
  simp only [E_bind, E_map]
  have inner : ∀ (v : Nat) (b : Bool), (unifNat 𝐩ₙ).E (fun r' : Nat => G ((v, ((t' + (e.2.getD 0 : Nat) + r') % 𝐩).toNat),
      pick b (e.2.isSome && decide (R.Admits (((t' + (e.2.getD 0 : Nat) + r') % 𝐩).toNat : Nat) r'))))
      = (unifNat 𝐩ₙ).E fun v' => G ((v, v'), pick b (R.bit t' e.2 v')) := fun v b =>
    (unif_shiftP (t' + (e.2.getD 0 : Nat)) fun v' r' => G ((v, v'), pick b (e.2.isSome && decide (R.Admits v' r')))).trans
      (E_congr _ fun v' => by simp only [R.bit_eq])
  refine (E_congr _ fun r => inner _ _).trans ?_
  exact (unif_shiftP (t + (e.1.getD 0 : Nat)) fun v r => (unifNat 𝐩ₙ).E fun v' =>
    G ((v, v'), pick (e.1.isSome && decide (R.Admits v r)) (R.bit t' e.2 v'))).trans (E_congr _ fun v => by simp only [R.bit_eq])
theorem trial_fst (t t' : Int) (G : Nat × Nat → Rat) : (R.trial t t').E (fun r => G r.1) =
    (unifNat 𝐩ₙ).E fun v => (unifNat 𝐩ₙ).E fun v' => G (v, v') := by
  rw [trial_eq]; dsimp only; exact PF.E_one R.noiseLaw_mass _
end Row
namespace Layer
variable (K : Layer) (sb : Ball)
attribute [local irreducible] ysLaw Row.rounded Row.trial in
theorem recOf_mass (A : Mat) (s : Nat → Int) (p : Pre) : (K.recOf sb A s p).mass = 1 := by
  cases p with
  | fresh R f x xa =>
    rw [recOf]
    refine PF.mass_bind ysLaw_mass fun ys => ?_
    refine PF.mass_bind (R.rounded_mass f x xa) fun y => ?_
    rw [PF.mass_map]
    exact R.trial_mass _ _
  | opened R x y sel => exact (PF.mass_map _ _).trans (R.trial_mass _ _)
  | tested y sel c j => simp [recOf, mass]
  | done => simp [recOf, mass]
theorem firstPair_mem (l : List (NP Int)) : ∀ (seen : List (NP Int)) {c : Two}, K.firstPair seen l = some c →
    c.1 ∈ seen ++ l ∧ c.2 ∈ l ∧ K.Pairs c.1 c.2 := by
  induction l with
  | nil => intro seen c h; simp [firstPair] at h
  | cons x l ih =>
    intro seen c h
    unfold firstPair at h
    split at h
    · rename_i c' e
      cases h
      have h1 := List.mem_of_find?_eq_some e
      have h2 := List.find?_some e
      exact ⟨List.mem_append_left _ h1, List.mem_cons_self, of_decide_eq_true h2⟩
    · obtain ⟨a, b, d⟩ := ih _ h
      exact ⟨by simpa using a, List.mem_cons_of_mem _ b, d⟩
theorem firstPair_append (l l' : List (NP Int)) : ∀ (seen : List (NP Int)) {c : Two}, K.firstPair seen l = some c →
    K.firstPair seen (l ++ l') = some c := by
  induction l with
  | nil => intro seen c h; simp [firstPair] at h
  | cons x l ih =>
    intro seen c h
    rw [List.cons_append]
    unfold firstPair at h ⊢
    split at h
    · exact h
    · exact ih _ h
/-- A pair that is selected passes the tests, and a pair that a prefix selects is the pair of the list. -/
theorem select_good {ys : List Y} {c : Two} (h : K.select sb ys = some c) : K.Good c := by
  obtain ⟨a, b, d⟩ := K.firstPair_mem _ _ h
  rw [List.nil_append] at a
  exact ⟨of_decide_eq_true (List.mem_filter.1 a).2, of_decide_eq_true (List.mem_filter.1 b).2, d⟩
theorem select_take {ys : List Y} {n : Nat} {c : Two} (h : K.select sb (ys.take n) = some c) : K.select sb ys = some c := by
  unfold select at h ⊢
  rw [← List.take_append_drop n ys, List.map_append, List.filter_append]
  exact K.firstPair_append _ _ _ h
theorem fin_test (A : Mat) (ζ : Int) (t : Vq) (x : Sol) (τ : Table Bytes Y) (u : List Y) : 0 ≤ K.fin sb A ζ t x τ u ∧ K.fin sb A ζ t x τ u ≤ 1 := by
  unfold fin
  split
  · exact ⟨Rat.le_refl, by decide⟩
  · exact ⟨E_test_nonneg _ (test_ind _), E_test_le_one _ (test_ind _)⟩
end Layer
end Lighter
