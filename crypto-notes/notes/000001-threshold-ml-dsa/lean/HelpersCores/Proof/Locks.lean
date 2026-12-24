import HelpersCores.Statement.Locks
import Common.Channels.Proof.PadsLaw
import Common.Tools.Coupled
import Common.Tools.Calls
/-! # The locks hold -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common
open scoped ENNReal
variable {L : Locks} {ι O : Type}

/-- One nonzero difference makes the inner product with a uniform key uniform. -/
theorem mean_inner [Fintype O] {G F : Type} [AddCommGroup G] [Fintype G] [Field F] [Fintype F] {n : ℕ} (part : G →+ (Fin n → F))
    (onto : Surjective part) {d : Fin n → F} (hd : d ≠ 0) (o : O) (t : F) :
    mean (unif (O → G)) (fun K => ind (∑ i, part (K o) i * d i = t)) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let φ : (O → G) →+ F := {
    toFun K := ∑ i, part (K o) i * d i
    map_zero' := by simp
    map_add' K K' := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib] }
  have s : Surjective φ := fun y => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    obtain ⟨g, hg⟩ := onto (Pi.single i (y / d i))
    refine ⟨fun _ => g, ?_⟩
    show ∑ j, part g j * d j = y
    rw [hg, sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, div_mul_cancel₀ _ hi]
  exact (Channels.Pads.mean_unif_onto φ s fun y => ind (y = t)).trans ((mean_ind_eq _ t).trans (unif_apply t))

theorem inv_le {n : ℕ} {ε : ℝ} (h : 1 / (n : ℝ) ≤ ε) (hn : 0 < n) : (n : ℝ≥0∞)⁻¹ ≤ .ofReal ε := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]

/-- Two different values have a given difference of tags with chance at most `ε`. -/
theorem mean_tag [Fintype O] {ε : ℝ} (ok : L.Ok ε) (o : O) {x x' : Value} (h : x ≠ x') (t : L.Tag) :
    mean (unif (O → L.Key)) (fun K => ind (L.tag (K o) x - L.tag (K o) x' = t)) ≤ .ofReal ε := by
  by_cases e : x.1 = x'.1
  · have e' : L.top x.2 - L.top x'.2 ≠ 0 := fun z => h (Prod.ext e (ok.covers (sub_eq_zero.1 z)))
    refine le_trans (mean_ind_mono _ fun K _ z => ?_) ((mean_inner (AddMonoidHom.snd _ _) Prod.snd_surjective e' o t.2).le.trans
      (inv_le ok.large Fintype.card_pos))
    simpa only [Locks.tag, Prod.snd_sub, ← sum_sub_distrib, ← mul_sub, AddMonoidHom.coe_snd, Pi.sub_apply] using congrArg Prod.snd z
  · have e' : L.pack x.1 - L.pack x'.1 ≠ 0 := fun z => e (ok.first.inj (sub_eq_zero.1 z))
    refine le_trans (mean_ind_mono _ fun K _ z => ?_) ((mean_inner (AddMonoidHom.fst _ _) Prod.fst_surjective e' o t.1).le.trans
      (inv_le ok.first.large.1 Fintype.card_pos))
    simpa only [Locks.tag, Prod.fst_sub, ← sum_sub_distrib, ← mul_sub, AddMonoidHom.coe_fst, Pi.sub_apply] using congrArg Prod.fst z

/-- The pair of values by which the drawn pair is read off the sums. Where nothing shows, any two different values serve. -/
def pairOf (o : Option (Value × Value)) : Value × Value := o.getD ((0, 0), (0, 1))
theorem pairOf_eq {o} (h : (pairOf o).1 = (pairOf o).2) : ∃ x, o = some (x, x) := by
  cases o with
  | none => exact absurd (congrFun (congrArg Prod.snd h) 0) (by decide)
  | some x => exact ⟨x.1, congrArg some (Prod.ext rfl h.symm)⟩
def gap (K : L.Key) (o : Option (Value × Value)) : L.Tag := L.tag K (pairOf o).1 - L.tag K (pairOf o).2
/-- The cell with the drawn pair in place of the sums. -/
def Cell.drawn (K : L.Key) (c : Cell L) : Cell L := { c with shut := c.shut.map fun y => (y.1, y.2 - gap K y.1) }
/-- The keyed locks, where the sums are drawn first. -/
def Cell.middle (K : L.Key) : (x : Op L) → Cell L → PMF (x.Reply × Cell L)
  | .bare, c => pure (∃ y ∈ c.shut, y.2 - gap K y.1 ∈ c.calls, c)
  | x, c => Cell.ideal x c
theorem Cell.middle_real (K : L.Key) (x : Op L) (c : Cell L) :
    (Cell.middle K x c).map (fun r => (r.1, r.2.drawn K)) = Cell.real K x (c.drawn K) := by
  cases x with
  | sums o =>
    obtain ⟨sh, calls⟩ := c
    cases sh with
    | some y => simp only [Cell.middle, Cell.ideal, Cell.real, Cell.drawn, Option.map_some, reduceCtorEq, if_false]; exact PMF.pure_map ..
    | none =>
      simp only [Cell.middle, Cell.ideal, Cell.real, Cell.drawn, Option.map_none, if_true]
      refine ext_mean fun φ => ?_
      simp only [mean_map, mean_map', Option.map_some]
      rw [← mean_unif_equiv (Equiv.subRight (gap K o)) fun g =>
        φ (o.map fun x => g + L.tag K x.1 - L.tag K x.2, ⟨some (o, g), calls⟩)]
      refine congrArg _ (funext fun g => congrArg φ (Prod.ext ?_ rfl))
      cases o with
      | none => rfl
      | some x => exact congrArg some (by simp only [Equiv.subRight_apply, gap, pairOf, Option.getD_some]; abel)
  | cover γ => exact PMF.pure_map ..
  | bare =>
    refine (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext (propext ?_) rfl))
    obtain ⟨sh, calls⟩ := c
    cases sh <;> simp [Cell.drawn]

/-- A call names the drawn pair of a cell whose values differ. -/
def Hit (K : ι → L.Key) (c : ι → Cell L) : Prop :=
  ∃ i, ∃ y ∈ (c i).shut, (pairOf y.1).1 ≠ (pairOf y.1).2 ∧ y.2 - gap (K i) y.1 ∈ (c i).calls
theorem mem_onCells {h : ι → (x : Op L) → Cell L → PMF (x.Reply × Cell L)} {y c r} (hr : r ∈ (onCells h y c).support) :
    ∃ u ∈ (h y.1 y.2 (c y.1)).support, r = (u.1, update c y.1 u.2) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨u, hu, rfl⟩
theorem mem_ideal {x : Op L} {c : Cell L} {u} (hu : u ∈ (Cell.ideal x c).support) :
    (c.shut ≠ none → u.2.shut = c.shut) ∧ (u.2.calls = c.calls ∨ ∃ γ, x = .cover γ ∧ u.2.calls = γ :: c.calls) := by
  cases x with
  | sums o =>
    simp only [Cell.ideal] at hu
    split_ifs at hu with e
    · obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact ⟨fun z => absurd e z, .inl rfl⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact ⟨fun _ => rfl, .inl rfl⟩
  | cover γ => rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact ⟨fun _ => rfl, .inr ⟨γ, rfl, rfl⟩⟩
  | bare => rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact ⟨fun _ => rfl, .inl rfl⟩

theorem until_hit (K : ι → L.Key) (P : Prog (ι × Op L) Named Prop) (c : ι → Cell L) :
    mean (lawWith (onCells fun i => Cell.middle (K i)) P c) (fun r => ind r.1) ≤
      mean (lawWith (onCells fun _ => Cell.ideal) P c) (fun r => ind r.1) +
      mean (lawWith (onCells fun _ => Cell.ideal) P c) fun r => ind (Hit K r.2) := by
  refine mean_lawWith_until_bad (fun y c no r _ => ?_) (fun y c bad r hr => ?_) P c fun _ => ind_le_one _
  · obtain ⟨i, x⟩ := y
    have : Cell.middle (K i) x (c i) = Cell.ideal x (c i) := by
      cases x with
      | bare =>
        refine congrArg PMF.pure (Prod.ext (propext ⟨?_, ?_⟩) rfl)
        · rintro ⟨y, hy, hit⟩
          obtain ⟨x, e⟩ := pairOf_eq (by_contra fun z => no ⟨i, y, hy, z, hit⟩)
          exact ⟨x, y.2, by rw [← e]; exact hy, by simpa [gap, e, pairOf] using hit⟩
        · rintro ⟨x, g, e, hit⟩
          exact ⟨_, e, by simpa [gap, pairOf] using hit⟩
      | _ => rfl
    simp only [onCells, this]
  · obtain ⟨u, hu, rfl⟩ := mem_onCells hr
    obtain ⟨i, z, hz, ne, hit⟩ := bad
    obtain ⟨a, b⟩ := mem_ideal hu
    refine ⟨i, z, ?_, ne, ?_⟩ <;> by_cases e : i = y.1
    · subst e; simp only [update_self]; rw [a (by rw [show (c y.1).shut = some z from hz]; nofun)]; exact hz
    · simpa only [update_of_ne e] using hz
    · subst e; simp only [update_self]
      rcases b with b | ⟨γ, -, b⟩ <;> rw [b]
      exacts [hit, List.mem_cons_of_mem _ hit]
    · simpa only [update_of_ne e] using hit

/-- All calls at covers stand in one short list. -/
theorem few_calls {P : Prog (ι × Op L) Named Prop} {Qg : ℕ} (hP : P.Calls (·.2.isCover) Qg) :
    ∀ r ∈ (lawWith (onCells fun _ => Cell.ideal) P fun _ => {}).support,
      ∃ l : List (ι × L.Tag), l.length ≤ Qg ∧ ∀ i, ∀ γ ∈ (r.2 i).calls, (i, γ) ∈ l := fun r hr => by
  obtain ⟨m, l, a, b⟩ := lawWith_inv_calls (Inv := fun m (c : ι → Cell L) => ∃ l : List (ι × L.Tag), l.length + m ≤ Qg ∧ ∀ i, ∀ γ ∈ (c i).calls, (i, γ) ∈ l)
    (o := (·.2.isCover)) (by
      rintro y c m hm ⟨l, a, b⟩ r hr
      obtain ⟨u, hu, rfl⟩ := mem_onCells hr
      rcases (mem_ideal hu).2 with e | ⟨γ, x, e⟩
      · refine ⟨l, by omega, fun i => ?_⟩
        by_cases z : i = y.1
        · subst z; simp only [update_self, e]; exact b _
        · simp only [update_of_ne z]; exact b i
      · have : y.2.isCover = true := by rw [x]; rfl
        refine ⟨(y.1, γ) :: l, by simp only [this, Bool.toNat_true, List.length_cons] at hm ⊢; omega, fun i => ?_⟩
        by_cases z : i = y.1
        · subst z; simp only [update_self, e, List.mem_cons]
          rintro γ' (rfl | h)
          exacts [.inl rfl, .inr (b _ _ h)]
        · simp only [update_of_ne z]; exact fun γ' h => List.mem_cons_of_mem _ (b i γ' h))
    hP.law ⟨[], by simp, by simp⟩ r hr
  exact ⟨l, by omega, b⟩

theorem mean_hit [Fintype O] {ε : ℝ} (ok : L.Ok ε) (owner : ι → O) (c : ι → Cell L) (l : List (ι × L.Tag))
    (h : ∀ i, ∀ γ ∈ (c i).calls, (i, γ) ∈ l) :
    mean (unif (O → L.Key)) (fun K => ind (Hit (fun i => K (owner i)) c)) ≤ l.length * .ofReal ε := by
  let E (z : ι × L.Tag) (K : O → L.Key) := ∃ y ∈ (c z.1).shut, (pairOf y.1).1 ≠ (pairOf y.1).2 ∧ gap (K (owner z.1)) y.1 = y.2 - z.2
  refine (mean_ind_mono (E' := fun K => ∃ z ∈ l.toFinset, E z K) _ ?_).trans ((mean_ind_exists_le _ _ _).trans ?_)
  · rintro K - ⟨i, y, hy, ne, hit⟩
    exact ⟨(i, _), List.mem_toFinset.2 (h i _ hit), y, hy, ne, by simp⟩
  · refine (sum_le_card_nsmul _ _ (.ofReal ε) fun z _ => ?_).trans ?_
    · cases e : (c z.1).shut with
      | none => exact (mean_le _ fun K _ => by simp [E, e, ind]).trans zero_le
      | some y =>
        by_cases ne : (pairOf y.1).1 = (pairOf y.1).2
        · exact (mean_le _ fun K _ => (ind_neg (by rintro ⟨y', hy, u, -⟩; cases e.symm.trans hy; exact u ne)).le).trans zero_le
        · refine le_trans (mean_ind_mono _ fun K _ => ?_) (mean_tag ok (owner z.1) ne (y.2 - z.2))
          rintro ⟨y', hy, -, u⟩
          cases e.symm.trans hy; exact u
    · rw [nsmul_eq_mul]; gcongr; exact_mod_cast l.toFinset_card_le

theorem locksHold : LocksHold := fun L ε ι O _ owner P Qg ok hP => by
  have pos : 0 ≤ ε := le_trans (by positivity) ok.large
  have real (K : O → L.Key) : mean (lawWith (realLocks L owner).answer P (K, fun _ => {})) (fun r => ind r.1) =
      mean (lawWith (onCells fun i => Cell.middle (K (owner i))) P fun _ => {}) fun r => ind r.1 := by
    have := lawWith_abs (h := onCells fun i => Cell.middle (K (owner i))) (h' := (realLocks L owner).answer)
      (fun c => (K, fun i => (c i).drawn (K (owner i)))) (fun y c => by
        simp only [realLocks, onCells, PMF.monad_map_eq_map, ← Cell.middle_real, PMF.map_comp, comp_def]
        refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl ?_))
        exact funext fun i => apply_update (fun i (c : Cell L) => c.drawn (K (owner i))) c y.1 r.2 i) P fun _ => {}
    exact (congrArg (mean · _) this.symm).trans (mean_map ..)
  have := Env.pr_le_of_law (realLocks L owner) (idealLocks L ι) (p := P) (p' := P) (k := 1) (e := Qg * ε) zero_le_one (by positivity) (by
    rw [ENNReal.ofReal_one, one_mul, Env.law_true, Env.law_true]
    simp only [realLocks, idealLocks, mean_map', mean_pure'] at real ⊢
    simp only [real]
    refine (mean_mono _ fun K _ => until_hit _ P _).trans ?_
    rw [mean_add, mean_const, mean_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine add_le_add le_rfl (mean_le _ fun r hr => ?_)
    obtain ⟨l, a, b⟩ := few_calls hP r hr
    exact (mean_hit ok owner r.2 l b).trans (by gcongr))
  rwa [one_mul] at this
end HelpersCores
