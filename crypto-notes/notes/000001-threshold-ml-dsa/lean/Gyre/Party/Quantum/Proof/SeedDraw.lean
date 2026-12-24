import Gyre.Party.Quantum.Proof.SeedLevels
import Gyre.Party.Proof.SeedProjectTab
/-! # Draws: a table that the adversary never reads, read once at each place, gives fresh draws -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup}

/-- Values of a uniform table at distinct places, put in for some slots of a uniform draw, leave it uniform. -/
theorem refill (q : Slot p.N → Option Pt) (hq : ∀ j j', ∀ y ∈ q j, y ∈ q j' → j = j') (Ψ : Draw p → ℝ≥0∞) :
    mean (unif (Draw p)) (fun a => mean (unif Tbl) fun t => Ψ fun j => (q j).elim (a j) t) = mean (unif (Draw p)) Ψ := by
  let S : Set (Slot p.N) := {j | (q j).isSome}
  let r : Slot p.N → Pt := fun j => (q j).getD (.kem, inp [], false)
  have fr : ∀ a (t : Tbl), (fun j => (q j).elim (a j) t) = S.piecewise (t ∘ r) a := fun a t => funext fun j => by
    rcases e : q j with _ | y <;> simp [Set.piecewise, S, r, e]
  have inj : Injective fun j : S => r j.1 := fun ⟨i, hi⟩ ⟨j, hj⟩ e => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj
    simp only [r, hy, hz, Option.getD_some] at e
    subst e; exact Subtype.ext (hq i j y hy hz)
  have one (a : Draw p) : (mean (unif Tbl) fun t => Ψ (S.piecewise (t ∘ r) a)) = mean (unif (Draw p)) fun c => Ψ (S.piecewise c a) := by
    let G : (S → Seed32) → ℝ≥0∞ := fun c => Ψ fun j => if h : j ∈ S then c ⟨j, h⟩ else a j
    have e1 := mean_unif_comp (I := S) (P := Pt) (V := Seed32) inj G
    have e2 := mean_unif_comp (I := S) (P := Slot p.N) (V := Seed32) Subtype.val_injective G
    simp only [G, comp_def] at e1 e2
    refine (Eq.trans ?_ e1).trans (e2.symm.trans ?_)
    · exact congrArg _ (funext fun t => congrArg Ψ (funext fun j => by simp only [Set.piecewise]; split <;> rfl))
    · exact congrArg _ (funext fun c => congrArg Ψ (funext fun j => by simp only [Set.piecewise]; split <;> rfl))
  simp only [fr, one]
  rw [mean_comm]; convert (Gyre.Links.mean_piecewise S Ψ).symm using 5
  congr
variable (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed) (a : ℕ)

theorem step_τ (x : Move) (u : St p) (w : Fresh p) : u.τ ⊆ (step κ g H E Ends wide ids links a x u w).2.τ := by
  unfold step; split
  · exact subset_rfl
  · exact Set.subset_union_left
theorem step_cap (x : Move) (u : St p) (w w' : Fresh p) (h : a ≤ u.m) : step κ g H E Ends wide ids links a x u w = step κ g H E Ends wide ids links a x u w' := by
  simp only [step, if_pos h]
theorem step_places (x : Move) (u : St p) (w : Fresh p) (h : ¬ a ≤ u.m) {j y} (hy : y ∈ at' κ g wide ids links x u w j) :
    y ∈ (step κ g H E Ends wide ids links a x u w).2.τ := by
  simp only [step, if_neg h]; exact .inr ⟨j, hy⟩
theorem host_supp {rd : St p → (x : Label × Input) → x.1.Out} {eff : Eff p} (x : Move) (u : St p) {P : St p → Prop} (hP : P u)
    (h : ∀ w, P (step κ g H E Ends wide ids links a x u (eff x u w)).2) : ∀ r ∈ (host κ g H E Ends wide ids links a rd eff x u).support, P r.2 := by
  cases x
  case hash y => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hP
  all_goals intro r hr; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h w

/-- The law of a move of `W` (on `some t`) or of `D` (on `none`). -/
def moveLaw (L : ℕ) (base : Eff p) (s : Tbl) (t : Option Tbl) (x : Move) (u : St p) : PMF (Except Abort Bytes × St p) :=
  (unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u (above κ g wide ids links L s x u
    (t.elim (base x u w) fun t => pullNew κ g wide ids links L t x u (base x u w)))
theorem W_move (L base P s t) (x : Move) (u : St p) (hx : ∀ y, x ≠ .hash y) :
    HEq (W κ g H E Ends wide ids links a L base P s t false x u) (moveLaw κ g H E Ends wide ids links a L base s (some t) x u) := by
  cases x <;> first | exact HEq.rfl | exact absurd rfl (hx _)
theorem D_move (L base s) (x : Move) (u : St p) (hx : ∀ y, x ≠ .hash y) :
    HEq (D κ g H E Ends wide ids links a L base s x u) (moveLaw κ g H E Ends wide ids links a L base s none x u) := by
  cases x <;> first | exact HEq.rfl | exact absurd rfl (hx _)
theorem seenW_false (L P s t) (u : St p) (x : Label × Input) : seenW g L P s t false u x = seen g L s u x := by simp [seenW]
theorem draws : Draws := by
  intro p κ g H E Ends wide ids links a _ _ L base P s α 𝒜 F h1 h2
  let Wt (t : Tbl) := W κ g H E Ends wide ids links a L base P s t false
  let Dh := D κ g H E Ends wide ids links a L base s
  have keep : ∀ t x u, ∀ r ∈ (Wt t x u).support, u.τ ⊆ r.2.τ := fun t x u =>
    host_supp κ g H E Ends wide ids links a x u (P := fun v => u.τ ⊆ v.τ) subset_rfl fun w => step_τ κ g H E Ends wide ids links a x u _
  have pnew {t t' : Tbl} {x u} {w : Fresh p} (e : New u.τ (only L (at' κ g wide ids links x u w)) → ∀ j, ∀ y ∈ only L (at' κ g wide ids links x u w) j, t y = t' y) :
      pullNew κ g wide ids links L t x u w = pullNew κ g wide ids links L t' x u w := by
    unfold pullNew; split
    · exact pull_congr x u w (e ‹_›)
    · rfl
  let M := moveLaw κ g H E Ends wide ids links a L base s
  have offM : ∀ (t t' : Tbl) x u, (∀ i ∉ u.τ, t i = t' i) → M (some t) x u = M (some t') x u := by
    intro t t' x u e
    exact congrArg (PMF.map · (unif (Fresh p))) (funext fun w => congrArg (fun z => step κ g H E Ends wide ids links a x u
      (above κ g wide ids links L s x u z)) (pnew fun n j y hy => e y (n.1 j y hy)))
  have readsM : ∀ (t t' : Tbl) x u r, (∀ i ∈ r.2.τ, t i = t' i) → M (some t) x u r = M (some t') x u r := by
    intro t t' x u r e
    have go (t t' : Tbl) (e : ∀ i ∈ r.2.τ, t i = t' i) (w) (hw : step κ g H E Ends wide ids links a x u
        (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))) = r) :
        step κ g H E Ends wide ids links a x u (above κ g wide ids links L s x u (pullNew κ g wide ids links L t' x u (base x u w))) = r := by
      by_cases c : a ≤ u.m
      · exact (step_cap κ g H E Ends wide ids links a x u _ _ c).trans hw
      have hp : pullNew κ g wide ids links L t' x u (base x u w) = pullNew κ g wide ids links L t x u (base x u w) :=
        pnew (t := t') (t' := t) fun _ j y hy => (e y (by
          have hy' : y ∈ only L (at' κ g wide ids links x u (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w)))) j := by
            rw [only_above, only_pullNew]; exact hy
          have := step_places κ g H E Ends wide ids links a x u _ c (mem_only.1 hy').2
          rw [hw] at this; exact this)).symm
      exact (congrArg (fun z => step κ g H E Ends wide ids links a x u (above κ g wide ids links L s x u z)) hp).trans hw
    exact Seeds.map_agree _ (go t t' e) (go t' t fun i hi => (e i hi).symm)
  have mixM : ∀ x u, M none x u = (unif Tbl).bind fun t => M (some t) x u := by
    intro x u
    refine ext_mean fun Φ => ?_
    simp only [M, moveLaw, Option.elim_none, Option.elim_some, mean_bind, mean_map]
    rw [mean_comm]
    simp only [mean_unif_prod]
    refine mean_congr _ fun v _ => ?_
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : Set (Slot p.N), Λ = {j | level j = L} := ⟨_, rfl⟩
    rw [Gyre.Links.mean_piecewise Λ, mean_comm]
    conv_rhs => rw [Gyre.Links.mean_piecewise Λ, mean_comm]
    refine mean_congr _ fun b _ => ?_
    have ba (a' a'' : Draw p) : (base x u (v, Λ.piecewise a' b)).1 = (base x u (v, Λ.piecewise a'' b)).1 ∧
        ∀ j, level j ≠ L → (base x u (v, Λ.piecewise a' b)).2 j = (base x u (v, Λ.piecewise a'' b)).2 j :=
      h1 x u _ _ rfl fun j hj => by simp [hΛ, Set.piecewise, hj]
    have qa (a' a'' : Draw p) : only L (at' κ g wide ids links x u (base x u (v, Λ.piecewise a' b))) =
        only L (at' κ g wide ids links x u (base x u (v, Λ.piecewise a'' b))) :=
      only_congr L x u (ba a' a'').1 fun j hj => (ba a' a'').2 j hj.ne
    generalize hq : only L (at' κ g wide ids links x u (base x u (v, Λ.piecewise 0 b))) = q
    have hq' (a' : Draw p) : only L (at' κ g wide ids links x u (base x u (v, Λ.piecewise a' b))) = q := (qa a' 0).trans hq
    have pw (a' : Draw p) (t : Tbl) (n : New u.τ q) : pullNew κ g wide ids links L t x u (base x u (v, Λ.piecewise a' b)) =
        base x u (v, Λ.piecewise (fun j => (q j).elim (a' j) t) b) := by
      unfold pullNew; rw [hq', if_pos n]
      refine Prod.ext (ba _ _).1 (funext fun j => ?_)
      by_cases c : level j = L
      · simp only [pull, hq', h2 x u _ j c]
        simp [hΛ, Set.piecewise, c]
      · rw [pull_off _ _ _ _ c, (ba a' _).2 j c]
    by_cases n : New u.τ q
    · simp only [pw _ _ n]
      exact (refill q n.2 fun a' => Φ (step κ g H E Ends wide ids links a x u
        (above κ g wide ids links L s x u (base x u (v, Λ.piecewise a' b))))).symm
    · have e (a' : Draw p) (t : Tbl) : pullNew κ g wide ids links L t x u (base x u (v, Λ.piecewise a' b)) = base x u (v, Λ.piecewise a' b) := by
        unfold pullNew; rw [hq', if_neg n]
      simp only [e, mean_const]
  have off : ∀ t t' x u, (∀ i ∉ u.τ, t i = t' i) → Wt t x u = Wt t' x u := by
    intro t t' x u e
    by_cases hx : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := hx
      show PMF.pure _ = PMF.pure _
      rw [seenW_false, seenW_false]
    push_neg at hx
    exact eq_of_heq ((W_move κ g H E Ends wide ids links a L base P s t x u hx).trans ((heq_of_eq (offM t t' x u e)).trans
      (W_move κ g H E Ends wide ids links a L base P s t' x u hx).symm))
  have reads : ∀ t t' x u r, (∀ i ∈ r.2.τ, t i = t' i) → Wt t x u r = Wt t' x u r := by
    intro t t' x u r e
    by_cases hx : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := hx
      show PMF.pure _ r = PMF.pure _ r
      rw [seenW_false, seenW_false]
    push_neg at hx
    cases x <;> first | exact absurd rfl (hx _) | exact readsM t t' _ u r e
  have mix : ∀ x u, Dh x u = (unif Tbl).bind fun t => Wt t x u := by
    intro x u
    by_cases hx : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := hx
      show PMF.pure _ = (unif Tbl).bind fun t => PMF.pure _
      simp only [seenW_false]; exact (PMF.bind_const _ _).symm
    push_neg at hx
    cases x <;> first | exact absurd rfl (hx _) | exact mixM _ u
  have part1 : ∀ u, mean (unif Tbl) (fun t => mean (lawWith (Wt t) 𝒜 u) F) = mean (lawWith Dh 𝒜 u) F := fun u =>
    (Gyre.Links.drawn_late Wt (fun u => u.τ) Dh keep off reads mix F 𝒜 u).symm
  refine ⟨part1, fun hl => ?_⟩
  have st (t : Tbl) (kem) : (start links kem).τ = kemSet links := rfl
  calc _ = mean (unif Tbl) (fun c => mean (unif Tbl) fun t =>
        mean (lawWith (Wt ((kemSet links).piecewise c t)) 𝒜 (start links (kemOf links ((kemSet links).piecewise c t)))) F) :=
        Gyre.Links.mean_piecewise (kemSet links) _
    _ = mean (unif Tbl) (fun c => mean (unif Tbl) fun t => mean (lawWith (Wt t) 𝒜 (start links (kemOf links c))) F) := by
        refine congrArg _ (funext fun c => congrArg _ (funext fun t => ?_))
        rw [kemOf_pw, Gyre.Links.spent_eq Wt (fun u => u.τ) keep off 𝒜 _ fun i hi => Set.piecewise_eq_of_notMem _ _ _ (by rwa [st t] at hi)]
    _ = mean (unif Tbl) (fun c => mean (lawWith Dh 𝒜 (start links (kemOf links c))) F) := congrArg _ (funext fun c => part1 _)
    _ = _ := kem_unif links hl fun kem => mean (lawWith Dh 𝒜 (start links kem)) F
end Gyre.Party.Seeds.Lifted
