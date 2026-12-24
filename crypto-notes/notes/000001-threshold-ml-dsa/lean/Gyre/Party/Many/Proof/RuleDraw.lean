import Gyre.Party.Many.Proof.RuleLevels
/-! # Draws: a table that the adversary never reads, read once at each place, gives fresh draws -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (refill mem_only level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal
variable {p : Setup} {K : ℕ}

theorem vaultOf_pw (links : Fin K → Seed) (a b : Tbl) : vaultOf links ((vaultSet links).piecewise a b) = vaultOf links a := by
  have m₁ (i u) : ((.kem, inp (List.ofFn (links i)), u) : Pt) ∈ vaultSet links := .inl ⟨i, u, rfl⟩
  have m₂ (i) (d : Seed) : ((.link, inp (List.ofFn (links i) ++ List.ofFn d), false) : Pt) ∈ vaultSet links := .inr ⟨i, d, rfl⟩
  simp only [vaultOf, Seeds.whole, Set.piecewise_eq_of_mem _ _ _ (m₁ _ _), Set.piecewise_eq_of_mem _ _ _ (m₂ _ _)]
/-- Under distinct link seeds, a uniform table gives uniform link keys and coins. -/
theorem vault_unif (links : Fin K → Seed) (hl : Injective links) (G : Vault K → ℝ≥0∞) :
    mean (unif Tbl) (fun a => G (vaultOf links a)) = mean (unif (Vault K)) G := by
  let f : Fin K × (Bool ⊕ Seed) → Pt := fun y => y.2.elim (fun b => (.kem, inp (List.ofFn (links y.1)), b))
    fun d => (.link, inp (List.ofFn (links y.1) ++ List.ofFn d), false)
  have hf : Injective f := by
    rintro ⟨i, b | b⟩ ⟨j, c | c⟩ e <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, reduceCtorEq, false_and, true_and, and_true] at e
    · rw [hl (List.ofFn_injective (inp_eq (by simp) (by simp) e.1)), e.2]
    · obtain ⟨e₁, e₂⟩ := List.append_inj (inp_eq (by simp) (by simp) e) (by simp)
      rw [hl (List.ofFn_injective e₁), List.ofFn_injective e₂]
  let eq : (Fin K × (Bool ⊕ Seed) → Seed32) ≃ Vault K :=
    ⟨fun w => ⟨fun i => glue (w (i, .inl false)) (w (i, .inl true)), fun i d => w (i, .inr d)⟩,
      fun v y => y.2.elim (fun b => if b then hi (v.kem y.1) else lo (v.kem y.1)) (v.coins y.1),
      fun w => funext fun ⟨i, b⟩ => by rcases b with (_ | _) | d <;> simp [lo_of_glue, hi_of_glue], fun v => by simp [glue_lo_hi]⟩
  exact (mean_unif_comp (I := Fin K × (Bool ⊕ Seed)) (P := Pt) (V := Seed32) hf fun w => G (eq w)).trans (mean_unif_congr eq G)
variable (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed) (links : Fin K → Seed) (a : ℕ)

theorem step_τ (x : Move p) (u : St p K) (w : Fresh p) : u.τ ⊆ (step κ g H E Ends dec wide ids links a x u w).2.τ := by
  unfold step; split
  · exact subset_rfl
  · exact Set.subset_union_left
theorem step_cap (x : Move p) (u : St p K) (w w' : Fresh p) (h : a ≤ u.m) : step κ g H E Ends dec wide ids links a x u w = step κ g H E Ends dec wide ids links a x u w' := by
  simp only [step, if_pos h]
theorem step_places (x : Move p) (u : St p K) (w : Fresh p) (h : ¬ a ≤ u.m) {j y} (hy : y ∈ at' κ g wide ids links x u w j) :
    y ∈ (step κ g H E Ends dec wide ids links a x u w).2.τ := by
  simp only [step, if_neg h]; exact .inr ⟨j, hy⟩
theorem host_supp {rd : St p K → (x : Label × Input) → x.1.Out} {eff : Eff p K} (x : Move p) (u : St p K) {P : St p K → Prop} (hP : P u)
    (h : ∀ w, P (step κ g H E Ends dec wide ids links a x u (eff x u w)).2) : ∀ r ∈ (host κ g H E Ends dec wide ids links a rd eff x u).support, P r.2 := by
  cases x
  case hash y => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hP
  all_goals intro r hr; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h w

/-- The law of a move of `W` (on `some t`) or of `D` (on `none`). -/
def moveLaw (L : ℕ) (base : Eff p K) (s : Tbl) (t : Option Tbl) (x : Move p) (u : St p K) : PMF (Except Abort Bytes × St p K) :=
  (unif (Fresh p)).map fun w => step κ g H E Ends dec wide ids links a x u (above κ g wide ids links L s x u
    (t.elim (base x u w) fun t => pullNew κ g wide ids links L t x u (base x u w)))
theorem W_move (L base P s t) (x : Move p) (u : St p K) (hx : ∀ y, x ≠ .hash y) :
    HEq (W κ g H E Ends dec wide ids links a L base P s t false x u) (moveLaw κ g H E Ends dec wide ids links a L base s (some t) x u) := by
  cases x <;> first | exact HEq.rfl | exact absurd rfl (hx _)
theorem D_move (L base s) (x : Move p) (u : St p K) (hx : ∀ y, x ≠ .hash y) :
    HEq (D κ g H E Ends dec wide ids links a L base s x u) (moveLaw κ g H E Ends dec wide ids links a L base s none x u) := by
  cases x <;> first | exact HEq.rfl | exact absurd rfl (hx _)
theorem seenW_false (L P s t) (u : St p K) (x : Label × Input) : seenW κ g ids L P s t false u x = seen κ g ids L s u x := by simp [seenW]
theorem draws : Draws := by
  intro p K κ g H E Ends dec wide ids links a _ L base P s α 𝒜 F h1 h2
  let Wt (t : Tbl) := W κ g H E Ends dec wide ids links a L base P s t false
  let Dh := D κ g H E Ends dec wide ids links a L base s
  have keep : ∀ t x u, ∀ r ∈ (Wt t x u).support, u.τ ⊆ r.2.τ := fun t x u =>
    host_supp κ g H E Ends dec wide ids links a x u (P := fun v => u.τ ⊆ v.τ) subset_rfl fun w => step_τ κ g H E Ends dec wide ids links a x u _
  have pnew {t t' : Tbl} {x u} {w : Fresh p} (e : New u.τ (only L (at' κ g wide ids links x u w)) → ∀ j, ∀ y ∈ only L (at' κ g wide ids links x u w) j, t y = t' y) :
      pullNew κ g wide ids links L t x u w = pullNew κ g wide ids links L t' x u w := by
    unfold pullNew; split
    · exact pull_congr x u w (e ‹_›)
    · rfl
  let M := moveLaw κ g H E Ends dec wide ids links a L base s
  have offM : ∀ (t t' : Tbl) x u, (∀ i ∉ u.τ, t i = t' i) → M (some t) x u = M (some t') x u := by
    intro t t' x u e
    exact congrArg (PMF.map · (unif (Fresh p))) (funext fun w => congrArg (fun z => step κ g H E Ends dec wide ids links a x u
      (above κ g wide ids links L s x u z)) (pnew fun n j y hy => e y (n.1 j y hy)))
  have readsM : ∀ (t t' : Tbl) x u r, (∀ i ∈ r.2.τ, t i = t' i) → M (some t) x u r = M (some t') x u r := by
    intro t t' x u r e
    have go (t t' : Tbl) (e : ∀ i ∈ r.2.τ, t i = t' i) (w) (hw : step κ g H E Ends dec wide ids links a x u
        (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w))) = r) :
        step κ g H E Ends dec wide ids links a x u (above κ g wide ids links L s x u (pullNew κ g wide ids links L t' x u (base x u w))) = r := by
      by_cases c : a ≤ u.m
      · exact (step_cap κ g H E Ends dec wide ids links a x u _ _ c).trans hw
      have hp : pullNew κ g wide ids links L t' x u (base x u w) = pullNew κ g wide ids links L t x u (base x u w) :=
        pnew (t := t') (t' := t) fun _ j y hy => (e y (by
          have hy' : y ∈ only L (at' κ g wide ids links x u (above κ g wide ids links L s x u (pullNew κ g wide ids links L t x u (base x u w)))) j := by
            rw [only_above, only_pullNew]; exact hy
          have := step_places κ g H E Ends dec wide ids links a x u _ c (mem_only.1 hy').2
          rw [hw] at this; exact this)).symm
      exact (congrArg (fun z => step κ g H E Ends dec wide ids links a x u (above κ g wide ids links L s x u z)) hp).trans hw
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
      exact (refill q n.2 fun a' => Φ (step κ g H E Ends dec wide ids links a x u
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
    exact eq_of_heq ((W_move κ g H E Ends dec wide ids links a L base P s t x u hx).trans ((heq_of_eq (offM t t' x u e)).trans
      (W_move κ g H E Ends dec wide ids links a L base P s t' x u hx).symm))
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
  have st (t : Tbl) (kem) : (start links kem : St p K).τ = vaultSet links := rfl
  calc _ = mean (unif Tbl) (fun c => mean (unif Tbl) fun t =>
        mean (lawWith (Wt ((vaultSet links).piecewise c t)) 𝒜 (start links (vaultOf links ((vaultSet links).piecewise c t)))) F) :=
        Gyre.Links.mean_piecewise (vaultSet links) _
    _ = mean (unif Tbl) (fun c => mean (unif Tbl) fun t => mean (lawWith (Wt t) 𝒜 (start links (vaultOf links c))) F) := by
        refine congrArg _ (funext fun c => congrArg _ (funext fun t => ?_))
        rw [vaultOf_pw, Gyre.Links.spent_eq Wt (fun u => u.τ) keep off 𝒜 _ fun i hi => Set.piecewise_eq_of_notMem _ _ _ (by rwa [st t] at hi)]
    _ = mean (unif Tbl) (fun c => mean (lawWith Dh 𝒜 (start links (vaultOf links c))) F) := congrArg _ (funext fun c => part1 _)
    _ = _ := vault_unif links hl fun kem => mean (lawWith Dh 𝒜 (start links kem)) F
end Gyre.Party.Many.Seeds.Lifted
