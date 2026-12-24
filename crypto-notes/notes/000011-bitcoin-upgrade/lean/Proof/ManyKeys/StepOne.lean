import Proof.ManyKeys.Cells
/-! The cells give the real game, and step 1 for one key. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V}

section
variable (ω : K.Cells)
theorem val_of_prf {p a} (h : K.dfn p = .prf a) : ω.val p = ω.v p := by simp [val, h]
theorem val_of_hash {p t} (h : K.dfn p = .hash t) : ω.val p = ω.v p := by simp [val, h]
theorem table_prf {p a} (h : K.dfn p = .prf a) : ω.table (.prf (ω.seed (K.seedV a)) a) = ω.v p := by
  have k : ω.seed (K.seedV a) = ω.seed (K.seedV a) ∧ ∃ p, K.dfn p = .prf a := ⟨rfl, p, h⟩
  rw [table, dite_eq_left k, K.own k.2.choose_spec h]
theorem table_hash {p t} (h : K.dfn p = .hash t) : ω.table (.hash t fun i => ω.val (K.ins t i)) = ω.v p := by
  obtain rfl := K.out_eq h
  rw [table, ite_eq_left ⟨h, rfl⟩]
theorem table_prfL (m j) : ω.table (.prfL (ω.seed K.seedL) (K.bind .prfL ω.roots m) j) = (ω.old m).try' j := by
  have k : ω.seed K.seedL = ω.seed K.seedL ∧ ∃ m', K.bind .prfL ω.roots m = K.bind .prfL ω.roots m' := ⟨rfl, m, rfl⟩
  rw [table, dite_eq_left k, ← (K.bind ..).injective k.2.choose_spec]
theorem table_prfF (p m) : ω.table (.prfF (ω.seed K.seedF) p (K.bind .prfF ω.roots m)) = ω.rf p m := by
  have k : ω.seed K.seedF = ω.seed K.seedF ∧ ∃ m', K.bind .prfF ω.roots m = K.bind .prfF ω.roots m' := ⟨rfl, m, rfl⟩
  rw [table, dite_eq_left k, ← (K.bind ..).injective k.2.choose_spec]
theorem table_hashL (m r) : ω.table (.hashL r (K.bind .hashL ω.roots m)) = (ω.old m).H r := by
  have k : ∃ m', K.bind .hashL ω.roots m = K.bind .hashL ω.roots m' := ⟨m, rfl⟩
  rw [table, dite_eq_left k, ← (K.bind ..).injective k.choose_spec]
theorem table_hashF (p m) : ω.table (.hashF (ω.rf p m) p (K.bind .hashF ω.roots m)) = ω.df p m := by
  have k : ∃ m', K.bind .hashF ω.roots m = K.bind .hashF ω.roots m' ∧ ω.rf p m = ω.rf p m' := ⟨m, rfl, rfl⟩
  rw [table, dite_eq_left k, ← (K.bind ..).injective k.choose_spec.1]
theorem hashL_bind (m r) : ω.hashL r (K.bind .hashL ω.roots m) = if r = ω.rl m then (ω.dl m).1 else ω.row m r := by
  have k : ∃ m', K.bind .hashL ω.roots m = K.bind .hashL ω.roots m' := ⟨m, rfl⟩
  rw [hashL, dite_eq_left k, ← (K.bind ..).injective k.choose_spec]
end

theorem val_world (ω : K.Cells) : Key.val ω.world = ω.val := by
  funext p
  induction h : K.rank p using Nat.strong_induction_on generalizing p with | _ n ih => ?_
  rw [Key.val]
  split
  · simp [val, *]
  · next a e => exact (ω.table_prf e).trans (ω.val_of_prf e).symm
  · next t e =>
    rw [funext fun i => ih _ (h ▸ K.earlier i e) _ rfl]
    exact (ω.table_hash e).trans (ω.val_of_hash e).symm
theorem roots_world (ω : K.Cells) : Key.roots ω.world = ω.roots := by rw [Key.roots, val_world]; rfl

/-- What the table hides of the background, in the place of the cells that the table shows. -/
def behind (ω : K.Cells) (m : K.Msg) : K.Old :=
  { ω.old m with
    try' := fun j => ω.bg (.prfL (ω.seed K.seedL) (K.bind .prfL ω.roots m) j)
    H := fun r => ω.bg (.hashL r (K.bind .hashL ω.roots m)) }
def under (ω : K.Cells) (p : K.Pos) : V := match K.dfn p with
  | .const _ => ω.v p
  | .prf a => ω.bg (.prf (ω.seed (K.seedV a)) a)
  | .hash t => ω.bg (.hash t fun i => ω.val (K.ins t i))
def exchange (ω : K.Cells) : K.Cells where
  seed := ω.seed
  bg := ω.table
  v := ω.under
  rl m := (K.split (ω.behind m)).1.1
  dl m := (K.split (ω.behind m)).1.2.1
  row m := (K.split (ω.behind m)).1.2.2
  aux m := (K.split (ω.behind m)).2
  rf p m := ω.bg (.prfF (ω.seed K.seedF) p (K.bind .prfF ω.roots m))
  df p m := ω.bg (.hashF (ω.rf p m) p (K.bind .hashF ω.roots m))
  tl := ω.tl
  tf := ω.tf
theorem old_exchange (ω : K.Cells) (m) : ω.exchange.old m = ω.behind m := K.split.symm_apply_apply _

theorem exchange_inj : Function.Injective (exchange : K.Cells → _) := fun x y h => by
  have hs : x.seed = y.seed := (congrArg seed h :)
  have ht : x.table = y.table := congrArg bg h
  have hu : x.under = y.under := congrArg v h
  have hb : ∀ m, x.behind m = y.behind m := fun m => by rw [← old_exchange, h, old_exchange]
  have hval : x.val = y.val := by rw [← val_world, ← val_world, world, world, hs, ht]
  have hr : x.roots = y.roots := by rw [roots, roots, hval]
  have hv : x.v = y.v := funext fun p => by
    cases e : K.dfn p with
    | const c => simpa [under, e] using congrFun hu p
    | prf a => rw [← val_of_prf _ e, ← val_of_prf _ e, hval]
    | hash a => rw [← val_of_hash _ e, ← val_of_hash _ e, hval]
  have hrf : x.rf = y.rf := by funext p m; rw [← table_prfF, ← table_prfF, hs, ht, hr]
  have hdf : x.df = y.df := by funext p m; rw [← table_hashF, ← table_hashF, hrf, ht, hr]
  have ho : ∀ m, x.old m = y.old m := fun m => Row.ext
    (by funext j; rw [← table_prfL, ← table_prfL, hs, ht, hr]) (by funext j; rw [← table_hashL, ← table_hashL, ht, hr])
    (congrArg Row.r' (hb m) :) (congrArg Row.e (hb m) :) (congrArg Row.f (hb m) :) (congrArg Row.z (hb m) :)
  have hp := fun m => K.split.symm.injective (ho m)
  refine Cells.ext hs (funext fun i => ?_) hv (funext fun m => congrArg (·.1.1) (hp m))
    (funext fun m => congrArg (·.1.2.1) (hp m)) (funext fun m => congrArg (·.1.2.2) (hp m))
    (funext fun m => congrArg (·.2) (hp m)) hrf hdf (congrArg tl h :) (congrArg tf h :)
  have e := congrFun ht i
  cases i with
  | hash t z =>
    by_cases k : y.Honest t z
    · obtain ⟨o, rfl⟩ := k
      have := congrFun hu (K.out t)
      simp only [under, show K.dfn _ = _ from o] at this
      rwa [hval] at this
    · rwa [table, table, ite_eq_right k, ite_eq_right (by rwa [Honest, hval])] at e
  | prf s a =>
    by_cases k : s = y.seed (K.seedV a) ∧ ∃ p, K.dfn p = .prf a
    · obtain ⟨rfl, p, o⟩ := k
      have := congrFun hu p
      simp only [under, o] at this
      rwa [hs] at this
    · rwa [table, table, dite_eq_right k, dite_eq_right (by rwa [hs])] at e
  | ctr => exact e
  | prfL s b j =>
    by_cases k : s = y.seed K.seedL ∧ ∃ m, b = K.bind .prfL y.roots m
    · obtain ⟨rfl, m, rfl⟩ := k
      have := congrFun (congrArg Row.try' (hb m)) j
      simp only [behind] at this
      rwa [hs, hr] at this
    · rwa [table, table, dite_eq_right k, dite_eq_right (by rwa [hs, hr])] at e
  | prfF s p b =>
    by_cases k : s = y.seed K.seedF ∧ ∃ m, b = K.bind .prfF y.roots m
    · obtain ⟨rfl, m, rfl⟩ := k
      have := congrFun₂ (congrArg rf h) p m
      simp only [exchange] at this
      rwa [hs, hr] at this
    · rwa [table, table, dite_eq_right k, dite_eq_right (by rwa [hs, hr])] at e
  | hashL r b =>
    by_cases k : ∃ m, b = K.bind .hashL y.roots m
    · obtain ⟨m, rfl⟩ := k
      have := congrFun (congrArg Row.H (hb m)) r
      simp only [behind] at this
      rwa [hr] at this
    · rwa [table, table, dite_eq_right k, dite_eq_right (by rwa [hr])] at e
  | hashF r p b =>
    by_cases k : ∃ m, b = K.bind .hashF y.roots m ∧ r = y.rf p m
    · obtain ⟨m, rfl, rfl⟩ := k
      have := congrFun₂ (congrArg df h) p m
      simp only [exchange] at this
      rwa [hr, hrf] at this
    · rwa [table, table, dite_eq_right k, dite_eq_right (by rwa [hr, hrf])] at e

theorem proj_world [Finite V] : Proj (world : K.Cells → K.World) :=
  ⟨_, (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 exchange_inj)).trans
    ⟨fun ω => (⟨ω.seed, ω.bg⟩, ω.v, ω.rl, ω.dl, ω.row, ω.aux, ω.rf, ω.df, ω.tl, ω.tf),
      fun ⟨w, a, b, c, d, e, f, g, h, i⟩ => ⟨w.seed, w.H, a, b, c, d, e, f, g, h, i⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩
theorem proj_draw [Nonempty K.Draw] : Proj fun ω : K.Cells => ω.draw :=
  ⟨_, ⟨fun ω => (ω.draw, ω.seed, ω.bg, ω.v, ω.rl, ω.dl, ω.row, ω.aux, ω.rf, ω.df, ω.tf),
    fun ⟨D, s, w, a, b, c, d, e, f, g, i⟩ => ⟨s, w, a, b, c, d, e, f, g, fun j => ⟨D j, .inl (D j).2⟩, i⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem same₁ [Nonempty K.Draw] (ω : K.Cells) (s : K.Past) (c : K.Call) (h : ¬ ω.Bad₁ s c)
    (a : ¬ Abandoned (⟨c, answer ω.world s c⟩ :: s)) : answer ω.world s c = ω.ansN s c := by
  unfold ansN; split_ifs
  · rfl
  have pl : ∀ m, (ω.old m).planted = (ω.rl m, ω.dl m, ω.row m) := fun m => by
    rw [← K.split_fst, old, Equiv.apply_symm_apply]
  have hr : ∀ m, (ω.old m).pick = ω.rl m := fun m => congrArg (·.1) (pl m)
  have hd : ∀ m, (ω.old m).H' (ω.rl m) = ω.dl m := fun m => hr m ▸ congrArg (·.2.1.1) (pl m)
  cases c with
  | query i =>
    cases i with
    | hashL r b =>
      show ω.table (.hashL r b) = ω.hashL r b
      by_cases k : ∃ m, b = K.bind .hashL ω.roots m
      · obtain ⟨m, rfl⟩ := k
        have e : (ω.old m).H' r = (ω.old m).H r := ite_eq_right (by rintro ⟨rfl, j⟩; exact h ⟨m, rfl, j⟩)
        rw [table_hashL, hashL_bind, ← e]
        split_ifs with j
        · rw [j, hd]
        · rw [← show _ = ω.row m from congrArg (·.2.2) (pl m)]
          exact (Function.update_of_ne (hr m ▸ j) ..).symm
      · rw [table, hashL, dite_eq_right k, dite_eq_right k]
    | _ => rfl
  | signL m =>
    simp only [answer, hidden] at a ⊢
    split_ifs at a ⊢ with k
    swap; · rfl
    have us : K.Us = K.Usable := funext fun d => propext
      ⟨fun u => u.elim id fun n => (n _ ((Classical.arbitrary K.Draw) ⟨_, k⟩).2).elim, .inl⟩
    have dg : ∀ r, digestL ω.world m r = (ω.old m).H r := fun r => by
      rw [digestL, roots_world]; exact ω.table_hashL m r
    have sr : search ω.world m = (ω.old m).found := by
      simp only [search, Row.found, dg, ← us]
      congr 2; funext j; rw [roots_world]; exact ω.table_prfL m j
    cases e : search ω.world m with
    | none => rw [e] at a; exact (a ⟨m, none, List.mem_cons_self⟩).elim
    | some r =>
      rw [sr] at e
      have : ω.rl m = r := by rw [← hr, Row.pick, e]; rfl
      simp only [dg, ← hd, this, Row.H'_of_usable _ (Row.found_usable _ e)]
  | _ => rfl

/-- Another planted point for the message `m`. -/
def replant (ω : K.Cells) (m : K.Msg) (r : K.RL) : K.Cells :=
  let y := K.split { ω.old m with r' := r }
  { ω with rl := Function.update ω.rl m y.1.1, dl := Function.update ω.dl m y.1.2.1,
           row := Function.update ω.row m y.1.2.2, aux := Function.update ω.aux m y.2 }
theorem old_replant (ω : K.Cells) (m r m') :
    (ω.replant m r).old m' = if m' = m then { ω.old m with r' := r } else ω.old m' := by
  split_ifs with h
  · subst h; simp [replant, old]
  · simp [replant, old, h]
theorem world_replant (ω : K.Cells) (m r) : (ω.replant m r).world = ω.world := by
  have a : ∀ m', ((ω.replant m r).old m').try' = (ω.old m').try' := fun m' => by
    rw [old_replant]; split_ifs with h <;> simp [*]
  have b : ∀ m', ((ω.replant m r).old m').H = (ω.old m').H := fun m' => by
    rw [old_replant]; split_ifs with h <;> simp [*]
  refine congrArg (World.mk ω.seed) (funext fun i => ?_)
  cases i <;> simp only [table, a, b] <;> rfl
theorem replant_replant (ω : K.Cells) (m r) : (ω.replant m r).replant m (ω.old m).r' = ω := by
  have : ({ (ω.replant m r).old m with r' := (ω.old m).r' } : K.Old) = ω.old m := by rw [old_replant, ite_eq_left rfl]
  rw [replant]; simp only [this]
  simp [replant, old]

theorem rare₁ [Finite V] [Inhabited V] (s : K.Past) (c : K.Call) (g : K.Cells → ℝ≥0∞)
    (hg : ∀ x y : K.Cells, x.world = y.world → g x = g y) :
    Ex (uniform K.Cells) (fun ω => if ω.Bad₁ s c then g ω else 0) ≤ weight c * Ex (uniform K.Cells) fun ω =>
      g ω * ⨆ _ : (∃ d, K.Usable d) ∧ ∃ d, ¬ K.Usable d, (Fintype.card K.RL : ℝ≥0∞)⁻¹ := by
  by_cases k : ∃ ω : K.Cells, ω.Bad₁ s c
  swap; · simp [not_exists.1 k, ex_const]
  obtain ⟨ω₀, m₀, rfl, n⟩ := k
  generalize (ω₀.old m₀).r' = r at n ⊢
  generalize K.bind .hashL ω₀.roots m₀ = b
  have both : (∃ d, K.Usable d) ∧ ∃ d, ¬ K.Usable d :=
    ⟨by_contra fun j => n (.inr (not_exists.1 j)), _, fun j => n (.inl j)⟩
  let P (ω : K.Cells) := ∃ m, b = K.bind .hashL ω.roots m
  let f (ω : K.Cells) : K.Msg := if h : P ω then h.choose else m₀
  let l : Lens K.Cells K.RL P := ⟨fun ω => (ω.old (f ω)).r', fun ω => ω.replant (f ω), fun _ _ h => h,
    fun ω c _ => by show ((ω.replant (f ω) c).old (f ω)).r' = c; rw [old_replant, ite_eq_left rfl],
    fun ω c _ => replant_replant ω (f ω) c⟩
  simp only [weight, Nat.cast_one, one_mul, iSup_pos both]
  refine le_trans (ex_le _ fun ω => ?_) (l.hit (fun _ c => c = r) g _ (fun ω c _ => hg _ _ (world_replant ..))
    (fun _ _ _ => rfl) fun _ _ => (pr_one r).trans_eq (by rw [Nat.card_eq_fintype_card]))
  by_cases h : ω.Bad₁ s (.query (.hashL r b))
  swap; · simp [h]
  obtain ⟨m, e, u⟩ := id h
  obtain ⟨rfl, rfl⟩ : r = _ ∧ b = _ := by simpa using e
  have p : P ω := ⟨m, rfl⟩
  have : f ω = m := by simp only [f, dite_eq_left p]; exact ((K.bind ..).injective p.choose_spec).symm
  rw [ite_eq_left h, ite_eq_left ⟨p, by show (ω.old (f ω)).r' = _; rw [this]⟩]

end Upgrade.ManyKeys.Key.Cells
