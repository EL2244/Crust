import Freshet.Dealing.Proof.Bad
import Freshet.Dealing.Proof.BadDraw
import Common.Tools.OracleTable
/-! # The salts of honest links are rare in root calls (`SaltRare`)

The lazy run never asks the base oracle at the salt of a link between two honest parties. So at the end of the run the
value there is drawn fresh (early sampling moves that draw to the start, and a run that never reads the point does not
see it), and a root call of the trace meets it with chance one in 2^256. Root calls are calls of oracles, at most `qh`. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open scoped ENNReal

/-! ## A run that never reads a point -/
section Frame
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- **Frame.** A run that never calls `z` gives, from a table with a value at `z`, what it gives from the table without
it, with the value put back at the end. -/
theorem lawWith_ro_frame {z : Z} : ∀ (p : Prog Z V α), p.Calls (fun y => decide (y = z)) 0 → ∀ (T : Tab V), T z = none →
    ∀ (v : V z), lawWith (ro ν) p (update T z (some v)) = (lawWith (ro ν) p T).map fun r => (r.1, update r.2 z (some v))
  | .ret a, _, T, _, v => by simp [lawWith, PMF.pure_map]
  | .draw q k, hp, T, hT, v => by
    simp only [lawWith, PMF.map_bind]
    exact congrArg _ (funext fun b => lawWith_ro_frame (k b) (hp b) T hT v)
  | .ask x k, hp, T, hT, v => by
    have hx : x ≠ z := by
      intro e; have := hp.1; simp [e] at this
    simp only [lawWith, PMF.map_bind]
    rcases hT' : T x with _ | w
    · have h1 : (update T z (some v)) x = none := by rw [update_of_ne hx]; exact hT'
      rw [ro_none ν h1, ro_none ν hT', PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun w => ?_)
      simp only [Function.comp]
      rw [Function.update_comm hx.symm]
      exact lawWith_ro_frame (k w) (by simpa using hp.2 w) (update T x (some w)) (by rw [update_of_ne hx.symm]; exact hT) v
    · have h1 : (update T z (some v)) x = some w := by rw [update_of_ne hx]; exact hT'
      rw [ro_some ν h1, ro_some ν hT', PMF.pure_bind, PMF.pure_bind]
      exact lawWith_ro_frame (k w) (by simpa using hp.2 w) T hT v
end Frame
/-! ## Values already in the table -/
section Keep
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- A value in the table stays there through any run. -/
theorem lawWith_ro_keeps {z : Z} {v : V z} (p : Prog Z V α) (T : Tab V) (hT : T z = some v) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some v := by
  refine lawWith_inv (Inv := fun T : Tab V => T z = some v) (fun x T hT r hr => ?_) p hT
  obtain ⟨h1, h2⟩ := mem_ro ν hr
  rw [h1]
  by_cases e : z = x
  · subst e; rw [update_self]; exact congrArg some (h2 v hT)
  · rw [update_of_ne e]; exact hT

/-- A read of a point that the table holds gives its value. -/
theorem lawWith_ro_read_some {z : Z} {v : V z} (T : Tab V) (hT : T z = some v) :
    ∀ r ∈ (lawWith (ro ν) (call z : Prog Z V (V z)) T).support, r.1 = v := by
  intro r hr
  rw [lawWith_call] at hr
  exact (mem_ro ν hr).2 v hT

/-- Under an invariant of the table that each part keeps, a property of each part's result holds of the results of
`each`. -/
theorem lawWith_ro_each {Inv : Tab V → Prop} {P : ℕ → β → Prop} :
    ∀ (n : ℕ) (f : Fin n → Prog Z V β),
    (∀ i T, Inv T → ∀ r ∈ (lawWith (ro ν) (f i) T).support, Inv r.2 ∧ P i r.1) →
    ∀ T, Inv T → ∀ r ∈ (lawWith (ro ν) (Common.each n f) T).support, Inv r.2 ∧ ∀ i : Fin n, P i (r.1 i)
  | 0, f, _, T, hT, r, hr => by
    simp only [Common.each, lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨hT, fun i => i.elim0⟩
  | n + 1, f, hf, T, hT, r, hr => by
    simp only [Common.each] at hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r2, hr2, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    subst hr
    obtain ⟨i1, p1⟩ := hf 0 T hT r1 hr1
    obtain ⟨i2, p2⟩ := lawWith_ro_each (P := fun i b => P (i + 1) b) n (fun i => f i.succ)
      (fun i T hT r hr => by simpa using hf i.succ T hT r hr) r1.2 i1 r2 hr2
    refine ⟨i2, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using p1
    · simpa using p2 j
end Keep
/-! ## The end reads give a held salt -/
section EndReads
variable {G : Setting}

theorem endReads_salt (κ : Fin G.U) (i l : Party G) (v : Fin 32 → Fin 256) (T : Tab Point.Ans)
    (hT : T (Point.salt κ i l) = some v) :
    ∀ r ∈ (lawWith (ro Point.law) (endReads (G := G)) T).support, r.1.2.2.2 κ i l = v := by
  intro r hr
  simp only [endReads] at hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r1, hr1, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r2, hr2, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r3, hr3, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r4, hr4, hr⟩ := hr
  rw [mem_lawWith_pure] at hr; subst hr
  have k1 := lawWith_ro_keeps Point.law _ T hT r1 hr1
  have k2 := lawWith_ro_keeps Point.law _ r1.2 k1 r2 hr2
  have k3 := lawWith_ro_keeps Point.law _ r2.2 k2 r3 hr3
  have h := lawWith_ro_each Point.law (Inv := fun T : Tab Point.Ans => T (Point.salt κ i l) = some v)
    (P := fun κ' (mat : Party G → Party G → Fin 32 → Fin 256) => κ' = κ.val → mat i l = v) G.U
    (fun κ' => Common.each G.N fun i' => Common.each G.N fun l' => read (Point.salt κ' i' l'))
    (fun κ' T hT r hr => by
      have h2 := lawWith_ro_each Point.law (Inv := fun T : Tab Point.Ans => T (Point.salt κ i l) = some v)
        (P := fun i' (row : Party G → Fin 32 → Fin 256) => κ' = κ ∧ i' = i.val → row l = v) G.N
        (fun i' => Common.each G.N fun l' => read (Point.salt κ' i' l'))
        (fun i' T hT r hr => by
          have h3 := lawWith_ro_each Point.law (Inv := fun T : Tab Point.Ans => T (Point.salt κ i l) = some v)
            (P := fun l' (s : Fin 32 → Fin 256) => κ' = κ ∧ i' = i ∧ l' = l.val → s = v) G.N
            (fun l' => read (Point.salt κ' i' l'))
            (fun l' T hT r hr => ⟨lawWith_ro_keeps Point.law _ T hT r hr, fun e => by
              obtain ⟨e1, e2, e3⟩ := e
              have e3' : l' = l := Fin.ext e3
              subst e1 e2 e3'
              exact lawWith_ro_read_some Point.law (z := Point.salt κ' i' l') T hT r hr⟩) T hT r hr
          exact ⟨h3.1, fun e => h3.2 l ⟨e.1, Fin.ext e.2, rfl⟩⟩) T hT r hr
      exact ⟨h2.1, fun e => h2.2 i ⟨Fin.ext e, rfl⟩⟩) r3.2 k3 r4 hr4
  exact h.2 κ rfl
end EndReads
/-! ## The trace counts the adversary's calls -/
section Count
variable {G : Setting}

theorem leaves_bind' {Q α β : Type} {R : Q → Type} {P : α → Prop} {P₂ : β → Prop} {p : Prog Q R α}
    {k : α → Prog Q R β} (hp : Leaves P p) (hk : ∀ a, P a → Leaves P₂ (k a)) : Leaves P₂ (p >>= k) := by
  induction p with
  | ret a => exact hk a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun r => ih r (hp r)

theorem salt_leaves_all {Q α : Type} {R : Q → Type} {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw d f ih => exact ih
  | ask x f ih => exact ih

/-- The number of moves of a trace that `o` marks. -/
def Trace.count (o : Move G → Bool) (tr : Trace G) : ℕ := (tr.filter fun m => o m.1).length

/-- The lazy host appends each move with its reply to the trace. -/
theorem lHostT_leaves (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G × Trace G) :
    Leaves (fun r : x.Reply × LState G × Trace G => r.2.2 = st.2 ++ [⟨x, r.1⟩]) (lHostT a sk x st) := by
  unfold lHostT
  exact leaves_bind' (P := fun _ => True) (salt_leaves_all (fun _ => trivial) _) fun r _ => by simp [Leaves]

theorem leaves_mono' {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun r => ih r (hp r)

/-- **The trace counts the adversary's marked moves.** -/
theorem serve_count (o : Move G → Bool) (a : Rho × Mat) (sk : Party G → G.Γ.SK) {α : Type}
    (p : Prog (Move G) Move.Reply α) : ∀ (n : ℕ), p.Calls o n → ∀ (st : LState G) (tr : Trace G),
    Leaves (fun r : α × LState G × Trace G => Trace.count o r.2.2 ≤ Trace.count o tr + n)
      (p.serve (lHostT a sk) (st, tr)) := by
  induction p with
  | ret b => intro n _ st tr; simp [Prog.serve, Leaves]
  | draw q k ih => intro n hp st tr; exact fun b => ih b n (hp b) st tr
  | ask x k ih =>
    intro n hp st tr
    simp only [Prog.serve]
    refine leaves_bind' (lHostT_leaves a sk x (st, tr)) fun r hr => ?_
    refine leaves_mono' (ih r.1 (n - (o x).toNat) (hp.2 r.1) r.2.1 r.2.2) fun r' h' => ?_
    have h1 := hp.1
    rw [hr] at h'
    simp only [Trace.count, List.filter_append, List.length_append, List.filter_cons, List.filter_nil] at h' ⊢
    cases h : o x <;> simp [h] at h' h1 ⊢ <;> omega
end Count
/-! ## The salts named by root calls -/
section Roots
variable {G : Setting}

/-- Every run of the lazy game has at most `qh` calls of oracles in its trace. -/
theorem lPlayT_count (a : Rho × Mat) (𝒜 : Adversary G) (qh : ℕ) (hh : ∀ i, (𝒜 i).Calls Move.isHash qh) :
    Leaves (fun e : LEndingT G => Trace.count Move.isHash e.trace ≤ qh) (lPlayT a 𝒜) := by
  unfold lPlayT
  refine leaves_bind' (P := fun _ => True) (salt_leaves_all (fun _ => trivial) _) fun k _ => ?_
  refine leaves_bind' (serve_count Move.isHash a _ _ qh (hh _) .empty []) fun r hr => ?_
  refine leaves_bind' (P := fun _ => True) (salt_leaves_all (fun _ => trivial) _) fun ok _ => ?_
  have h : Trace.count Move.isHash r.2.2 ≤ qh := by simpa [Trace.count] using hr
  exact h

/-- The salts that the trace's root calls name at link `p = (κ, i, l)`. -/
def rootSalts (tr : Trace G) (p : Fin G.U × Party G × Party G) : Finset (Fin 32 → Fin 256) :=
  (tr.filterMap fun m => match m.1 with
    | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
    | _ => none).toFinset

theorem mem_rootSalts {tr : Trace G} {j : ℕ} {κ : Fin G.U} {i l : Party G} {s : Fin 32 → Fin 256} {h : Holding G}
    {m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)} (hc : calledAt tr j (.root κ i l s h m)) : s ∈ rootSalts tr (κ, i, l) := by
  obtain ⟨x, hx, e⟩ := hc
  unfold rootSalts
  rw [List.mem_toFinset, List.mem_filterMap]
  refine ⟨x, List.mem_of_getElem? hx, ?_⟩
  rw [e]; simp

/-- Each root call names at most one salt at one link, and it is a call of an oracle. -/
theorem sum_card_rootSalts (tr : Trace G) :
    ∑ p, (rootSalts tr p).card ≤ Trace.count Move.isHash tr := by
  have key : ∀ tr : Trace G, ∑ p, (tr.filterMap fun m => match m.1 with
      | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
      | _ => none).length ≤ Trace.count Move.isHash tr := by
    intro tr
    induction tr with
    | nil => simp [Trace.count]
    | cons m tr ih =>
      rw [show (∑ p, ((m :: tr).filterMap fun m => match m.1 with
          | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
          | _ => none).length) = ∑ p, ((match m.1 with
          | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
          | _ => none).toList.length + (tr.filterMap fun m => match m.1 with
          | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
          | _ => none).length) from Finset.sum_congr rfl fun p _ => by
            rw [List.filterMap_cons]; split <;> simp_all <;> omega]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ p, (match m.1 with
          | .call (.root κ i l s _ _) => if (κ, i, l) = p then some s else none
          | _ => none).toList.length ≤ (if Move.isHash m.1 then 1 else 0) := by
        rcases m with ⟨x, y⟩
        cases x with
        | call z =>
          cases z with
          | root κ i l s h mm =>
            simp only [Move.isHash, if_true]
            rw [Finset.sum_eq_single (κ, i, l) (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
            simp
          | _ => simp
        | _ => simp
      have h2 : Trace.count Move.isHash (m :: tr) = (if Move.isHash m.1 then 1 else 0) + Trace.count Move.isHash tr := by
        simp only [Trace.count, List.filter_cons]; split <;> simp_all; omega
      rw [h2]; omega
  refine (Finset.sum_le_sum fun p _ => List.toFinset_card_le _).trans (key tr)
end Roots
/-! ## SaltRare from the lazy run's freedom of honest salts -/
section Assembly
variable {G : Setting}

/-- The lazy run never calls the salt of a link between two honest parties. -/
def SaltFree : Prop := ∀ (G : Setting) (𝒜 : Adversary G) (κ : Fin G.U) (i l : Party G), i ∉ G.C → l ∉ G.C →
  (lRunT 𝒜).Calls (fun y => decide (y = Point.salt κ i l)) 0

theorem card_salt : (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin]; norm_num

theorem lRunT_count (𝒜 : Adversary G) (qh : ℕ) (hh : ∀ i, (𝒜 i).Calls Move.isHash qh) :
    ∀ r ∈ (lawWith (ro Point.law) (lRunT 𝒜) (fun _ => none)).support, Trace.count Move.isHash r.1.trace ≤ qh := by
  have hl : Leaves (fun e : LEndingT G => Trace.count Move.isHash e.trace ≤ qh) (lRunT 𝒜) := by
    unfold lRunT
    exact leaves_bind' (P := fun _ => True) (salt_leaves_all (fun _ => trivial) _) fun a _ => lPlayT_count a 𝒜 qh hh
  exact lawWith_leaves (h := ro Point.law) hl (fun _ => none)

/-- One honest link: the chance that a root call of the trace names the salt read at the end. -/
theorem salt_one (hZ : SaltFree) (𝒜 : Adversary G) (κ : Fin G.U) (i l : Party G) (hi : i ∉ G.C) (hl : l ∉ G.C) :
    mean (lawWith (ro Point.law) (runEnd 𝒜) (fun _ => none))
      (fun r => ind (∃ j h m, calledAt r.1.1.trace j (.root κ i l (r.1.2.2.2.2 κ i l) h m))) ≤
    mean (lawWith (ro Point.law) (lRunT 𝒜) (fun _ => none))
      (fun r => ((rootSalts r.1.trace (κ, i, l)).card : ℝ≥0∞) / 2 ^ 256) := by
  set z : Point G := Point.salt κ i l
  rw [ro_early Point.law z (runEnd 𝒜) (fun _ => none) rfl (fun a T' w => rfl)]
  have hre : runEnd 𝒜 = lRunT 𝒜 >>= fun e => endReads >>= fun r => pure (e, r) := rfl
  rw [hre]
  simp only [mean_lawWith_seq]
  have hfr := fun v => lawWith_ro_frame Point.law (lRunT 𝒜) (hZ G 𝒜 κ i l hi hl) (fun _ => none) rfl v
  have hfr' : ∀ (F : LEndingT G × Tab (@Point.Ans G) → ℝ≥0∞), (mean (Point.law z) fun v =>
      mean (lawWith (ro Point.law) (lRunT 𝒜) (update (fun _ => none) z (some v))) F) =
      mean (Point.law z) fun v => mean (lawWith (ro Point.law) (lRunT 𝒜) (fun _ => none))
        fun r => F (r.1, update r.2 z (some v)) := fun F => by
    refine congrArg _ (funext fun v => ?_)
    rw [hfr v, mean_map]
  rw [hfr', mean_comm]
  refine mean_mono _ fun r _ => ?_
  calc mean (Point.law z) (fun v => mean (lawWith (ro Point.law) endReads (update r.2 z (some v))) fun r' =>
          mean (lawWith (ro Point.law) (pure (r.1, r'.1)) r'.2) fun r'' =>
            ind (∃ j h m, calledAt r''.1.1.trace j (.root κ i l (r''.1.2.2.2.2 κ i l) h m)))
      ≤ mean (Point.law z) (fun v => ind (v ∈ rootSalts r.1.trace (κ, i, l))) := by
        refine mean_mono _ fun v _ => mean_le _ fun r' hr' => ?_
        have hs := endReads_salt κ i l v (update r.2 z (some v)) (by simp [z]) r' hr'
        simp only [lawWith_pure, mean_pure]
        refine ind_mono fun ⟨j, h, m, hc⟩ => ?_
        rw [hs] at hc; exact mem_rootSalts hc
    _ ≤ ((rootSalts r.1.trace (κ, i, l)).card : ℝ≥0∞) / 2 ^ 256 := by
        show mean (unif (Fin 32 → Fin 256)) _ ≤ _
        rw [← card_salt]
        exact mean_unif_set _ _ (by simp [Set.encard_coe_eq_coe_finsetCard])

/-- **SaltRare**, given that the lazy run never calls an honest link's salt. -/
theorem saltRare_of (hZ : SaltFree) : SaltRare := by
  intro G fit 𝒜 qh qm hc
  refine Env.pr_le_ofReal _ (by positivity) ?_
  have hlaw : (Env.random Point.law).law ((fun x => saltBad x.1 x.2) <$> runEnd 𝒜) True =
      mean (lawWith (ro Point.law) (runEnd 𝒜) (fun _ => none))
        (fun r : (LEndingT G × EndVals G) × Tab (@Point.Ans G) => ind (saltBad r.1.1 r.1.2)) := by
    rw [Env.law_random, lazy_eq_lawWith, ← mean_ind_true, mean_map]
    exact mean_lawWith_map (h := ro Point.law) _ _ _ _
  rw [hlaw]
  -- the union over honest links
  set H : Finset (Fin G.U × Party G × Party G) := univ.filter fun p => p.2.1 ∉ G.C ∧ p.2.2 ∉ G.C
  have hsub : ∀ r : (LEndingT G × EndVals G) × Tab (@Point.Ans G), saltBad r.1.1 r.1.2 →
      ∃ p ∈ H, ∃ j h m, calledAt r.1.1.trace j (.root p.1 p.2.1 p.2.2 (r.1.2.2.2.2 p.1 p.2.1 p.2.2) h m) := by
    rintro r ⟨κ, i, l, j, h, m, hi, hl, -, hcall⟩
    exact ⟨(κ, i, l), by simp [H, hi, hl], j, h, m, hcall⟩
  calc mean (lawWith (ro Point.law) (runEnd 𝒜) (fun _ => none))
        (fun r : (LEndingT G × EndVals G) × Tab (@Point.Ans G) => ind (saltBad r.1.1 r.1.2))
      ≤ mean (lawWith (ro Point.law) (runEnd 𝒜) (fun _ => none)) (fun r : (LEndingT G × EndVals G) × Tab (@Point.Ans G) => ind (∃ p ∈ H, ∃ j h m,
          calledAt r.1.1.trace j (.root p.1 p.2.1 p.2.2 (r.1.2.2.2.2 p.1 p.2.1 p.2.2) h m))) :=
        mean_ind_mono _ fun r _ hr => hsub r hr
    _ ≤ ∑ p ∈ H, mean (lawWith (ro Point.law) (runEnd 𝒜) (fun _ => none)) (fun r : (LEndingT G × EndVals G) × Tab (@Point.Ans G) => ind (∃ j h m,
          calledAt r.1.1.trace j (.root p.1 p.2.1 p.2.2 (r.1.2.2.2.2 p.1 p.2.1 p.2.2) h m))) :=
        mean_ind_exists_le _ _ _
    _ ≤ ∑ p ∈ H, mean (lawWith (ro Point.law) (lRunT 𝒜) (fun _ => none))
          (fun r : LEndingT G × Tab (@Point.Ans G) => ((rootSalts r.1.trace p).card : ℝ≥0∞) / 2 ^ 256) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.1 hp).2
        exact salt_one hZ 𝒜 p.1 p.2.1 p.2.2 hp'.1 hp'.2
    _ = mean (lawWith (ro Point.law) (lRunT 𝒜) (fun _ => none))
          (fun r : LEndingT G × Tab (@Point.Ans G) => ∑ p ∈ H, ((rootSalts r.1.trace p).card : ℝ≥0∞) / 2 ^ 256) :=
        (mean_sum ..).symm
    _ ≤ (qh : ℝ≥0∞) / 2 ^ 256 := by
        refine mean_le _ fun r hr => ?_
        rw [show ∑ p ∈ H, ((rootSalts r.1.trace p).card : ℝ≥0∞) / 2 ^ 256 =
            (∑ p ∈ H, ((rootSalts r.1.trace p).card : ℝ≥0∞)) / 2 ^ 256 by
          simp only [div_eq_mul_inv, Finset.sum_mul]]
        gcongr
        calc ∑ p ∈ H, ((rootSalts r.1.trace p).card : ℝ≥0∞) ≤ ∑ p, ((rootSalts r.1.trace p).card : ℝ≥0∞) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ ≤ (qh : ℝ≥0∞) := by
              have := (sum_card_rootSalts r.1.trace).trans (lRunT_count 𝒜 qh hc.1 r hr)
              exact_mod_cast this
    _ ≤ ENNReal.ofReal ((qh : ℝ) / 2 ^ 256) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp
end Assembly
end Freshet.Dealing
