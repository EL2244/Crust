import Graupel.Flat.Proof.Keys.Parts
import Graupel.Flat.Tamper.Proof.Tools
/-! # Flat Graupel after a change: the new M_w parts keys, but for a chance for each oracle call -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Graupel.Tamper (Named any)
open Graupel.Tamper.Phase (phases)
open Graupel.Flat.Signer hiding late drawn Named
open scoped ENNReal
namespace Worst
variable {Q D Z Y α β : Type} {R : Q → Type} {V : Z → Type} {U : Y → Type} (bad : D → Prop) (ν : (z : Z) → PMF (V z))

/-- The chance that the first change is bad, when the calls before it get the worst replies. -/
def worst : Prog (Q ⊕ D) (Named R D) α → ℝ≥0∞
  | .ret _ => 0
  | .draw p f => mean p fun b => worst (f b)
  | .ask (.inl _) f => ⨆ r, worst (f r)
  | .ask (.inr d) _ => ind (bad d)
/-- The same for a program with private random oracles, from the table T. -/
def inside : Prog ((Q ⊕ D) ⊕ Z) (Two (Named R D) V) α → Tab V → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p f, T => mean p fun b => inside (f b) T
  | .ask (.inl (.inl _)) f, T => ⨆ r, inside (f r) T
  | .ask (.inl (.inr d)) _, _ => ind (bad d)
  | .ask (.inr z) f, T => (T z).elim (mean (ν z) fun v => inside (f v) (update T z (some v))) fun v => inside (f v) T
theorem worst_side (p : Prog ((Q ⊕ D) ⊕ Z) (Two (Named R D) V) α) (T : Tab V) :
    worst bad (Prod.fst <$> p.serve (keeps ν) T) = inside bad ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q f ih => exact congrArg (mean q) (funext fun b => ih b T)
  | ask y f ih =>
    rcases y with (x | d) | z
    · exact congrArg iSup (funext fun r => ih r T)
    · rfl
    · rw [Prog.serve, keeps, inside]
      cases T z with
      | some v => exact ih v T
      | none => exact congrArg (mean (ν z)) (funext fun v => ih v _)
theorem lazy_most {ν : (y : Y) → PMF (U y)} {c : ℝ≥0∞} {k : β → Prog Y U Bool} (h : ∀ b T, lazy ν (k b) T true ≤ c) (q : Prog Y U β)
    (T) : lazy ν (q >>= k) T true ≤ c := by
  induction q generalizing T with
  | ret a => exact h ..
  | draw p f ih => exact (PMF.bind_apply ..).trans_le (mean_le _ fun b _ => ih b T)
  | ask z f ih =>
    cases e : T z with
    | some v => exact (congrArg (· true) (lazy_ask_some (fun v => f v >>= k) e)).trans_le (ih v T)
    | none =>
      exact (congrArg (· true) (lazy_ask_none (fun v => f v >>= k) e)).trans_le
        ((PMF.bind_apply ..).trans_le (mean_le _ fun v _ => ih v _))
theorem phases_le [DecidablePred bad] {ν : (y : Y) → PMF (U y)} (ora : (x : Q) → Prog Y U (R x)) (p : Prog (Q ⊕ D) (Named R D) α) (T) :
    lazy ν (phases ora (fun d _ => pure (decide (bad d))) false p) T true ≤ worst bad p := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_apply_of_ne false true nofun).le
  | draw q f ih => exact (PMF.bind_apply ..).trans_le (mean_mono _ fun b _ => ih b T)
  | ask y f ih =>
    rcases y with x | d
    · exact lazy_most (fun r T => (ih r T).trans (le_iSup (fun r => worst bad (f r)) r)) _ T
    · show PMF.pure (decide (bad d)) true ≤ ind (bad d)
      by_cases u : bad d <;> simp [u, ind]
theorem inside_widen {c : ℝ≥0∞} {k : β → Prog ((Q ⊕ D) ⊕ Z) (Two (Named R D) V) α} (h : ∀ b T, inside bad ν (k b) T ≤ c)
    (q : Prog (Q ⊕ Z) (Two R V) β) (T) : inside bad ν (q.via Graupel.Tamper.widen >>= k) T ≤ c := by
  induction q generalizing T with
  | ret a => exact h ..
  | draw p f ih => exact mean_le _ fun b _ => ih b T
  | ask y f ih =>
    rcases y with x | z
    · exact iSup_le fun r => ih r T
    · show (T z).elim _ _ ≤ c
      cases T z
      exacts [mean_le _ fun v _ => ih v _, ih _ T]
/-- A layer that passes the change on as it comes. -/
theorem inside_passed {I Q' α' I' : Type} {R' : Q' → Type} (L : Layer I' R' α' I R α) (o no lost)
    (p : Prog (Q' ⊕ D) (Named R' D) α') (s T) : let M := sending L o no lost fun (d : D) s => pure (d, s)
    inside bad L.ν (p.serve M.host (none, s) >>= fun r => M.last r.1 r.2) T ≤ worst bad p := by
  intro M
  induction p generalizing s T with
  | ret a => exact le_rfl
  | draw q f ih => exact mean_mono _ fun b _ => ih b s T
  | ask y f ih =>
    rcases y with x | d
    swap; · exact le_rfl
    have rest (r s T) := (ih r s T).trans (le_iSup (fun r => worst bad (f r)) r)
    refine (congrArg (inside bad L.ν · T) (Law.bind_assoc ..)).trans_le ?_
    by_cases h : o x
    · refine (congrArg (inside bad L.ν · T) ((congrArg (· >>= _) (if_pos (.inr h))).trans (Graupel.Tamper.bm ..))).trans_le ?_
      exact inside_widen bad L.ν (fun r T => rest r.1 r.2 T) (L.host x s) T
    · rw [show M.host (.inl x) (none, s) = _ from if_neg (by simpa using h)]
      exact rest ..

/-! ## The private oracle for M_w -/
/-- Some value of M_w in the table does not part keys. -/
def Spoilt (T : Tab Fixed.Ans) : Prop := ∃ h W, T (.wMatrix h) = some W ∧ ¬ Parting W
def rare : ℝ≥0∞ := .ofReal (1 / 2 ^ 4000)
theorem mean_bad : mean (unif WMatrix) (fun W => ind (¬ Parting W)) ≤ rare := (mean_ind ..).trans_le Signer.parts
theorem spoilt_step (T : Tab Fixed.Ans) (z : Fixed) :
    mean z.dist (fun v => ind (Spoilt (update T z (some v)))) ≤ ind (Spoilt T) + rare := by
  by_cases old : Spoilt T
  · exact (mean_le_one _ fun _ => ind_le_one _).trans (le_add_right (ind_pos old).ge)
  have other (v) (n : ∀ h, z ≠ .wMatrix h) : ¬ Spoilt (update T z (some v)) := fun ⟨h, W, e, u⟩ =>
    old ⟨h, W, (update_of_ne (n h).symm ..).symm.trans e, u⟩
  rcases z with z | z | z | z | z
  iterate 4 exact (mean_le _ fun v _ => (ind_neg (other v fun _ e => nomatch e)).le).trans zero_le
  refine le_add_left ((mean_mono _ fun W _ => ind_mono fun ⟨h, W', e, u⟩ => ?_).trans mean_bad)
  by_cases same : h = z
  · subst same; rw [update_self] at e; exact Option.some.inj e ▸ u
  · exact (old ⟨h, W', (update_of_ne (fun e => same (Fixed.wMatrix.inj e)) ..).symm.trans e, u⟩).elim
theorem inside_core (G : Drawing) (p) (m : ℕ) (few : Law.Calls (onBelow (onBelow Signer.Call.isOra)) p m) (b t c T) :
    inside (fun d : Turn => ¬ Parting d.wMatrix) Fixed.dist (Prog.serve (toCore G).host p (b, none, t, c) >>= fun r =>
      (toCore G).last r.1 r.2) T ≤ ind (Spoilt T) + (m + 1) * rare := by
  induction p generalizing m b c T with
  | ret a => exact zero_le
  | draw q f ih => exact mean_le _ fun x u => ih x m (few x u) ..
  | ask y f ih =>
    have rest (r b c T) := (ih r _ (few.2 r) b c T).trans
      (add_le_add_right (mul_le_mul_left (add_le_add_left (Nat.cast_le.2 (Nat.sub_le ..)) 1) rare) _)
    have asked (z : Fixed) (k : z.Ans → _) (j : ℝ≥0∞) (h : ∀ v T, inside (fun d : Turn => ¬ Parting d.wMatrix) Fixed.dist (k v) T ≤
        ind (Spoilt T) + j * rare) : inside (α := Signer.Output) (R := MidReply) (fun d : Turn => ¬ Parting d.wMatrix) Fixed.dist
          (.ask (.inr z) k) T ≤ ind (Spoilt T) + (j + 1) * rare := by
      show (T z).elim _ _ ≤ _
      cases T z with
      | some v => exact (h v T).trans (add_le_add_right (mul_le_mul_left le_self_add _) _)
      | none =>
        refine (mean_mono _ fun v _ => h v _).trans ((mean_add_const ..).trans_le ?_)
        rw [add_mul, one_mul, add_comm _ rare, ← add_assoc]
        exact add_le_add_left (spoilt_step T z) _
    rcases y with (((z | z) | x | x) | d) | x
    · cases b <;> exact iSup_le fun r => rest ..
    · have one : ((m - 1 : ℕ) + 1 : ℝ≥0∞) = m := by exact_mod_cast Nat.sub_add_cancel few.1
      have fresh (r b c T) := (ih r _ (few.2 r) b c T).trans_eq (congrArg (ind (Spoilt T) + · * rare) one)
      have e : (toCore G).host (.inl (.inl (.ora (.inr z)))) (b, none, t, c) =
          (·, b, none, t, c) <$> (kept t (fun z => call (Sum.inr z)) z).via Graupel.Tamper.widen := by
        cases b <;> exact (Graupel.Tamper.mm ..).trans ((congrArg _ (Common.via_map ..)).trans (Graupel.Tamper.mm ..))
      refine (congrArg (inside _ _ · T) ((Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (Graupel.Tamper.bm ..)))).trans_le ?_
      rcases z with z | z | z | z | z <;> simp only [kept, written]
      any_goals split_ifs
      all_goals first | exact asked _ _ _ fun v T => fresh .. | exact rest ..
    · cases b <;> exact rest ..
    · cases b <;> exact rest ..
    · cases b
      swap; · exact rest ..
      show (T (.wMatrix d.place)).elim (mean (unif WMatrix) fun W => ind (¬ Parting W)) (fun W => ind (¬ Parting W)) ≤ _
      cases e : T (.wMatrix d.place) with
      | some W => exact le_add_right (ind_mono fun u => ⟨_, W, e, u⟩)
      | none => exact le_add_left (mean_bad.trans (le_mul_of_one_le_left' le_add_self))
    · cases b <;> exact rest ..
theorem worst_passed {I Q' α' I' : Type} {R' : Q' → Type} (L : Layer I' R' α' I R α) (o no lost) (y : I → I' × L.σ)
    (first : ∀ i, L.first i = pure (y i)) (B : I' → Prog (Q' ⊕ D) (Named R' D) α') (i) :
    worst bad ((sending L o no lost fun (d : D) s => pure (d, s)).run B i) ≤ worst bad (B (y i).1) := by
  refine (worst_side bad L.ν _ _).trans_le (le_of_eq_of_le (congrArg (inside bad L.ν · _) ?_) (inside_passed bad L o no lost _ (y i).2 _))
  exact congrArg (fun p => (_ <$> Prog.via Graupel.Tamper.widen p) >>= _) (first i)
theorem worst_core (G : Drawing) (B) (n : ℕ) (few : ∀ i, Law.Calls (onBelow (onBelow Signer.Call.isOra)) (B i) n) (i) :
    worst (fun d : Turn => ¬ Parting d.wMatrix) ((toCore G).run B i) ≤ (n + 1) * rare := by
  refine (worst_side _ Fixed.dist _ _).trans_le (mean_le _ fun x _ => (inside_core G _ n (few _) _ _ _ _).trans_eq ?_)
  rw [ind_neg (by rintro ⟨_, _, ⟨⟩, -⟩), zero_add]
end Worst
open Worst in
theorem parts_holds : Parts' := fun G B n few i => by
  have core := worst_core G B n few i
  generalize (toCore G).run B = B' at core ⊢
  refine (phases_le (fun d : Turn => ¬ Parting d.wMatrix) waiting _ _).trans (((worst_passed _ Signer.toInner _ _ _
    (fun i => (i, fun _ => none)) (fun _ => rfl) B' i).trans core).trans_eq ?_)
  rw [rare, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ← ENNReal.ofReal_mul (by positivity), mul_one_div]
end Graupel.Flat.Tamper
