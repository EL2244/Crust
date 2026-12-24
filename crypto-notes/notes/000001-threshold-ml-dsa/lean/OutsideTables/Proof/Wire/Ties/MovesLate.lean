import OutsideTables.Proof.Wire.Ties.MovesShape
import OutsideTables.Proof.Wire.Ties.Fresh

/-! # The last board, with the draws of an Answer in the order of the middle board -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinTables (Name Item Fp)

section General
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazy_sample (μ : PMF α) (f : α → Prog Z V β) (T : Tab V) : lazy ν (sample μ >>= f) T = μ.bind fun a => lazy ν (f a) T := rfl
theorem blur_of_eq {q q' : Prog Z V α} (e : q = q') : Blur ν q q' := e ▸ Blur.refl q
/-- Two draws that give a value of the law `ξ`. -/
theorem blur_draws {μ : PMF α} {μ' : PMF β} {ξ : PMF γ} {g : α → β → γ} (e : (μ.bind fun a => μ'.map (g a)) = ξ) {δ : Type} (f : γ → Prog Z V δ) :
    Blur ν (sample μ >>= fun a => sample μ' >>= fun b => f (g a b)) (sample ξ >>= f) := fun _ k T => by
  simp only [bind_assoc, lazy_sample, ← e, PMF.bind_bind, PMF.bind_map]; rfl
theorem blur_swap (μ : PMF α) (q : Prog Z V β) (f : α → β → Prog Z V γ) :
    Blur ν (sample μ >>= fun a => q >>= f a) (q >>= fun b => sample μ >>= fun a => f a b) := fun _ k T => by
  simp only [bind_assoc, lazy_sample, Blur.lazy_seq q]
  exact PMF.bind_comm ..
/-- After code has run, the tables hold what it drew. -/
theorem blur_after (q : Prog Z V α) {f f' : α → Prog Z V β}
    (h : ∀ T, ∀ r ∈ (lawWith (ro ν) q T).support, ∀ (δ : Type) (k : β → Prog Z V δ), lazy ν (f r.1 >>= k) r.2 = lazy ν (f' r.1 >>= k) r.2) :
    Blur ν (q >>= f) (q >>= f') := fun δ k T => by
  rw [bind_assoc, bind_assoc, Blur.lazy_seq, Blur.lazy_seq]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  exact mean_congr _ fun r hr => by rw [h T r hr]
/-- A second run of code with no draw gives the same value. -/
theorem blur_again {q : Prog Z V α} (n : NoDraw q) (g : α → Prog Z V β) (f : α → β → α → Prog Z V γ) :
    Blur ν (q >>= fun a => g a >>= fun b => q >>= f a b) (q >>= fun a => g a >>= fun b => f a b a) := blur_after q fun T r hr δ k => by
  simp only [bind_assoc, Blur.lazy_seq (g r.1)]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun s hs => ?_
  rw [Blur.lazy_seq q, pure_of_run n hr (grows_of_run hs), PMF.pure_bind]
end General

variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
/-- The values at the places of honest keepers, and zero at the others. -/
def masked {β : Type} [Zero β] (y : Item) (k : p.Place → β) (t : p.Place) : β := if p.keeper y t ∉ C then k t else 0
variable (j : p.Holder) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e : R.L × R.K) (B : Board R)
/-- The draws of the last message of an Answer, given the true `e'`. -/
def draws (e' : R.L × R.K) : Work R (p.Place → R.Tok × (Bool → R.K)) :=
  let n := (l.at i).attempt; let a := p.keeper (.attempt n); let part := (B.desk.naming n.unpair.1).token n; let b := decide (B.Passes (l.at i).kit v)
  if v = B.number l i π ∧ e.1 = e'.1 then do
    let k ← masked C (.attempt n) <$> sample (unif (p.Place → R.Tok))
    let w ← streams C B n k; let u ← sample (unif (p.Place → Bool → R.K))
    if e.2 = e'.2 then do
      let k' ← masked C (.attempt n) <$> sample (unif (p.Place → R.K))
      pure fun t => (k t - (part (a t)).1, if a t ∉ C then update (u t) b (k' t - (part (a t)).2 b + w t b) else u t)
    else pure fun t => (k t - (part (a t)).1, u t)
  else sample (unif _)
def late : Work R ((Label.answer l i π v e).Msg × Board R) := do
  lockBy C Cs j (.answer l i π v e) B 0 (← draws C l i π v e B (← opened C Cs B l i π v))

/-- Uniform values that take the place of one entry. -/
theorem unif_merge {K : Type} [AddCommGroup K] [Fintype K] (S : p.Place → Prop) (b : Bool) (c w : p.Place → K) :
    ((unif (p.Place → Bool → K)).bind fun u => (unif (p.Place → K)).map fun k t => if S t then update (u t) b (k t - c t + w t) else u t) =
      unif (p.Place → Bool → K) := by
  let f : (p.Place → Bool → K) × (p.Place → K) → (p.Place → Bool → K) × (p.Place → K) := fun x =>
    (fun t => if S t then update (x.1 t) b (x.2 t - c t + w t) else x.1 t, fun t => if S t then x.1 t b - w t + c t else x.2 t)
  have inv : Involutive f := fun x => Prod.ext (funext fun t => by by_cases h : S t <;> simp [f, h]) (funext fun t => by by_cases h : S t <;> simp [f, h])
  have := congrArg (PMF.map Prod.fst) (unif_map_equiv inv.toPerm)
  rw [PMF.map_comp, unif_prod, PMF.map_bind, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  refine Eq.trans this (Eq.trans (congrArg _ (funext fun u => ?_)) (PMF.bind_pure _))
  exact PMF.map_const ..
theorem unif_pairs {A K : Type} [AddCommGroup A] [Fintype A] [Fintype K] [Nonempty K] (c : p.Place → A) :
    ((unif (p.Place → A)).bind fun k => (unif (p.Place → K)).map fun u t => (k t - c t, u t)) = unif (p.Place → A × K) := by
  have := unif_map_equiv (((Equiv.subRight c).prodCongr (Equiv.refl (p.Place → K))).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  rw [unif_prod, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  exact this

/-- `closing` in the fair case, from the values `u` with zeros at the places of corrupt keepers. -/
def fairly {σ : Type} (W : Desk R) (M : Notes R) (release : σ → Work R (Option (Vec 5 Fq) × σ)) (s : σ) (e' : R.L × R.K)
    (r u : p.Place → R.Tok × (Bool → R.K)) : Work R ((p.Place → R.Tok × (Bool → R.K)) × Notes R × σ) :=
  let n := (l.at i).attempt; let a := p.keeper (.attempt n); let H := univ.filter (a · ∉ C); let part := (W.naming n.unpair.1).token n
  let κ (t) := (u t).1 + (part (a t)).1
  if e.2 ≠ e'.2 then pure (u - r, M, s) else do
  let (z, s) ← release s; let b := z.isSome; let y ← mine (.gifts n)
  let w : p.Place → Wrap R ← each (p.h + 1) fun t => if t ∈ H then M.read (.wrap n (a t) (κ t)) else pure 0
  let under (t) := ∑ t' ∈ H, (w t' t b - (y (a t')).2.1 t b)
  let u := fun t => ((u t).1, if t ∈ H then (u t).2 else update (u t).2 b (under t)); let κ' (t) := (u t).2 b - under t + (part (a t)).2 b
  let M := H.toList.foldl (fun M t => M.put (.show n (a t) b (κ' t)) ((y (a t)).2.2 b)) M
  match z, H.toList with
  | some z, t₀ :: ts => do
    let V : List (Vec 5 Fq) ← ts.mapM fun t => M.read (.cover n (a t) (κ t) (κ' t))
    let r' : Vec 5 Fq ← rest C W (.respond l i π v); let T : Vec 5 Fq ← mine (.ahead n)
    pure (u - r, M.put (.cover n (a t₀) (κ t₀) (κ' t₀)) (z - r' - T - ∑ l ∈ p.wide n \ C, (y l).1 - V.sum), s)
  | _, _ => pure (u - r, M, s)
theorem closing_eq {σ : Type} (W : Desk R) (M : Notes R) (v₀ u) (release : σ → Work R (Option (Vec 5 Fq) × σ)) (s : σ) :
    closing C Cs W M l i π v₀ v e u release s = rest C W (.open l i π v) >>= fun x => rest C W (.answer l i π v e) >>= fun r =>
      let e' : R.L × R.K := ∑ j ∈ l.signers \ Cs, M.sent (.open l i π v) j + x
      if ¬ (v = v₀ ∧ e.1 = e'.1) then pure (u, M, s) else fairly C l i π v e W M release s e' r
        fun t => (if t ∈ univ.filter (p.keeper (.attempt (l.at i).attempt) · ∉ C) then (u t).1 else 0, (u t).2) := rfl

variable {C Cs cap j l i π v e B}
/-- The last message reads the true values first, and in the fair case it reads `κ^P` at honest places alone. -/
theorem lockBy_answer (last : (l.signers \ Cs).erase j ⊆ B.who (.answer l i π v e)) : ∃ tail : R.L × R.K → _ → Work R _,
    (∀ e₀ u, lockBy C Cs j (.answer l i π v e) B e₀ u = opened C Cs B l i π v >>= fun e' => tail e' u) ∧
    ∀ e', v = B.number l i π ∧ e.1 = e'.1 → ∀ u u' : p.Place → R.Tok × (Bool → R.K),
      (∀ t, (p.keeper (.attempt (l.at i).attempt) t ∉ C → (u t).1 = (u' t).1) ∧ (u t).2 = (u' t).2) → tail e' u = tail e' u' := by
  let y := truths B (.answer l i π v e)
  refine ⟨fun e' u => rest C B.desk (.answer l i π v e) >>= fun r => (if ¬ (v = y.1 ∧ e.1 = e'.1) then pure (u, B.toNotes, B.released) else
    fairly C l i π v e B.desk B.toNotes (fun s => pure (y.2.2, insert (l, y.2.1, y.2.2.isSome) s)) B.released e' r
      fun t => (if t ∈ univ.filter (p.keeper (.attempt (l.at i).attempt) · ∉ C) then (u t).1 else 0, (u t).2)) >>= ?f, fun e₀ u => ?_, fun e' fair u u' h => ?_⟩
  rotate_left
  · simp only [lockBy, fakeWith, Label.listing, if_pos last, closing_eq, opened, map_eq_pure_bind, bind_assoc, pure_bind, reduceCtorEq, false_and, if_false]
    rfl
  · have : (fun t => (if t ∈ univ.filter (p.keeper (.attempt (l.at i).attempt) · ∉ C) then (u t).1 else 0, (u t).2)) =
        fun t => (if t ∈ univ.filter (p.keeper (.attempt (l.at i).attempt) · ∉ C) then (u' t).1 else 0, (u' t).2) := funext fun t => by
      rw [(h t).2]; split_ifs with c
      exacts [by rw [(h t).1 (mem_filter.1 c).2], rfl]
    simp only [y, truths, if_neg (not_not.2 fair), this]
theorem blur_late (last : (l.signers \ Cs).erase j ⊆ B.who (.answer l i π v e)) : Blur (Cell.law R) (late C Cs j l i π v e B)
    (sample (unif (Seeds p)) >>= fun e₀ => sample (unif (Label.answer l i π v e).Msg) >>= lockBy C Cs j (.answer l i π v e) B e₀) := by
  obtain ⟨tail, eq, same⟩ := lockBy_answer (C := C) last
  simp only [late, funext (eq _)]
  have nd : NoDraw (opened C Cs B l i π v) := noDraw_map _ (noDraw_rest _ _)
  refine (blur_again nd _ fun _ u e' => tail e' u).trans (Blur.symm ((Blur.drop _ _).trans ?_))
  refine (blur_swap _ _ fun u e' => tail e' u).trans (Blur.right _ fun e' => Blur.symm ?_)
  unfold draws
  dsimp only
  split_ifs with fair two
  · simp only [bind_assoc, map_eq_pure_bind, pure_bind]
    refine Blur.trans (Blur.right _ fun k => (Blur.right _ fun w => ?_).trans (Blur.drop _ _)) (blur_draws (unif_pairs fun t =>
      ((B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t)).1) (tail e'))
    refine Blur.trans ?_ (blur_draws (unif_merge (p.keeper (.attempt (l.at i).attempt) · ∉ C) (decide (B.Passes (l.at i).kit v))
      (fun t => ((B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t)).2 (decide (B.Passes (l.at i).kit v)))
      (w · (decide (B.Passes (l.at i).kit v)))) fun u => tail e' fun t =>
        (k t - ((B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t)).1, u t))
    refine Blur.right _ fun u => Blur.right _ fun k' => ?_
    refine blur_of_eq (same e' fair _ _ fun t => ⟨fun h => ?_, ?_⟩)
    · simp only [masked, if_pos h]
    · simp only [masked]; split_ifs <;> rfl
  · simp only [bind_assoc, map_eq_pure_bind, pure_bind]
    refine Blur.trans (Blur.right _ fun k => (Blur.drop _ _).trans (Blur.right _ fun u => ?_)) (blur_draws (unif_pairs fun t =>
      ((B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t)).1) (tail e'))
    exact blur_of_eq (same e' fair _ _ fun t => ⟨fun h => by simp only [masked, if_pos h], rfl⟩)
  · exact Blur.refl _

end OutsideTables.Wire.Ties
