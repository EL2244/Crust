import LargeFew.Proof.Wire.Sampled.Ratio

/-! # The noise in cells of its own, read late or early -/
noncomputable section
namespace LargeFew.Wire.Sampling
open Common Common.KeyOnly Function Classical Finset Ends
open MoulinTables (Name Shares)
open MoulinCores (Blur)
open MoulinCores.Wire.Relay (spent_zero)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β σ τ : Type} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key}

theorem run_le {X : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {h' : (x : X) → τ → PMF (Y x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t)) (A : Prog X Y α) {s t} (first : Rel s t)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (ends : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t)) : mean (lawWith h A s) φ ≤ mean (lawWith h' A t) φ' := by
  have c := Coupled.run (Inv := fun _ => Rel) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (step x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero _) first
  have := c φ φ' one fun r r' ⟨e, _, i⟩ => by have := ends r.1 _ _ i; rwa [show (r.1, r'.2) = r' from e ▸ rfl] at this
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
theorem bind₀ {α' β' : Type} {Rel₀ : α → β → Prop} {Rel : α' → β' → Prop} {l : PMF α} {l' : PMF β} {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel₀ 1 0 l l')
    (h : ∀ a b, Rel₀ a b → Coupled Rel 1 0 (f a) (f' b)) : Coupled Rel 1 0 (l.bind f) (l'.bind f') := (c.bind h).mono (fun _ _ e => e) (by simp) (by simp)

theorem tab_ne {Z : Type} {V : Z → Type} (U : Tab V) {z c : Z} (h : c ≠ z) (v) : update U z v c = U c := update_of_ne h ..

abbrev Spot (p : Profile) := p.Req × Name × Fin p.T₂ × Shares
abbrev OnSpots (p : Profile) := Prog (Spot p) fun _ => Pair
abbrev Spots (p : Profile) := Tab fun _ : Spot p => Pair
variable (C) in
def spot (y : Named R) (X : Name → Pair) (x : p.Req) (n : Name) (t : Fin p.T₂) : Spot p := (x, n, t, shareOf C y X x n t)
variable (C) in
def ownStep (y : Named R) (X : Name → Pair) (x : p.Req) (a : p.Helper) (V : Vault p) (z : Place R) : OnSpots p (Vault p) :=
  if Mine x a z then put x (nm x z) z.2.2 V <$> call (spot C y X x (nm x z) z.2.2) else pure V
variable (C) in
def allStep (y : Named R) (X : Name → Pair) (x : p.Req) (z : Fin p.most × Slot R) : OnSpots p (Fin p.T₂ → Pair) := let n := nameOf x.attempts z.1 z.2
  if n ∈ x.allAttempts then each p.T₂ fun t => if t ∈ corrupt C x n then pure 0 else call (spot C y X x n t) else pure 0
variable (g C C' Cs Q key) in
/-- The game where noise is read from cells, and at the first hand-off for all makers if early holds. -/
def mid (ν : Shares → PMF Pair) (early : Bool) : (x : Bytes ⊕ Move R) → Stand R × Cells R → OnSpots p (Ans R x × Stand R × Cells R)
  | .inr (.hand a x y), u => let y' := (u.1.1.named x).getD y; let X := (u.1.2 x).getD u.1.1.vault.nonces
    if Goes Q u.1.1.book a x then
      (if early ∧ u.1.2 x = none then (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun _ z => (fun _ => ()) <$> allStep C y' X x z) () else pure ()) >>= fun _ =>
      (univ : Finset (Place R)).toList.foldlM (ownStep C y' X x a) u.1.1.vault >>= fun V =>
        sample ((lawWith (ro Table.law) (message C C' Cs key V y' x a) u.2).map fun r => (some r.1, handed u.1 a x y V, r.2))
    else pure (none, u)
  | x, u => sample (late g C C' Cs Q key ν x u)
variable {ν : Shares → PMF Pair}
abbrev spotLaw (ν : Shares → PMF Pair) (c : Spot p) : PMF Pair := ν c.2.2.2
theorem mid_other {x : Bytes ⊕ Move R} (hx : ∀ y, x = .inr y → ¬ Hands y) (early u) : mid g C C' Cs Q key ν early x u = sample (late g C C' Cs Q key ν x u) := by
  rcases x with z | x
  · rfl
  · cases x <;> first | exact (hx _ rfl trivial).elim | rfl
theorem own_fresh (y : Named R) (X x a) (l : List (Place R)) (nd : l.Nodup) (V : Vault p) (U : Spots p) (h : ∀ z ∈ l, Mine x a z → U (spot C y X x (nm x z) z.2.2) = none) :
    Coupled (fun V r => V = r.1 ∧ ∀ c, r.2 c ≠ none → U c ≠ none ∨ (c.1 = x ∧ p.maker x c.2.1 c.2.2.1 = a)) 1 0
      (l.foldlM (fun V z => if Mine x a z then put x (nm x z) z.2.2 V <$> ν (shareOf C y X x (nm x z) z.2.2) else pure V) V)
      (lawWith (ro (spotLaw ν)) (l.foldlM (ownStep C y X x a) V) U) := by
  induction l generalizing V U with
  | nil => exact .pure ⟨rfl, fun _ => .inl⟩
  | cons z l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, ownStep]
    have nd' := List.nodup_cons.1 nd
    split_ifs with c
    · rw [lawWith_map, lawWith_call, ro_none _ (h z List.mem_cons_self c), PMF.map_comp]
      change Coupled _ 1 0 ((PMF.map _ _).bind _) _
      rw [PMF.bind_map, PMF.bind_map]
      refine bind₀ (.refl _) ?_
      rintro u _ rfl
      refine (ih nd'.2 _ _ fun z' hz' c' => ?_).mono (fun V r e => ⟨e.1, fun w hw => ?_⟩) le_rfl le_rfl
      · dsimp only [comp_apply]; rw [tab_ne, h z' (List.mem_cons_of_mem _ hz') c']
        intro e
        simp only [spot, Prod.mk.injEq] at e
        exact nd'.1 (nm_inj e.2.1 e.2.2.1 ▸ hz')
      · refine (e.2 w hw).elim (fun e' => ?_) .inr
        by_cases q : w = spot C y X x (nm x z) z.2.2
        · subst q; exact .inr ⟨rfl, c.2⟩
        · exact .inl (by dsimp only [comp_apply] at e'; rwa [tab_ne _ q] at e')
    · simp only [lawWith_pure, PMF.pure_bind, pure_bind]
      exact ih nd'.2 V U fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
theorem late_mid (A : Player R α) {φ : α → Desk R → ℝ≥0∞} (one : ∀ a D, φ a D ≤ 1) :
    mean (lawWith (late g C C' Cs Q key ν) A (({}, fun _ => none), fun _ => none)) (fun r => φ r.1 r.2.1.1) ≤
      mean (lawWith (under (ro (spotLaw ν)) (mid g C C' Cs Q key ν false)) A ((({}, fun _ => none), fun _ => none), fun _ => none)) fun r => φ r.1 r.2.1.1.1 := by
  refine run_le (fun u u' => u = u'.1 ∧ u.1.1.book.Stocked C Q ∧ ∀ c, u'.2 c ≠ none → (p.maker c.1 c.2.1 c.2.2.1, c.1) ∈ u.1.1.book.handed) ?_ A
    ⟨rfl, .first, fun _ h => (h rfl).elim⟩ (fun _ => one ..) fun a s t h => by rw [h.1]
  rintro x ⟨u, T⟩ ⟨_, U⟩ ⟨rfl, st, h⟩
  rcases cases_move x with ⟨a, x, y, rfl⟩ | hx
  · rw [late_hand, under, mid]
    dsimp only
    split_ifs with c c'
    · exact nomatch c'.1
    · rw [pure_bind, lawWith_seq, PMF.map_bind, drawing_eq]
      refine bind₀ (own_fresh _ _ x a _ (nodup_toList _) _ U fun z _ m => by_contra fun e => fresh_hand st c.2 (m.2 ▸ h _ e)) ?_
      rintro V ⟨_, U'⟩ ⟨rfl, e⟩
      rw [lawWith_sample, PMF.map_comp, PMF.map_comp]
      refine coupled_self _ fun r _ => ⟨rfl, rfl, handing_stocked st c.2, fun w hw => (e w hw).elim (fun z => .inr (h w z)) fun z => .inl ?_⟩
      rw [z.1, z.2]
    · rw [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, st, h⟩
  · rw [under, mid_other hx, lawWith_sample, PMF.map_comp, late_other hx, PMF.map_comp]
    exact coupled_self _ fun r hr => have := (wired_later hx _ _ r hr).1 st; ⟨rfl, rfl, this.1, fun c e => this.2 (h c e)⟩
theorem mid_early (A : Player R α) (φ : α → Desk R → ℝ≥0∞) (u) :
    mean (lawWith (under (ro (spotLaw ν)) (mid g C C' Cs Q key ν false)) A (u, fun _ => none)) (fun r => φ r.1 r.2.1.1.1) =
      mean (lawWith (under (ro (spotLaw ν)) (mid g C C' Cs Q key ν true)) A (u, fun _ => none)) fun r => φ r.1 r.2.1.1.1 := by
  have e (x u) : Blur (spotLaw ν) (mid g C C' Cs Q key ν false x u) (mid (R := R) g C C' Cs Q key ν true x u) := by
    rcases cases_move x with ⟨a, x, y, rfl⟩ | hx
    · simp only [mid, Bool.false_eq_true, false_and, if_false, pure_bind]
      split_ifs
      exacts [(Blur.drop _ _).symm, .refl _, .refl _]
    · rw [mid_other hx, mid_other hx]; exact .refl _
  have := congrArg (fun l => mean l fun r => φ r.1 r.2.1.1) (Blur.serve e A u _ pure fun _ => none)
  simpa only [bind_pure, Blur.lazy_ro, mean_map, mean_lawWith_serve] using this

end LargeFew.Wire.Sampling
