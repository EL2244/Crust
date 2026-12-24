import Graupel.Moves.Quantum.Proof.FetchSteps
/-! # Across resharing: unlock strings may be fetched when their party is corrupted -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Falls.Sums.Steady (Sealed Shown reshown Tied)
open Graupel.Falls.Sums.Offset (staying_choose staying_move)
open Graupel.Adaptive.After (Staged rest lawWith_widen staged_val sign blank)
open Graupel.Proof.Up (beside)
open Graupel.Tamper (above)
open scoped ENNReal
namespace Sums.Steady.Fetch
variable {L : Line}

/-! ## The last stage -/
theorem rest_le {Z κ β σ C D μ : Type} {V : Z → Type} {code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ}
    {last : κ → Signer.Last caps V} {key : κ → PK} {g : (z : Z) → V z} {g₀ : (z : Own L) → z.Ans} (E : Evaluator) (T : Table)
    {H : (x : (Signer.Call Top Batch ⊕ D) ⊕ C) → μ → PMF (Staged (Signer.Reply caps engine) D C x × μ)} (φ : Signer.State κ β σ → μ)
    (h : ∀ x s, H (.inl (.inl x)) (φ s) = (fixed g (Signer.hosting caps code last key x s)).map fun r => (r.1, φ r.2))
    (fin : Output → μ → ℝ≥0∞) (same : ∀ o s u, fin o (φ (reshown u s)) = fin o (φ s)) {t s W sl u u' w}
    (r : Tied sl u u' w) (k : Inv t s W sl u u') (p) :
    rest (σ := Table × Summing L) (beside g₀ H) fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> (calling E s.1).serve E s.1 x s.2).via After.widen) (fun a _ => pure (id a)) p (T, t, s) (φ w.1) ≤
    rest (σ := Table × Summing L) (beside g₀ H) fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> summing E s.1 x s.2).via After.widen) (fun a _ => pure (id a)) p
      (T, t, { s with written := W }) (φ w.2) := by
  refine val_le_rel (fun a b => ∃ t s W sl u u' w, a = ((T, t, s), φ w.1) ∧ b = ((T, t, { s with written := W }), φ w.2) ∧
    Tied sl u u' w ∧ Inv t s W sl u u') ?_ ?_ p _ _ ⟨t, s, W, sl, u, u', w, rfl, rfl, r, k⟩
  · rintro o _ _ ⟨t, s, W, sl, u, u', w, rfl, rfl, r, -⟩
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm)
    exact ((congrArg (fun y => fin o (φ y)) r.1).trans (same o _ u')).ge
  · rintro x _ _ F F' ⟨t, s, W, sl, u, u', w, rfl, rfl, r, k⟩ l
    dsimp only
    rw [lawWith_widen φ h, lawWith_widen φ h, lawWith_map, lawWith_map, avg_map, avg_map, avg_map, avg_map, avg_map, avg_map]
    refine step_both E T r k x _ _ ?_
    rintro ⟨⟨y, t, s⟩, a⟩ ⟨⟨_, _⟩, b⟩ ⟨rfl, W, sl, u, u', rfl, r, k⟩
    exact l _ _ _ ⟨t, s, W, sl, u, u', (a, b), rfl, rfl, r, k⟩

/-! ## The three stages -/
variable (S : Source) (E : Evaluator) (rel : Bool) (g : (z : Top) → z.Ans engine) (g₀ : (z : Own L) → z.Ans)
/-- The state before the change: nothing but the corrupted parties and the shares. -/
def early (T : Table) (C : L.Place → Finset Party) (st : Deal.Stock L) : Table × Summing L :=
  (T, { Tries.start with deal := { Deal.Record.start with fallen := C } }, ⟨st, [], fun _ => none, fun _ => none⟩)
theorem law_ora (z : Top) (s) : lawWith (beside g₀ ((sign S rel).fix g).host)
    (call (Sum.inl (Sum.inl (Sum.inl (Signer.Call.ora z))))) (.inl s) = .pure (g z, .inl s) := (lawWith_call ..).trans rfl
set_option exponentiation.threshold 500 in
theorem run (p b T C st κ) (few : ∀ c : L.Place, #(C c) < L.t c) : let M := (sign S rel).fix g
    val (M.under (Sums.toSign L E S) g₀).host (M.under (Sums.toSign L E S) g₀).fin p (.inl (b, early T C st), .inl (b, κ)) ≤
      val (M.under (toSign L E S) g₀).host (M.under (toSign L E S) g₀).fin p (.inl (b, early T C st), .inl (b, κ)) := by
  intro M
  refine staged_val M g₀ M g₀ (fun b t t' w => ∃ T C κ, (∀ c : L.Place, #(C c) < L.t c) ∧ t = early T C st ∧ t' = early T C st ∧
    w = (.inl (b, κ), .inl (b, κ))) ?_ ?_ ?_ ?_ p b _ _ _ _ ⟨T, C, κ, few, rfl, rfl, rfl⟩
  · rintro (_ | ⟨_ | _, s⟩) <;> exact PMF.pure_apply_of_ne _ _ nofun
  · rintro b x _ _ _ ⟨T, C, κ, few, rfl, rfl, rfl⟩
    cases x
    case ora z =>
      have e : lawWith (beside g₀ M.host) (((fun r => (r.1, T, r.2)) <$> summing E T (.ora z) (early T C st).2).via After.widen) (.inl (b, κ)) =
          (PMF.pure ()).map fun _ => ((g z, early T C st), .inl (b, κ)) :=
        (congrArg (PMF.bind · _) ((lawWith_call ..).symm.trans (law_ora S rel g g₀ z (b, κ)))).trans
          ((PMF.pure_bind ..).trans (Eq.symm (PMF.pure_map ..)))
      exact sim_of _ _ _ e e fun _ => ⟨rfl, T, C, κ, few, rfl, rfl, rfl⟩
    case fall m =>
      simp only [Call.isEarly, if_true, summing, Code.serve]
      by_cases a : (early T C st).2.1.deal.Falls m
      swap; · erw [if_neg a]; exact Judge.ret _ ⟨rfl, T, C, κ, few, rfl, rfl, rfl⟩
      erw [if_pos a]
      refine Judge.draw _ _ fun r e => ?_
      obtain rfl := (PMF.mem_support_pure_iff ..).1 e
      refine Judge.ret _ ⟨rfl, T, update C m.1 (insert m.2 (C m.1)), κ, fun c => ?_, rfl, rfl, rfl⟩
      by_cases q : c = m.1
      · subst q; rw [update_self]; exact (card_insert_le ..).trans_lt a.2
      · rw [update_of_ne q]; exact few c
    all_goals exact Judge.ret _ ⟨rfl, T, C, κ, few, rfl, rfl, rfl⟩
  · rintro c _ _ _ ⟨T, C, κ, few, rfl, rfl, rfl⟩
    have e : lawWith (beside g₀ M.host) ((fun (r : Option IdealKeygen.Bodies) => (r.getD 0, fill (r.getD 0) T, (early T C st).2)) <$>
        call (Sum.inl (Sum.inr c))) (.inl (false, κ)) =
        (S.draw c (above κ)).map fun y => ((y.1, early (fill y.1 T) C st), .inl (true, After.put κ y)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (staying_choose g rel c κ))).trans (PMF.map_comp ..))
    exact sim_of _ _ _ e e fun y => ⟨rfl, _, C, _, few, rfl, rfl, rfl⟩
  · rintro d _ _ _ ⟨T, C, κ, few, rfl, rfl, rfl⟩
    let s₀ : (Signer.sign caps engine rel).σ := (Tamper.shifted d.shift (κ.k, seedOf κ.x), (.start, ()), .start)
    let t : Tries L Kept' := { Tries.start with deal := (early T C st).2.1.deal.dealt }
    let s : Held L := ⟨st.changed d.shares, [], fun _ => none, fun _ => none⟩
    have e : lawWith (beside g₀ M.host) ((fun _ => (true, d.table T, t, s)) <$>
        call (Sum.inl (Sum.inl (Sum.inr d.shift)))) (.inl (true, κ)) = (PMF.pure ()).map fun _ => ((true, d.table T, t, s), .inr (true, s₀)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (staying_move g rel d.shift κ))).trans
        ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
    refine sim_of _ _ _ e e fun _ _ => ⟨rfl, fun p => ?_⟩
    refine rest_le (code := Sign.signing caps engine) (last := fun k => Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) k.1.D)
      (key := (·.1.pk)) (g := g) (μ := M.σ) (sl := fun _ => none) (u := fun _ => ∅) (u' := fun _ => ∅) (w := (s₀, s₀)) (W := fun _ => none)
      (t := t) (s := s) E _ (fun s => .inr (true, s)) (fun x s => ?_) M.fin (fun _ _ _ => rfl) ⟨rfl, rfl, rfl⟩
      ⟨few, fun _ => empty_subset _, fun _ => empty_subset _, nofun, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ => rfl,
        fun _ _ _ _ => ⟨rfl, (ite_self _).symm⟩⟩ p
    exact (congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans (fixed_map ..)
theorem worth (one : ∀ c : L.Place, 0 < L.t c) (B) :
    (((sign S rel).fix g).under (Sums.toSign L E S) g₀).worth B ≤ (((sign S rel).fix g).under (toSign L E S) g₀).worth B := by
  let M := (sign S rel).fix g
  have first : M.first = (fixed g (Two.Up.start engine)).map fun κ => (blank κ.table.toPublic, .inl (false, κ)) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans
      (Functor.map_map ..)))).trans (fixed_map ..)
  refine (Up.first_under M _ g₀ _).trans_le (le_of_le_of_eq ?_ (Up.first_under M _ g₀ _).symm)
  rw [first, avg_map, avg_map]
  refine avg_le_avg fun κ _ => ?_
  have up {α : Type} (z) (k : _ → Prog _ _ α) (φ) : val (beside g₀ M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, κ)) =
      val (beside g₀ M.host) φ (k (g z)) (.inl (false, κ)) := (val_ask ..).trans (avg_pure ..)
  let y := blank κ.table.toPublic
  let T : Table := .above ⟨y, g (.inr (.a y.rho)), g (.inr (.main y.seed)), g (.inr (.sub y.seed))⟩
  have start (φ) : val (beside g₀ M.host) φ ((Sums.toSign L E S).first y) (.inl (false, κ)) = avg (unif (Fin (L.t 0 - 1) → RQ)) fun c =>
      φ (y, .inl (false, early T (fun _ => ∅) (.start 0 c))) (.inl (false, κ)) :=
    (up ..).trans ((up ..).trans ((up ..).trans ((val_draw ..).trans (congrArg _ (funext fun _ => val_ret ..)))))
  exact (start fun r t => val (M.under (Sums.toSign L E S) g₀).host (M.under (Sums.toSign L E S) g₀).fin (B r.1) (r.2, t)).trans_le
    ((avg_le_avg fun c _ => run S E rel g g₀ (B y) false T (fun _ => ∅) (.start 0 c) κ one).trans_eq
      (start fun r t => val (M.under (toSign L E S) g₀).host (M.under (toSign L E S) g₀).fin (B r.1) (r.2, t)).symm)
end Sums.Steady.Fetch
/-- The layer that fetches strings at the corruption wins at least as often as the layer that asks at the look. -/
theorem Steady.fetches : Steady.Fetches := fun S E L rel B sized => by
  have : ∀ z : Sums.Own L ⊕ Sign.Top, Countable (Two Sums.Own.Ans (Sign.Top.Ans engine) z) := fun
    | .inl (.inl z) => Falls.Wide.prf_countable (.coins z.j z.string z.u z.x)
    | .inl (.inr (.inl _)) => inferInstanceAs (Countable Point)
    | .inl (.inr (.inr _)) => inferInstanceAs (Countable Deal.Blinds)
    | .inr z => Up.Sums.top_countable z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (ν := laws (laws Sums.Place.law Deal.Cell.law) (Sign.Top.dist engine))
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  exact (congrArg (·.worth B) (Up.fix_comp ..)).trans_le (le_of_le_of_eq (Sums.Steady.Fetch.worth S E rel _ _ (fun c => (sized c).1) B)
    (congrArg (·.worth B) (Up.fix_comp ..)).symm)
end Graupel.Reshare.Moves
