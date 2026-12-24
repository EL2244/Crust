import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.FetchStrings
/-! # After influenced keys: unlock strings may be fetched when their party is corrupted -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Falls.Sums (Place Tries)
open Graupel.Falls.Sums.Steady (Kept' Inv judge below_still below_both both_draw both_sample take_eq look_both fall_both reshown)
open Graupel.Proof.Up (beside)
open Graupel.Tamper (any above)
open scoped ENNReal
namespace Fetch

/-! ## The last stage -/
section
variable {Z κ β σ : Type} {V : Z → Type} {code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ} {last : κ → Signer.Last caps V}
  {key : κ → PK} {g : (z : Z) → V z} {g₀ : (z : Place) → z.Ans} {n : ℕ} {t : Tries Kept'} {s : Sums.Held} {W : Tab Place.Ans} {sl : Sums.Steady.Sealed}
  {u u' : Sums.Steady.Shown} (E : Evaluator) (T : Table) (v : Party → RQ) {w : Signer.State κ β σ × Signer.State κ β σ}
set_option exponentiation.threshold 500 in
theorem serve_both (r : Sums.Steady.Tied sl u u' w) (k : Inv n t s W sl u u') (x : Sums.Call) (h1 : ∀ z, x ≠ .look z) (h2 : ∀ i, x ≠ .fall i) :
    (judge code last key g g₀).J w ((calling E v T).serve E T n x (t, s)) ((calling E v T).serve E T n x (t, { s with written := W }))
      (Sums.Steady.Post n) := by
  have le : ∀ (k k' : ℕ) (w : Signer.State κ β σ × Signer.State κ β σ), k ≤ k' → Sums.Steady.Tied sl u u' w → Sums.Steady.Tied sl u u' w :=
    fun _ _ _ _ => id
  have up (z) : (judge code last key g g₀).Still (fun _ => Sums.Steady.Tied sl u u') 0 ((calling E v T).up z) ((calling E v T).up z) :=
    below_still code last key g g₀ nofun nofun
  have no {ρ : Type} (a : ρ) : (judge code last key g g₀).J w (pure (a, t, s)) (pure (a, t, { s with written := W })) (Sums.Steady.Post n) :=
    Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  cases x
  case look z => exact absurd rfl (h1 z)
  case fall i => exact absurd rfl (h2 i)
  case ora z => exact Sums.Steady.serve_both E T r k (.ora z) nofun nofun
  case more pre nb => exact Sums.Steady.serve_both E T r k (.more pre nb) nofun nofun
  all_goals simp only [Sums.Code.serve]
  case moment x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; swap; · exact no _
    refine Judge.bind _ (mid := fun a b w => ∃ ch, a.2.2 = { s with chains := ch } ∧
      b = (a.1, a.2.1, { s with chains := ch, written := W }) ∧ Sums.Steady.Tied sl u u' w) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => Judge.draw _ _ fun ⟨e', o'⟩ _ => both_draw _ _ _ _ fun y ch => both_draw _ _ _ _ fun y' ch' => ?_
      refine Judge.bind _ (below_still code last key g g₀ (x := .moment _) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.ret _ ⟨ch', rfl, rfl, r⟩
    rintro ⟨a, y, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    refine Judge.bind _ (Still.digest le up _ _ 0 w r) ?_
    rintro mu _ w ⟨rfl, r⟩
    refine Judge.bind _ (Still.steer le up _ _ _ 0 w r) ?_
    rintro o _ w ⟨rfl, r⟩
    refine Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl (fun τ h e => ?_) rfl (List.subset_append_right ..) rfl rfl⟩
    dsimp only at e
    by_cases q : τ = x.τ
    · subst q
      rw [update_self] at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨rfl, c.2.2.2.1⟩
    · rw [update_of_ne q] at e; exact k.kept τ h e
  case tell τ j x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; · exact no _
    refine Judge.map _ (mid := fun a b w => ∃ ch, a.2 = { s with chains := ch } ∧
      b = (a.1, { s with chains := ch, written := W }) ∧ Sums.Steady.Tied sl u u' w) ?_ ?_
    · exact Judge.draw _ _ fun ⟨e, o⟩ _ => both_draw _ _ _ _ fun y ch => Judge.ret _ ⟨ch, rfl, rfl, r⟩
    rintro ⟨a, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl k.kept rfl (List.subset_append_right ..) rfl rfl⟩
  case «seal» τ x keys =>
    split; swap; · exact no _
    rename_i h e₁ e₂
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    obtain ⟨rfl, big⟩ := k.kept τ h e₁
    let H := h.x.S \ t.fallen
    let f (z : Place) := if z.j ∈ H ∧ z = h.string keys z.j then some h.x.τ else s.string z
    refine Judge.map _ (mid := fun a b w => ∃ ch sl', a.2 = { s with chains := ch, string := f } ∧
      b = (a.1, { s with chains := ch, written := W, string := f }) ∧ Sums.Steady.Tied sl' u u' w ∧
      (sl' = sl ∨ ∃ sd, sl' = update sl h.x.τ (some (H, sd)))) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => both_draw _ _ _ _ fun y ch => ?_
      refine Judge.bind _ (below_both code last key g g₀ (x := .round (.seal _ _)) nofun r) ?_
      rintro a _ w ⟨rfl, sl', r, c⟩
      exact Judge.ret _ ⟨ch, sl', rfl, rfl, r, c.imp_right fun ⟨_, _, sd, q, _, d⟩ => by cases q; exact ⟨sd, d⟩⟩
    rintro ⟨a, _⟩ _ w ⟨ch, sl', rfl, rfl, r, c⟩
    have off (υ) (q : υ ≠ h.x.τ) : sl' υ = sl υ := by rcases c with rfl | ⟨_, rfl⟩; exacts [rfl, update_of_ne q ..]
    refine ⟨rfl, W, sl', u, u', rfl, r, k.few, k.shown, k.shown', fun υ H' sd d => ?_, k.kept, fun z υ d => ?_, k.plain, fun j y c' => ?_⟩
    · rcases c with rfl | ⟨sd', rfl⟩
      · exact k.wide υ H' sd d
      by_cases q : υ = h.x.τ
      · subst q
        obtain ⟨rfl, -⟩ : H = H' ∧ sd' = sd := by simpa using d
        exact big.trans (card_le_card fun i m => by by_cases b : i ∈ t.fallen <;> simp [H, m, b])
      · exact k.wide υ H' sd ((update_of_ne q ..).symm.trans d)
    · dsimp only [f] at d ⊢
      split_ifs at d with q
      · cases d
        refine ⟨by simp, List.mem_append_left _ (List.mem_flatMap.2 ⟨h.string keys, by simp, List.mem_map.2 ⟨z.j, mem_toList.2 q.1, q.2.symm⟩⟩)⟩
      · have := k.once z υ d
        refine ⟨fun b => this.1 ?_, List.mem_append_right _ this.2⟩
        by_cases q' : υ = h.x.τ
        · subst q'; simp at b
        · rwa [update_of_ne q'] at b
    · refine ⟨(k.unlock j y c').1, (k.unlock j y c').2.trans ?_⟩
      dsimp only [f]
      split_ifs with a b
      · exact absurd a (mem_sdiff.1 b.1).2
      · rcases d : s.string ⟨j, y, .unlock, c'⟩ with _ | υ
        · rfl
        · have q : υ ≠ h.x.τ := fun q => (k.once _ υ d).1 (q ▸ e₂)
          simp only [Option.map_some, Sums.Steady.stringOf, off υ q]
      · rfl
  case lock τ j l' x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; · exact no _
    refine Judge.bind _ (Still.multipliers le up _ _ _ 0 w r) ?_
    rintro B _ w ⟨rfl, r⟩
    refine Judge.map _ (mid := fun a b w => ∃ ch, a.2 = { s with chains := ch } ∧
      b = (a.1, { s with chains := ch, written := W }) ∧ Sums.Steady.Tied sl u u' w) ?_ ?_
    · refine both_sample _ fun ⟨e, o⟩ => Judge.bind _ (below_still code last key g g₀ (x := .round (.lock _ l' _ _)) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.draw _ _ fun _ _ => both_draw _ _ _ _ fun y ch => Judge.ret _ ⟨ch, rfl, rfl, r⟩
    rintro ⟨a, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl k.kept rfl (List.subset_append_right ..) rfl rfl⟩
theorem step_both (r : Sums.Steady.Tied sl u u' w) (k : Inv n t s W sl u u') (x : Sums.Call) :
    (judge code last key g g₀).J w ((calling E v T).serve E T n x (t, s)) (summing E n T v x (t, { s with written := W }))
      (Sums.Steady.Post n) := by
  cases x
  case look z =>
    simp only [summing, Sums.Code.serve]
    split_ifs with m
    · refine Judge.mapR _ (mid := fun a b w => ∃ y u, a = (some y, t, s) ∧ b = some y ∧ Sums.Steady.Tied sl u u' w ∧ ∀ τ, u τ ⊆ t.fallen)
        (Judge.map _ (look_both E T r k z m) ?_) ?_
      · rintro _ _ _ ⟨rfl, u, r, a⟩
        exact ⟨_, u, rfl, rfl, r, a⟩
      · rintro _ _ _ ⟨_, u, rfl, rfl, r, a⟩
        exact ⟨rfl, W, sl, u, u', rfl, r, { k with shown := a }⟩
    · exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  case fall i =>
    simp only [summing, Sums.Code.serve]
    split_ifs with c
    · have := Judge.map _ (f := fun y => (some (y.1 + v i), { t with fallen := insert i t.fallen }, y.2))
        (f' := fun y => (some (y.1 + v i), { t with fallen := insert i t.fallen }, y.2)) (fall_both (code := code) (last := last) (key := key)
        (g := g) (g₀ := g₀) E T r k i c) (post := Sums.Steady.Post n) (by
          rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, W, u', rfl, a⟩
          exact ⟨rfl, W, sl, u, u', rfl, a⟩)
      simp only [calling]
      erw [Functor.map_map, Functor.map_map, bind_map_left]
      simp only [Functor.map_map, _root_.map_bind] at this
      exact this
    · exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  all_goals exact serve_both E T v r k _ nofun nofun
variable {C D μ : Type} {H : (x : (Signer.Call Top Batch ⊕ D) ⊕ C) → μ → PMF (Staged (Signer.Reply caps engine) D C x × μ)}
  (φ : Signer.State κ β σ → μ)
  (h : ∀ x s, H (.inl (.inl x)) (φ s) = (fixed g (Signer.hosting caps code last key x s)).map fun r => (r.1, φ r.2))
  (fin : Sign.Output → μ → ℝ≥0∞) (same : ∀ o s u, fin o (φ (reshown u s)) = fin o (φ s))
include h same in
/-- The two layers after the change, from related states. -/
theorem rest_le (r : Sums.Steady.Tied sl u u' w) (k : Inv n t s W sl u u') (p) :
    rest (σ := (Table × (Party → RQ)) × Summing) (beside g₀ H) fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> (calling E s.1.2 s.1.1).serve E s.1.1 n x s.2).via widen) (fun a _ => pure (id a)) p
      ((T, v), t, s) (φ w.1) ≤
    rest (σ := (Table × (Party → RQ)) × Summing) (beside g₀ H) fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> summing E n s.1.1 s.1.2 x s.2).via widen) (fun a _ => pure (id a)) p
      ((T, v), t, { s with written := W }) (φ w.2) := by
  refine val_le_rel (fun a b => ∃ t s W sl u u' w, a = (((T, v), t, s), φ w.1) ∧ b = (((T, v), t, { s with written := W }), φ w.2) ∧
    Sums.Steady.Tied sl u u' w ∧ Inv n t s W sl u u') ?_ ?_ p _ _ ⟨t, s, W, sl, u, u', w, rfl, rfl, r, k⟩
  · rintro o _ _ ⟨t, s, W, sl, u, u', w, rfl, rfl, r, -⟩
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm)
    exact ((congrArg (fun y => fin o (φ y)) r.1).trans (same o _ u')).ge
  · rintro x _ _ F F' ⟨t, s, W, sl, u, u', w, rfl, rfl, r, k⟩ l
    dsimp only
    rw [lawWith_widen φ h, lawWith_widen φ h, lawWith_map, lawWith_map, avg_map, avg_map, avg_map, avg_map, avg_map, avg_map]
    refine step_both E T v r k x _ _ ?_
    rintro ⟨⟨y, t, s⟩, a⟩ ⟨⟨_, _⟩, b⟩ ⟨rfl, W, sl, u, u', rfl, r, k⟩
    exact l _ _ _ ⟨t, s, W, sl, u, u', (a, b), rfl, rfl, r, k⟩
end

/-! ## The three stages -/
variable (S : Source) (E : Evaluator) (n : ℕ) (rel : Bool) (g : (z : Top) → z.Ans engine) (g₀ : (z : Place) → z.Ans)
/-- The state before the change: nothing but the corrupted parties and their shares. -/
def early (T : Table) (C : Finset Party) (f : Party → Option RQ) : Table × Summing :=
  (T, { Tries.start with fallen := C }, ⟨f, [], fun _ => none, fun _ => none⟩)
theorem law_ora (z : Top) (s) : lawWith (beside g₀ ((sign S rel).fix g).host)
    (call (Sum.inl (Sum.inl (Sum.inl (Signer.Call.ora z))))) (.inl s) = .pure (g z, .inl s) := (lawWith_call ..).trans rfl
set_option exponentiation.threshold 500 in
theorem run (p b T C f κ) (few : #C < n) : let M := (sign S rel).fix g
    val (M.under (After.toSign S E n) g₀).host (M.under (After.toSign S E n) g₀).fin p (.inl (b, early T C f), .inl (b, κ)) ≤
      val (M.under (toSign S E n) g₀).host (M.under (toSign S E n) g₀).fin p (.inl (b, early T C f), .inl (b, κ)) := by
  intro M
  refine staged_val M g₀ M g₀ (fun b t t' w => ∃ T C f κ, #C < n ∧ t = early T C f ∧ t' = early T C f ∧ w = (.inl (b, κ), .inl (b, κ)))
    ?_ ?_ ?_ ?_ p b _ _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
  · rintro (_ | ⟨_ | _, s⟩) <;> exact PMF.pure_apply_of_ne _ _ nofun
  · rintro b x _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
    cases x
    case ora z =>
      have e : lawWith (beside g₀ M.host) (((Sums.toSign E n).host (.ora z) (early T C f)).via widen) (.inl (b, κ)) =
          (PMF.pure ()).map fun _ => ((g z, early T C f), .inl (b, κ)) :=
        (congrArg (PMF.bind · _) ((lawWith_call ..).symm.trans (law_ora S rel g g₀ z (b, κ)))).trans
          ((PMF.pure_bind ..).trans (Eq.symm (PMF.pure_map ..)))
      exact sim_of _ _ _ e e fun _ => ⟨rfl, T, C, f, κ, few, rfl, rfl, rfl⟩
    case fall i =>
      simp only [isEarly, if_true, Sums.toSign, Sums.Code.serve]
      by_cases a : i ∉ C ∧ #C + 1 < n
      swap; · erw [if_neg a]; exact Judge.ret _ ⟨rfl, T, C, f, κ, few, rfl, rfl, rfl⟩
      erw [if_pos a]
      exact Judge.draw _ _ fun v _ => Judge.draw _ _ fun r m => by
        obtain rfl := (PMF.mem_support_pure_iff ..).1 m
        exact Judge.ret _ ⟨rfl, T, insert i C, update f i (some v), κ, (card_insert_of_notMem a.1).trans_lt a.2, rfl, rfl, rfl⟩
    all_goals exact Judge.ret _ ⟨rfl, T, C, f, κ, few, rfl, rfl, rfl⟩
  · rintro c _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
    have e : lawWith (beside g₀ M.host) ((fun (r : Option Bodies) => (r.getD 0, fill (r.getD 0) T, (early T C f).2)) <$>
        call (Sum.inl (Sum.inr c))) (.inl (false, κ)) =
        (S.draw c (above κ)).map fun y => ((y.1, early (fill y.1 T) C f), .inl (true, put κ y)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (Sums.Offset.staying_choose g rel c κ))).trans (PMF.map_comp ..))
    exact sim_of _ _ _ e e fun y => ⟨rfl, _, C, f, _, few, rfl, rfl, rfl⟩
  · rintro d _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
    let s₀ : (Signer.sign caps engine rel).σ := (Tamper.shifted d.shift (κ.k, seedOf κ.x), (.start, ()), .start)
    have e : lawWith (beside g₀ M.host) ((fun _ => (true, (d.table T, d.shares), (early T C f).2)) <$>
        call (Sum.inl (Sum.inl (Sum.inr d.shift)))) (.inl (true, κ)) =
        (PMF.pure ()).map fun _ => ((true, (d.table T, d.shares), (early T C f).2), .inr (true, s₀)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (Sums.Offset.staying_move g rel d.shift κ))).trans
        ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
    refine sim_of _ _ _ e e fun _ _ => ⟨rfl, fun p => ?_⟩
    refine rest_le (code := Sign.signing caps engine) (last := fun k => Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) k.1.D)
      (key := (·.1.pk)) (g := g) (μ := M.σ) (sl := fun _ => none) (u := fun _ => ∅) (u' := fun _ => ∅) (w := (s₀, s₀)) (W := fun _ => none)
      (t := (early T C f).2.1) (s := (early T C f).2.2) E _ _
      (fun s => .inr (true, s)) (fun x s => ?_) M.fin (fun _ _ _ => rfl) ⟨rfl, rfl, rfl⟩
      ⟨few, fun _ => empty_subset _, fun _ => empty_subset _, nofun, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ => rfl, fun _ _ _ => ⟨rfl, (ite_self _).symm⟩⟩ p
    exact (congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans (fixed_map ..)
theorem worth (one : 1 ≤ n) (B) :
    (((sign S rel).fix g).under (After.toSign S E n) g₀).worth B ≤ (((sign S rel).fix g).under (toSign S E n) g₀).worth B := by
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
  have start (φ) : val (beside g₀ M.host) φ ((After.toSign S E n).first y) (.inl (false, κ)) =
      φ (y, .inl (false, early T ∅ fun _ => none)) (.inl (false, κ)) :=
    (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
  exact (start fun r t => val (M.under (After.toSign S E n) g₀).host (M.under (After.toSign S E n) g₀).fin (B r.1) (r.2, t)).trans_le
    ((run S E n rel g g₀ (B y) false T ∅ (fun _ => none) κ one).trans_eq
      (start fun r t => val (M.under (toSign S E n) g₀).host (M.under (toSign S E n) g₀).fin (B r.1) (r.2, t)).symm)
end Fetch
theorem fetches : Fetches := fun S E n rel B one _ => by
  have : ∀ z : Place ⊕ Top, Countable (Two Place.Ans (Sign.Top.Ans engine) z) := fun
    | .inl z => Wide.prf_countable (.coins z.j z.string z.u z.x)
    | .inr z => Up.Sums.top_countable z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (ν := laws Place.law (Sign.Top.dist engine)) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  exact (congrArg (·.worth B) (Up.fix_comp ..)).trans_le (le_of_le_of_eq (Fetch.worth S E n rel _ _ one B)
    (congrArg (·.worth B) (Up.fix_comp ..)).symm)
end Graupel.Adaptive.After.Steady
