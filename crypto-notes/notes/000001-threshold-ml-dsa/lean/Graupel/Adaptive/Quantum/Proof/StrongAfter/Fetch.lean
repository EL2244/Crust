import Graupel.Adaptive.Quantum.Proof.Strong.Fetch
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SmudgeTrack
/-! # After influenced keys: unlock strings may be fetched at the corruption, below the signer that notes picked points -/
noncomputable section
namespace Graupel.Falls.Sums.Turned
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls.Judge Graupel.Falls.Sums.Marked
open Graupel.Adaptive.After (Source lawWith_widen staged_val isEarly blank)
open Graupel.Adaptive.After.Steady (Summing summing)
open Graupel.Adaptive.After.Steady.Fetch (step_both early)
open Graupel.Falls.Sums.Steady (Inv reshown)
open Graupel.Proof.Whole (costs_map costs_add costs_call costs_elim)
open Graupel.Release.Marks (Points)
open Graupel.Tamper (above)
open scoped ENNReal
set_option exponentiation.threshold 500
variable {σ σ' : Type} {g : (z : Top) → z.Ans engine} (X : Sides g σ σ') (E : Evaluator) (v : Party → RQ) (T : Table) (n : ℕ)

theorem track_early (x : Call) {t : Tries Own} (named : ∀ τ h, t.kept τ = some h → h.x.τ = τ) (h : Held) (s p F) :
    val X.K' F (summing E n T v x (t, h)) (X.e s p) =
      val X.K (fun r w => F r (X.e w (tracked g x r.1 (X.view s) (X.view w) p))) (summing E n T v x (t, h)) s := by
  cases x
  case look z =>
    refine X.quiet (costs_map ?_) F s p
    split_ifs
    exacts [costs_map (costs_elim (costs_call _ le_rfl) fun _ => trivial), trivial]
  case fall i =>
    refine X.quiet (costs_add (n := 0) (m := 0) (quiet_serve E v T n (.fall i) nofun nofun _) fun r => ?_) F s p
    split_ifs
    exacts [costs_map (quiet_fetch ..), trivial]
  all_goals exact track X E v T n _ named h s p F
variable (S : Source) (g) (g₀ : (z : Place) → z.Ans)
/-- The two layers after the change, from related states. -/
theorem rest_le {t s W sl u u' w} (r : Steady.Tied sl u u' w) (k : Inv n t s W sl u u') (q : Points) (p) :
    After.rest (σ := (Table × (Party → RQ)) × Summing) (Up.beside g₀ (staying g S).host) (staying g S).fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> (After.calling E s.1.2 s.1.1).serve E s.1.1 n x s.2).via After.widen) (fun a _ => pure (id a)) p
      ((T, v), t, s) (.inr (true, w.1, q)) ≤
    After.rest (σ := (Table × (Party → RQ)) × Summing) (Up.beside g₀ (staying g S).host) (staying g S).fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$> summing E n s.1.1 s.1.2 x s.2).via After.widen) (fun a _ => pure (id a)) p
      ((T, v), t, { s with written := W }) (.inr (true, w.2, q)) := by
  let X := fixedly g g₀
  have plain : signer g true = fun x s => fixed g (Signer.hosting caps (Sign.signing caps engine)
    (fun k => Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk) x s) := funext₂ fun _ _ => Up.host_on ..
  refine val_le_rel (fun a b => ∃ t s W sl u u' w q, a = (((T, v), t, s), .inr (true, w.1, q)) ∧
    b = (((T, v), t, { s with written := W }), .inr (true, w.2, q)) ∧ Steady.Tied sl u u' w ∧ Inv n t s W sl u u') ?_ ?_ p _ _
    ⟨t, s, W, sl, u, u', w, q, rfl, rfl, r, k⟩
  · rintro o _ _ ⟨t, s, W, sl, u, u', ⟨a, b⟩, q, rfl, rfl, r, -⟩
    obtain rfl : b = reshown u' a := r.1
    exact (val_ret ..).trans_le (le_of_le_of_eq (b := (staying g S).fin o (.inr (true, reshown u' a, q))) le_rfl (val_ret ..).symm)
  · rintro x _ _ F F' ⟨t, s, W, sl, u, u', ⟨a, b⟩, q, rfl, rfl, r, k⟩ l
    obtain rfl : b = reshown u' a := r.1
    have law (p : Below (x.Reply × Summing)) (z : Inside × Points) (G) : avg ((lawWith (Up.beside g₀ (staying g S).host)
        (((fun r => (r.1, (T, v), r.2)) <$> p).via After.widen) (.inr (true, z))).map fun r => (r.1.1, r.1.2, r.2)) G =
        val X.K' (fun y z => G (y.1, ((T, v), y.2), .inr (true, z))) p z := by
      erw [lawWith_widen (H := (staying g S).host) (H₁ := (Strong.sign.fix g).host) (fun s => .inr (true, s)) (staying_host g) g₀ _ z,
        lawWith_map, avg_map, avg_map, avg_map]
      rfl
    refine ((law ..).trans (track X E v T n x (fun τ h c => (k.kept τ h c).1) s a q _)).trans_le (le_of_le_of_eq ?_ ((law ..).trans
      (track_early X E v T n x (fun τ h c => (k.kept τ h c).1) { s with written := W } (reshown u' a) q _)).symm)
    simp only [X, fixedly, plain]
    refine step_both E T v r k x _ _ ?_
    rintro ⟨⟨y, t, s⟩, a'⟩ ⟨⟨_, _⟩, b'⟩ ⟨rfl, W, sl, u, u₂, rfl, r', k'⟩
    obtain rfl : b' = reshown u₂ a' := r'.1
    exact (l _ _ _ ⟨t, s, W, sl, u, u₂, (a', reshown u₂ a'), _, rfl, rfl, r', k'⟩).trans_eq
      (congrArg (fun c => F' (y, ((T, v), t, { s with written := W }), .inr (true, reshown u₂ a', c))) (tracked_reshown ..).symm)
theorem law_ora (z : Top) (s) : lawWith (Up.beside g₀ (staying g S).host)
    (call (Sum.inl (Sum.inl (Sum.inl (Signer.Call.ora z))))) (.inl s) = .pure (g z, .inl s) := (lawWith_call ..).trans rfl
theorem run (p b T C f κ) (few : #C < n) : let M := staying g S
    val (M.under (After.toSign S E n) g₀).host (M.under (After.toSign S E n) g₀).fin p (.inl (b, early T C f), .inl (b, κ)) ≤
      val (M.under (After.Steady.toSign S E n) g₀).host (M.under (After.Steady.toSign S E n) g₀).fin p (.inl (b, early T C f), .inl (b, κ)) := by
  intro M
  refine staged_val M g₀ M g₀ (fun b t t' w => ∃ T C f κ, #C < n ∧ t = early T C f ∧ t' = early T C f ∧ w = (.inl (b, κ), .inl (b, κ)))
    ?_ ?_ ?_ ?_ p b _ _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
  · rintro (_ | ⟨_ | _, s⟩) <;> exact PMF.pure_apply_of_ne _ _ nofun
  · rintro b x _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
    cases x
    case ora z =>
      have e : lawWith (Up.beside g₀ M.host) (((Sums.toSign E n).host (.ora z) (early T C f)).via After.widen) (.inl (b, κ)) =
          (PMF.pure ()).map fun _ => ((g z, early T C f), .inl (b, κ)) :=
        (congrArg (PMF.bind · _) ((lawWith_call ..).symm.trans (law_ora g S g₀ z (b, κ)))).trans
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
    have e : lawWith (Up.beside g₀ M.host) ((fun (r : Option IdealKeygen.Bodies) => (r.getD 0, IdealKeygen.fill (r.getD 0) T, (early T C f).2)) <$>
        call (Sum.inl (Sum.inr c))) (.inl (false, κ)) =
        (S.draw c (above κ)).map fun y => ((y.1, early (IdealKeygen.fill y.1 T) C f), .inl (true, After.put κ y)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (staying_choose g c κ))).trans (PMF.map_comp ..))
    exact sim_of _ _ _ e e fun y => ⟨rfl, _, C, f, _, few, rfl, rfl, rfl⟩
  · rintro d _ _ _ ⟨T, C, f, κ, few, rfl, rfl, rfl⟩
    let s₀ : Inside := (Tamper.shifted d.shift (κ.k, seedOf κ.x), (.start, ()), .start)
    have e : lawWith (Up.beside g₀ M.host) ((fun _ => (true, (d.table T, d.shares), (early T C f).2)) <$>
        call (Sum.inl (Sum.inl (Sum.inr d.shift)))) (.inl (true, κ)) =
        (PMF.pure ()).map fun _ => ((true, (d.table T, d.shares), (early T C f).2), .inr (true, s₀, .start)) :=
      (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (staying_move g d.shift κ))).trans
        ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
    refine sim_of _ _ _ e e fun _ _ => ⟨rfl, fun p => ?_⟩
    exact rest_le g E _ _ n S g₀ (sl := fun _ => none) (u := fun _ => ∅) (u' := fun _ => ∅) (w := (s₀, s₀)) (W := fun _ => none)
      (t := (early T C f).2.1) (s := (early T C f).2.2) ⟨rfl, rfl, rfl⟩
      ⟨few, fun _ => empty_subset _, fun _ => empty_subset _, nofun, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ => rfl,
        fun _ _ _ => ⟨rfl, (ite_self _).symm⟩⟩ .start p
theorem fetch_worth (one : 1 ≤ n) (B) :
    ((staying g S).under (After.toSign S E n) g₀).worth B ≤ ((staying g S).under (After.Steady.toSign S E n) g₀).worth B := by
  let M := staying g S
  refine (Up.first_under M _ g₀ _).trans_le (le_of_le_of_eq ?_ (Up.first_under M _ g₀ _).symm)
  rw [staying_first, avg_map, avg_map]
  refine avg_le_avg fun κ _ => ?_
  have up {α : Type} (z) (k : _ → Prog _ _ α) (φ) : val (Up.beside g₀ M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, κ)) =
      val (Up.beside g₀ M.host) φ (k (g z)) (.inl (false, κ)) := (val_ask ..).trans (avg_pure ..)
  let y := blank κ.table.toPublic
  let T : Table := .above ⟨y, g (.inr (.a y.rho)), g (.inr (.main y.seed)), g (.inr (.sub y.seed))⟩
  have start (φ) : val (Up.beside g₀ M.host) φ ((After.toSign S E n).first y) (.inl (false, κ)) =
      φ (y, .inl (false, early T ∅ fun _ => none)) (.inl (false, κ)) :=
    (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
  exact (start fun r t => val (M.under (After.toSign S E n) g₀).host (M.under (After.toSign S E n) g₀).fin (B r.1) (r.2, t)).trans_le
    ((run g E n S g₀ (B y) false T ∅ (fun _ => none) κ one).trans_eq (start fun r t =>
      val (M.under (After.Steady.toSign S E n) g₀).host (M.under (After.Steady.toSign S E n) g₀).fin (B r.1) (r.2, t)).symm)
end Graupel.Falls.Sums.Turned
namespace Graupel.Adaptive.After.Strong
open Function Common Common.Hop Graupel.Falls Graupel.Proof
theorem fetches : Fetches := fun S E n B one _ => by
  have : ∀ z : Sums.Place ⊕ Sign.Top, Countable (Two Sums.Place.Ans (Sign.Top.Ans engine) z) := fun
    | .inl z => Wide.prf_countable (.coins z.j z.string z.u z.x)
    | .inr z => Up.Sums.top_countable z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (ν := laws Sums.Place.law (Sign.Top.dist engine)) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  exact (congrArg (·.worth B) (Up.fix_comp ..)).trans_le (le_of_le_of_eq (Sums.Turned.fetch_worth _ E n S _ one B)
    (congrArg (·.worth B) (Up.fix_comp ..)).symm)
end Graupel.Adaptive.After.Strong
