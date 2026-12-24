import Common.Hops.Proof.LawVal
import Graupel.Resets.Keys.Proof.WholeLink
import Graupel.Resets.Keys.Proof.WholeShares
/-! # Graupel under copies, after influenced keys: the claims on shares that the adversary names whole -/
noncomputable section
namespace Graupel.Resets.After.Whole
open Classical Finset Function Common
open Graupel.Tamper (mm mb bm away)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

variable (F T N C)
/-- The dealt states, where party i holds the key plus u i. -/
def held (κ : Keys) (u : Party → RQ) (K : Party × Party → Key) (i : Party) : State E :=
  ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N), ringElement κ.ok + u i, fun j => K (min i j, max i j)⟩,
    fun _ => .idle, fun _ => none⟩
/-- What the opening shows of the states D. -/
def view (t : Table) (D : Party → State E) : Given E := (fill 0 t, fun i => if i ∈ C then some (bare (D i)) else none)
theorem opening_eq : opening F T N C call = keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif _) >>= fun K =>
    pure (view C κ.table (held F T N κ (curve a) K), ⟨false, false, κ, κ.table, held F T N κ (curve a) K, []⟩) := by
  simp only [opening, via_self, Tamper.dealer, mb]; rfl
/-- The view that the layer shows, and its first notes, for its coefficients b. -/
def told (y : Given E) : Given E := (y.1, fun i => (y.2 i).map (retag T))
def notes (y : Given E) (b : Fin (T - 1) → RQ) : Notes := (y.1, fun i => (y.2 i).elim 0 (·.secrets.share), curve b)
theorem narrow_run (A : Adversary S E) (y) : (narrow S F T N C).run A y =
    sample (unif _) >>= fun b => Prod.fst <$> (A (told T y)).serve (relay S F T N C) (notes T y b) := by
  refine (aside_drop ..).trans (congrArg (Prog.draw _) (funext fun b => ?_))
  exact (via_map drop ((A (told T y)).serve (narrow S F T N C).host (notes T y b)) Prod.fst).trans
    (congrArg (Prod.fst <$> ·) (via_serve ..))
variable {F T N C}
theorem kept (few : #C < T) {r : Rule E} (blind : ∀ κ w msg, r κ (raised T w) msg ↔ r κ w msg) (A : Adversary S E) :
    forge S F T N C r A = After.forge S F (#C + 1) N C r ((narrow S F T N C).run A) := by
  rw [forge_eq, After.forge, After.game, Hop.chance_on, Hop.chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Prog.Same.lazy_eq ?_ ..)
  simp only [Hop.play, opening_eq, narrow_run, bm, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_seq, serve_sample, serve_map]
  refine .right _ fun κ => Prog.Same.trans (law (C := C) (n := #C + 1 - 1) rfl (by omega) fun u => sample (unif _) >>= fun K =>
    (A (view C κ.table (held F T N κ u K))).serve (both S F T N C) (⟨false, false, κ, κ.table, held F T N κ u K, []⟩, ()) >>= fun y =>
      verdict C call r y.1 y.2.1).symm (.right _ fun a => Prog.Same.trans (.sample_swap _ _ _) (.right _ fun K => .right _ fun b => ?_))
  let D := held F (#C + 1) N κ (curve a) K
  let u (i : Party) : RQ := curve a i + (curve b i - joining C (curve b) i)
  have seen : view C κ.table (held F T N κ u K) = told T (view C κ.table D) := congrArg (Prod.mk _) (funext fun i => by
    dsimp only [view]
    split_ifs with m
    · simp only [u, held, joining_at _ m, sub_self, add_zero]; rfl
    · rfl)
  have state : (⟨κ.table, held F T N κ u K, []⟩ : World E) =
      spread T C (F.hash (.sharing κ.table.toPublished T N)) (curve b) ⟨κ.table, D, []⟩ :=
    congrArg (World.mk _ · _) (funext fun i => congrArg (fun x => (⟨⟨_, _, _, _, _, x, _⟩, _, _⟩ : State E)) (add_assoc ..).symm)
  refine .of_eq ?_
  erw [seen, state]
  refine link_run (#C + 1) _ (fun f s t l h => link_verdict blind f h)
    (.early false κ _ _ (notes T (view C κ.table D) b) (fun _ => few) rfl nofun fun i => ?_)
  exact (share_eq rfl _ a i).trans (congrArg (_ + ·) (joining_congr (fun j m => by simp only [notes, view, if_pos m]; rfl) i))

/-! ## Counts -/
theorem relay_calls {o : Call S → Bool} (same : ∀ d d', o (.inl (.inr d)) = o (.inl (.inr d'))) (p : Prog (Call S) (Reply S) α) :
    ∀ n l, Law.Calls o p n → Law.Calls o (Prod.fst <$> p.serve (relay S F T N C) l) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n l h b m => ih b n l (h b m)
  | ask x k ih =>
    intro n l h
    rcases x with ((z | y | p | ⟨p, r, x⟩) | d) | c
    case inl.inr => exact ⟨same _ _ ▸ h.1, fun r => ih r _ _ (same _ _ ▸ h.2 r)⟩
    case inl.inl.start =>
      refine (congrArg (fun q => Law.Calls o (Prod.fst <$> (q >>= fun r : Output × Notes => (k r.1).serve (relay S F T N C) r.2)) n)
        (via_ite ..)).mpr ?_
      split_ifs
      exacts [⟨h.1, fun r => ih r _ _ (h.2 r)⟩, ih _ _ _ (Law.calls_mono (h.2 _) (Nat.sub_le ..))]
    all_goals exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
theorem narrowed : Narrowed := fun S E F T N C A few =>
  ⟨fun _ h => kept few (rule_raised T h) A, fun qH M h y => by
    rw [narrow_run]
    exact ⟨fun _ _ => relay_calls (fun _ _ => rfl) _ _ _ (h _).1, fun _ _ => relay_calls (fun _ _ => rfl) _ _ _ (h _).2⟩⟩

/-! ## Changes in the first form -/
theorem resolve_first {d : Change} (h : d.whole = false) (s : Play E) : resolve C d s = d := by
  simp only [resolve, Tamper.Change.share, h, Bool.false_eq_true, if_false, add_sub_cancel_left]
  rw [← h]
theorem serve_first (p : Prog (Call S) (Reply S) α) : Law.Calls (fun | .inl (.inr d) => d.whole | _ => false) p 0 →
    ∀ s, (p.serve (both S F T N C) s).Same (p.serve (plain S F T N C) s) := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ => .refl _
  | hs _ q k ih => exact fun h s => .sample_right q fun b m => ih b (h b m) s
  | hc x k ih =>
    intro h s
    rw [serve_seq, serve_seq, serve_call, serve_call]
    refine .bind (.of_eq ?_) fun r => ih _ (Law.calls_mono (h.2 _) (Nat.sub_le ..)) _
    rcases x with (x | d) | c
    exacts [rfl, congrArg (β := Prog _ _ (Unit × _)) (fun d => plain S F T N C (.inl (.inr d)) s) (resolve_first (by simpa using h.1) s.1), rfl]
theorem same : Same := fun S E F T N C r A h => by
  rw [forge_eq, After.forge, After.game, Hop.chance_on, Hop.chance_on]
  exact congrArg (fun p : PMF Bool => (p true).toReal)
    (Prog.Same.lazy_eq (.right _ fun y => .left (serve_first _ (h _) _) _) ..)

/-! ## The bounds -/
theorem bounds {D : Drift S} {table Correct} (h : After.Bounds D table Correct) : Bounds D table Correct :=
  fun E F T N C A ε qH M le most few pos ok b => by
    obtain ⟨keep, count⟩ := narrowed S E F T N C A few
    intro limit
    rw [keep _ (by simp), keep _ (by simp), keep (passed F C _) (by simp), keep (passed F C Tamper.Release.Opens) (by simp),
      keep (passed F C Tamper.Release.Clear) (by simp)]
    exact h E F (#C + 1) N C _ ε qH M (by omega) most (by omega) pos ok (count qH M b)
theorem altered (h : After.Altered) : Altered := bounds h
theorem afterIdeal (h : After.AfterIdeal) : AfterIdeal := bounds h
end Graupel.Resets.After.Whole
