import Graupel.Flat.Proof.Seals.Wait
import Graupel.Flat.Tamper.Proof.Plan
/-! # Flat Graupel after a choice and a change: pads between honest signers, read from the game on pads -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Finset hiding val
open Graupel.Proof Graupel.Proof.Up
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Tamper (Change Named Short any)
open Graupel.Flat.Wait
open scoped ENNReal
namespace Waiting

/-! ## A layer that takes a choice or a change, over a game at a fixed table -/
section
variable {I Q α I' Q' α' D τ ρ : Type} {R : Q → Type} {R' : Q' → Type} (M : Up.Fix I' R' α') (L : Layer I R α I' R' α') (g)
  {o : Q → Bool} {no : (x : Q) → R x}
theorem val_routed {σ σ' : Type} {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q') → σ' → PMF (R' x × σ')} {fin : α → σ → ℝ≥0∞}
    {fin' : α → σ' → ℝ≥0∞} (φ : σ' → σ) (r : (x : Q) → Prog Q' R' (R x))
    (step : ∀ x t F, avg (H x (φ t)) F = val H' (fun v t => F (v, φ t)) (r x) t) (last : ∀ a t, fin a (φ t) = fin' a t)
    (p : Prog Q R α) (t) : val H fin p (φ t) = val H' fin' (p.via r) t := by
  induction p generalizing t with
  | ret a => exact (val_ret ..).trans ((last ..).trans (val_pure ..).symm)
  | draw q f ih => exact (val_draw ..).trans ((congrArg _ (funext fun c => ih c t)).trans (val_draw ..).symm)
  | ask y f ih =>
    exact (val_ask ..).trans ((step ..).trans ((congrArg (val _ · _ _) (funext₂ fun v t => ih v t)).trans (val_bind ..).symm))
theorem under_drawn {first : I' → _} {move : D → τ → L.σ → Prog _ _ (ρ × L.σ)} (p s t) :
    let Λ := M.under (IdealKeygen.drawn L o no first move) g
    val Λ.host Λ.fin p ((none, s), t) = val (M.under L g).host (M.under L g).fin (IdealKeygen.erase p) (s, t) := by
  refine val_routed (fun u : L.σ × M.σ => ((none, u.1), u.2)) _ ?_ (fun _ _ => rfl) p (s, t)
  rintro (x | d) ⟨u, v⟩ F
  · refine (avg_under ..).trans ((val_map ..).trans (Eq.symm ?_))
    exact (val_call (M.under L g).host x _ (u, v)).trans (avg_under M L g x u v _)
  · refine (avg_under ..).trans ((val_pure ..).trans (Eq.symm ?_))
    exact val_pure ..
theorem under_late {lost} {move : D → L.σ → _} (b : Bool) (p s t) : let Λ := M.under (Graupel.Tamper.late L o no lost move) g
    val Λ.host Λ.fin p ((some b, s), t) = val (M.under L g).host (fun a s => val (beside g M.host) M.fin
      ((if b then · else lost) <$> L.last a s.1) s.2) (Graupel.Tamper.erase p) (s, t) := by
  refine val_routed (fun u : L.σ × M.σ => ((some b, u.1), u.2)) _ ?_ (fun _ _ => rfl) p (s, t)
  rintro (x | d) ⟨u, v⟩ F
  · refine (avg_under ..).trans ((val_map ..).trans (Eq.symm ?_))
    exact (val_call (M.under L g).host x _ (u, v)).trans (avg_under M L g x u v _)
  · refine (avg_under ..).trans ((val_pure ..).trans (Eq.symm ?_))
    exact val_pure ..
end

variable {G : Drawing} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
/-! ## Callers that ask for no hash of a sharing -/
/-- No listed input is a sharing. -/
def Unnamed (l : List (HashInput E)) : Prop := ∀ y ∈ l, names (.hash y) = false
theorem Unnamed.note {g table} {w : Record E} (h : Unnamed w.listed) {x} (n : names x = false) (r) :
    Unnamed (w.note g table x r).listed := by
  cases x <;> try exact h
  · exact List.forall_mem_cons.2 ⟨n, h⟩
  · simp only [Record.note]; split <;> exact h
theorem handled_hash (h) {y : HashInput E} (n : names (.hash y) = false) : (handled F h).hash y = F.hash y := by
  cases y <;> first | rfl | cases n
theorem Unnamed.apart {l} (u : Unnamed l) (h) (a : Apart F l) : Apart (handled F h) l := fun x m y m' e =>
  a x m y m' ((handled_hash h (u x m)).symm.trans (e.trans (handled_hash h (u y m'))))
/-- The simulation of follows_le, for such a caller. -/
theorem follows_unnamed {g table} {σ τ α : Type} {H : (x : Op E) → σ → PMF (x.Reply × σ)} {H' : (x : Op E) → τ → PMF (x.Reply × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : Record E → σ → τ → Prop)
    (step : ∀ x w s t (φ : _ → ℝ≥0∞) (φ' : _ → ℝ≥0∞), names x = false → w.Sound F T N C g table → w.Allows F T N C g table x →
      Rel w s t → (∀ r s' t', Exact F g x r → Rel (w.note g table x r) s' t' → φ (r, s') ≤ φ' (r, t')) →
      avg (H x s) φ ≤ avg (H' x t) φ')
    (last : ∀ a w s t, Unnamed w.listed → Rel w s t → fin a s ≤ fin' a t) (p : Prog (Op E) Op.Reply α) :
    ∀ w s t, w.Sound F T N C g table → Unnamed w.listed → Follows F T N C g table p w → Law.Calls names p 0 → Rel w s t →
      val H fin p s ≤ val H' fin' p t := by
  induction p with
  | ret a => intro w s t _ k _ _ e; rw [val_ret, val_ret]; exact last a w s t k e
  | draw q f ih => intro w s t k n u c e; rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b w s t k n (u b) (c b m) e
  | ask x f ih =>
    intro w s t k n u c e; rw [val_ask, val_ask]
    have none : names x = false := by have := c.1; cases h : names x <;> simp_all
    exact step x w s t _ _ none k u.1 e fun r s' t' a b =>
      ih r _ s' t' (k.note u.1 r) (n.note none r) (u.2 r a) (Law.calls_mono (c.2 r) (Nat.sub_le ..)) b

/-! ## The three stages -/
variable (g : (z : Wait.Joint) → z.Ans)
theorem ora_le (z) (k : Dealt) (l s m φ φ') (le : ∀ r s', Exact F (top g) (.ora z) r → φ (r, k, l, ()) s' ≤ φ' (r, k, l, s') m) :
    val (Wait.early g) φ ((Flat.shares F T C).host (.ora z) (k, l, ())) s ≤
      val (Wait.late C g) φ' ((Flat.middle F T C).host (.ora z) (k, l, s)) m := by
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  refine ((val_map ..).trans (val_call ..)).trans_le (le_trans (avg_le_avg fun r i => le _ _ ?_) ((reads_low C g).via ..).ge)
  rcases z with z | z
  · cases (PMF.mem_support_pure_iff ..).1 i; rfl
  · trivial
theorem after_le {table h} (b : Bool) (k : Dealt) (s) (q) (u : Follows (handled F h) T N C (top g) table q .start)
    (c : Law.Calls names q 0) :
    val ((earlyBox g).under (Flat.shares F T C) (prfs g)).host (fun a s => val (Wait.early g) (earlyBox g).fin
      ((if b then · else false) <$> (Flat.shares F T C).last a s.1) s.2) q ((k, ⟨[], []⟩, ()), s) ≤
    val ((lateBox C g).under (Flat.middle F T C) (cells g)).host (fun a s => val (Wait.late C g) (lateBox C g).fin
      ((if b then · else false) <$> (Flat.middle F T C).last a s.1) s.2) q ((k, ⟨[], []⟩, s), []) := by
  refine follows_unnamed (fun w s t => s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.2 = t.1.2.2 ∧
    Tied (handled F h) T N C g table w s.1.2.1 t.2) ?_ ?_ q _ _ _ .start nofun u c ⟨rfl, rfl, rfl, rfl, nofun⟩
  · rintro y w ⟨⟨k', l, _⟩, s⟩ ⟨⟨_, _, _⟩, m⟩ φ φ' n sound allows ⟨rfl, rfl, rfl, t⟩ le
    refine (avg_under ..).trans_le (le_trans ?_ (avg_under ..).ge)
    have e : (Flat.shares F T C).host y (k', l, ()) = (Flat.shares (handled F h) T C).host y (k', l, ()) ∧
        (Flat.middle F T C).host y (k', l, s) = (Flat.middle (handled F h) T C).host y (k', l, s) := by
      rcases y with _ | x | _ | _ | _ | _ | _ | _ | _ <;> try exact ⟨rfl, rfl⟩
      cases x <;> first | exact ⟨rfl, rfl⟩ | cases n
    exact (congrArg (val _ _ · _) e.1).trans_le (le_of_le_of_eq (Wait.step k' y sound allows t _ _ fun r l' s' m' e t' =>
      le r ((k', l', ()), s') ((k', l', s'), m') e ⟨rfl, rfl, rfl, t'⟩) (congrArg (val _ _ · _) e.2).symm)
  · rintro o w ⟨⟨k', l, _⟩, s⟩ ⟨⟨_, _, _⟩, m⟩ n ⟨rfl, rfl, rfl, t⟩
    have fin {Q : Type} {R : Q → Type} (up : (z : Top) → Prog Q R z.Ans) : ending F C k' up o l = (· && decide (Apart F l.listed)) <$>
        (Signer.forges k'.table.pk (fun y => call (Top.inner (.inl (.H y)))) (l.freed C k'.κ) o).via up := by
      simp only [ending, via_forges, via_call]
    refine ((val_map ..).trans ((congrArg (val _ _ · _) (fin _)).trans ((val_map ..).trans ((serves_early C g).up.via ..)))).trans_le
      (le_trans (avg_le_avg fun r _ => ?_) ((val_map ..).trans ((val_map ..).trans ((congrArg (val _ _ · _) (fin _)).trans
        ((val_map ..).trans ((serves_late C g).up.via ..))))).ge)
    have key (r : Bool) : PMF.pure ((if b then r && decide (Apart F l.listed) else false) && !s.1.clash) true ≤ PMF.pure
        ((if b then r && decide (Apart F l.listed) && !s.1.clash else false) && decide (Pad.Clear (pads C) m)) true := by
      by_cases c : Apart F l.listed
      · cases b <;> simp [t.clear ((t.listed ▸ n).apart h c)]
      · simp [c]
    exact key _
variable (G F T C)
abbrev above := (earlyBox g).under (shares G F T C) (prfs g)
abbrev below := (lateBox C g).under (middle G F T C) (cells g)
/-- The two layers below the choice. -/
abbrev changing {Q' σ Z : Type} {R' : Q' → Type} {V : Z → Type} {ν f h l} (up : (z : Top) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) :=
  Graupel.Tamper.late (⟨Dealt × σ, Z, V, ν, f, h, l⟩ : Layer (Table × (Party → RQ)) (Op.Reply (E := E)) Signer.Output Unit R' Bool)
    Op.isOra any false fun (d : Change) s =>
      (fun W => (decide (Short (d.moved s.1.κ)), moveDealt C d W s.1, s.2)) <$> up (.inr (place d F.name s.1.table))
abbrev upper := let L := Flat.shares F T C; (earlyBox g).under (changing F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
  fun z => call (R := Two (Commit.Call.Reply seals) PrfCall.Ans) (Sum.inl (.ora (.inl z)))) (prfs g)
abbrev lower' := let L := Flat.middle F T C; (lateBox C g).under (changing F C (ν := L.ν) (f := L.first) (h := L.host)
  (l := L.last) fun z => call (Sum.inr (Sum.inr (Sum.inl z)))) (cells g)
variable {G F T C}
theorem lost_zero (s) : val (beside (prfs g) (earlyBox g).host) (earlyBox g).fin (pure false) s = 0 :=
  (val_pure ..).trans (PMF.pure_apply_of_ne false true nofun)
theorem changes_le {t} (k : Dealt) (p) (u : Changes F T N C (top g) t p) (s) :
    val (upper F T C g).host (upper F T C g).fin p ((none, k, ⟨[], []⟩, ()), s) ≤
      val (lower' F T C g).host (lower' F T C g).fin p ((none, k, ⟨[], []⟩, s), []) := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans_le (le_of_eq_of_le (lost_zero g s) zero_le)
  | draw q f ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (u b) s).trans (val_draw ..).ge)
  | ask y f ih =>
    refine ((val_ask ..).trans (avg_under ..)).trans_le (le_trans ?_ ((val_ask ..).trans (avg_under ..)).ge)
    rcases y with x | d
    · obtain ⟨z, rfl⟩ : ∃ z, x = .ora z := by cases x <;> first | exact ⟨_, rfl⟩ | cases u.1
      refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
      exact ora_le g z k _ _ _ _ _ fun r s' e => ih r (u.2 r e) s'
    · refine ((val_map ..).trans ((val_map ..).trans ((serves_early C g).up ..))).trans_le
        (le_trans ?_ ((val_map ..).trans ((val_map ..).trans ((serves_late C g).up ..))).ge)
      exact (under_late ..).trans_le ((after_le g _ _ _ _ u.1 u.2).trans (under_late ..).ge)
theorem chooses_le {t} (k : Dealt) (p) (u : Chooses G F T N C (top g) t p) (s) :
    val (above G F T C g).host (above G F T C g).fin p ((some (), none, k, ⟨[], []⟩, ()), s) ≤
      val (below G F T C g).host (below G F T C g).fin p ((some (), none, k, ⟨[], []⟩, s), []) := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans_le (le_of_eq_of_le (lost_zero g s) zero_le)
  | draw q f ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (u b) s).trans (val_draw ..).ge)
  | ask y f ih =>
    refine ((val_ask ..).trans (avg_under ..)).trans_le (le_trans ?_ ((val_ask ..).trans (avg_under ..)).ge)
    rcases y with (x | d) | c
    · obtain ⟨z, rfl⟩ : ∃ z, x = .ora z := by cases x <;> first | exact ⟨_, rfl⟩ | cases u.1
      refine ((val_map ..).trans (val_map ..)).trans_le (le_trans ?_ ((val_map ..).trans (val_map ..)).ge)
      exact ora_le g z k _ _ _ _ _ fun r s' e => ih r (u.2 r e) s'
    · exact u.elim
    · refine ((val_map ..).trans ((val_map ..).trans (val_sample ..))).trans_le
        (le_trans (avg_le_avg fun y _ => ?_) ((val_map ..).trans ((val_map ..).trans (val_sample ..))).ge)
      exact (under_drawn ..).trans_le ((changes_le g _ _ (u _) _).trans (under_drawn ..).ge)
theorem worth_le (B : Caller G E) (h : Obeys G F T N C B) : (above G F T C g).worth B ≤ (below G F T C g).worth B := by
  refine (first_under ..).trans_le (le_trans ?_ (first_under ..).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine ((val_map ..).trans ((val_map ..).trans (val_map ..))).trans_le
    (le_trans ?_ ((val_map ..).trans ((val_map ..).trans (val_map ..))).ge)
  have deal {Q : Type} {R : Q → Type} (up : (z : Top) → Prog Q R z.Ans) : dealing F T up = (dealing F T call).via up := by
    simp only [via_dealing, via_call]
  refine ((congrArg (val _ _ · _) (deal _)).trans ((serves_early C g).up.via ..)).trans_le
    (le_trans (avg_le_avg fun k _ => ?_) ((congrArg (val _ _ · _) (deal _)).trans ((serves_late C g).up.via ..)).ge)
  exact chooses_le g k _ (h _ _) _
end Waiting
open Waiting in
theorem waits_holds : Waits := fun G E F T N C B h => by
  have := joint_countable
  rw [← chance_comp, ← chance_comp]
  let P := left F T C; let P' := right F T C
  refine compare' (Γ := (shares G F T C).comp (Commit.last seals)) (Γ' := (middle G F T C).comp (Pad.real (pads C)))
    ⟨P.e, P.m, P.inj, P.law⟩ ⟨P'.e, P'.m, P'.inj, P'.law⟩ B B fun g => ?_
  have e : (fun z => P.pull g (.inl z)) = prfs g := funext (by rintro ⟨_, _ | _⟩ <;> rfl)
  have l := (fix_comp (shares G F T C) (Commit.last seals) (P.pull g)).trans
    (congrArg₂ (Up.Fix.under · _ ·) (show (Commit.last seals).fix _ = earlyBox g from fix_on ..) e)
  have r := (fix_comp (middle G F T C) (Pad.real (pads C)) (P'.pull g)).trans
    (congrArg (Up.Fix.under · _ _) (show (Pad.real (pads C)).fix _ = lateBox C g from fix_on ..))
  exact (congrArg (Up.Fix.worth · B) l).trans_le ((Waiting.worth_le g B h).trans (congrArg (Up.Fix.worth · B) r).ge)
end Graupel.Flat.Tamper
