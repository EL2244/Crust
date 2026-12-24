import Graupel.Proof.TwoUpHeldPeek
import Graupel.Proof.UpHeldCopy
open Common.Hop Common.PadGame Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys avg_under beside fin_on first_on first_under fixed_still host_on val_call val_yields)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added avg_true val_plugged)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β δ : Type} {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (κ : Keys E)
  (h : Cell 128 → S.Share × Values) (look : Look S α β) (v : Ends E β)

theorem fixed_left {γ : Type} (p : Prog Sign.Top (Top.Ans E) γ) :
    fixed (both' g h : (z : _) → Both S z) (p.via fun z => call (Sum.inl z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
def dealing (X : S.Share) := (R.targets.real .nothing X).fix h
def K₁ (X : S.Share) : (y : Step S ⊕ Empty) → Disks S → PMF (Two Offsets.Call.Reply Nothing y × Disks S) :=
  beside (fun e => e.elim) (dealing R h X).host
theorem val_step (X q fin d) : Hop.val (K₁ R h X) fin (step q) d = avg (ans R h (fun _ _ => blind) q d) fun r => fin r.1 r.2 :=
  (val_call (K₁ R h X) (Sum.inl q) ..).trans (congrArg (avg · _) ((host_on ..).trans (fixed_answer R h _ h call (fun _ => rfl) q d)))
theorem yields_peek (X r name i) (fin : δ → _) (d) : Yields (Hop.val (K₁ R h X) fin · d) (step (.peek r name i)) (d.disk r name i) :=
  fun _ => (val_bind ..).trans ((val_step ..).trans (avg_pure ..))
def watched := (dealing R h (S.whole κ)).under (copied R C H g κ look v) fun e => e.elim
def handedAt := (handedWith R C H look v).fix (both' g h : (z : _) → Both S z)
theorem handed_host (x) (s : State S (Vec 5 Fq)) (d : Disks S) (F) : avg ((handedAt R C H g h look v).host x (κ, s, d)) F =
    avg (fixed (both' g h : (z : _) → Both S z) (handing R C κ.table (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c))
      (fun c => sample c.dist) x (s, d))) fun r => F (r.1, κ, r.2) :=
  (congrArg (avg · _) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem watched_host (x) (c : Copy S) (d : Disks S) (F) : avg ((watched R C H g κ h look v).host x (c, d)) F =
    Hop.val (K₁ R h (S.whole κ)) (fun r d => F (r.1, r.2, d)) (copying R C g κ x c) d := avg_under ..
theorem handed_fin (a) (s : State S (Vec 5 Fq)) (d : Disks S) :
    (handedAt R C H g h look v).fin a (κ, s, d) = fixed g (verdict R H κ look v a s d.disk) true :=
  (fin_on ..).trans (congrArg (· true) ((fixed_map ..).trans ((congrArg _ (fixed_left ..)).trans (fixed_map ..).symm)))
theorem watched_fin (a) (c : Copy S) (d : Disks S) :
    (watched R C H g κ h look v).fin a (c, d) = fixed g (verdict R H κ look v a c.s c.mine) true :=
  (val_plugged ..).trans (avg_true _)
theorem handed_first (F) : avg (handedAt R C H g h look v).first F = avg (fixed g (start E)) fun κ => avg (unif _) fun a =>
    F ((κ.table.toPublic, (R.targets.shared (S.whole κ) a).1), κ, State.start, (R.targets.shared (S.whole κ) a).2) :=
  (congrArg (avg · F) ((first_on ..).trans ((fixed_bind ..).trans (congrArg (PMF.bind · _) (fixed_left ..))))).trans
    ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..)))))
theorem copy_le (p : Prog (Ask S) Ask.Reply α) (d : Disks S) (c : Copy S) (m : c.mine = d.disk) (e : ∀ k, c.seen k = true ↔ d.echo k ≠ none)
    (k : Knows c.who d) : Hop.val (handedAt R C H g h look v).host (handedAt R C H g h look v).fin p (κ, c.s, d) ≤
      Hop.val (watched R C H g κ h look v).host (watched R C H g κ h look v).fin p (c, d) := by
  refine val_le_rel (fun s t => s = (κ, t.1.s, t.2) ∧ t.1.mine = t.2.disk ∧ (∀ k, t.1.seen k = true ↔ t.2.echo k ≠ none) ∧
    Knows t.1.who t.2) ?_ ?_ p _ (c, d) ⟨rfl, m, e, k⟩
  · rintro a _ ⟨c, d⟩ ⟨rfl, m, -⟩
    exact ((handed_fin ..).trans (by rw [← show c.mine = d.disk from m])).trans_le (watched_fin ..).ge
  rintro x _ ⟨c, d⟩ F F' ⟨rfl, m, e, k⟩ le
  refine (handed_host R C H g κ h look v x c.s d F).trans_le (le_of_le_of_eq ?_ (watched_host ..).symm)
  have same (y) := le y (κ, c.s, d) (c, d) ⟨rfl, m, e, k⟩
  have answer (q) := fixed_answer R h (fun _ _ => blind) (both' g h : (z : _) → Both S z) (fun c => call (Sum.inr c)) (fun _ => rfl) q d
  rcases x with y | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ <;> simp only [handing, copying]
  · rw [val_pure, fixed_pure, avg_pure]; exact le _ _ (_, d) ⟨rfl, m, e, k⟩
  · rw [fixed_still]
    have eq : c.disks.disk = d.disk := m
    rcases guarded_cases (R := R) d r name x with ⟨y, rfl, n⟩ | ⟨n, u⟩
    · rw [guarded, guarded, eq, if_neg n, if_neg n, val_pure, val_pure]; exact same _
    · obtain ⟨_, rfl, n'⟩ | ⟨-, u'⟩ := guarded_cases (R := R) c.disks r name x
      · exact (n' (eq ▸ n _ rfl)).elim
      rw [u, u', val_map, val_map, ← fixed_still, sum_via, fixed_left, val_plugged,
        show stored c.disks r name = stored d r name from funext fun j => by rw [stored, eq]; rfl]
      exact avg_le_avg fun y _ => le _ _ ({ c with s := y.2 }, d) ⟨rfl, m, e, k⟩
  · split_ifs with n
    · rw [val_pure, fixed_pure, avg_pure]; exact same _
    rw [fixed_map, Hyb.avg_map, answer, val_bind, val_step]
    by_cases w : ∃ p name, q = .write p name
    · obtain ⟨p, name, rfl⟩ := w
      obtain ⟨⟨b, d'⟩, u, h1, h2, h3⟩ := ans_write (R := R) (h := h) (φ := fun _ _ => blind) k p name
      rw [u, avg_pure, avg_pure, val_map]
      cases b
      · refine le_of_le_of_eq ?_ (val_pure (K₁ R h (S.whole κ)) _ c d').symm
        exact le _ _ (c, d') ⟨rfl, m.trans h3.symm, h1 ▸ e, h2⟩
      · refine le_of_le_of_eq ?_ (val_yields ((yields_peek R h _ _ _ _ _ _).map _)).symm
        exact le _ _ (_, d') ⟨rfl, by have := (h3.trans (if_pos rfl)).symm; rw [← m] at this; exact this, h1 ▸ e, h2⟩
    · refine avg_le_avg fun y u => ?_
      obtain ⟨h1, h2, h3⟩ := ans_quiet (by simpa using n) (fun p name t => w ⟨p, name, t⟩) k y u
      rw [val_map, show after q y.1 c = pure c by cases q <;> first | rfl | exact (w ⟨_, _, rfl⟩).elim, val_pure]
      exact le _ _ (c, y.2) ⟨rfl, m.trans h1.symm, h2 ▸ e, h3⟩
  · split_ifs with n
    swap; · rw [val_pure, fixed_pure, avg_pure]; exact same _
    rw [fixed_map, Hyb.avg_map, answer]
    refine le_of_le_of_eq ?_ ((val_map ..).trans (val_step R h _ (.list p _) _ d)).symm
    obtain ⟨⟨y, d'⟩, u, h1, h2⟩ := ans_list (R := R) (h := h) (φ := fun _ _ => blind) k p (R.weights (added κ.table c.s.e) ρ)
    rw [u, avg_pure, avg_pure]
    rcases h2 with h2 | ⟨y, rfl, h2⟩
    · cases h2; exact le _ _ (c, d) ⟨by simp, m, e, k⟩
    · have new : decide (d.echo y.1 = none) = !c.seen y.1 := by
        have := e y.1; cases t : c.seen y.1 <;> simp_all
      refine le _ _ (c.listed p (some y), d') ⟨by simp only [Option.elim, new]; rfl, m.trans h1.symm, fun k' => ?_, h2.2⟩
      rw [show d'.echo = _ from h2.1]
      by_cases t : k' = y.1 <;> simp [Copy.listed, t, e]
theorem handed_le (B) : (handedAt R C H g h look v).worth B ≤ avg (fixed g (start E)) fun κ => (watched R C H g κ h look v).worth B := by
  refine (handed_first ..).trans_le (avg_le_avg fun κ _ => le_of_le_of_eq ?_ ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans
    ((fixed_map ..).trans (congrArg _ (fix_sample' ..))))).trans (Hyb.avg_map ..))).symm)
  refine avg_le_avg fun a _ => le_of_le_of_eq ?_ (val_yields ((Yields.each fun k => yields_peek R h _ 0 0 k _ _).map _)).symm
  refine copy_le R C H g κ h look v _ _ ⟨.start, _, _, _⟩ (funext fun r => funext fun n => funext fun k => ?_) (by
    simp [Offsets.Setting.shared]) nofun
  simp only [Offsets.Setting.shared]
  by_cases t : r = 0 ∧ n = 0
  · simp [t]
  · rw [if_neg t, if_neg fun u => t ⟨u.1, u.2.1⟩]
end Graupel.Proof.Two.Up.Held
