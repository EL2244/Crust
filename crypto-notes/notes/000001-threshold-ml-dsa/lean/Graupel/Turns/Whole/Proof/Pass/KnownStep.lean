import Graupel.Proof.Release.KnownStep
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.SmudgeFive
import Graupel.Turns.Whole.Proof.SmudgeTied
open Common.Hop Graupel.Proof
/-! # Graupel with tokens: one request on smudged sums, against the signer with tokens and its record -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Sign.Tokens (Shut shown)
open Graupel.Proof.Up (hashOf avg_under host_on val_call yields_mult)
open Graupel.Proof.Up.Sums (more summed_wide rest_pos heldOf opened)
open Graupel.Proof.Two Graupel.Proof.Two.Up.Tokens Graupel.Proof.Two.Up.Tokens.Held
open Graupel.Release (Freed holds_iff next_freed)
open scoped ENNReal
variable {E : Two.Sign.Engine} (C : Caps) {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)

/-- The signer with tokens and its record, at the table g. -/
def marked : (y : Sign.Tokens.Call ⊕ Empty) → Inside E × Freed →
    PMF (Two (Sign.Tokens.Call.Reply E) Nothing y × Inside E × Freed) :=
  Up.beside (V := Nothing) (fun e => e.elim) ((tokens C E).fix g).host
theorem reads_marked : Up.Reads g (marked C g) fun z => Up.Tokens.below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
theorem val_marked (x fin k s) (n : Freed) : val (marked C g) fin (Up.Tokens.below x) ((k, s), n) =
    val (boxed C g forging) (fun r w => fin r (w, noted n s.1.1 w.2.1.1 x)) (Up.Tokens.below x) (k, s) :=
  (val_call (marked C g) (Sum.inl x) _ _).trans ((congrArg (avg · _) (host_on ..)).trans ((Up.fixed_still ..).trans ((val_map ..).trans
    (val_below C g forging x (fun r w => fin r (w, noted n s.1.1 w.2.1.1 x)) s).symm)))
/-- The layer toSign over the signer with its record. -/
def signer := ((tokens C E).fix g).under (toSign R C H Sign.Output) fun e => e.elim
theorem signer_host (x T s u F) : avg ((signer C R H g).host x ((T, s), u)) F = val (marked C g) (fun r u => F (r.1, (T, r.2), u))
    (serve R C H T (fun T r => calling (R.at r) T) (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s)
    u := (avg_under ..).trans (val_map ..)
variable {C} (κ : Proof.Up.Keys E) {Y : Type}
/-- The record holds the μ of each attempt that waits for its lock. -/
def Noted (t : Up.Tokens.Tries Y) (n : Freed) : Prop :=
  ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → n.mu τ = muOf (hashOf g) κ.table.pk (h.x.m.getD [])
/-- The list grows only at a close on which the ciphertexts of all parties hold the reported value and accept. -/
def Grown (x : Held.Call S) (s s' : Held.State S Y) (n n' : Freed) : Prop := n'.freed = n.freed ∨
  ∃ τ l' r off h, x = .sum (.close τ l') r off ∧ s.t.stage τ = .told h ∧ s'.t.stage τ = .locked h ∧
    (∀ j, Release.Holds S κ (added κ.table s.e) j (S.eval (added κ.table s.e) h.α) h.x.k h.c l') ∧
    n'.freed = muOf (hashOf g) κ.table.pk (h.x.m.getD []) :: n.freed
variable {g κ R} {t : Up.Tokens.Tries Y} {n : Freed}
theorem Noted.set (m : Noted g κ t n) {τ v n'} (mu : n'.mu = n.mu)
    (old : ∀ h, v = .picked h ∨ v = .told h → t.stage τ = .picked h ∨ t.stage τ = .told h) : Noted g κ (t.set τ v) n' := fun τ' h e => by
  rw [mu]
  by_cases c : τ' = τ
  · subst c; exact m _ h (old h (by simpa only [Up.Tokens.Tries.set, update_self] using e))
  · exact m _ h (by simpa only [Up.Tokens.Tries.set, update_of_ne c] using e)
theorem Noted.after (m : Noted g κ t n) (pk : κ.k.pk = κ.table.pk) {u : Sign.Tries E.Block} {x : Up.Tokens.Moment}
    (new : u.stage x.τ = .new) (S' T b y tk d w v p k) : let o : Sign.Open := ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, p⟩
    Noted g κ (t.after g S' T x b y tk) (n.next u (opened g u κ.k.pk o k) (.use (.moment o) : Sign.Call Sign.Top Sign.Batch)) := by
  intro o τ h e
  simp only [Freed.next, o, new]
  by_cases c : τ = x.τ
  · subst c
    simp only [Up.Tokens.Tries.after, update_self, Up.Tokens.Moment.pick] at e
    cases a : x.m with
    | none => simp [a] at e
    | some msg =>
      generalize Option.bind _ _ = p at e
      rcases p with _ | p
      · simp at e
      obtain rfl : _ = h := by simpa using e
      simp only [update_self, opened, a, pk, Option.elim, List.headD_cons, Option.getD_some]
  · rw [update_of_ne c]; exact m _ h (by simpa only [Up.Tokens.Tries.after, update_of_ne c] using e)
theorem noted_lock {β : Type} {u : Sign.Tries β} {x : Shut} {c a z} (e : u.stage x.τ = .ready c a z) :
    let n' := noted n u { u with stage := update u.stage x.τ .over } (.lock x)
    n'.mu = n.mu ∧ (n'.freed = n.freed ∨ (x.l' = a.v ∧ a.accepts (rangeOf x.l')) ∧ n'.freed = n.mu x.τ :: n.freed) := by
  simp only [noted, e, update_self]; split_ifs with o
  · exact ⟨rfl, .inr ⟨⟨Fin.ext (by have := o.1; simp only [Lock.Picked.delta] at this; omega), by
      by_contra n; simpa [Lock.Picked.rejected, n] using o.2⟩, rfl⟩⟩
  · exact ⟨rfl, .inl rfl⟩
theorem flooded_step {α : Type} (v : Up.Held.Ends E α) (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ)
    (pk : κ.k.pk = κ.table.pk) (x : Held.Call S) {s c u zs} (h : Good C R κ s c) (t : Linked R κ zs s.t u) (m : Noted g κ s.t n) (F F')
    (go : ∀ {r s' c u zs n'}, Good C R κ s' c → Linked R κ zs s'.t u → Noted g κ s'.t n' → Grown g κ x s s' n n' →
      F (r, (κ, s'), c) ≤ F' (r, (κ.table, lowered R κ zs s'), ((κ.k, E.key κ.x), (u, ()), Held.entries zs s'.t), n'))
    (zero : ∀ r s', Long R s'.1.1 s'.1.2 → F (r, s') = 0) :
    avg ((flooded C R H (SumRequest.ideal (2 ^ C.bits)) g v).host x ((κ, s), c)) F ≤
      avg ((signer C R H g).host x ((κ.table, lowered R κ zs s), ((κ.k, E.key κ.x), (u, ()), Held.entries zs s.t), n)) F' := by
  have rd := Up.Held.reads_up R.most g H (SumRequest.ideal (2 ^ C.bits))
  have rd' := reads_marked C g
  refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (signer_host ..).symm)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · rw [serve, serve, val_pure, val_pure]
    have a := h.add e
    unfold Held.State.add at a ⊢
    by_cases n : ¬ s.fixed ∧ R.spare e
    · rw [if_pos n] at a; rw [if_pos n, if_pos (show ¬ (lowered R κ zs s).fixed ∧ _ from n)]; exact go a t m (.inl rfl)
    · rw [if_neg n, if_neg (show ¬ (¬ (lowered R κ zs s).fixed ∧ _) from n)]; exact go h t m (.inl rfl)
  swap
  · rw [serve, serve]
    by_cases ok : Held.Ranged ρ ∧ s.lists < H
    swap
    · rw [if_neg ok, if_neg (show ¬ (_ ∧ (lowered R κ zs s).lists < H) from ok), val_pure, val_pure]; exact go h t m (.inl rfl)
    rw [if_pos ok, if_pos (show _ ∧ (lowered R κ zs s).lists < H from ok)]
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    refine ((val_map ..).trans (Up.Held.val_listing g H _ (Up.Held.listed E S R κ _ ρ ex short ok.1) (h.lists ▸ ok.2) _)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact (Up.Held.blinded_ideal _ fun y => F (some y, (κ, _), more c .reshare)).trans_le
      (Hyb.avg_mono _ fun y => go h.listed t m (.inl rfl))
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  dsimp only [lowered]
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · rw [val_ora rd, val_ora rd']; exact go h.same t m (.inl rfl)
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more rd, val_more rd']
    by_cases room : s.t.blocks.length + x.nb < C.blocks
    swap
    · exact (if_neg room).trans_le ((go (h.next h.sound rfl) t m (.inl rfl)).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_marked ..).trans
      (box_more C g _ (by rw [t.blocks, List.length_map]; exact room) _))).symm)
    refine Hyb.avg_mono _ fun d => go (h.next (h.sound.grown x d) rfl) ⟨?_, t.used, t.mus, t.new, t.held, t.kept⟩ m (.inl rfl)
    simp only [Up.Tokens.Tries.grown, List.map_append, List.map_ofFn, t.blocks]; rfl
  · by_cases a : ∃ b, Up.Tokens.Ready C (R.at r) (added κ.table s.e) x s.t b
    swap
    · rw [serve_refused (not_exists.1 a), serve_refused fun b e => a ⟨b, low_ready.1 e⟩, val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.inl rfl)
    obtain ⟨b, a⟩ := a
    have some' := (fits.base.each r).nonempty a.2.2.2.2.1
    have pos := card_pos.2 some'
    have w := summed_wide pos
    let T := added κ.table s.e
    rw [asks_moment H _ g fits ex' cap h.sound a, val_moment rd' _ (low_ready.2 a)]
    refine (((answer_ideal fits (NeZero.ne _) (fits_x fits ex' a.2.2.2.2.1 a.2.2.2.2.2) _).old .nonce).x pos fun y e =>
      avg (lot #x.set (x.set \ R.bad r)) fun tk => F (some (T.A.app y + e), (κ, { s with
        t := s.t.after g (R.at r) T x b (T.A.app y + e, y, r, off) tk, fixed := s.fixed || true }), more c .nonce)).trans_le ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (dif_pos w)).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun k => le_of_le_of_eq ?_ ((val_map ..).trans ((val_marked ..).trans
      (box_moment C g _ (t.ready a _ w _ _) _ _ _))).symm
    refine Hyb.avg_mono _ fun y => ?_
    refine le_of_le_of_eq ?_ (congrArg (avg (unif (Token #x.set))) (funext fun tk => val_lot ..)).symm
    refine le_of_le_of_eq (Hyb.avg_mono _ fun tk => ?_) (lot_apart (first_least some').1 _)
    obtain ⟨e1, e2, t'⟩ := t.after (g := g) (T := T) pk a.2.1 b _ w (Proof.Up.halves k) y r off tk
    refine (go (h.next (h.sound.after a _ _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)) t'
      (m.after pk (t.new _ a.2.1).1 _ _ _ _ _ _ w (Proof.Up.halves k) (drop #x.set) (heldOf g κ.k
        ⟨x.τ, x.no, x.k, x.m, _, w, Proof.Up.halves k, x.uo, x.sh, drop #x.set⟩ (E.generate (E.key κ.x) b) y))
      (.inl (next_freed ..))).trans_eq ?_
    rw [show κ.k.pk.A = T.A from congrArg (·.A) pk, lowered, ← e1, ← e2]
    rfl
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    swap
    · rw [serve_untold (not_exists.1 e), serve_untold fun k n => e (low_picked n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.inl rfl)
    obtain ⟨k, e⟩ := e
    have ok := (h.sound.kept τ k (.inl e)).2
    rw [asks_tell H _ g fits ex' cap h.sound e, val_tell (k := lowKept R κ k) _ (congrArg (lowStage R κ) e)]
    refine (((answer_ideal fits (by norm_num) (fits_rest fits ex' ok).1 _).old .value).told
      (card_pos.2 ((fits.base.each _).nonempty ok.1)) fun y =>
      F (some y, (κ, { s with t := s.t.set τ (.told k), fixed := s.fixed || true }), more c .value)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    refine Hyb.avg_mono _ fun y => (go (h.next (h.sound.told e).2 (more_h4 nofun)) ?_ (m.set rfl fun _ u => ?_) (.inl rfl)).trans_eq
      (by rw [lowered, ← low_set]; rfl)
    · refine t.keep nofun (fun k' n => ?_) (by simp [Held.Holds, e])
      obtain rfl : k = k' := by simpa using n
      exact t.held τ k (.inl e)
    · obtain rfl : k = _ := by simpa using u
      exact .inl e
  · by_cases e : ∃ k, s.t.stage τ = .told k
    swap
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed fun k n => e (low_told n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.inl rfl)
    obtain ⟨k, e⟩ := e
    obtain ⟨rfl, ok⟩ := h.sound.kept τ k (.inr (.inl e))
    obtain ⟨j, held⟩ := t.held _ k (.inr e)
    have crew := (t.kept _ k (.inr (.inl e))).1
    have some' := (fits.base.each _).nonempty ok.1
    have pos := card_pos.2 some'
    have size := crew_size fits ok.1
    have few := (Turns.length_holds _ size.1 size.2).1
    let B := k.x.set \ R.bad k.y.2.1
    rw [asks_close H _ g fits ex' cap h.sound l' e, val_close (k := lowKept R κ k) _ l' (congrArg (lowStage R κ) e)]
    simp only [shut_apart some' sdiff_subset]
    refine (((answer_ideal fits (by norm_num) ((fits_rest fits ex' ok).2.1 _ _) _).old .lock).lock pos
      (fun π => 16 * ownPlaces k.x.set (first B) (k.tk (first B)) π) fun y =>
      F (some (shown (lockLength #k.x.set) y + ∑ i ∈ B.erase (first B), Two.Up.Tokens.carried k.x.set i (blank B k.tk i)),
        (κ, { s with t := s.t.set k.x.τ (.locked k), fixed := s.fixed || true }), more c .lock)).trans_le ?_
    refine le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (dif_pos ⟨rest_pos pos, rest_le ((card_le_card sdiff_subset).trans size.2)⟩)).trans
      ((yields_mult (rd'.yields _ _) _ _ _ _).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun w => le_of_le_of_eq ?_ ((val_bind ..).trans ((val_marked ..).trans
      (box_lock C g _ held (congrArg (Option.map _) crew) few _))).symm
    refine le_of_eq_of_le (congrArg (avg · _) (congrArg _ (funext fun π => ?_))) (Hyb.avg_mono _ fun y => ?_)
    · refine congrArg (fun x => (wrappedDraw _ _ x).map _) (congrArg₂ (· + ·) ?_ ?_)
      · exact congrArg (Lock.mask _ _ _ _) (Fin.ofNat_val_eq_self (π.castLE (few.trans (by norm_num))))
      · refine Eq.trans ?_ (congrArg (· + _) (dif_pos π.2)).symm
        have (o : ℕ) (w : ℝ) : (((16 * o : ℕ) : ℝ) - w) / 2 ^ 11 = -w / 2 ^ 11 + 16 * o / 2 ^ 11 := by push_cast; ring
        exact this ..
    refine le_of_le_of_eq ?_ (val_pure ..).symm
    rw [show (lowTries R κ zs s.t).set k.x.τ (.locked (lowKept R κ k)) = _ from low_set (.locked k)]
    refine go (h.next (h.sound.closed e).2 (more_h4 nofun)) (t.set nofun nofun (by simp [Held.Holds, e]))
      (m.set (noted_lock held).1 nofun) ((noted_lock held).2.imp_right fun ⟨o, a⟩ =>
        ⟨_, _, _, _, k, rfl, e, update_self .., fun j => ?_, a.trans (congrArg (· :: _) (m _ k (.inr e)))⟩)
    exact (holds_iff (S := S) (κ := { κ with table := added κ.table s.e }) (fits.base.each 0).unit ex' j l' ok.2.1 ok.2.2).2 o
  · by_cases ok : ∃ e, s.t.Tests τ j e
    swap
    · rw [serve_untested (not_exists.1 ok), serve_untested fun e n => ok (tests_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.inl rfl)
    obtain ⟨e, ok⟩ := ok
    have low := first_least ⟨j, ok.2.1⟩
    by_cases least : IsLeast (e.hon : Set Party) j
    · obtain rfl := least.unique low
      rw [val_verdict _ x ok least, val_verdict _ x (low_tests ok) least]
      refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_marked ..).trans
        (box_test C g _ x (congrArg (Option.map _) ok.1) (decide_eq_false ok.2.2) _ _))).symm)
      refine (go (h.next (h.sound.clear ..) rfl) (t.clear ok.1 _ _) m (.inl rfl)).trans_eq ?_
      rw [lowered, ← low_clear, ← entries_clear ok.1]
      by_cases pass : Accepted #e.set (fun i => x i) (e.tk (e.hon.min.getD 0))
      · rw [if_pos pass, if_pos (show (Held.entry zs s.t.tested τ e).Passes x from pass)]; rfl
      · rw [if_neg pass, if_neg (show ¬ (Held.entry zs s.t.tested τ e).Passes x from pass)]; rfl
    · have ne : j ≠ first e.hon := fun n => least (n ▸ low)
      rw [serve_other x ok least, serve_other x (low_tests ok) least, val_pure, val_pure,
        show (lowCrew e).tk j = e.tk j from update_of_ne ne ..]
      refine (go (h.next (h.sound.mark _) rfl) (t.mark ok.1 _) m (.inl rfl)).trans_eq ?_
      rw [entries_mark ok.1 ne]; rfl
  · by_cases e : ∃ k z, s.t.Responds τ k z
    swap
    · rw [serve_silent fun k z n => e ⟨k, z, n⟩, serve_silent fun k z n => e (responds_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.inl rfl)
    obtain ⟨k, z, e⟩ := e
    have ok := (h.sound.kept τ k e.1).2
    have t' : Linked R κ zs (s.t.set τ .over) u := t.keep nofun nofun (by simp [Held.Holds])
    have m' : Noted g κ (s.t.set τ .over) n := m.set rfl nofun
    rw [val_respond _ (low_responds e), (t.kept τ k e.1).2, show (lowTries R κ zs s.t).set τ .over = _ from low_set .over]
    by_cases n : k.x.exact
    · rw [val_respond _ e]
      refine ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_
        ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).symm)
      rw [weights_away ((fits.base.each _).few.trans_le ok.1.2), one_smul, ← modq_scale]
      exact go (h.next h.sound.over rfl) t' m' (.inl rfl)
    · rw [asks_respond H _ g fits ex' cap h.sound e n]
      refine ((answer_ideal fits (NeZero.ne _) (fits_rest fits ex' ok).2.2 _).z (card_pos.2 ((fits.base.each _).nonempty ok.1)) k.y.1 fun y =>
        F (some y, (κ, { s with t := s.t.set τ .over, fixed := s.fixed || true }), more c .response)).trans_le
        (le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (if_neg n)).trans ((val_map ..).trans (val_sample ..))).symm)
      exact Hyb.avg_mono _ fun y => go (h.next (h.sound.responded e.1).2 (more_h4 nofun)) t' m' (.inl rfl)
end Graupel.Turns.Whole.Pass
