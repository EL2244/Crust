import Graupel.Proof.Strong.Release.Known
import Graupel.Turns.Keys.Strong.Proof.Tokens.Guard
import Graupel.Turns.Whole.Proof.Pass.KnownStep
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: one request on smudged sums, against the signer with its points -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Known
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
open Graupel.Turns.Whole (drop ownPlaces)
open Graupel.Release (holds_iff)
open Graupel.Release.Marks (Points Pointed)
open scoped ENNReal
variable {E : Two.Sign.Engine} (C : Caps) {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)

/-- The signer with tokens and its record, at the table g. -/
def recording : (y : Sign.Tokens.Call ⊕ Empty) → Inside E × Points →
    PMF (Two (Sign.Tokens.Call.Reply E) Nothing y × Inside E × Points) :=
  Up.beside (V := Nothing) (fun e => e.elim) ((tokens₀ C E).fix g).host
theorem reads_marked : Up.Reads g (recording C g) fun z => Up.Tokens.below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
theorem val_marked (x fin k s) (n : Points) : val (recording C g) fin (Up.Tokens.below x) ((k, s), n) =
    val (boxed C g Up.Held.forging) (fun r w => fin r (w, pointing n k.1.pk.A s.1.1 w.2.1.1 x r)) (Up.Tokens.below x) (k, s) :=
  (val_call (recording C g) (Sum.inl x) _ _).trans ((congrArg (avg · _) (host_on ..)).trans ((Up.fixed_still ..).trans ((val_map ..).trans
    (val_below C g Up.Held.forging x (fun r w => fin r (w, pointing n k.1.pk.A s.1.1 w.2.1.1 x r)) s).symm)))
/-- The layer toSign over the signer with its record. -/
def signer := ((tokens₀ C E).fix g).under (Up.Tokens.Held.toSign R C H Sign.Output) fun e => e.elim
theorem signer_host (x T s u F) : avg ((signer C R H g).host x ((T, s), u)) F = val (recording C g) (fun r u => F (r.1, (T, r.2), u))
    (serve R C H T (fun T r => calling (R.at r) T) (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s)
    u := (avg_under ..).trans (val_map ..)
variable {C} (κ : Proof.Up.Keys E) {Y : Type}
/-- The record holds the point of each attempt that waits for its lock, and it lists no new attempt. -/
def Named (t : Up.Tokens.Tries Y) (n : Points) : Prop := (∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h →
  Pointed n τ (muOf (hashOf g) κ.table.pk (h.x.m.getD []))) ∧ ∀ τ ∈ n.freed, t.stage τ ≠ .new
/-- The points p after the call x with its reply. -/
def pointsAfter (p : Sign.Name → Option Bytes) : (x : Held.Call S) → x.Reply → Sign.Name → Option Bytes
  | .sum (.moment y) .., some w => update p y.τ (spotAt g κ.table y w)
  | _, _ => p
/-- The list grows only at a close on which the ciphertexts of all parties hold the reported value and accept. The points
of listed attempts stay. -/
def Grown (x : Held.Call S) (y : x.Reply) (s s' : Held.State S Y) (n n' : Points) : Prop :=
  (n'.point = pointsAfter g κ n.point x y ∧ ∀ τ ∈ n.freed, n'.point τ = n.point τ) ∧ (n'.freed = n.freed ∨
    ∃ τ l' r off h, x = .sum (.close τ l') r off ∧ s.t.stage τ = .told h ∧ s'.t.stage τ = .locked h ∧
      (∀ j, Release.Holds S κ (added κ.table s.e) j (S.eval (added κ.table s.e) h.α) h.x.k h.c l') ∧
      n'.freed = τ :: n.freed ∧ Pointed n' τ (muOf (hashOf g) κ.table.pk (h.x.m.getD [])))
variable {g κ R} {t : Up.Tokens.Tries Y} {n : Points}
theorem Grown.same {x : Held.Call S} {y} {s s' : Held.State S Y} (e : n.point = pointsAfter g κ n.point x y) :
    Grown g κ x y s s' n n := ⟨⟨e, fun _ _ => rfl⟩, .inl rfl⟩
theorem Named.set (m : Named g κ t n) {τ v} {n' : Points} (same : n'.point = n.point)
    (old : ∀ h, v = .picked h ∨ v = .told h → t.stage τ = .picked h ∨ t.stage τ = .told h) (ne : v ≠ .new)
    (sub : ∀ τ' ∈ n'.freed, τ' = τ ∨ τ' ∈ n.freed) : Named g κ (t.set τ v) n' := by
  refine ⟨fun τ' h e => .moved ?_ same, fun τ' u => ?_⟩ <;> by_cases c : τ' = τ
  · subst c; exact m.1 _ h (old h (by simpa only [Up.Tokens.Tries.set, update_self] using e))
  · exact m.1 _ h (by simpa only [Up.Tokens.Tries.set, update_of_ne c] using e)
  · subst c; exact (update_self ..).trans_ne ne
  · exact (update_of_ne c ..).trans_ne (m.2 _ ((sub _ u).resolve_left c))
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood in
theorem Named.after (m : Named g κ t n) (pk : κ.k.pk = κ.table.pk) (u : Sign.Tries E.Block) {x : Up.Tokens.Moment}
    (new : t.stage x.τ = .new) (S' e b d w v) (y : Pair) (z l tk) :
    let o : Sign.Open := ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, drop #x.set⟩
    let n' := n.used κ.k.pk.A u (opened g u κ.k.pk o (heldOf g κ.k o (E.generate (E.key κ.x) b) y)) (.moment o)
      (some (image κ.k.pk.A y, l))
    Named g κ (t.after g S' (added κ.table e) x b (image κ.table.A y, z) tk) n' ∧
      n'.point = update n.point x.τ (spotAt g κ.table x (image κ.table.A y)) ∧ ∀ τ ∈ n.freed, n'.point τ = n.point τ := by
  intro o n'
  have off (τ) (c : τ ∈ n.freed) : τ ≠ x.τ := fun a => m.2 τ c (a ▸ new)
  have at' : n'.point = update n.point x.τ (spotAt g κ.table x (image κ.table.A y)) := by
    refine congrArg (update n.point x.τ) ?_
    cases msg : x.m with
    | none => simp only [o, opened, heldOf, msg, update_self, Option.bind_none, Option.elim, spotAt]; rfl
    | some msg' =>
      simp only [spotAt, Release.Marks.spotOf, o, opened, heldOf, msg, update_self, Option.bind_some, Option.elim, List.headD_cons, pk,
        Sign.keepOf, Sign.armOf, rounded_eq, Sign.Open.cells, Up.Tokens.Moment.rounded, show κ.table.pk.A = κ.table.A from rfl]
      generalize firstGood _ = j
      cases j <;> rfl
  refine ⟨⟨fun τ h a => ?_, fun τ c => (update_of_ne (off τ c) ..).trans_ne (m.2 τ c)⟩, at', fun τ c => update_of_ne (off τ c) ..⟩
  by_cases c : τ = x.τ
  swap
  · obtain ⟨w, p⟩ := m.1 _ h (by simpa only [Up.Tokens.Tries.after, update_of_ne c] using a)
    exact ⟨w, (update_of_ne c ..).trans p⟩
  subst c
  simp only [Up.Tokens.Tries.after, update_self, Up.Tokens.Moment.pick] at a
  cases msg : x.m with
  | none => simp [msg] at a
  | some msg' =>
    simp only [msg, Option.bind_some, Up.steerOf, show (added κ.table e).A = κ.table.A from rfl,
      show (added κ.table e).pk = κ.table.pk from rfl] at a
    simp only [Release.Marks.Pointed, at', update_self, spotAt, Release.Marks.spotOf, msg, Option.bind_some]
    generalize firstGood _ = j at a ⊢
    rcases j with _ | j
    · simp at a
    obtain rfl : _ = h := by simpa using a
    exact ⟨_, by simp only [msg, Option.getD_some]; rfl⟩
theorem pointing_lock {β : Type} {E : Proof.Sign.Engine} {A} {u : Sign.Tries β} {x : Shut} {c a z r} (e : u.stage x.τ = .ready c a z) :
    let n' := pointing (E := E) n A u { u with stage := update u.stage x.τ .over } (.lock x) r
    n'.point = n.point ∧ (n'.freed = n.freed ∨ (x.l' = a.v ∧ a.accepts (rangeOf x.l')) ∧ n'.freed = x.τ :: n.freed) := by
  simp only [pointing, e, update_self]; split_ifs with o
  · exact ⟨rfl, .inr ⟨⟨Fin.ext (by have := o.1; simp only [Lock.Picked.delta] at this; omega), by
      by_contra n; simpa [Lock.Picked.rejected, n] using o.2⟩, rfl⟩⟩
  · exact ⟨rfl, .inl rfl⟩
theorem flooded_step {α : Type} (v : Up.Held.Ends E α) (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ)
    (pk : κ.k.pk = κ.table.pk) (x : Held.Call S) {s c u zs} (h : Good C R κ s c) (t : Linked R κ zs s.t u) (m : Named g κ s.t n) (F F')
    (go : ∀ {r s' c u zs n'}, Good C R κ s' c → Linked R κ zs s'.t u → Named g κ s'.t n' → Grown g κ x r s s' n n' →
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
    · rw [if_pos n] at a; rw [if_pos n, if_pos (show ¬ (lowered R κ zs s).fixed ∧ _ from n)]; exact go a t m (.same rfl)
    · rw [if_neg n, if_neg (show ¬ (¬ (lowered R κ zs s).fixed ∧ _) from n)]; exact go h t m (.same rfl)
  swap
  · rw [serve, serve]
    by_cases ok : Held.Ranged ρ ∧ s.lists < H
    swap
    · rw [if_neg ok, if_neg (show ¬ (_ ∧ (lowered R κ zs s).lists < H) from ok), val_pure, val_pure]; exact go h t m (.same rfl)
    rw [if_pos ok, if_pos (show _ ∧ (lowered R κ zs s).lists < H from ok)]
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    refine ((val_map ..).trans (Up.Held.val_listing g H _ (Up.Held.listed E S R κ _ ρ ex short ok.1) (h.lists ▸ ok.2) _)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact (Up.Held.blinded_ideal _ fun y => F (some y, (κ, _), more c .reshare)).trans_le
      (Hyb.avg_mono _ fun y => go h.listed t m (.same rfl))
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  dsimp only [lowered]
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · rw [val_ora rd, val_ora rd']; exact go h.same t m (.same rfl)
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more rd, val_more rd']
    by_cases room : s.t.blocks.length + x.nb < C.blocks
    swap
    · exact (if_neg room).trans_le ((go (h.next h.sound rfl) t m (.same rfl)).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_marked ..).trans
      (box_more C g _ (by rw [t.blocks, List.length_map]; exact room) _))).symm)
    refine Hyb.avg_mono _ fun d => go (h.next (h.sound.grown x d) rfl) ⟨?_, t.used, t.mus, t.new, t.held, t.kept⟩ m (.same rfl)
    simp only [Up.Tokens.Tries.grown, List.map_append, List.map_ofFn, t.blocks]; rfl
  · by_cases a : ∃ b, Up.Tokens.Ready C (R.at r) (added κ.table s.e) x s.t b
    swap
    · rw [serve_refused (not_exists.1 a), serve_refused fun b e => a ⟨b, low_ready.1 e⟩, val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.same rfl)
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
    have m' := m.after pk u a.2.1 (R.at r) s.e b _ w (Proof.Up.halves k) y (modq y.1, r, off) none tk
    refine (go (r := some (image κ.table.A y)) (h.next (h.sound.after a _ _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)) t'
      m'.1 ⟨m'.2, .inl rfl⟩).trans_eq ?_
    rw [show κ.k.pk.A = T.A from congrArg (·.A) pk, lowered, ← e1, ← e2]
    rfl
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    swap
    · rw [serve_untold (not_exists.1 e), serve_untold fun k n => e (low_picked n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.same rfl)
    obtain ⟨k, e⟩ := e
    have ok := (h.sound.kept τ k (.inl e)).2
    rw [asks_tell H _ g fits ex' cap h.sound e, val_tell (k := lowKept R κ k) _ (congrArg (lowStage R κ) e)]
    refine (((answer_ideal fits (by norm_num) (fits_rest fits ex' ok).1 _).old .value).told
      (card_pos.2 ((fits.base.each _).nonempty ok.1)) fun y =>
      F (some y, (κ, { s with t := s.t.set τ (.told k), fixed := s.fixed || true }), more c .value)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    refine Hyb.avg_mono _ fun y => (go (h.next (h.sound.told e).2 (more_h4 nofun)) ?_ (m.set rfl (fun _ u => ?_) nofun fun _ => .inr) (.same rfl)).trans_eq
      (by rw [lowered, ← low_set]; rfl)
    · refine t.keep nofun (fun k' n => ?_) (by simp [Held.Holds, e])
      obtain rfl : k = k' := by simpa using n
      exact t.held τ k (.inl e)
    · obtain rfl : k = _ := by simpa using u
      exact .inl e
  · by_cases e : ∃ k, s.t.stage τ = .told k
    swap
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed fun k n => e (low_told n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.same rfl)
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
      (m.set (pointing_lock held).1 nofun nofun fun _ c => (pointing_lock held).2.elim (fun a => .inr (a ▸ c)) fun a => List.mem_cons.1 (a.2 ▸ c))
      ⟨⟨(pointing_lock held).1, fun τ _ => congrFun (pointing_lock held).1 τ⟩, (pointing_lock held).2.imp_right fun ⟨o, a⟩ =>
        ⟨_, _, _, _, k, rfl, e, update_self .., fun j => ?_, a, (m.1 _ k (.inr e)).moved (pointing_lock held).1⟩⟩
    exact (holds_iff (S := S) (κ := { κ with table := added κ.table s.e }) (fits.base.each 0).unit ex' j l' ok.2.1 ok.2.2).2 o
  · by_cases ok : ∃ e, s.t.Tests τ j e
    swap
    · rw [serve_untested (not_exists.1 ok), serve_untested fun e n => ok (tests_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.same rfl)
    obtain ⟨e, ok⟩ := ok
    have low := first_least ⟨j, ok.2.1⟩
    by_cases least : IsLeast (e.hon : Set Party) j
    · obtain rfl := least.unique low
      rw [val_verdict _ x ok least, val_verdict _ x (low_tests ok) least]
      refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_marked ..).trans
        (box_test C g _ x (congrArg (Option.map _) ok.1) (decide_eq_false ok.2.2) _ _))).symm)
      refine (go (h.next (h.sound.clear ..) rfl) (t.clear ok.1 _ _) m (.same rfl)).trans_eq ?_
      rw [lowered, ← low_clear, ← entries_clear ok.1]
      by_cases pass : Accepted #e.set (fun i => x i) (e.tk (e.hon.min.getD 0))
      · rw [if_pos pass, if_pos (show (Held.entry zs s.t.tested τ e).Passes x from pass)]; rfl
      · rw [if_neg pass, if_neg (show ¬ (Held.entry zs s.t.tested τ e).Passes x from pass)]; rfl
    · have ne : j ≠ first e.hon := fun n => least (n ▸ low)
      rw [serve_other x ok least, serve_other x (low_tests ok) least, val_pure, val_pure,
        show (lowCrew e).tk j = e.tk j from update_of_ne ne ..]
      refine (go (h.next (h.sound.mark _) rfl) (t.mark ok.1 _) m (.same rfl)).trans_eq ?_
      rw [entries_mark ok.1 ne]; rfl
  · by_cases e : ∃ k z, s.t.Responds τ k z
    swap
    · rw [serve_silent fun k z n => e ⟨k, z, n⟩, serve_silent fun k z n => e (responds_low n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (.same rfl)
    obtain ⟨k, z, e⟩ := e
    have ok := (h.sound.kept τ k e.1).2
    have t' : Linked R κ zs (s.t.set τ .over) u := t.keep nofun nofun (by simp [Held.Holds])
    have m' : Named g κ (s.t.set τ .over) n := m.set rfl nofun nofun fun _ => .inr
    rw [val_respond _ (low_responds e), (t.kept τ k e.1).2, show (lowTries R κ zs s.t).set τ .over = _ from low_set .over]
    by_cases n : k.x.exact
    · rw [val_respond _ e]
      refine ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_
        ((congrArg (Hop.val _ _ · _) (if_pos n)).trans (val_pure ..)).symm)
      rw [weights_away ((fits.base.each _).few.trans_le ok.1.2), one_smul, ← modq_scale]
      exact go (h.next h.sound.over rfl) t' m' (.same rfl)
    · rw [asks_respond H _ g fits ex' cap h.sound e n]
      refine ((answer_ideal fits (NeZero.ne _) (fits_rest fits ex' ok).2.2 _).z (card_pos.2 ((fits.base.each _).nonempty ok.1)) k.y.1 fun y =>
        F (some y, (κ, { s with t := s.t.set τ .over, fixed := s.fixed || true }), more c .response)).trans_le
        (le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (if_neg n)).trans ((val_map ..).trans (val_sample ..))).symm)
      exact Hyb.avg_mono _ fun y => go (h.next (h.sound.responded e.1).2 (more_h4 nofun)) t' m' (.same rfl)
end Graupel.Turns.Keys.Strong.Tokens.Known
