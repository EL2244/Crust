import Graupel.Proof.RangeWitBase
import Graupel.Proof.Release.KnownStep
import Graupel.Proof.Strong.Release.Guard
import Graupel.Proof.Strong.Release.SignBase
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: one request on smudged sums, against the ideal signer with the record of picked points -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Sums (Tied Inside armed held_cases more val_masks summed_wide rest_pos places_mono heldOf opened)
open Graupel.Proof.Two.Up.Sums (boxed box_more box_moment box_lock)
open scoped ENNReal
variable {E : Two.Sign.Engine} (C : Caps) {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)

/-- The ideal signer with its record, at the table g. -/
def marking : (y : Sign.Call Sign.Top Sign.Batch ⊕ Empty) → Inside E × Points → PMF (Two (Sign.Reply E) Nothing y × Inside E × Points) :=
  Up.beside (V := Nothing) (fun e => e.elim) ((sign C E).fix g).host
theorem reads_marked : Up.Reads g (marking C g) fun z => below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
theorem val_marked (x fin) (s : Inside E) (n : Points) : val (marking C g) fin (below x) (s, n) =
    val (boxed C g) (fun r w => fin r (w, n.next s.1.1.pk.A s.2.1 w.2.1 x r)) (below x) s :=
  (val_call (marking C g) (Sum.inl x) _ _).trans ((congrArg (avg · _) ((host_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans
    ((val_call (boxed C g) (Sum.inl x) (fun r w => fin r (w, n.next s.1.1.pk.A s.2.1 w.2.1 x r)) s).trans (congrArg (avg · _) (host_on ..))).symm))
/-- The layer toSign of the first claim, over the signer with its record. -/
def layer := ((sign C E).fix g).under (Reductions.toSign R C H Sign.Output) fun e => e.elim
theorem layer_host (x T s u F) : avg ((layer C R H g).host x ((T, s), u)) F = val (marking C g) (fun r u => F (r.1, (T, r.2), u))
    (serve R C H T (fun T r => calling (R.at r) T) (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s)
    u := (avg_under ..).trans (val_map ..)
variable {C} (κ : Proof.Up.Keys E) {Y : Type}
/-- The record holds a point for the attempt τ, which begins with μ. -/
def Pointed (n : Points) (τ : Sign.Name) (mu : Bytes) : Prop := ∃ w, n.point τ = some (mu ++ w1Encode w)
/-- The record holds the point of each attempt that waits for step W3, and it lists no new attempt. -/
def Named (t : Up.Tries Y) (n : Points) : Prop := (∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h →
  Pointed n τ (muOf (hashOf g) κ.table.pk (h.x.m.getD []))) ∧ ∀ τ ∈ n.freed, t.stage τ ≠ .new
/-- The points p after the call x with its reply. -/
def pointsAfter (p : Sign.Name → Option Bytes) : (x : Held.Call S) → x.Reply → Sign.Name → Option Bytes
  | .sum (.moment y) .., some w => update p y.τ (spotAt g κ.table y w)
  | _, _ => p
/-- The list grows only at a close with a true value, on which the ciphertexts of all parties hold that value and accept.
The points of listed attempts stay. -/
def Grown (x : Held.Call S) (y : x.Reply) (s s' : Held.State S Y) (n n' : Points) : Prop :=
  (n'.point = pointsAfter g κ n.point x y ∧ ∀ τ ∈ n.freed, n'.point τ = n.point τ) ∧
  (n'.freed = n.freed ∨ ∃ τ l' r off h, x = .sum (.close τ l') r off ∧ (s.t.stage τ).live = some h ∧ s'.t.stage τ = .over ∧
    l' = (armed κ h.α h.x.k h.c).v ∧ (∀ j, Holds S κ (added κ.table s.e) j (S.eval (added κ.table s.e) h.α) h.x.k h.c l') ∧
    n'.freed = τ :: n.freed ∧ Pointed n' τ (muOf (hashOf g) κ.table.pk (h.x.m.getD [])))
variable {g κ R} {t : Up.Tries Y} {n : Points}
theorem Pointed.moved {n' : Points} {τ mu} (h : Pointed n τ mu) (e : n'.point = n.point) : Pointed n' τ mu :=
  h.imp fun _ => (congrFun e τ).trans
theorem Grown.same {x : Held.Call S} {y} {s s' : Held.State S Y} (e : n.point = pointsAfter g κ n.point x y) :
    Grown g κ x y s s' n n := ⟨⟨e, fun _ _ => rfl⟩, .inl rfl⟩
theorem Named.set (m : Named g κ t n) {τ v l} (old : ∀ h, v = .picked h ∨ v = .told h → t.stage τ = .picked h ∨ t.stage τ = .told h)
    (ne : v ≠ .new) (sub : ∀ τ' ∈ l, τ' = τ ∨ τ' ∈ n.freed) : Named g κ (t.set τ v) ⟨n.point, l⟩ := by
  refine ⟨fun τ' h e => ?_, fun τ' u => ?_⟩ <;> by_cases c : τ' = τ
  · subst c; exact m.1 _ h (old h (by simpa only [Up.Tries.set, update_self] using e))
  · exact m.1 _ h (by simpa only [Up.Tries.set, update_of_ne c] using e)
  · subst c; exact (update_self ..).trans_ne ne
  · exact (update_of_ne c ..).trans_ne (m.2 _ ((sub _ u).resolve_left c))
theorem Named.after (m : Named g κ t n) (pk : κ.k.pk = κ.table.pk) (u : Sign.Tries E.Block) {x : Up.Moment} (new : t.stage x.τ = .new)
    (e b d w v) (y : Pair) (z l) : let o : Sign.Open := ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, ⟨0, by decide⟩⟩
    let n' := n.used κ.k.pk.A u (opened g u κ.k.pk o (heldOf g κ.k o (E.generate (E.key κ.x) b) y)) (.moment o)
      (some (image κ.k.pk.A y, l))
    Named g κ (t.after g (added κ.table e) x b (image κ.table.A y, z)) n' ∧
      n'.point = update n.point x.τ (spotAt g κ.table x (image κ.table.A y)) ∧ ∀ τ ∈ n.freed, n'.point τ = n.point τ := by
  intro o n'
  have off (τ) (c : τ ∈ n.freed) : τ ≠ x.τ := fun a => m.2 τ c (a ▸ new)
  have at' : n'.point = update n.point x.τ (spotAt g κ.table x (image κ.table.A y)) := by
    refine congrArg (update n.point x.τ) ?_
    cases msg : x.m with
    | none => simp only [o, opened, heldOf, msg, update_self, Option.bind_none, Option.elim, spotAt]; rfl
    | some msg' =>
      simp only [spotAt, spotOf, o, opened, heldOf, msg, update_self, Option.bind_some, Option.elim,
        List.headD_cons, pk, Sign.keepOf, Sign.armOf, Sign.Open.rounded, Sign.Open.cells, show κ.table.pk.A = κ.table.A from rfl]
      generalize firstGood _ = j
      cases j <;> rfl
  refine ⟨⟨fun τ h a => ?_, fun τ c => (update_of_ne (off τ c) ..).trans_ne (m.2 τ c)⟩, at', fun τ c => update_of_ne (off τ c) ..⟩
  by_cases c : τ = x.τ
  swap
  · obtain ⟨w, p⟩ := m.1 _ h (by simpa only [Up.Tries.after, update_of_ne c] using a)
    exact ⟨w, (update_of_ne c ..).trans p⟩
  subst c
  simp only [Up.Tries.after, update_self, Up.Moment.pick] at a
  cases msg : x.m with
  | none => simp [msg] at a
  | some msg' =>
    simp only [msg, Option.bind_some, steerOf, show (added κ.table e).A = κ.table.A from rfl,
      show (added κ.table e).pk = κ.table.pk from rfl] at a
    simp only [Pointed, at', update_self, spotAt, spotOf, msg, Option.bind_some]
    generalize firstGood _ = j at a ⊢
    rcases j with _ | j
    · simp at a
    obtain rfl : _ = h := by simpa using a
    exact ⟨_, by simp only [msg, Option.getD_some]; rfl⟩
section
variable {β : Type} {A : Mat} {u u' : Sign.Tries β} {x : Sign.Close} {r : Option x.Value} {τ c a z}
theorem next_point : (n.next (Z := Sign.Top) (γ := Sign.Batch) (V := Top.Ans E) (ρ := Dig) A u u' (.use (.lock x)) r).point = n.point := by
  simp only [Points.next, Points.used]; split
  exacts [by split_ifs <;> rfl, rfl]
theorem next_lock (e : u.stage τ = .ready c a z) (hx : x.τ = τ) :
    let n' := n.next (Z := Sign.Top) (γ := Sign.Batch) (V := Top.Ans E) (ρ := Dig) A u u' (.use (.lock x)) r
    n'.freed = n.freed ∨ (x.l' = a.v ∧ a.accepts (rangeOf x.l')) ∧ n'.freed = τ :: n.freed := by
  subst hx
  simp only [Points.next, Points.used, e]; split_ifs with o
  exacts [.inr ⟨Release.released o, rfl⟩, .inl rfl]
theorem Named.closed (m : Named g κ t n) (e : u.stage τ = .ready c a z) (hx : x.τ = τ) : Named g κ (t.set τ .over)
    (n.next (Z := Sign.Top) (γ := Sign.Batch) (V := Top.Ans E) (ρ := Dig) A u u' (.use (.lock x)) r) :=
  have := m.set (τ := τ) (v := .over) nofun nofun fun _ c => (next_lock (E := E) (A := A) (u' := u') (r := r) e hx).elim
    (fun a => .inr (a ▸ c)) fun a => List.mem_cons.1 (a.2 ▸ c)
  ⟨fun τ h a => (this.1 τ h a).moved next_point, this.2⟩
end
theorem flooded_step {α : Type} (v : Up.Held.Ends E α) (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk)
    (x : Held.Call S) {s c u} (h : Good C R κ s c) (t : Tied κ (swapped (·.y.1) s.t) u) (m : Named g κ s.t n) (F F')
    (go : ∀ {r s' c u n'}, Good C R κ s' c → Tied κ (swapped (·.y.1) s'.t) u → Named g κ s'.t n' → Grown g κ x r s s' n n' →
      F (r, (κ, s'), c) ≤ F' (r, (κ.table, lowered κ s'), ((κ.k, E.key κ.x), u, ()), n'))
    (zero : ∀ r s', Long R s'.1.1 s'.1.2 → F (r, s') = 0) :
    avg ((flooded C R H (SumRequest.ideal (2 ^ C.bits)) g v).host x ((κ, s), c)) F ≤
      avg ((layer C R H g).host x ((κ.table, lowered κ s), ((κ.k, E.key κ.x), u, ()), n)) F' := by
  have fit := fitted; have small := Two.Up.Held.listed
  have rd := reads_up R.most g H (SumRequest.ideal (2 ^ C.bits))
  have rd' := reads_marked C g
  refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (layer_host ..).symm)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · rw [serve, serve, val_pure, val_pure]
    have a := h.add e
    unfold State.add at a ⊢
    by_cases n : ¬ s.fixed ∧ R.spare e
    · rw [if_pos n] at a; rw [if_pos n, if_pos (show ¬ (lowered κ s).fixed ∧ _ from n)]; exact go a t m (Grown.same rfl)
    · rw [if_neg n, if_neg (show ¬ (¬ (lowered κ s).fixed ∧ _) from n)]; exact go h t m (Grown.same rfl)
  swap
  · rw [serve, serve]
    by_cases ok : Held.Ranged ρ ∧ s.lists < H
    swap
    · rw [if_neg ok, if_neg (show ¬ (_ ∧ (lowered κ s).lists < H) from ok), val_pure, val_pure]; exact go h t m (Grown.same rfl)
    rw [if_pos ok, if_pos (show _ ∧ (lowered κ s).lists < H from ok)]
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    refine ((val_map ..).trans (val_listing g H _ (small E S R κ _ ρ ex short ok.1) (h.lists ▸ ok.2) _)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact (blinded_ideal _ fun y => F (some y, (κ, _), more c .reshare)).trans_le (Hyb.avg_mono _ fun y => go h.listed t m (Grown.same rfl))
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  dsimp only [lowered]
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩
  · rw [val_ora rd, val_ora rd']; exact go h.same t m (Grown.same rfl)
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more rd, val_more rd']
    by_cases room : s.t.blocks.length + x.nb < C.blocks
    swap
    · exact (if_neg room).trans_le ((go (h.next h.sound rfl) t m (Grown.same rfl)).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
      ((val_marked ..).trans (box_more C g (by rw [t.blocks, List.length_map]; exact room) _))).symm)
    refine Hyb.avg_mono _ fun d => go (h.next (h.sound.grown x d) rfl) ⟨?_, t.used, t.mus, t.new, t.held⟩ m (Grown.same rfl)
    simp only [swapped, Up.Tries.grown, List.map_append, List.map_ofFn, t.blocks]; rfl
  · by_cases a : ∃ b, Ready C (R.at r) (added κ.table s.e) x s.t b
    swap
    · rw [serve_refused (not_exists.1 a), serve_refused fun b e => a ⟨b, swapped_ready.1 e⟩, val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (Grown.same rfl)
    obtain ⟨b, a⟩ := a
    have pos := card_pos.2 ((fits.each r).nonempty a.2.2.2.2.1)
    have w := summed_wide pos
    let T := added κ.table s.e
    rw [asks_moment H _ g fits fit ex' cap h.sound a, val_moment rd' _ (swapped_ready.2 a)]
    refine (Up.Held.Ideal.x pos (answer_ideal fits (fits_x fits fit ex' a.2.2.2.2.1 a.2.2.2.2.2) _) fun y e => F (some (T.A.app y + e),
      (κ, { s with t := s.t.after g T x b (T.A.app y + e, y, r, off), fixed := s.fixed || true }), more c .nonce)).trans_le ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (dif_pos w)).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun k => le_of_le_of_eq ?_ ((val_map ..).trans
      ((val_marked ..).trans (box_moment C g (t.ready (swapped_ready.2 a) _ w _) _))).symm
    refine Hyb.avg_mono _ fun y => ?_
    have t' := ((retabled (T' := T) t).after (g := g) pk x b _ w (halves k) y).2
    rw [swapped_after (y := (modq y.1, r, off)) fun _ _ => rfl] at t'
    refine (go (r := some (image κ.table.A y)) (h.next (h.sound.after a _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)) (retabled t')
      (m.after pk u a.2.1 s.e b _ w (halves k) y _ none).1 ⟨(m.after pk u a.2.1 s.e b _ w (halves k) y (modq y.1, r, off) none).2,
        .inl rfl⟩).trans_eq ?_
    rw [show κ.k.pk.A = T.A from congrArg (·.A) pk, lowered, ← swapped_after fun o e => ?_]
    · rfl
    · rcases held_cases (κ := { κ with table := T }) (g := g) pk x b _ w (halves k) y with ⟨n, -⟩ | ⟨p, j, n, n'⟩
      · exact nomatch n.symm.trans e
      · obtain rfl := Option.some.inj (n.symm.trans e)
        exact congrArg (fun z : Option Sign.Held => (z.map (·.2.1.v), r, off)) n'
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    swap
    · rw [serve_untold (not_exists.1 e), serve_untold fun k n => e (swapped_picked n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (Grown.same rfl)
    obtain ⟨k, e⟩ := e
    have ok := (h.sound.kept τ k (.inl e)).2
    rw [asks_tell H _ g fits fit ex' cap h.sound e, val_tell (k := swap (lower κ) k) _ (congrArg (swapStage _) e)]
    refine (Up.Held.Ideal.told (card_pos.2 ((fits.each _).nonempty ok.1)) (answer_ideal fits (fits_rest fits fit ex' ok).1 _) fun y =>
      F (some y, (κ, { s with t := s.t.set τ (.told k), fixed := s.fixed || true }), more c .value)).trans_le
      (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    refine Hyb.avg_mono _ fun y => (go (h.next (h.sound.told e).2 (more_h4 nofun)) ?_ (m.set (fun _ u => ?_) nofun fun _ => .inr) (Grown.same rfl)).trans_eq (by rw [lowered, ← swapped_set]; rfl)
    · exact swapped_set (f := (·.y.1)) (.told k) ▸ t.told (congrArg (swapStage _) e)
    · obtain rfl : k = _ := by simpa using u
      exact .inl e
  · by_cases e : ∃ k, s.t.stage τ = .picked k ∨ s.t.stage τ = .told k
    swap
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed fun k n => e (swapped_live n), val_pure, val_pure]
      exact go (h.next h.sound rfl) t m (Grown.same rfl)
    obtain ⟨k, e⟩ := e
    obtain ⟨rfl, ok⟩ := h.sound.kept τ k e
    obtain ⟨j, held⟩ := t.held _ (Held.plain k) (e.imp (congrArg (swapStage _)) (congrArg (swapStage _)))
    have pos := card_pos.2 ((fits.each _).nonempty ok.1)
    have few : lockPlaces #k.x.set ≤ 64 * 256 := (places_mono (ok.1.card_le.trans (fits.each _).room.2)).trans (by decide)
    obtain ⟨-, f, f'⟩ := fits_rest fits fit ex' ok
    rw [asks_close H _ g fits fit ex' cap h.sound l' e, val_close (k := swap (lower κ) k) _ l'
      (e.imp (congrArg (swapStage _)) (congrArg (swapStage _)))]
    refine (close_law (S := R.at k.y.2.1) g (h := Held.plain k) pos (answer_ideal fits (f _ _) _) (answer_ideal fits f' _) fun y =>
      F (some y, (κ, { s with t := s.t.set k.x.τ .over, fixed := s.fixed || true }), more (more c .lock) .response)).trans_le ?_
    refine le_of_le_of_eq ?_ ((congrArg (Hop.val _ _ · _) (dif_pos ⟨pos, rest_pos pos, few⟩)).trans
      ((yields_mult (rd'.yields _ _) _ _ _ _).trans ((val_bind ..).trans (val_sample ..)))).symm
    refine Hyb.avg_mono _ fun sd => le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm
    refine Hyb.avg_mono _ fun w => le_of_le_of_eq ?_ ((val_bind ..).trans ((val_marked ..).trans (box_lock C g held _))).symm
    refine Hyb.avg_mono _ fun b => le_of_eq_of_le (congrArg (avg · _) (congrArg _ (funext fun π => ?_))) (Hyb.avg_mono _ fun y => ?_)
    · exact congrArg (fun x => (wrappedDraw _ _ (Lock.mask _ _ _ _ x + _)).map _) (Fin.ofNat_val_eq_self (π.castLE few))
    refine le_of_le_of_eq (Hyb.avg_mono _ fun z => ?_) ((val_bind ..).trans (val_sample ..)).symm
    refine le_of_le_of_eq ?_ (val_masks g rd' ..).symm
    refine le_of_le_of_eq ?_ (val_pure ..).symm
    rw [show (swapped (lower κ) s.t).set k.x.τ .over = _ from swapped_set .over]
    refine go (h.next (h.sound.closed e).2.2 ((more_h4 (k := .response) nofun).trans (more_h4 nofun)))
      (t.put t.blocks t.used t.mus (v := .over) (congrArg Up.Tries.stage (swapped_set (t := s.t) .over).symm) rfl nofun nofun)
      (m.closed held rfl) ⟨⟨next_point, fun τ _ => congrFun next_point τ⟩, (next_lock held rfl).imp_right fun ⟨o, a⟩ =>
        ⟨_, _, _, _, k, rfl, Up.Stage.live_iff.2 e, update_self .., o.1, fun j => ?_, a,
          (m.1 _ k e).moved next_point⟩⟩
    exact (holds_iff (S := S) (κ := { κ with table := added κ.table s.e }) (fits.each 0).unit ex' j l' ok.2.1 ok.2.2).2 o
end Graupel.Release.Marks
