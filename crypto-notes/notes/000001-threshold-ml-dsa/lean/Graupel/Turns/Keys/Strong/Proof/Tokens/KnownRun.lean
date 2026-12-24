import Graupel.Turns.Keys.Strong.Proof.Tokens.KnownStep
import Graupel.Turns.Whole.Proof.Pass.Known
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the layer guard lists each attempt whose lock opens below -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Known
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (length_muOf)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Up (avg_under host_on fin_on fix_comp)
open Graupel.Proof.Two Graupel.Proof.Two.Up.Tokens Graupel.Proof.Two.Up.Tokens.Held
open Graupel.LastMessage (Does)
open Graupel.Release (Stays shown sidePart side_eq)
open Graupel.Release.Marks (Points given against)
open Graupel.Turns.Whole.Pass (Mirror sum_moves asksPart asks_eq)
open Graupel.Turns.Whole.Pass.Below (Changed val_mapped both_pure both_bared)
open scoped ENNReal
variable {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Offsets.Cell 128 → S.Share × Values)

/-! ## The two games -/
variable (C) in
abbrev sums := flooded C R H (SumRequest.ideal (2 ^ C.bits)) g given
theorem sums_reads (z r off u F) : avg ((sums C R H g).host (.sum (.ora z) r off) u) F = F (g z, u) := by
  obtain ⟨⟨κ, e, b, n, t⟩, c⟩ := u
  refine (flooded_host ..).trans ((val_sum ..).trans ((val_ora (Up.Held.reads_up R.most g H _) ..).trans ?_))
  cases b <;> rfl
theorem signer_reads (z r off u F) : avg ((signer C R H g).host (.sum (.ora z) r off) u) F = F (g z, u) := by
  obtain ⟨⟨T, e, b, n, t⟩, c⟩ := u
  refine (signer_host ..).trans ((val_sum ..).trans ((val_ora (reads_marked C g) ..).trans ?_))
  cases b <;> rfl
theorem sums_stay : Stays (sums C R H g) fun s => ¬ R.Exact s.1.1 ∨ Long R s.1.1 s.1.2 := Whole.Pass.Below.sums_stay R H g
theorem sums_change (x κ s c) : ∀ r ∈ ((sums C R H g).host x ((κ, s), c)).support, Changed R g κ.table s r.2.1.2 x r.1 :=
  Whole.Pass.Below.sums_change R H g x κ s c

/-! ## The points that guard holds -/
section
variable {R g} {κ : Proof.Up.Keys E} {Y : Type} {γ : Seen S} {s s' : Held.State S Y}
theorem freed_sub (γ : Seen S) (x y) : γ.freed ⊆ (γ.next g R κ x y).freed := by
  have same := List.Subset.refl γ.freed
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> try exact same
  all_goals cases y <;> try exact same
  · simp only [Seen.next]; cases γ.blocks[x.no]? <;> cases x.m <;> exact same
  · simp only [Seen.next]; cases γ.live τ
    · exact same
    · simp only [Option.elim]; split_ifs; exacts [List.subset_cons_self .., same]
/-- The layer guard holds the points p at the attempts that wait for their locks. -/
def Pins (γ : Seen S) (s : Held.State S Y) (p : Sign.Name → Option Bytes) : Prop :=
  ∀ τ h, s.t.stage τ = .picked h ∨ s.t.stage τ = .told h → γ.point τ = p τ
theorem Pins.next {p} (u : Pins γ s p) (m : Mirror g κ γ.plain s) {x r n off y} (v : Whole.Pass.Moved g R κ.table s s' (.sum x r n) y) :
    Pins (γ.next g R κ (.sum x r n) y) s' (pointsAfter (S := S) g κ p (.sum x r off) y) := by
  have calm (e : s'.t.stage = s.t.stage) : Pins γ s' p := fun τ k a => u τ k (e ▸ a)
  have set {τ w} (t : s'.t = s.t.set τ w) (old : ∀ k, w = .picked k ∨ w = .told k → s.t.stage τ = .picked k ∨ s.t.stage τ = .told k) :
      Pins γ s' p := fun τ' k a => by
    rw [t] at a
    by_cases c : τ' = τ
    · subst c; exact u _ k (old k (by simpa only [Up.Tokens.Tries.set, update_self] using a))
    · exact u _ k (by simpa only [Up.Tokens.Tries.set, update_of_ne c] using a)
  rcases x with z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ
  · exact calm v.2.2
  all_goals rcases y with _ | y; · exact calm v.2.2
  · exact calm (by rw [v.2]; rfl)
  · obtain ⟨-, -, α, w, f, tk, found, t⟩ := v
    intro τ k a
    have found' : γ.blocks[x.no]? = some α := (congrArg (·[x.no]?) m.blocks).trans found
    simp only [Seen.next, pointsAfter, found', Option.elim]
    by_cases c : τ = x.τ
    · cases msg : x.m with
      | none => simp [c, t, Up.Tokens.Tries.after, Up.Tokens.Moment.pick, msg] at a
      | some _ => simp only [c, update_self]
    · have := u τ k (by simpa only [t, Up.Tokens.Tries.after, update_of_ne c] using a)
      cases x.m <;> simpa only [update_of_ne c] using this
  · obtain ⟨-, k, was, t⟩ := v
    exact set t fun k' a => by obtain rfl : k = k' := by simpa using a
                               exact .inl was
  · obtain ⟨-, k, -, t⟩ := v
    have a := set t nofun
    simp only [Seen.next]
    cases γ.live τ
    · exact a
    · simp only [Option.elim]; split_ifs <;> exact a
  · exact calm v.2.2
  · exact set v.2 nofun
/-- A lock that opens below is listed by guard, with its point. -/
theorem grown_le (m : Mirror g κ γ.plain s) {x r off name y} (v : Whole.Pass.Moved g R κ.table s s' (.sum x r name) y) {n n'}
    (w : Grown g κ (.sum x r off) y s s' n n') (pins : Pins γ s n.point) (sub : Release.Marks.Listed γ.freed n) :
    Release.Marks.Listed (γ.next g R κ (.sum x r name) y).freed n' := by
  obtain ⟨⟨now, same⟩, w | ⟨τ, l', _, _, k, e, told, ended, holds, w, z, point⟩⟩ := w
  · exact sub.next (freed_sub γ _ _) same w
  cases e
  rcases y with _ | y
  · rw [v.2.2, told] at ended; cases ended
  rw [Seen.next, show γ.live τ = _ from m.live τ k (.inr told), Option.elim,
    if_pos (show γ.Frees R κ _ l' from fun j _ => (show γ.e = s.e from m.e) ▸ holds j)]
  intro τ' u
  rcases List.mem_cons.1 (w ▸ u) with rfl | u
  · rw [pins _ k (.inr told), ← show n'.point = n.point from now, point]
    exact ⟨_, z, List.mem_cons_self, length_muOf .., rfl⟩
  · obtain ⟨mu, w, a, b, p⟩ := sub τ' u
    exact ⟨mu, w, List.mem_cons_of_mem _ a, b, (same τ' u).trans p⟩
end

/-! ## One request -/
variable {κ : Proof.Up.Keys E}
variable (C κ) in
/-- The states of both games, below the layer toHeld, and the state γ of guard. -/
def Joined (γ : Seen S) (a : (sums C R H g).σ) (b : (signer C R H g).σ) : Prop := ∃ s c u zs n, a = ((κ, s), c) ∧
  b = ((κ.table, lowered R κ zs s), ((κ.k, E.key κ.x), (u, ()), Held.entries zs s.t), n) ∧ Good C R κ s c ∧ Linked R κ zs s.t u ∧
  Named g κ s.t n ∧ Mirror g κ γ.plain s ∧ Pins γ s n.point ∧ Release.Marks.Listed γ.freed n
variable {R g} (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk)
include fits cap ex pk
/-- One request, after which guard has the state γ'. -/
theorem call_le {γ a b} (l : Joined C R H g κ γ a b) (y : Held.Call S) (γ' : y.Reply → Seen S)
    (follows : ∀ r (s s' : Held.State S (Vec 5 Fq)), Mirror g κ γ.plain s → Changed R g κ.table s s' y r → Mirror g κ (γ' r).plain s' ∧
      ∀ n n', Grown g κ y r s s' n n' → Pins γ s n.point → Release.Marks.Listed γ.freed n →
        Pins (γ' r) s' (pointsAfter g κ n.point y r) ∧ Release.Marks.Listed (γ' r).freed n') (G G')
    (go : ∀ r a b, Joined C R H g κ (γ' r) a b → G (r, a) ≤ G' (r, b)) (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host y a) G ≤ avg ((signer C R H g).host y b) G' := by
  obtain ⟨s, c, u, zs, n, rfl, rfl, good, tied, named, m, pins, sub⟩ := l
  refine (avg_le_avg (F' := fun r => if Changed R g κ.table s r.2.1.2 y r.1 then G r else 0) fun r a =>
    (if_pos (sums_change R H g y κ s c r a)).ge).trans (flooded_step H given fits cap ex pk y good tied named _ G'
      (fun a b c d => ?_) fun r a d => by split_ifs; exacts [zero r a d, rfl])
  split_ifs with e
  swap; · exact zero_le
  have := (follows _ _ _ m e).2 _ _ d pins sub
  exact go _ _ _ ⟨_, _, _, _, _, rfl, rfl, a, b, c, (follows _ _ _ m e).1, d.1.1 ▸ this.1, this.2⟩
theorem guarded_step {γ a b} (l : Joined C R H g κ γ a b) (x : Ask S) (d : Bare S) (F F')
    (go : ∀ r d a b, Joined C R H g κ (γ.next g R κ x r) a b → F (r, d, a) ≤ F' (r, d, b))
    (zero : ∀ r d a, Long R a.1.1 a.1.2 → F (r, d, a) = 0) :
    avg (((sums C R H g).under (Up.Tokens.Held.toHeld R _) h).host x (d, a)) F ≤
      avg (((signer C R H g).under (Up.Tokens.Held.toHeld R _) h).host x (d, b)) F' := by
  have pass (x : Up.Tokens.Sums.Call) (r name)
      (F : x.Reply E × Bare S × (sums C R H g).σ → ℝ≥0∞) (F' : x.Reply E × Bare S × (signer C R H g).σ → ℝ≥0∞)
      (go : ∀ y d a b, Joined C R H g κ (γ.next g R κ (.sum x r name) y) a b → F (y, d, a) ≤ F' (y, d, b))
      (zero : ∀ y d a, Long R a.1.1 a.1.2 → F (y, d, a) = 0) (off) :
      val (Up.beside h (sums C R H g).host) (fun y t => F (y.1, y.2, t)) ((·, d) <$> Held.asked (.sum x r off)) a ≤
      val (Up.beside h (signer C R H g).host) (fun y t => F' (y.1, y.2, t)) ((·, d) <$> Held.asked (.sum x r off)) b := by
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact call_le H fits cap ex pk l (.sum x r off) (γ.next g R κ (.sum x r name)) (fun _ _ _ m v =>
      ⟨mirror_next m (v name), fun _ _ w u sub => ⟨u.next m (v name), grown_le m (v name) w u sub⟩⟩) _ _ (go · d) (zero · d)
  have calm {y : Held.Call S} (no : ∀ x r off, y ≠ .sum x r off) {r} {s s' : Held.State S (Vec 5 Fq)} {n n'}
      (w : Grown g κ y r s s' n n') : n'.freed = n.freed := w.2.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => no _ _ _ e
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;>
    refine (Whole.Pass.Below.held_host ..).trans_le (le_of_le_of_eq ?_ (Whole.Pass.Below.held_host ..).symm) <;> simp only [relaying, guarded]
  case add =>
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine call_le H fits cap ex pk l (.add e) (γ.next g R κ (.add e)) (fun r s s' m v => ⟨mirror_next m v, fun _ _ w u sub =>
      ⟨?_, sub.next (freed_sub γ (.add e) _) w.1.2 (calm (fun _ _ _ e => by cases e) w)⟩⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a
    simp only [Changed, Whole.Pass.Moved, Held.State.add] at v
    split_ifs at v <;> cases v <;> exact u
  case sum.moment =>
    split_ifs
    exacts [pass (.moment x) r name F F' go zero _, both_pure (go none d _ _ l)]
  case hand =>
    split_ifs
    · exact both_pure (go none d _ _ l)
    · exact both_bared R fun _ => both_pure (go _ _ _ _ l)
  case list =>
    split_ifs
    swap; · exact both_pure (go none d _ _ l)
    refine both_bared R ?_
    rintro ⟨_ | ⟨k, i, v⟩, d'⟩
    · exact both_pure (go none _ _ _ l)
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
    cases d.y k
    swap; · exact both_pure (go _ _ _ _ l)
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact call_le H fits cap ex pk l (.list ρ) (fun _ => γ) (fun _ _ _ m v => ⟨⟨v.1 ▸ m.e, v.2 ▸ m.blocks, v.2 ▸ m.live⟩, fun _ _ w u sub =>
      ⟨fun τ k a => u τ k (v.2 ▸ a), sub.next (List.Subset.refl _) w.1.2 (calm (fun _ _ _ e => by cases e) w)⟩⟩) _ _
      (fun _ a b => go _ _ a b) fun _ a => zero _ _ a
  case token =>
    rw [val_map, val_map, val_sample, val_sample]
    exact avg_le_avg fun _ _ => go _ d _ _ l
  exacts [pass (.ora z) r name F F' go zero _, pass (.more x) r name F F' go zero _, pass (.tell τ) r name F F' go zero _,
    pass (.close τ l') r name F F' go zero _, pass (.verdict τ j x) r name F F' go zero _, pass (.respond τ) r name F F' go zero _]
omit fits cap ex pk

/-! ## The games with all layers -/
variable (C R g κ)
def left := ((shown (sums C R H g) (·.1.1)).under (Release.passing (Up.Tokens.Held.toHeld R _) _) h).under (guard₀ R) fun e => e.elim
def right := (signer C R H g).under (Up.Tokens.Held.toHeld R _) h
theorem left_host (x γ t F) : avg ((left C R H g h).host x ((κ, γ), t)) F =
    avg (((sums C R H g).under (Up.Tokens.Held.toHeld R _) h).host x t) fun r => F (r.1, (κ, γ.next g R κ x r.1), r.2) :=
  (avg_under ..).trans ((val_map ..).trans (val_guarding g R κ ((sums C R H g).under (Up.Tokens.Held.toHeld R _) h).host
    (fun _ _ _ => (Whole.Pass.Below.held_host ..).trans ((val_mapped ..).trans (sums_reads ..))) ..))
theorem left_fin (o γ d s c) : (left C R H g h).fin o ((κ, γ), d, (κ, s), c) = avg (fixed g (against γ.freed o κ.table.pk []))
    fun b => PMF.pure (b && decide (R.Short κ (added κ.table s.e) ∧ R.Exact κ)) true :=
  (val_pure ..).trans ((val_pure ..).trans (flooded_fin ..))
theorem right_fin (o d s k u n) : (right C R H g h).fin o (d, s, (k, u), n) = fixed g (n.beaten (Up.hashing call) k.1.pk o) true :=
  (val_pure ..).trans ((val_pure ..).trans (fin_on ..))
theorem left_stays : Stays (left C R H g h) fun s => ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2 :=
  (Stays.under (M := shown (sums C R H g) (·.1.1)) (sums_stay R H g) (Release.passing (Up.Tokens.Held.toHeld R _) _) h).under (guard₀ R) _
theorem left_lost (o) (s : (left C R H g h).σ) (d : ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2) : (left C R H g h).fin o s = 0 := by
  obtain ⟨γ, b, ⟨κ, s⟩, c⟩ := s
  refine (val_pure ..).trans ((val_pure ..).trans ((flooded_fin ..).trans ?_))
  rcases d with d | d
  exacts [by simp [show ¬ R.Exact κ from d, avg], by simp [d.2, avg]]
def leftPart : Up.Part ((guard₀ R).comp ((Release.passing (Up.Tokens.Held.toHeld R _) (Proof.Up.Keys E)).comp
    ((Whole.Pass.asks R C H given).comp (floods (Sign.Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))))))
    (laws (Sign.Top.dist E) (Held.cells S)) :=
  have : IsEmpty (guard₀ R).Z := inferInstanceAs (IsEmpty Empty)
  (sidePart (asksPart R C H _ given) _).bare _
def rightPart : Up.Part ((Up.Tokens.Held.toHeld R _).comp ((Up.Tokens.Held.toSign R C H Sign.Output).comp (tokens₀ C E)))
    (laws (Sign.Top.dist E) (Held.cells S)) :=
  have : IsEmpty (Up.Tokens.Held.toSign R C H Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  sidePart ((Up.Part.self (tokens₀ C E)).bare _) _
theorem left_eq (t) : Game.fix _ ((leftPart C R H).pull t) = left C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans ((congrArg _ (funext fun e => e.elim)).trans (congrArg (Up.Fix.under · (guard₀ R) fun e => e.elim)
    ((side_eq ..).trans (congrArg (Up.Fix.under · (Release.passing (Up.Tokens.Held.toHeld R _) (Proof.Up.Keys E)) fun z => t (.inr z))
      (asks_eq R C H _ given fun z => t (.inl z))))))
theorem right_eq (t) : Game.fix _ ((rightPart C R H).pull t) = right C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans (congrArg (Up.Fix.under · (Up.Tokens.Held.toHeld R _) _) ((fix_comp ..).trans (congrArg _ (funext fun e => e.elim))))
end Graupel.Turns.Keys.Strong.Tokens.Known
