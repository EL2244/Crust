import Graupel.Proof.OneMore.LowSift
import Graupel.Proof.Release.Known
import Graupel.Proof.Strong.Release.Guard
import Graupel.Proof.Strong.Release.KnownStep
import Graupel.Proof.Strong.Release.Upward
open Common.Hop Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: a lock that opens at the ideal signer belongs to an attempt that the layer guard lists -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Sums (Tied tableOf)
open Graupel.LastMessage (Does)
open scoped ENNReal
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Proof.Hops.Core (muOf length_muOf)
open Graupel.OneMore (unpack High)
variable {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Offsets.Cell 128 → S.Share × Values) {σ δ : Type}

/-! ## The last step -/
/-- Each attempt that the record lists is in the list l, with its μ and its point. -/
def Listed (l : List Done) (n : Points) : Prop :=
  ∀ τ ∈ n.freed, ∃ mu w, (mu, τ, mu ++ w1Encode w) ∈ l ∧ mu.length = 64 ∧ n.point τ = some (mu ++ w1Encode w)
variable {g} in
theorem Listed.beaten {l n pk f} (h : Listed l n) (sound : Sound (hashOf g) pk (some f))
    (out : Outruns l (muOf (hashOf g) pk f.1) (unpack f.2.ct)) : n.Beaten (hashOf g) pk (some f) := by
  have named {w : High} (u : n.Spent (muOf (hashOf g) pk f.1 ++ w1Encode w)) : ∃ τ,
      (muOf (hashOf g) pk f.1, τ, muOf (hashOf g) pk f.1 ++ w1Encode w) ∈ l ∧
      n.point τ = some (muOf (hashOf g) pk f.1 ++ w1Encode w) := by
    obtain ⟨τ, a, b⟩ := u
    obtain ⟨mu, w', p, q, r⟩ := h τ a
    have e := Option.some.inj (r.symm.trans b)
    rw [e, (List.append_inj e (q.trans (length_muOf ..).symm)).1] at p
    exact ⟨τ, p, b⟩
  obtain ⟨e, he, free⟩ : ∃ e ∈ unpack f.2.ct, ¬ n.Spent (muOf (hashOf g) pk f.1 ++ w1Encode e.1) := by
    by_contra! all
    rcases out with ⟨e, he, new⟩ | few
    · exact let ⟨τ, a, _⟩ := named (all e he); new τ a
    have pick (w : High) (m : w ∈ (unpack f.2.ct).map (·.1)) : ∃ τ, (∃ c, (muOf (hashOf g) pk f.1, τ, c) ∈ l) ∧
        n.point τ = some (muOf (hashOf g) pk f.1 ++ w1Encode w) := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
      obtain ⟨τ, a, b⟩ := named (all e he)
      exact ⟨τ, ⟨_, a⟩, b⟩
    choose! name a b using pick
    have := Set.ncard_le_ncard_of_injOn (s := ((unpack f.2.ct).map (·.1)).toFinset)
      (t := {τ | ∃ c, (muOf (hashOf g) pk f.1, τ, c) ∈ l}) name
      (fun w m => a w (List.mem_toFinset.1 m)) (fun w m w' m' e => encodings.2.1 (List.append_cancel_left (Option.some.inj
        ((b w (List.mem_toFinset.1 m)).symm.trans (e ▸ b w' (List.mem_toFinset.1 m')))))) (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (sound f rfl).2, List.length_map] at this
    exact absurd few (not_lt.2 this)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : High × Sig =>
    decide (¬ n.Spent (muOf (hashOf g) pk f.1 ++ w1Encode e.1) ∧ weight e.2.h ≤ 55))).2
    ⟨e, he, decide_eq_true ⟨free, ((sound f rfl).1 e he).2.1⟩⟩)
  obtain ⟨v, -, w⟩ := (sound f rfl).1 d (List.mem_of_find?_eq_some hd)
  have found := List.find?_some hd
  exact ⟨(f.1, d.2), congrArg (Option.map fun e : High × Sig => (f.1, e.2)) hd, v, w ▸ (of_decide_eq_true found).1⟩

/-! ## The two games -/
variable (C) in
abbrev sums := flooded C R H (SumRequest.ideal (2 ^ C.bits)) g given
variable (C) in
def signer := ((sign C E).fix g).under (toSign R C H Sign.Output) fun e => e.elim
theorem sums_reads (z r off u F) : avg ((sums C R H g).host (.sum (.ora z) r off) u) F = F (g z, u) := by
  obtain ⟨⟨κ, e, b, n, t⟩, c⟩ := u
  refine (flooded_host ..).trans ((val_sum ..).trans ((val_ora (reads_up R.most g H _) ..).trans ?_))
  cases b <;> rfl
theorem signer_reads (z r off u F) : avg ((signer C R H g).host (.sum (.ora z) r off) u) F = F (g z, u) := by
  obtain ⟨⟨T, e, b, n, t⟩, c⟩ := u
  refine (layer_host ..).trans ((val_sum ..).trans ((val_ora (reads_marked C g) ..).trans ?_))
  cases b <;> rfl
theorem sums_stay : Stays (sums C R H g) fun s => ¬ R.Exact s.1.1 ∨ Long R s.1.1 s.1.2 := by
  rintro x ⟨⟨κ, s⟩, c⟩ F (d | d) zero
  · exact (flooded_host ..).trans (val_zero (leaves_true _) (fun y c _ => zero y.1 ((κ, y.2), c) (.inl d)) _)
  · exact (flooded_host ..).trans (val_zero (serve_fixed R H _ _ x d.1) (fun y _ u => zero _ _ (.inr ⟨u.2, u.1 ▸ d.2⟩)) _)
theorem sums_change (x κ s c) : ∀ r ∈ ((sums C R H g).host x ((κ, s), c)).support, Changed R g κ.table s r.2.1.2 x r.1 := by
  let ok : (y : (Sign.Top ⊕ SumRequest tableSampler) ⊕ Empty) → Two (SmudgeReply tableSampler (Top.Ans E)) Nothing y → Prop
    | .inl (.inl z), o => o = g z
    | _, _ => True
  have d : Does ok (fun _ => True) (fun y => Changed R g κ.table s y.2 x y.1)
      (serve R C H κ.table (asking R κ) (fun T ρ => Held.listing ((R.weights T ρ).at (S.whole κ))) x s) := by
    rcases x with e | ⟨x, r, off⟩ | ρ
    · exact rfl
    · have up (δ : Type) (P : δ → Prop) (z) : Sign.Yields (Does ok (fun _ => True) P) (Up.Sums.up z) (g z) :=
        fun k => propext ⟨fun u => u.2 _ rfl, fun u => ⟨trivial, fun _ e => e ▸ u⟩⟩
      refine (sum_moves (c := asking R κ (added κ.table s.e)) C κ.table s.e (fun _ _ => up) s x r off 0).mono fun y u n => ?_
      rcases x with _ | _ | _ | _ | _ <;> first | exact u | (obtain ⟨_ | _, _⟩ := y <;> exact u)
    · rw [serve]; split_ifs
      exacts [.over (Two.Whole.Wide.Ground.does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  intro r m
  obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine Does.support (h := flooding R.most g H _) ?_ (d.map (P' := fun y => Changed R g κ.table s y.2.2 x y.1) fun _ u => u) c u mu
  rintro ((z | y) | e) l r m <;> try trivial
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ((congrArg (r ∈ PMF.support ·) (host_on (Top.dist E) _ _ _ g (Sum.inl z) l)).mp m); rfl
variable {R g} {κ : Proof.Up.Keys E}
theorem reported_eq {γ : Seen S} {s : Held.State S (Vec 5 Fq)} (m : Mirror γ s) (τ l') :
    γ.reported R κ τ l' = reported R (κ.table, lowered κ s) τ l' := by
  simp only [Seen.reported, reported, m.live, m.e, lowered, swapped]
  cases s.t.stage τ <;> rfl
theorem freed_sub (γ : Seen S) (x y) : γ.freed ⊆ (γ.next g R κ x y).freed := by
  have same := List.Subset.refl γ.freed
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, n⟩ | q | ⟨p, ρ⟩ <;> try exact same
  all_goals cases y <;> try exact same
  · simp only [Seen.next]; cases γ.blocks[x.no]? <;> cases x.m <;> exact same
  · simp only [Seen.next]; cases γ.live τ
    · exact same
    · simp only [Option.elim]; split_ifs; exacts [List.subset_cons_self .., same]
theorem Listed.next {l l' n n'} (h : Listed l n) (sub : l ⊆ l') (same : ∀ τ ∈ n.freed, n'.point τ = n.point τ)
    (e : n'.freed = n.freed) : Listed l' n' := fun τ m =>
  let ⟨mu, w, a, b, p⟩ := h τ (e ▸ m); ⟨mu, w, sub a, b, (same τ (e ▸ m)).trans p⟩
/-- The layer guard holds the points p at the attempts that wait for step W3. -/
def Pins (γ : Seen S) (p : Sign.Name → Option Bytes) : Prop := ∀ τ, (γ.live τ).isSome → γ.point τ = p τ
theorem Pins.next {γ : Seen S} {p} (h : Pins γ p) {Y} {s s' : Held.State S Y} (m : Mirror γ s) {x r n off y}
    (v : Moved g R κ.table s s' (.sum x r n) y) :
    Pins (γ.next g R κ (.sum x r n) y) (pointsAfter (S := S) g κ p (.sum x r off) y) := by
  rcases x with z | x | x | τ | ⟨τ, l'⟩ <;> try exact h
  all_goals rcases y with _ | y <;> try exact h
  · obtain ⟨-, new, α, -, -, found, -⟩ := v
    intro τ u
    by_cases e : τ = x.τ <;> simp only [Seen.next, pointsAfter, m.blocks, found, Option.elim] at u ⊢ <;> cases msg : x.m <;>
      simp only [msg] at u ⊢
    · rw [e, m.live, new] at u; cases u
    · rw [e, update_self, update_self]
    · exact (h τ u).trans (update_of_ne e ..).symm
    · rw [update_of_ne e] at u ⊢; exact (h τ u).trans (update_of_ne e ..).symm
  · intro τ' u
    simp only [Seen.next] at u ⊢
    cases e : γ.live τ <;> simp only [e, Option.elim] at u ⊢
    · exact h τ' u
    by_cases c : τ' = τ
    · rw [c, update_self] at u; cases u
    · exact h τ' (update_of_ne c none γ.live ▸ u)
variable (C R g κ) in
/-- The states of both games, below the layer toHeld, and the state γ of guard. -/
def Linked (γ : Seen S) (a : (sums C R H g).σ) (b : (signer C R H g).σ) : Prop := ∃ s c u n, a = ((κ, s), c) ∧
  b = ((κ.table, lowered κ s), ((κ.k, E.key κ.x), u, ()), n) ∧ Good C R κ s c ∧ Tied κ (swapped (·.y.1) s.t) u ∧
  Named g κ s.t n ∧ Mirror γ s ∧ Pins γ n.point ∧ Listed γ.freed n
variable (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk)
include fits cap ex pk
theorem call_le {s c u n} (good : Good C R κ s c) (tied : Tied κ (swapped (·.y.1) s.t) u) (named : Named g κ s.t n)
    (y : Held.Call S) (G G') (next : ∀ r s' c u n', Good C R κ s' c → Tied κ (swapped (·.y.1) s'.t) u → Named g κ s'.t n' →
      Grown g κ y r s s' n n' → Changed R g κ.table s s' y r →
        G (r, (κ, s'), c) ≤ G' (r, (κ.table, lowered κ s'), ((κ.k, E.key κ.x), u, ()), n'))
    (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) : avg ((sums C R H g).host y ((κ, s), c)) G ≤
      avg ((layer C R H g).host y ((κ.table, lowered κ s), ((κ.k, E.key κ.x), u, ()), n)) G' :=
  (avg_le_avg (F' := fun r => if Changed R g κ.table s r.2.1.2 y r.1 then G r else 0) fun r a =>
    (if_pos (sums_change R H g y κ s c r a)).ge).trans (flooded_step H given fits cap ex pk y good tied named _ G'
      (fun a b c d => by split_ifs with e; exacts [next _ _ _ _ _ a b c d e, zero_le])
      fun r a d => by split_ifs; exacts [zero r a d, rfl])
/-- A request other than a close, which the layer toSign answers as in the first claim. -/
theorem plain_le {γ a b} (l : Linked C R H g κ γ a b) (y : Held.Call S) (no : ∀ τ l r off, y ≠ .sum (.close τ l) r off)
    (γ' : y.Reply → Seen S) (grows : ∀ r, γ.freed ⊆ (γ' r).freed)
    (follows : ∀ r (s s' : Held.State S (Vec 5 Fq)), Mirror γ s → Changed R g κ.table s s' y r →
      Mirror (γ' r) s' ∧ ∀ p, Pins γ p → Pins (γ' r) (pointsAfter g κ p y r)) (G G')
    (go : ∀ r a b, Linked C R H g κ (γ' r) a b → G (r, a) ≤ G' (r, b)) (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host y a) G ≤ avg ((signer C R H g).host y b) G' := by
  obtain ⟨s, c, u, n, rfl, rfl, good, tied, named, m, pins, sub⟩ := l
  refine (call_le H fits cap ex pk good tied named y G G' (fun r s' c u n' a b e w v => go _ _ _ ⟨s', c, u, n', rfl, rfl, a, b, e,
    (follows _ _ _ m v).1, w.1.1 ▸ (follows _ _ _ m v).2 _ pins, w.2.elim (sub.next (grows r) w.1.2) fun ⟨_, _, _, _, _, e, _⟩ => (no _ _ _ _ e).elim⟩)
    zero).trans_eq ?_
  rcases y with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _
  case sum.close => exact (no _ _ _ _ rfl).elim
  all_goals exact (avg_under ..).trans (avg_under ..).symm
theorem close_le {γ a b} (l : Linked C R H g κ γ a b) (τ l' r off name) (G G')
    (go : ∀ y a b, Linked C R H g κ (γ.next g R κ (.sum (.close τ l') r name) y) a b → G (y, a) ≤ G' (y, b))
    (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host (.sum (.close τ (γ.reported R κ τ l')) r off) a) G ≤
      avg ((signer C R H g).host (.sum (.close τ l') r off) b) G' := by
  obtain ⟨s, c, u, n, rfl, rfl, good, tied, named, m, pins, sub⟩ := l
  refine (call_le H fits cap ex pk good tied named (.sum (.close τ _) r off) G G' (fun y s' c u n' a b e w v => go _ _ _
    ⟨s', c, u, n', rfl, rfl, a, b, e, m.next (by cases y <;> exact v name),
      w.1.1 ▸ pins.next m (s' := s') (x := .close τ l') (off := off) (by cases y <;> exact v name), ?_⟩) zero).trans_eq
    (by rw [reported_eq m]; exact (avg_under ..).trans (avg_under ..).symm)
  obtain ⟨⟨now, same⟩, w | ⟨_, _, _, _, k, e, live, ended, value, holds, w, z, point⟩⟩ := w
  · exact sub.next (freed_sub γ _ _) same w
  cases e
  have seen : γ.live τ = some (bare k) := by rw [m.live, live]; rfl
  rcases y with _ | y
  · rw [← (v name).2, ended] at live; cases live
  rw [Seen.reported, seen, Option.elim] at value holds
  split_ifs at value holds with agreed
  swap; · exact absurd (add_eq_left.1 value) (by decide)
  rw [Seen.next, seen, Option.elim, if_pos ⟨agreed, fun j _ => m.e ▸ holds j⟩]
  intro τ' u
  rcases List.mem_cons.1 (w ▸ u) with rfl | u
  · rw [pins _ (by rw [seen]; rfl), ← show n'.point = n.point from now, point]
    exact ⟨_, z, List.mem_cons_self, length_muOf .., rfl⟩
  · obtain ⟨mu, w, a, b, p⟩ := sub τ' u
    exact ⟨mu, w, List.mem_cons_of_mem _ a, b, (same τ' u).trans p⟩
theorem guarded_step {γ a b} (l : Linked C R H g κ γ a b) (x : Held.Ask S) (d : Bare S) (F F')
    (go : ∀ r d a b, Linked C R H g κ (γ.next g R κ x r) a b → F (r, d, a) ≤ F' (r, d, b))
    (zero : ∀ r d a, Long R a.1.1 a.1.2 → F (r, d, a) = 0) :
    avg (γ.send R κ ((sums C R H g).under (toHeld R _) h).host x (d, a)) F ≤
      avg (((signer C R H g).under (toHeld R _) h).host x (d, b)) F' := by
  have pass (x : Up.Sums.Call) (r name) (no : ∀ τ l, x ≠ .close τ l)
      (F : x.Reply E × Bare S × (sums C R H g).σ → ℝ≥0∞) (F' : x.Reply E × Bare S × (signer C R H g).σ → ℝ≥0∞)
      (go : ∀ y d a b, Linked C R H g κ (γ.next g R κ (.sum x r name) y) a b → F (y, d, a) ≤ F' (y, d, b))
      (zero : ∀ y d a, Long R a.1.1 a.1.2 → F (y, d, a) = 0) (off) :
      val (Up.beside h (sums C R H g).host) (fun y t => F (y.1, y.2, t)) ((·, d) <$> asked (.sum x r off)) a ≤
      val (Up.beside h (signer C R H g).host) (fun y t => F' (y.1, y.2, t)) ((·, d) <$> asked (.sum x r off)) b := by
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact ((plain_le H fits cap ex pk l (.sum x r off) (fun τ l _ _ e => no τ l (Held.Call.sum.inj e).1)
      (γ.next g R κ (.sum x r name)) (freed_sub γ (.sum x r name)) (fun _ _ _ m v => ⟨m.next (v name), fun _ u => u.next m (v name)⟩) _ _
      (go · d) (zero · d)))
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, name⟩ | q | ⟨p, ρ⟩ <;>
    refine (held_host ..).trans_le (le_of_le_of_eq ?_ (held_host ..).symm) <;> simp only [relaying, guarded]
  case add =>
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact ((plain_le H fits cap ex pk l (.add e) nofun (γ.next g R κ (.add e)) (freed_sub γ (.add e))
      (fun r _ _ m v => ⟨m.next v, fun _ u => by cases r <;> exact u⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a))
  case sum.moment =>
    split_ifs
    exacts [pass (.moment x) r name nofun F F' go zero _, both_pure (go none d _ _ l)]
  case sum.close =>
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact ((close_le H fits cap ex pk l τ l' r _ name _ _ (go · d) (zero · d)))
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
    exact ((plain_le H fits cap ex pk l (.list ρ) nofun (fun _ => γ) (fun _ => List.Subset.refl _)
      (fun _ _ _ m v => ⟨⟨v.1 ▸ m.e, v.2 ▸ m.blocks, v.2 ▸ m.live⟩, fun _ => id⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a))
  exacts [pass (.ora z) r name nofun F F' go zero _, pass (.more x) r name nofun F F' go zero _, pass (.tell τ) r name nofun F F' go zero _]
omit fits cap ex pk
variable (C R g κ)
def left := ((shown (sums C R H g) (·.1.1)).under (passing (toHeld R _) _) h).under (guard R) fun e => e.elim
def right := (signer C R H g).under (toHeld R _) h
theorem left_host (x γ t F) : avg ((left C R H g h).host x ((κ, γ), t)) F =
    avg (γ.send R κ ((sums C R H g).under (toHeld R _) h).host x t) fun r => F (r.1, (κ, γ.next g R κ x r.1), r.2) :=
  (avg_under ..).trans ((val_map ..).trans (val_guarding g R κ ((sums C R H g).under (toHeld R _) h).host
    (fun _ _ _ => (held_host ..).trans ((val_mapped ..).trans (sums_reads ..))) ..))
theorem left_fin (o γ d s c) : (left C R H g h).fin o ((κ, γ), d, (κ, s), c) = avg (fixed g (against γ.freed o κ.table.pk []))
    fun b => PMF.pure (b && decide (R.Short κ (added κ.table s.e) ∧ R.Exact κ)) true :=
  (val_pure ..).trans ((val_pure ..).trans (flooded_fin ..))
theorem right_fin (o d s k u n) : (right C R H g h).fin o (d, s, (k, u, ()), n) = fixed g (n.beaten (hashing call) k.1.pk o) true :=
  (val_pure ..).trans ((val_pure ..).trans (fin_on ..))
theorem left_stays : Stays (left C R H g h) fun s => ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2 :=
  (Stays.under (M := shown (sums C R H g) (·.1.1)) (sums_stay R H g) (passing (toHeld R _) _) h).under (guard R) _
theorem left_lost (o) (s : (left C R H g h).σ) (d : ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2) : (left C R H g h).fin o s = 0 := by
  obtain ⟨γ, b, ⟨κ, s⟩, c⟩ := s
  refine (val_pure ..).trans ((val_pure ..).trans ((flooded_fin ..).trans ?_))
  rcases d with d | d
  exacts [by simp [show ¬ R.Exact κ from d, avg], by simp [d.2, avg]]
theorem signer_first (F) : avg (signer C R H g).first F = avg (fixed g (Two.Up.start E)) fun κ =>
    F (κ.table.toPublic, (tableOf g κ.table.toPublic, Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  have e : Two.Sign.start E = (fun κ => (κ.table.toPublic, κ.k, E.key κ.x)) <$> Two.Up.start E := rfl
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) ((congrArg _ e).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ℝ≥0∞) := (reads_marked C g).yields f
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
variable {C R}
theorem left_true (rho) (x s) : ∀ r ∈ ((left C R H g h).host x s).support, trueAsk (hashOf g) rho (g (.inr (.a rho))) x r.1 := by
  obtain ⟨⟨κ, γ⟩, d, t⟩ := s
  rcases x with _ | ⟨z | _ | _ | _ | _, k, n⟩ | _ | _ <;> try exact fun _ _ => trivial
  have e : (left C R H g h).host (.sum (.ora z) k n) ((κ, γ), d, t) = .pure (g z, (κ, γ), d, t) := Sign.Once.pmf_ext fun F =>
    (left_host ..).trans (((held_host ..).trans ((val_mapped ..).trans (sums_reads ..))).trans (avg_pure ..).symm)
  intro r m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e ▸ m)
  exact Sign.Low.true_of g rho z
theorem guarded_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (B)
    (sound : ∀ v A i, Gives (trueAsk v i.1.rho A) (Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)) :
    (left C R H g h).worth B ≤ (right C R H g h).worth B := by
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) ((first_under ..).trans (signer_first ..)).symm)
  obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_)
    (val_start R g h _ (signer_reads R H g · 0 0) ..).symm)
  refine (val_pure ..).trans_le ?_
  by_cases ex : R.Exact κ
  swap; · exact ((left_stays C R H g h).zero (left_lost C R H g h) _ _ (.inl ex)).trans_le zero_le
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk table.symm
  refine le_trans (avg_le_avg (F' := fun r => if Sound (hashOf g) κ.table.pk r.1 then (left C R H g h).fin r.1 r.2 else 0)
    fun r m => (if_pos (key ▸ Does.support (left_true H g h κ.table.rho) (sound _ _ (κ.table.toPublic, _)) _ r m)).ge) ?_
  refine val_le_lost (fin := fun o s => if Sound (hashOf g) κ.table.pk o then (left C R H g h).fin o s else 0)
    (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Linked C R H g κ γ a b) _
    (fun o s d => by rw [left_lost C R H g h o s d, ite_self]) (left_stays C R H g h) ?_ ?_ _ _ _
    ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, .start, rfl, by rw [table]; rfl, .start, .start,
      ⟨fun _ _ e => by simp [Held.State.start, Up.Tries.start] at e, nofun⟩, .start, nofun, nofun⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, n, rfl, rfl, -, -, -, -, -, sub⟩
    split_ifs with ok
    swap; · exact zero_le
    have hash (y) : Sign.Yields (fixed g : Prog _ _ Bool → _) (hashing call y) (hashOf g y) := fun _ => rfl
    refine (left_fin ..).trans_le (le_of_le_of_eq ?_ (right_fin ..).symm)
    rw [fixed_against, avg_pure, (yields_beaten n _ hash o).fixed, pk]
    refine Hops.Core.pure_le fun u => decide_eq_true ?_
    obtain ⟨f, rfl, out⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 u).1
    exact sub.beaten ok out
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex pk l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
variable (C R)
def leftPart : Part ((guard R).comp ((passing (toHeld R _) (Proof.Up.Keys E)).comp ((asks R C H given).comp
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits)))))) (laws (Top.dist E) (cells S)) :=
  have : IsEmpty (guard R).Z := inferInstanceAs (IsEmpty Empty)
  (sidePart (asksPart R C H _ given) _).bare _
def rightPart : Part ((toHeld R _).comp ((toSign R C H Sign.Output).comp (sign C E))) (laws (Top.dist E) (cells S)) :=
  have : IsEmpty (toSign R C H Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  sidePart ((Up.Part.self (sign C E)).bare _) _
theorem inner_eq (t) : Game.fix _ ((sidePart (asksPart R C H (SumRequest.ideal (2 ^ C.bits)) given)
    (passing (toHeld R _) (Proof.Up.Keys E))).pull t) = (shown (sums C R H fun z => t (.inl z)) (·.1.1)).under
      (passing (toHeld R _) _) fun z => t (.inr z) :=
  (side_eq ..).trans (congrArg (Up.Fix.under · (passing (toHeld R _) (Proof.Up.Keys E)) fun z => t (.inr z))
    (asks_eq R C H _ given fun z => t (.inl z)))
theorem left_eq (t) : Game.fix _ ((leftPart C R H).pull t) = left C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans ((congrArg _ (funext fun e => e.elim)).trans
    (congrArg (Up.Fix.under · (guard R) fun e => e.elim) (inner_eq C R H t)))
theorem right_eq (t) : Game.fix _ ((rightPart C R H).pull t) = right C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans (congrArg (Up.Fix.under · (toHeld R _) _) ((fix_comp ..).trans (congrArg _ (funext fun e => e.elim))))
theorem known : Known := fun C H E S R eK a r B sound => by
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  rw [← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' (leftPart C R H) (rightPart C R H) B B fun t => ?_
  rw [left_eq, right_eq]
  exact guarded_le H _ _ r.fits r.tries B sound
end Graupel.Release.Marks
