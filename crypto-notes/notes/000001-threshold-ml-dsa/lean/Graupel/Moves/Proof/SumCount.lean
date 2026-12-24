import Graupel.Adaptive.Keys.Proof.SumAll
import Graupel.Moves.Proof.SumMid
/-! # Across resharing under adaptive corruption: the rules over the box in three stages, and their counts -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Layer)
open Graupel.Adaptive.After (Staged staged blank)
open Graupel.Tamper (above any)
open Graupel.Proof.Up (yields_hash yields_streams yields_steer yields_mult)
open Graupel.Proof.Sign (Yields)
open Graupel.Falls.Sums (Drops calls_drop)
open Graupel.Falls.Sums.Offset (drops_map)
variable {Z Y σ α β : Type} {R : Z → Type} {L : Line}
variable (S : Source) (g : (z : Top) → z.Ans engine) (E : Evaluator) (rel : Bool) (κ : Up.Keys engine)

/-- The keys, the state of the rules and that of the code. -/
abbrev Middle (L : Line) := Up.Keys engine × Tries L (Vec 5 Fq) × Mid L
def midHost (x : Call L) (s : Middle L) : Over L (x.Reply × Middle L) :=
  (fun r => (r.1, s.1, r.2)) <$> (boxed E g s.1).serve E (.above s.1.table) x s.2
def midLast (o : Output) (s : Middle L) : Over L Bool :=
  pure (Sign.forgesOf (Up.hashOf g) s.1.table.pk o (if rel then s.2.2.freed else s.2.1.mus))
def midMove (d : Change) (s : Middle L) : Over L (Bool × Middle L) :=
  let T := d.table (.above s.1.table); let s' : Middle L := (d.low s.1, { s.2.1 with deal := s.2.1.deal.dealt }, s.2.2)
  if d.passes s.1 ∧ (Box.Call.change (L := L) T d.shares).Tame (ringElement κ.x') then (fun _ => (true, s')) <$> ask (.change T d.shares)
  else pure (false, s')
variable (L) in
/-- The rules over the box in three stages, for the first keys κ. -/
def mid : Layer (Public engine) (Staged (Call.Reply (L := L)) Change S.Choice) Output Unit (Joint.Reply (L := L)) Bool :=
  staged Place.law (midHost g E) (midLast g rel) false
    (fun _ => pure (blank κ.table.toPublic, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
    (fun x s => if x.isEarly then midHost g E x s else pure (any x, s))
    (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1))) (midMove κ)

/-! ## Counts -/
theorem drops_one {o : Z → Bool} {Φ : Tries L Y → ℕ} {p : Prog Z R β} {a m : ℕ} (c : p.Calls o a) (f : β → α × Tries L Y × σ)
    (l : ∀ r, Φ (f r).2.1 + a ≤ m) (le : a ≤ m) : Drops o (fun s : Tries L Y × σ => Φ s.1) (f <$> p) m :=
  ⟨a, le, c.map, Hop.leaves_bind (Hop.leaves_true _) fun r _ => l r⟩
/-- The attempts that wait for a sum of the kind k. -/
def Tries.waits (t : Tries L Y) (k : Kind) : Set Name := {τ | (t.kept τ).isSome ∧ match k with
  | .value => ¬ t.told τ | .response => t.sealed τ = none | .lock => ¬ t.locked τ | _ => False}
/-- How many sums of the kind k can still be given. -/
def Tries.left (k : Kind) (t : Tries L Y) : ℕ := caps.tries - t.used.length + (t.waits k).ncard
theorem left_after {T x} {t : Tries L Y} {α} (a : Ready E T x t α) (k w y) :
    (t.after g E T x α w y).left k + (if k = .wide ∨ k = .narrow then 1 else 0) ≤ t.left k := by
  have := a.2.2.2.2.1
  have s : (t.after g E T x α w y).waits k ⊆ insert x.τ (t.waits k) := fun τ m => by
    by_cases e : τ = x.τ
    · exact .inl e
    · exact .inr ⟨by simpa [Tries.after, update_of_ne e] using m.1, m.2⟩
  have c := (Set.ncard_le_ncard s (Set.toFinite _)).trans (Set.ncard_insert_le ..)
  simp only [Tries.left, show (t.after g E T x α w y).used.length = t.used.length + 1 from rfl]
  split_ifs with e
  · have z (t : Tries L Y) : t.waits k = ∅ := Set.eq_empty_of_forall_notMem fun τ m => by rcases e with rfl | rfl <;> exact m.2
    simp only [z, Set.ncard_empty]; omega
  · omega
theorem left_done {t t' : Tries L Y} {k k' : Kind} {τ} (u : t'.used = t.used) (s : t'.waits k ⊆ t.waits k)
    (d : k' = k → τ ∈ t.waits k ∧ τ ∉ t'.waits k) : t'.left k + (decide (k' = k)).toNat ≤ t.left k := by
  simp only [Tries.left, u]
  by_cases e : k' = k
  · have := Set.ncard_lt_ncard ⟨s, fun c => (d e).2 (c (d e).1)⟩ (Set.toFinite _)
    simp only [e, decide_true, Bool.toNat_true]; omega
  · have := Set.ncard_le_ncard s (Set.toFinite _)
    simp only [e, decide_false, Bool.toNat_false]; omega
/-- Each step pays for its marked calls from the potential Φ. -/
structure Paying (T : Table) (Φ : Tries L Y → ℕ) (a : Kind → ℕ) : Prop where
  grown : ∀ t l, Φ { t with blocks := l } ≤ Φ t
  after : ∀ x t α w y, Ready E T x t α → Φ (t.after g E T x α w y) + (a .wide + a .narrow) ≤ Φ t
  tell : ∀ t τ j x h, Tells E T t τ j x h → Φ (t.telling E T τ j x h) + a .value ≤ Φ t
  sealing : ∀ t τ x keys h, Seals T t τ x keys h → Φ (t.sealing T τ x keys h) + a .response ≤ Φ t
  lock : ∀ t τ j l' x h keys, Locks E T t τ j l' x h keys → Φ (t.locking E T τ j l' x h) + a .lock ≤ Φ t
  deal : ∀ t r, Φ { t with deal := r } ≤ Φ t
theorem serve_drops [Inhabited Y] {o : Z → Bool} {T} {Φ : Tries L Y → ℕ} {a} (pay : Paying g E T Φ a) {c : Code R L Y σ}
    (up : ∀ {δ : Type} (ev : Prog Z R δ → Prop) z, Yields ev (c.up z) (g z)) (piece : ∀ x, (c.piece x).Calls o 0)
    (shown : ∀ x y y' α H s, (c.shown x y y' α H s).Calls o (a .wide + a .narrow)) (told : ∀ h y j H s, (c.told h y j H s).Calls o (a .value))
    (sealed : ∀ h y k H s, (c.sealed h y k H s).Calls o (a .response))
    (locked : ∀ h y j l B k H s, (c.locked h y j l B k H s).Calls o (a .lock)) (fall : ∀ r i s, (c.fall r i s).Calls o 0)
    (look : ∀ z s, (c.look z s).Calls o 0) (deal : ∀ y s, (c.deal y s).Calls o 0) (x s) :
    Drops o (fun s => Φ s.1) (c.serve E T x s) (Φ s.1) := by
  have no {β} {t s} {v : β} : Drops (R := R) o (fun s : _ × σ => Φ s.1) (pure (v, t, s)) (Φ t) := ⟨0, zero_le, trivial, le_rfl⟩
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z | y
  · exact (up (Drops o _ · _) z _).mpr no
  · rw [Code.serve]; split_ifs
    · exact ⟨0, zero_le, (piece _).bind (b := 0) fun u => (up (·.Calls o 0) _ _).mpr ((yields_streams (up (·.Calls o 0)) _ _ _).mpr trivial),
        Hop.leaves_bind (Hop.leaves_true _) fun u _ => (up (Leaves _) _ _).mpr ((yields_streams (up (Leaves _)) _ _ _).mpr (pay.grown ..))⟩
    · exact no
  · by_cases a : ∃ α, Ready E T x t α
    swap; · rw [no_moment _ (not_exists.1 a)]; exact no
    obtain ⟨α, a⟩ := a
    simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]
    exact ⟨_, le_of_add_le_right (pay.after x t α 0 default a), (shown ..).bind (b := 0) fun _ =>
      (Sign.yields_digest (yields_hash (up (·.Calls o 0))) _ _ _).mpr ((yields_steer (up (·.Calls o 0)) _ _ _ _).mpr trivial),
      Hop.leaves_bind (Hop.leaves_true _) fun _ _ => (Sign.yields_digest (yields_hash (up (Leaves _))) _ _ _).mpr
        ((yields_steer (up (Leaves _)) _ _ _ _).mpr (pay.after x t α _ _ a))⟩
  · by_cases a : ∃ h, Tells E T t τ j x h
    swap; · rw [no_tell _ (not_exists.1 a)]; exact no
    obtain ⟨h, a⟩ := a
    simp only [Code.serve, a.1, take_eq, if_pos a.2.1, if_pos a.2.2]
    exact drops_one (told ..) _ (fun _ => pay.tell _ _ _ _ _ a) (le_of_add_le_right (pay.tell _ _ _ _ _ a))
  · by_cases a : ∃ h, Seals T t τ x keys h
    swap; · rw [no_seal _ (not_exists.1 a)]; exact no
    obtain ⟨h, a⟩ := a
    simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2]
    exact drops_one (sealed ..) _ (fun _ => pay.sealing _ _ _ _ _ a) (le_of_add_le_right (pay.sealing _ _ _ _ _ a))
  · by_cases a : ∃ h keys, Locks E T t τ j l' x h keys
    swap; · rw [no_lock _ (by simpa using a)]; exact no
    obtain ⟨h, keys, a⟩ := a
    simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2.1, if_pos a.2.2.2]
    exact (yields_mult (up (Drops o _ · _)) _ _ _ _).mpr (drops_one (locked ..) _ (fun _ => pay.lock _ _ _ _ _ _ _ a)
      (le_of_add_le_right (pay.lock _ _ _ _ _ _ _ a)))
  · rw [Code.serve]; split_ifs with a
    exacts [drops_one (fall ..) _ (fun _ => pay.deal ..) zero_le, no]
  · rw [Code.serve]; split_ifs
    exacts [drops_one (look ..) _ (fun _ => le_rfl) zero_le, no]
  · exact drops_one (deal ..) _ (fun _ => pay.deal ..) zero_le
variable {S} (B : Public engine → Prog _ (Staged (Call.Reply (L := L)) Change S.Choice) Output)
attribute [local irreducible] Tamper.Change.passes Box.Call.Tame in
theorem middle_drops (mark : Joint L → Bool) {Φ : Tries L (Vec 5 Fq) → ℕ} {a} (pay : ∀ T, Paying g E T Φ a)
    (ha : ∀ k y t, (mark (.close k y t)).toNat = a k) (hb : ∀ i, mark (.fall i) = false) (hc : ∀ y, mark (.deal y) = false)
    (hd : ∀ T v, (Box.Call.change (L := L) T v).Tame (ringElement κ.x') → mark (.change T v) = false) :
    ((mid L S g E rel κ).run B ()).Calls mark (Φ .start) := by
  let o : Joint L ⊕ Place L → Bool := Sum.elim mark fun _ => false
  have one (k y t) : (ask (.close k y t)).Calls o (a k) := (Prog.Calls.call _).mono (ha ..).le
  have free (x) (h : mark x = false) : (ask x).Calls o 0 := (Prog.Calls.call _).mono (by simp [o, h])
  have step (x s) : Drops o (fun s : Middle L => Φ s.2.1) (midHost g E x s) (Φ s.2.1) :=
    drops_map (serve_drops (o := o) g E (pay (.above s.1.table)) (c := boxed E g s.1)
    (fun _ _ _ => rfl) (fun _ _ => trivial) (fun _ _ _ _ _ _ => (one ..).bind fun _ => (one ..).bind (b := 0) fun _ => .pure ..)
    (fun _ _ _ _ _ => (one ..).map) (fun _ _ _ _ _ => (one ..).bind (b := 0) fun _ => .sample_bind fun _ => .pure ..)
    (fun _ _ _ _ _ _ _ _ => (one ..).map) (fun _ _ _ => (free _ (hb _)).map) (fun z s => by
      simp only [boxed]
      cases s.written z
      · cases (s.string z).bind z.ofKey
        exacts [.call _, trivial]
      · trivial) (fun _ _ => (free _ (hc _)).map) x s.2) _ fun _ => rfl
  let Ψ : (mid L S g E rel κ).σ → ℕ := Sum.elim (fun s => Φ s.2.2.1) fun s => Φ s.2.2.1
  have no {β} {s} {v : β} : Drops (R := Two Joint.Reply Place.Ans) o Ψ (pure (v, s)) (Ψ s) := ⟨0, zero_le, trivial, le_rfl⟩
  have host (x s) : Drops o Ψ ((mid L S g E rel κ).host x s) (Ψ s) := by
    rcases x with (x | d) | c <;> rcases s with ⟨b, t⟩ | ⟨b, t⟩
    · refine drops_map (Φ := fun s => Φ s.2.1) ?_ _ fun _ => rfl
      beta_reduce; split_ifs
      exacts [step x t, ⟨0, zero_le, trivial, le_rfl⟩]
    · exact drops_map (step x t) _ fun _ => rfl
    · cases b
      · exact no
      refine drops_map (Φ := fun s => Φ s.2.1) ?_ _ fun _ => rfl
      have le := (pay (.above t.1.table)).deal t.2.1 t.2.1.deal.dealt
      unfold midMove; dsimp only; split
      next e => exact ⟨0, zero_le, (free _ (hd _ _ e.2)).map, leaves_map _ fun _ => le⟩
      next => exact ⟨0, zero_le, trivial, le⟩
    · exact no
    · cases b
      exacts [⟨0, zero_le, fun _ => trivial, fun _ => le_rfl⟩, no]
    · exact no
  let out (r : Output × (mid L S g E rel κ).σ) : Bool := match r.2 with
    | .inr (true, s) => Sign.forgesOf (Up.hashOf g) s.1.table.pk r.1 (if rel then s.2.2.freed else s.2.1.mus) | _ => false
  have last : (fun r => pure (out r)) = fun r : Output × (mid L S g E rel κ).σ => (mid L S g E rel κ).last r.1 r.2 := by
    funext ⟨a, s⟩; rcases s with _ | ⟨_ | _, s⟩ <;> rfl
  have all := calls_drop host out (B (blank κ.table.toPublic)) (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
  erw [last] at all
  refine (Prog.Calls.serve (o := o) (k := 1) (fun x T => ?_) all _).map.mono (one_mul _).le
  rcases x with x | z
  · exact (Prog.Calls.call _).map.mono (one_mul _).ge
  · simp only [keeps]; split
    exacts [trivial, (Prog.Calls.sample _ _).map]
/-- Marks the requests of the kind k, and the changes to a table with a long error. -/
def Joint.is (k : Kind) : Joint L → Bool | close k' .. => decide (k' = k) | _ => false
def Joint.wild (x : RQ) : Joint L → Bool | change T v => decide ¬ (Box.Call.change (L := L) T v).Tame x | _ => false
theorem middle_tame : ((mid L S g E rel κ).run B ()).Calls (Joint.wild (ringElement κ.x')) 0 :=
  middle_drops g E rel κ B _ (Φ := fun _ => 0) (a := 0) (fun _ => ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ h => by simp [Joint.wild, h]
theorem middle_sums (k) : ((mid L S g E rel κ).run B ()).Calls (Joint.is k) (2 ^ 60) := by
  have flip {f : Name → Bool} {τ a} (m : ¬ update f τ true a) : ¬ f a := fun c => m (by
    by_cases e : a = τ; exacts [e ▸ update_self .., (update_of_ne e ..).trans c])
  refine (middle_drops g E rel κ B _ (Φ := Tries.left k) (a := fun k' => (decide (k' = k)).toNat) (fun T => ⟨fun _ _ => le_rfl,
    fun x t α w y a => ?_, fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_, fun _ _ => le_rfl⟩)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl).mono ?_
  · refine le_trans (le_of_eq ?_) (left_after g E a k w y)
    cases k <;> simp
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2⟩, fun m => m.2 (update_self ..)⟩
  · cases k <;> first | exact m.2 | skip
    by_cases e : b = τ; exacts [e ▸ a.2.1, (update_of_ne e ..).symm.trans m.2]
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.1⟩, fun m => nomatch (update_self ..).symm.trans m.2⟩
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2.2⟩, fun m => m.2 (update_self ..)⟩
  · have : (Tries.start : Tries L (Vec 5 Fq)).waits k = ∅ := Set.eq_empty_of_forall_notMem fun _ m => nomatch m.1
    have e : caps.tries = 2 ^ 60 := rfl
    simp only [Tries.left, this, Set.ncard_empty]; omega
end Graupel.Reshare.Moves.Sums
