import Common.Tools.Calls
import Graupel.Adaptive.Whole.Proof.SumBase
import Graupel.Adaptive.Whole.Proof.SumFit
/-! # Graupel under adaptive corruption: the rules on sums over the box, and their counts -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (maskOf multOf yields_hash yields_streams yields_steer yields_mult)
open Graupel.Proof.Sign (Yields)
variable {Z Y σ α β : Type} {R : Z → Type}

/-- The coins that the box wrote, the unlock strings at their points, and the values μ of attempts that were released. -/
structure Mid where (written : Tab Place.Ans) (string : Place → Option Key) (freed : List Bytes)
/-- A string as the coins at a point of unlock strings. -/
def Place.ofKey : (z : Place) → Key → Option z.Ans | ⟨_, _, .unlock, _⟩, k => some k | _, _ => none
abbrev Over := Prog (Ask ⊕ Place) (Two Ask.Reply Place.Ans)
def ask (x : Ask) : Over x.Reply := call (Sum.inl x)
variable (g : (z : Top) → z.Ans engine) (E : Evaluator) (κ : Up.Keys engine) (n : ℕ) (rel : Bool)
/-- The sums come from the box, which is told the plaintexts. -/
def boxed : Code (Two Ask.Reply Place.Ans) (Vec 5 Fq) Mid where
  up z := pure (g z)
  piece _ := sample (unif Digest)
  shown x wide narrow α _ s := do
    let y ← ask (.close .wide wide (nonceOf κ α x.τ.2).1); let y' ← ask (.close .narrow narrow (nonceOf κ α x.τ.2).2)
    pure (Common.image κ.table.A (y, y'), modq y, s)
  told h y _ _ s := (fun r => ((r 0 : ValueShare), s)) <$> ask (.close .value y (valueOf κ h))
  sealed h y keys H s := do
    let r ← ask (.close .response y (responseOf κ h)); let sd ← sample (unif (Party → Key))
    pure (raised h.y + Up.fine r + ∑ j, if j ∈ H then maskOf g h.x.τ j (sd j) else 0,
      { s with string := fun z => if z.j ∈ H ∧ z = h.string keys z.j then some (sd z.j) else s.string z })
  locked h y _ l' B keys H s := (fun r => (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) +
      (∑ j ∈ H, encodeString h.x.S j ((s.string (h.string keys j)).getD 0) π : ℕ) else 0, { s with
      freed := if ∀ j ∈ H, Holds E (.above κ.table) κ.x' j (E.eval (.above κ.table) h.α) h.x.τ.2 h.c l' then h.mu :: s.freed
        else s.freed })) <$> ask (.close .lock y (lockOf κ h l' B))
  fall i s := (fun r => (r.1, { s with written := r.2 })) <$> ask (.corrupt i)
  look z s := (s.written z).elim (((s.string z).bind z.ofKey).elim (call (Sum.inr z)) pure) pure
/-- The run of a caller on this code, up to the verdict. -/
def inner (B : Public engine → Prog Call Call.Reply Output) : Over Bool :=
  (B κ.table.toPublic).serve ((boxed g E κ).serve E (.above κ.table) n) (.start, ⟨fun _ => none, fun _ => none, []⟩) >>= fun r =>
    pure (Sign.forgesOf (Up.hashOf g) κ.table.pk r.1 (if rel then r.2.2.freed else r.2.1.mus))
def middle (B : Public engine → Prog Call Call.Reply Output) : Prog Ask Ask.Reply Bool := aside Place.law (inner g E κ n rel B)

/-! ## Counts -/
section
variable {o : Z → Bool} {P : α → Prop}
theorem calls_leaves {p : Prog Z R α} {f : α → Prog Z R β} {a b : ℕ} (hp : p.Calls o a) (l : Leaves P p)
    (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x l).mono (Nat.le_add_left ..)
  | draw q k ih => exact fun v => ih v (hp v) (l v)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => (ih r (hp.2 r) (l r)).mono (by have := hp.1; omega)⟩
/-- The step makes some number a of marked calls, and the potential falls by a. -/
def Drops (o : Z → Bool) (Φ : σ → ℕ) (p : Prog Z R (α × σ)) (m : ℕ) : Prop :=
  ∃ a ≤ m, p.Calls o a ∧ Leaves (fun r => Φ r.2 + a ≤ m) p
theorem calls_drop {Q : Type} {V : Q → Type} {h : (x : Q) → σ → Prog Z R (V x × σ)} {Φ : σ → ℕ} (step : ∀ x s, Drops o Φ (h x s) (Φ s))
    (f : α × σ → β) (p : Prog Q V α) (s : σ) : (p.serve h s >>= fun r => pure (f r)).Calls o (Φ s) := by
  induction p generalizing s with
  | ret x => trivial
  | draw q k ih => exact fun v => ih v s
  | ask x k ih =>
    obtain ⟨a, le, c, l⟩ := step x s
    have := calls_leaves (b := Φ s - a) c l fun r e => (ih r.1 r.2).mono (by omega)
    rw [Nat.add_sub_cancel' le] at this
    exact (LawfulMonad.bind_assoc (h x s) _ _).symm ▸ this
theorem Drops.map {Φ : Tries Y → ℕ} {p : Prog Z R β} {a m : ℕ} (c : p.Calls o a) {t : Tries Y} (l : Φ t + a ≤ m) (f : β → α) (f' : β → σ) :
    Drops o (fun s : Tries Y × σ => Φ s.1) ((fun r => (f r, t, f' r)) <$> p) m :=
  ⟨a, le_of_add_le_right l, c.map, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => l⟩
end
/-- The attempts that wait for a sum of the kind k. -/
def Tries.waits (t : Tries Y) (k : Kind) : Set Name := {τ | (t.kept τ).isSome ∧ match k with
  | .value => ¬ t.told τ | .response => t.sealed τ = none | .lock => ¬ t.locked τ | _ => False}
/-- How many sums of the kind k can still be given. -/
def Tries.left (k : Kind) (t : Tries Y) : ℕ := caps.tries - t.used.length + (t.waits k).ncard
theorem left_after {T x} {t : Tries Y} {α} (a : Ready E T n x t α) (k w y) :
    (t.after g E T x α w y).left k + (if k = .wide ∨ k = .narrow then 1 else 0) ≤ t.left k := by
  have := a.2.2.2.2.1
  have s : (t.after g E T x α w y).waits k ⊆ insert x.τ (t.waits k) := fun τ m => by
    by_cases e : τ = x.τ
    · exact .inl e
    · exact .inr ⟨by simpa [Tries.after, update_of_ne e] using m.1, m.2⟩
  have c := (Set.ncard_le_ncard s (Set.toFinite _)).trans (Set.ncard_insert_le ..)
  simp only [Tries.left, show (t.after g E T x α w y).used.length = t.used.length + 1 from rfl]
  split_ifs with e
  · have z (t : Tries Y) : t.waits k = ∅ := Set.eq_empty_of_forall_notMem fun τ m => by rcases e with rfl | rfl <;> exact m.2
    simp only [z, Set.ncard_empty]; omega
  · omega
theorem left_done {t t' : Tries Y} {k k' : Kind} {τ} (u : t'.used = t.used) (s : t'.waits k ⊆ t.waits k)
    (d : k' = k → τ ∈ t.waits k ∧ τ ∉ t'.waits k) : t'.left k + (decide (k' = k)).toNat ≤ t.left k := by
  simp only [Tries.left, u]
  by_cases e : k' = k
  · have := Set.ncard_lt_ncard ⟨s, fun c => (d e).2 (c (d e).1)⟩ (Set.toFinite _)
    simp only [e, decide_true, Bool.toNat_true]; omega
  · have := Set.ncard_le_ncard s (Set.toFinite _)
    simp only [e, decide_false, Bool.toNat_false]; omega
/-- Each step pays for its marked calls from the potential Φ. -/
structure Paying (T : Table) (Φ : Tries Y → ℕ) (a : Kind → ℕ) (b : ℕ) : Prop where
  grown : ∀ t l, Φ { t with blocks := l } ≤ Φ t
  after : ∀ x t α w y, Ready E T n x t α → Φ (t.after g E T x α w y) + (a .wide + a .narrow) ≤ Φ t
  tell : ∀ t τ j x h, Tells E T t τ j x h → Φ (t.telling E T τ j x h) + a .value ≤ Φ t
  sealing : ∀ t τ x keys h, Seals T t τ x keys h → Φ (t.sealing T τ x keys h) + a .response ≤ Φ t
  lock : ∀ t τ j l' x h keys, Locks E T t τ j l' x h keys → Φ (t.locking E T τ j l' x h) + a .lock ≤ Φ t
  fall : ∀ t i, i ∉ t.fallen ∧ #t.fallen + 1 < n → Φ { t with fallen := insert i t.fallen } + b ≤ Φ t
theorem serve_drops [Inhabited Y] {o : Z → Bool} {T} {Φ : Tries Y → ℕ} {a b} (pay : Paying g E n T Φ a b) {c : Code R Y σ}
    (up : ∀ {δ : Type} (ev : Prog Z R δ → Prop) z, Yields ev (c.up z) (g z)) (piece : ∀ x, (c.piece x).Calls o 0)
    (shown : ∀ x y y' α H s, (c.shown x y y' α H s).Calls o (a .wide + a .narrow)) (told : ∀ h y j H s, (c.told h y j H s).Calls o (a .value))
    (sealed : ∀ h y k H s, (c.sealed h y k H s).Calls o (a .response))
    (locked : ∀ h y j l B k H s, (c.locked h y j l B k H s).Calls o (a .lock)) (fall : ∀ i s, (c.fall i s).Calls o b)
    (look : ∀ z s, (c.look z s).Calls o 0) (x s) : Drops o (fun s => Φ s.1) (c.serve E T n x s) (Φ s.1) := by
  have no {β} {t s} {v : β} : Drops (R := R) o (fun s : _ × σ => Φ s.1) (pure (v, t, s)) (Φ t) := ⟨0, zero_le, trivial, le_rfl⟩
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z
  · exact (up (Drops o _ · _) z _).mpr no
  · rw [Code.serve]; split_ifs
    · exact ⟨0, zero_le, (piece _).bind (b := 0) fun u => (up (·.Calls o 0) _ _).mpr ((yields_streams (up (·.Calls o 0)) _ _ _).mpr trivial),
        Hop.leaves_bind (Hop.leaves_true _) fun u _ => (up (Leaves _) _ _).mpr ((yields_streams (up (Leaves _)) _ _ _).mpr (pay.grown ..))⟩
    · exact no
  · by_cases a : ∃ α, Ready E T n x t α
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
    exact .map (told ..) (pay.tell _ _ _ _ _ a) ..
  · by_cases a : ∃ h, Seals T t τ x keys h
    swap; · rw [no_seal _ (not_exists.1 a)]; exact no
    obtain ⟨h, a⟩ := a
    simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2]
    exact .map (sealed ..) (pay.sealing _ _ _ _ _ a) ..
  · by_cases a : ∃ h keys, Locks E T t τ j l' x h keys
    swap; · rw [no_lock _ (by simpa using a)]; exact no
    obtain ⟨h, keys, a⟩ := a
    simp only [Code.serve, a.1, a.2.1, take_eq, if_pos a.2.2.1, if_pos a.2.2.2]
    exact (yields_mult (up (Drops o _ · _)) _ _ _ _).mpr (.map (locked ..) (pay.lock _ _ _ _ _ _ _ a) ..)
  · rw [Code.serve]; split_ifs with a
    exacts [.map (fall ..) (pay.fall t i a) .., no]
  · rw [Code.serve]; split_ifs
    exacts [.map (look ..) le_rfl .., no]
theorem boxed_drops (mark : Ask → Bool) {Φ : Tries (Vec 5 Fq) → ℕ} {a b} (pay : Paying g E n (.above κ.table) Φ a b)
    (ha : ∀ k y t, (mark (.close k y t)).toNat ≤ a k) (hb : ∀ i, (mark (.corrupt i)).toNat ≤ b) (B) :
    (middle g E κ n rel B).Calls mark (Φ .start) := by
  let o : Ask ⊕ Place → Bool := Sum.elim mark fun _ => false
  have one (k y t) : (ask (.close k y t)).Calls o (a k) := (Prog.Calls.call _).mono (ha ..)
  refine (Prog.Calls.serve (o := o) (k := 1) (fun x T => ?_) (calls_drop (Φ := fun s => Φ s.1) (serve_drops g E n pay (c := boxed g E κ)
    (fun _ _ _ => rfl) (fun _ _ => trivial) (fun _ _ _ _ _ _ => (one ..).bind fun _ => (one ..).bind (b := 0) fun _ => .pure ..)
    (fun _ _ _ _ _ => (one ..).map) (fun _ _ _ _ _ => (one ..).bind (b := 0) fun _ => .sample_bind fun _ => .pure ..) (fun _ _ _ _ _ _ _ _ => (one ..).map)
    (fun i _ => ((Prog.Calls.call (o := o) (.inl (.corrupt i))).mono (hb _)).map) fun z s => ?_) _ _ _) _).map.mono (one_mul _).le
  · rcases x with x | z
    · exact (Prog.Calls.call _).map.mono (one_mul _).ge
    · simp only [keeps]; split
      exacts [trivial, (Prog.Calls.sample _ _).map]
  · simp only [boxed]
    cases s.written z
    · cases (s.string z).bind z.ofKey
      exacts [.call _, trivial]
    · trivial
theorem middle_falls (B) : (middle g E κ n rel B).Calls Ask.falls (n - 1) :=
  boxed_drops g E κ n rel _ (Φ := fun t => n - 1 - #t.fallen) (a := 0) (b := 1) ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl,
    fun t i a => by simp only [card_insert_of_notMem a.1]; omega⟩ (fun _ _ _ => le_rfl) (fun _ => le_rfl) B
theorem middle_sums (B k) : (middle g E κ n rel B).Calls (Ask.is k) (2 ^ 60) := by
  have flip {f : Name → Bool} {τ a} (m : ¬ update f τ true a) : ¬ f a := fun c => m (by
    by_cases e : a = τ; exacts [e ▸ update_self .., (update_of_ne e ..).trans c])
  refine (boxed_drops g E κ n rel _ (Φ := Tries.left k) (a := fun k' => (decide (k' = k)).toNat) (b := 0) ⟨fun _ _ => le_rfl,
    fun x t α w y a => ?_, fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_, fun _ _ _ => le_rfl⟩
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) B).mono ?_
  · refine le_trans (le_of_eq ?_) (left_after g E n a k w y)
    cases k <;> simp
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2⟩, fun m => m.2 (update_self ..)⟩
  · cases k <;> first | exact m.2 | skip
    by_cases e : b = τ; exacts [e ▸ a.2.1, (update_of_ne e ..).symm.trans m.2]
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.1⟩, fun m => nomatch (update_self ..).symm.trans m.2⟩
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2.2⟩, fun m => m.2 (update_self ..)⟩
  · have : (Tries.start : Tries (Vec 5 Fq)).waits k = ∅ := Set.eq_empty_of_forall_notMem fun _ m => nomatch m.1
    rw [Tries.left, this, Set.ncard_empty]; rfl
end Graupel.Falls.Sums
