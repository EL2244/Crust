import Graupel.Proof.Release.Guard
import Graupel.Proof.Release.KnownStep
import Graupel.Proof.Release.Sums
import Graupel.Proof.Top.NumGains
open Common.Hop Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: a lock that opens at the ideal signer belongs to an attempt that the layer guard lists -/
noncomputable section
namespace Graupel.Release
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
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
/-- No outcome of a call from a dead state is worth anything, if dead states are worth nothing. -/
def Stays (M : Up.Fix I R α) (dead : M.σ → Prop) : Prop :=
  ∀ x s F, dead s → (∀ r s', dead s' → F (r, s') = 0) → avg (M.host x s) F = 0
theorem Stays.val {M : Up.Fix I' R' α'} {dead} (h : Stays M dead) {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) {F : β → M.σ → ℝ≥0∞}
    (zero : ∀ a s, dead s → F a s = 0) (p) : ∀ s, dead s → val (Up.beside g M.host) F p s = 0 := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (zero a s d)
  | draw q k ih => intro s d; rw [val_draw]; simp [fun b => ih b s d, avg]
  | ask x k ih =>
    intro s d; rw [val_ask]
    rcases x with x | z
    exacts [h x s _ d fun r s' => ih r s', (avg_pure ..).trans (ih _ s d)]
theorem Stays.zero {M : Up.Fix I R α} {dead} (h : Stays M dead) (lost : ∀ a s, dead s → M.fin a s = 0) (p) :
    ∀ s, dead s → Hop.val M.host M.fin p s = 0 := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (lost a s d)
  | draw q k ih => intro s d; rw [val_draw]; simp [fun b => ih b s d, avg]
  | ask x k ih => intro s d; rw [val_ask]; exact h x s _ d fun r s' => ih r s'
theorem Stays.under {M : Up.Fix I' R' α'} {dead} (h : Stays M dead) (L : Layer I R α I' R' α') (g) :
    Stays (M.under L g) fun s => dead s.2 := fun _ _ _ d zero => (avg_under ..).trans (h.val g (fun _ _ d => zero _ _ d) _ _ d)
end
variable {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Offsets.Cell 128 → S.Share × Values) {σ δ : Type}

/-! ## The layer toHeld over any host -/
section
variable (K : (x : Held.Call S) → σ → PMF (x.Reply × σ))
theorem val_asked (x F u) : val (Up.beside h K) F (asked x) u = avg (K x u) fun r => F r.1 r.2 := val_call _ (Sum.inl x) ..
theorem val_mapped (x : Held.Call S) (f : x.Reply → δ) (F u) : Hop.val (Up.beside h K) F (f <$> Held.asked x) u = avg (K x u) fun r => F (f r.1) r.2 :=
  (val_map ..).trans (val_asked ..)
theorem held_host {α : Type} (M : Up.Fix (Sign.Public E) (Held.Call.Reply (S := S)) α) (x d u F) :
    avg ((M.under (toHeld R α) h).host x (d, u)) F = val (Up.beside h M.host) (fun r t => F (r.1, r.2, t)) (relaying R x d) u :=
  avg_under ..
theorem val_bared (q d F u) : val (Up.beside h K) F (Held.bare R q d) u = avg (ans R h (Held.thin R) q d) (F · u) := by
  have := (Offsets.keeps_via fun c : Offsets.Cell 128 => (call (Sum.inr c) : Under S _)).answer R.targets .nothing call
    (fun ρ j => sample (Held.thin R ρ j)) q d
  simp only [Sign.Table.via_call, Sign.Table.via_sample] at this
  rw [Held.bare, ← this, ← fixed_answer R h _ h call fun _ => rfl]
  exact val_route (fun _ _ => law_side ..) ..
variable {h K} {σ' : Type} {K' : (x : Held.Call S) → σ' → PMF (x.Reply × σ')} {F : δ → σ → ℝ≥0∞} {F' : δ → σ' → ℝ≥0∞} {u u'} in
theorem both_pure {a} (e : F a u ≤ F' a u') : Hop.val (Up.beside h K) F (pure a) u ≤ Hop.val (Up.beside h K') F' (pure a) u' := by
  rwa [val_pure, val_pure]
variable {h K} {σ' : Type} {K' : (x : Held.Call S) → σ' → PMF (x.Reply × σ')} {F : δ → σ → ℝ≥0∞} {F' : δ → σ' → ℝ≥0∞} {u u'} in
theorem both_bared {q d k} (e : ∀ y, Hop.val (Up.beside h K) F (k y) u ≤ Hop.val (Up.beside h K') F' (k y) u') :
    Hop.val (Up.beside h K) F (Held.bare R q d >>= k) u ≤ Hop.val (Up.beside h K') F' (Held.bare R q d >>= k) u' := by
  rw [val_bind, val_bind, val_bared, val_bared]; exact avg_le_avg fun y _ => e y
theorem val_start (reads : ∀ z u F, avg (K (.sum (.ora z) 0 0) u) F = F (g z, u)) (α i F u) :
    val (Up.beside h K) F ((toHeld R α).first i) u = avg (unif _) fun a =>
      F ((i, (R.targets.shared 0 a).1), ⟨tableOf g i, (R.targets.shared 0 a).2, fun _ => none⟩) u := by
  have read {δ : Type} (z) (F : δ → σ → ℝ≥0∞) (k) : val (Up.beside h K) F (asked (.sum (.ora z) 0 0) >>= k) u = val _ F (k (g z)) u :=
    (val_bind ..).trans ((val_asked ..).trans (reads ..))
  exact (read ..).trans ((read ..).trans ((read ..).trans ((val_bind ..).trans ((val_sample ..).trans
    (congrArg _ (funext fun _ => val_pure ..))))))
end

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
/-- What a request does to the state of the sums. -/
def Changed (T : Up.Table E) {Y : Type} (s s' : Held.State S Y) : (x : Held.Call S) → x.Reply → Prop
  | .add e, b => Moved g R T s s' (.add e) b
  | .sum x r _, y => ∀ n, Moved g R T s s' (.sum x r n) y
  | .list _, _ => s'.e = s.e ∧ s'.t = s.t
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
variable (C R g κ) in
/-- The states of both games, below the layer toHeld, and the state γ of guard. -/
def Linked (γ : Seen S) (a : (sums C R H g).σ) (b : (signer C R H g).σ) : Prop := ∃ s c u n, a = ((κ, s), c) ∧
  b = ((κ.table, lowered κ s), ((κ.k, E.key κ.x), u, ()), n) ∧ Good C R κ s c ∧ Tied κ (swapped (·.y.1) s.t) u ∧
  Named g κ s.t n ∧ Mirror γ s ∧ n.freed ⊆ γ.freed
variable (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk)
include fits cap ex pk
theorem call_le {s c u n} (good : Good C R κ s c) (tied : Tied κ (swapped (·.y.1) s.t) u) (named : Named g κ s.t n)
    (y : Held.Call S) (G G') (next : ∀ r s' c u n', Good C R κ s' c → Tied κ (swapped (·.y.1) s'.t) u → Named g κ s'.t n' →
      Grown g κ y s s' n n' → Changed R g κ.table s s' y r →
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
    (follows : ∀ r (s s' : Held.State S (Vec 5 Fq)), Mirror γ s → Changed R g κ.table s s' y r → Mirror (γ' r) s') (G G')
    (go : ∀ r a b, Linked C R H g κ (γ' r) a b → G (r, a) ≤ G' (r, b)) (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host y a) G ≤ avg ((signer C R H g).host y b) G' := by
  obtain ⟨s, c, u, n, rfl, rfl, good, tied, named, m, sub⟩ := l
  refine (call_le H fits cap ex pk good tied named y G G' (fun r s' c u n' a b e w v => go _ _ _ ⟨s', c, u, n', rfl, rfl, a, b, e,
    follows _ _ _ m v, w.elim (fun e => e ▸ List.Subset.trans sub (grows r)) fun ⟨_, _, _, _, _, e, _⟩ => (no _ _ _ _ e).elim⟩)
    zero).trans_eq ?_
  rcases y with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _
  case sum.close => exact (no _ _ _ _ rfl).elim
  all_goals exact (avg_under ..).trans (avg_under ..).symm
theorem close_le {γ a b} (l : Linked C R H g κ γ a b) (τ l' r off name) (G G')
    (go : ∀ y a b, Linked C R H g κ (γ.next g R κ (.sum (.close τ l') r name) y) a b → G (y, a) ≤ G' (y, b))
    (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host (.sum (.close τ (γ.reported R κ τ l')) r off) a) G ≤
      avg ((signer C R H g).host (.sum (.close τ l') r off) b) G' := by
  obtain ⟨s, c, u, n, rfl, rfl, good, tied, named, m, sub⟩ := l
  refine (call_le H fits cap ex pk good tied named (.sum (.close τ _) r off) G G' (fun y s' c u n' a b e w v => go _ _ _
    ⟨s', c, u, n', rfl, rfl, a, b, e, m.next (by cases y <;> exact v name), ?_⟩) zero).trans_eq
    (by rw [reported_eq m]; exact (avg_under ..).trans (avg_under ..).symm)
  obtain w | ⟨_, _, _, _, k, e, live, ended, value, holds, w⟩ := w
  · exact w ▸ List.Subset.trans sub (freed_sub γ _ _)
  cases e
  have seen : γ.live τ = some (bare k) := by rw [m.live, live]; rfl
  rcases y with _ | y
  · rw [← (v name).2, ended] at live; cases live
  rw [Seen.reported, seen, Option.elim] at value holds
  split_ifs at value holds with agreed
  swap; · exact absurd (add_eq_left.1 value) (by decide)
  rw [w, Seen.next, seen, Option.elim, if_pos ⟨agreed, fun j _ => m.e ▸ holds j⟩]
  exact List.cons_subset_cons _ sub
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
      (γ.next g R κ (.sum x r name)) (freed_sub γ (.sum x r name)) (fun _ _ _ m v => m.next (v name)) _ _ (go · d) (zero · d)))
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, name⟩ | q | ⟨p, ρ⟩ <;>
    refine (held_host ..).trans_le (le_of_le_of_eq ?_ (held_host ..).symm) <;> simp only [relaying, guarded]
  case add =>
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact ((plain_le H fits cap ex pk l (.add e) nofun (γ.next g R κ (.add e)) (freed_sub γ (.add e))
      (fun _ _ _ m v => m.next v) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a))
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
      (fun _ _ _ m v => ⟨v.1 ▸ m.e, v.2 ▸ m.blocks, v.2 ▸ m.live⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a))
  exacts [pass (.ora z) r name nofun F F' go zero _, pass (.more x) r name nofun F F' go zero _, pass (.tell τ) r name nofun F F' go zero _]
omit fits cap ex pk
variable (C R g κ)
def left := ((shown (sums C R H g) (·.1.1)).under (passing (toHeld R _) _) h).under (guard R) fun e => e.elim
def right := (signer C R H g).under (toHeld R _) h
theorem left_host (x γ t F) : avg ((left C R H g h).host x ((κ, γ), t)) F =
    avg (γ.send R κ ((sums C R H g).under (toHeld R _) h).host x t) fun r => F (r.1, (κ, γ.next g R κ x r.1), r.2) :=
  (avg_under ..).trans ((val_map ..).trans (val_guarding g R κ ((sums C R H g).under (toHeld R _) h).host
    (fun _ _ _ => (held_host ..).trans ((val_mapped ..).trans (sums_reads ..))) ..))
theorem left_fin (o γ d s c) : (left C R H g h).fin o ((κ, γ), d, (κ, s), c) = avg (fixed g (Up.Held.forging o κ.table.pk γ.freed))
    fun b => PMF.pure (b && decide (R.Short κ (added κ.table s.e) ∧ R.Exact κ)) true :=
  (val_pure ..).trans ((val_pure ..).trans (flooded_fin ..))
theorem right_fin (o d s k u n) : (right C R H g h).fin o (d, s, (k, u, ()), n) = fixed g (Up.Held.forging o k.1.pk n.freed) true :=
  (val_pure ..).trans ((val_pure ..).trans (fin_on ..))
theorem left_stays : Stays (left C R H g h) fun s => ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2 :=
  (Stays.under (M := shown (sums C R H g) (·.1.1)) (sums_stay R H g) (passing (toHeld R _) _) h).under (guard R) _
theorem left_lost (o) (s : (left C R H g h).σ) (d : ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2) : (left C R H g h).fin o s = 0 := by
  obtain ⟨γ, b, ⟨κ, s⟩, c⟩ := s
  refine (val_pure ..).trans ((val_pure ..).trans ((flooded_fin ..).trans ?_))
  rcases d with d | d
  exacts [by simp [show ¬ R.Exact κ from d, avg], by simp [d.2, avg]]
theorem signer_first (F) : avg (signer C R H g).first F = avg (fixed g (Two.Up.start E)) fun κ =>
    F (κ.table.toPublic, (tableOf g κ.table.toPublic, Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Freed.start) := by
  have e : Two.Sign.start E = (fun κ => (κ.table.toPublic, κ.k, E.key κ.x)) <$> Two.Up.start E := rfl
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) ((congrArg _ e).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ℝ≥0∞) := (reads_marked C g).yields f
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
variable {C R}
theorem guarded_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (B) : (left C R H g h).worth B ≤ (right C R H g h).worth B := by
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) ((first_under ..).trans (signer_first ..)).symm)
  obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_)
    (val_start R g h _ (signer_reads R H g · 0 0) ..).symm)
  refine (val_pure ..).trans_le ?_
  by_cases ex : R.Exact κ
  swap; · exact ((left_stays C R H g h).zero (left_lost C R H g h) _ _ (.inl ex)).trans_le zero_le
  refine val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Linked C R H g κ γ a b) _ (left_lost C R H g h)
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, .start, rfl, by rw [table]; rfl, .start, .start,
      fun _ _ e => by simp [Held.State.start, Up.Tries.start] at e, .start, List.Subset.refl _⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, n, rfl, rfl, -, -, -, -, sub⟩
    refine (left_fin ..).trans_le (le_of_le_of_eq (le_trans ?_ ((fair E).1 g o _ _ _ sub)) (right_fin ..).symm)
    rw [pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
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
theorem known : Known := fun C H E S R eK a r B => by
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  rw [← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' (leftPart C R H) (rightPart C R H) B B fun t => ?_
  rw [left_eq, right_eq]
  exact guarded_le H _ _ r.fits r.tries B
end Graupel.Release
