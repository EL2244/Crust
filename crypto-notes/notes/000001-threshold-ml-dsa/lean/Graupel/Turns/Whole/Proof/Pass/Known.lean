import Graupel.Proof.Release.Known
import Graupel.Turns.Whole.Proof.Pass.Guard
import Graupel.Turns.Whole.Proof.Pass.KnownStep
import Graupel.Turns.Whole.Proof.Pass.Sums
open Common.Hop Graupel.Proof
/-! # Graupel with tokens: a lock that opens at the signer with tokens belongs to an attempt that the layer guard lists -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Below
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Up (avg_under host_on val_call val_route law_side first_under first_on fin_on fix_comp compare')
open Graupel.Proof.Up.Sums (tableOf)
open Graupel.Proof.Two Graupel.Proof.Two.Up.Tokens Graupel.Proof.Two.Up.Tokens.Held
open Graupel.LastMessage (Does)
open Graupel.Release (Freed Stays given shown first_passing sidePart side_eq)
open scoped ENNReal
variable {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Offsets.Cell 128 → S.Share × Values) {σ δ : Type}

/-! ## The layer toHeld over any host -/
section
variable (K : (x : Held.Call S) → σ → PMF (x.Reply × σ))
theorem val_asked (x F u) : val (Up.beside h K) F (Held.asked x) u = avg (K x u) fun r => F r.1 r.2 := val_call _ (Sum.inl x) ..
theorem val_mapped (x : Held.Call S) (f : x.Reply → δ) (F u) :
    Hop.val (Up.beside h K) F (f <$> Held.asked x) u = avg (K x u) fun r => F (f r.1) r.2 := (val_map ..).trans (val_asked ..)
theorem held_host {α : Type} (M : Up.Fix (Sign.Public E) (Held.Call.Reply (S := S)) α) (x d u F) :
    avg ((M.under (toHeld R α) h).host x (d, u)) F = val (Up.beside h M.host) (fun r t => F (r.1, r.2, t)) (relaying R x d) u :=
  avg_under ..
theorem val_bared (q d F u) : val (Up.beside h K) F (Held.bare R q d) u = avg (Held.ans R h (Held.thin R) q d) (F · u) := by
  have := (Offsets.keeps_via fun c : Offsets.Cell 128 => (call (Sum.inr c) : Held.Under S _)).answer R.targets .nothing call
    (fun ρ j => sample (Held.thin R ρ j)) q d
  simp only [Sign.Table.via_call, Sign.Table.via_sample] at this
  rw [Held.bare, ← this, ← fixed_answer R h _ h call fun _ => rfl]
  exact val_route (fun _ _ => law_side ..) ..
section
variable {h K} {σ' : Type} {K' : (x : Held.Call S) → σ' → PMF (x.Reply × σ')} {F : δ → σ → ℝ≥0∞} {F' : δ → σ' → ℝ≥0∞} {u : σ} {u' : σ'}
theorem both_pure {a} (e : F a u ≤ F' a u') : Hop.val (Up.beside h K) F (pure a) u ≤ Hop.val (Up.beside h K') F' (pure a) u' := by
  rwa [val_pure, val_pure]
theorem both_bared {q d k} (e : ∀ y, Hop.val (Up.beside h K) F (k y) u ≤ Hop.val (Up.beside h K') F' (k y) u') :
    Hop.val (Up.beside h K) F (Held.bare R q d >>= k) u ≤ Hop.val (Up.beside h K') F' (Held.bare R q d >>= k) u' := by
  rw [val_bind, val_bind, val_bared, val_bared]; exact avg_le_avg fun y _ => e y
end
theorem val_start (reads : ∀ z u F, avg (K (.sum (.ora z) 0 0) u) F = F (g z, u)) (α i F u) :
    val (Up.beside h K) F ((toHeld R α).first i) u = avg (unif _) fun a =>
      F ((i, (R.targets.shared 0 a).1), ⟨tableOf g i, (R.targets.shared 0 a).2, fun _ => none⟩) u := by
  have read {δ : Type} (z) (F : δ → σ → ℝ≥0∞) (k) :
      val (Up.beside h K) F (Held.asked (.sum (.ora z) 0 0) >>= k) u = val _ F (k (g z)) u :=
    (val_bind ..).trans ((val_asked ..).trans (reads ..))
  exact (read ..).trans ((read ..).trans ((read ..).trans ((val_bind ..).trans ((val_sample ..).trans
    (congrArg _ (funext fun _ => val_pure ..))))))
end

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
  let ok : (y : (Sign.Top ⊕ SumRequest tableSampler) ⊕ Empty) → Two (SmudgeReply tableSampler (Sign.Top.Ans E)) Nothing y → Prop
    | .inl (.inl z), o => o = g z
    | _, _ => True
  have d : Does ok (fun _ => True) (fun y => Changed R g κ.table s y.2 x y.1)
      (serve R C H κ.table (Held.asking R κ) (fun T ρ => Held.listing ((R.weights T ρ).at (S.whole κ))) x s) := by
    rcases x with e | ⟨x, r, off⟩ | ρ
    · exact rfl
    · have up (δ : Type) (P : δ → Prop) (z) : Sign.Yields (Does ok (fun _ => True) P) (Up.Sums.up z) (g z) :=
        fun k => propext ⟨fun u => u.2 _ rfl, fun u => ⟨trivial, fun _ e => e ▸ u⟩⟩
      refine (sum_moves (c := Held.asking R κ (added κ.table s.e)) C κ.table s.e (fun _ _ => up) s x r off 0).mono fun y u n => ?_
      rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact u | (obtain ⟨_ | _, _⟩ := y <;> exact u)
    · rw [serve]; split_ifs
      exacts [.over (Two.Whole.Wide.Ground.does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  intro r m
  obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine Does.support (h := Up.Held.flooding R.most g H _) ?_
    (d.map (P' := fun y => Changed R g κ.table s y.2.2 x y.1) fun _ u => u) c u mu
  rintro ((z | y) | e) l r m <;> try trivial
  obtain rfl := (PMF.mem_support_pure_iff _ _).1
    ((congrArg (r ∈ PMF.support ·) (host_on (Sign.Top.dist E) _ _ _ g (Sum.inl z) l)).mp m); rfl
variable {κ : Proof.Up.Keys E}
variable (C κ) in
/-- The states of both games, below the layer toHeld, and the state γ of guard. -/
def Joined (γ : Seen S) (a : (sums C R H g).σ) (b : (signer C R H g).σ) : Prop := ∃ s c u zs n, a = ((κ, s), c) ∧
  b = ((κ.table, lowered R κ zs s), ((κ.k, E.key κ.x), (u, ()), Held.entries zs s.t), n) ∧ Good C R κ s c ∧ Linked R κ zs s.t u ∧
  Noted g κ s.t n ∧ Mirror g κ γ s ∧ n.freed ⊆ γ.freed
variable {R g} (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (ex : R.Exact κ) (pk : κ.k.pk = κ.table.pk)
include fits cap ex pk
/-- One request, after which guard has the state γ'. -/
theorem call_le {γ a b} (l : Joined C R H g κ γ a b) (y : Held.Call S) (γ' : y.Reply → Seen S)
    (follows : ∀ r (s s' : Held.State S (Vec 5 Fq)), Mirror g κ γ s → Changed R g κ.table s s' y r → Mirror g κ (γ' r) s' ∧
      ∀ n n', Grown g κ y s s' n n' → n.freed ⊆ γ.freed → n'.freed ⊆ (γ' r).freed) (G G')
    (go : ∀ r a b, Joined C R H g κ (γ' r) a b → G (r, a) ≤ G' (r, b)) (zero : ∀ r a, Long R a.1.1 a.1.2 → G (r, a) = 0) :
    avg ((sums C R H g).host y a) G ≤ avg ((signer C R H g).host y b) G' := by
  obtain ⟨s, c, u, zs, n, rfl, rfl, good, tied, named, m, sub⟩ := l
  refine (avg_le_avg (F' := fun r => if Changed R g κ.table s r.2.1.2 y r.1 then G r else 0) fun r a =>
    (if_pos (sums_change R H g y κ s c r a)).ge).trans (flooded_step H given fits cap ex pk y good tied named _ G'
      (fun a b c d => ?_) fun r a d => by split_ifs; exacts [zero r a d, rfl])
  split_ifs with e
  exacts [go _ _ _ ⟨_, _, _, _, _, rfl, rfl, a, b, c, (follows _ _ _ m e).1, (follows _ _ _ m e).2 _ _ d sub⟩, zero_le]
omit fits cap ex pk in
/-- A lock that opens below is listed by guard. -/
theorem grown_le {γ : Seen S} {s s' : Held.State S (Vec 5 Fq)} (m : Mirror g κ γ s) {x r off name y}
    (v : Moved g R κ.table s s' (.sum x r name) y) {n n'} (w : Grown g κ (.sum x r off) s s' n n') (sub : n.freed ⊆ γ.freed) :
    n'.freed ⊆ (γ.next g R κ (.sum x r name) y).freed := by
  obtain w | ⟨τ, l', _, _, k, e, told, ended, holds, w⟩ := w
  · exact w ▸ List.Subset.trans sub (next_freed γ _ _)
  cases e
  rcases y with _ | y
  · rw [v.2.2, told] at ended; cases ended
  rw [w, Seen.next, m.live τ k (.inr told), Option.elim, if_pos (show γ.Frees R κ _ l' from fun j _ => m.e ▸ holds j)]
  exact List.cons_subset_cons _ sub
theorem guarded_step {γ a b} (l : Joined C R H g κ γ a b) (x : Ask S) (d : Bare S) (F F')
    (go : ∀ r d a b, Joined C R H g κ (γ.next g R κ x r) a b → F (r, d, a) ≤ F' (r, d, b))
    (zero : ∀ r d a, Long R a.1.1 a.1.2 → F (r, d, a) = 0) :
    avg (((sums C R H g).under (toHeld R _) h).host x (d, a)) F ≤ avg (((signer C R H g).under (toHeld R _) h).host x (d, b)) F' := by
  have pass (x : Up.Tokens.Sums.Call) (r name)
      (F : x.Reply E × Bare S × (sums C R H g).σ → ℝ≥0∞) (F' : x.Reply E × Bare S × (signer C R H g).σ → ℝ≥0∞)
      (go : ∀ y d a b, Joined C R H g κ (γ.next g R κ (.sum x r name) y) a b → F (y, d, a) ≤ F' (y, d, b))
      (zero : ∀ y d a, Long R a.1.1 a.1.2 → F (y, d, a) = 0) (off) :
      val (Up.beside h (sums C R H g).host) (fun y t => F (y.1, y.2, t)) ((·, d) <$> Held.asked (.sum x r off)) a ≤
      val (Up.beside h (signer C R H g).host) (fun y t => F' (y.1, y.2, t)) ((·, d) <$> Held.asked (.sum x r off)) b := by
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact call_le H fits cap ex pk l (.sum x r off) (γ.next g R κ (.sum x r name))
      (fun _ _ _ m v => ⟨m.next (v name), fun _ _ => grown_le m (v name)⟩) _ _ (go · d) (zero · d)
  have calm {y : Held.Call S} (no : ∀ x r off, y ≠ .sum x r off) {s s' : Held.State S (Vec 5 Fq)} {n n'} (w : Grown g κ y s s' n n') :
      n'.freed = n.freed := w.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => no _ _ _ e
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;>
    refine (held_host ..).trans_le (le_of_le_of_eq ?_ (held_host ..).symm) <;> simp only [relaying, guarded]
  case add =>
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    exact call_le H fits cap ex pk l (.add e) (γ.next g R κ (.add e)) (fun _ _ _ m v => ⟨m.next v, fun _ _ w sub =>
      calm (fun _ _ _ e => by cases e) w ▸ List.Subset.trans sub (next_freed γ (.add e) _)⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a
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
    exact call_le H fits cap ex pk l (.list ρ) (fun _ => γ) (fun _ _ _ m v => ⟨⟨v.1 ▸ m.e, v.2 ▸ m.blocks, v.2 ▸ m.live⟩,
      fun _ _ w sub => calm (fun _ _ _ e => by cases e) w ▸ sub⟩) _ _ (fun _ a b => go _ _ a b) fun _ a => zero _ _ a
  case token =>
    rw [val_map, val_map, val_sample, val_sample]
    exact avg_le_avg fun _ _ => go _ d _ _ l
  exacts [pass (.ora z) r name F F' go zero _, pass (.more x) r name F F' go zero _, pass (.tell τ) r name F F' go zero _,
    pass (.close τ l') r name F F' go zero _, pass (.verdict τ j x) r name F F' go zero _, pass (.respond τ) r name F F' go zero _]
omit fits cap ex pk
variable (C R g κ)
def left := ((shown (sums C R H g) (·.1.1)).under (Release.passing (toHeld R _) _) h).under (Pass.guard R) fun e => e.elim
def right := (signer C R H g).under (toHeld R _) h
theorem left_host (x γ t F) : avg ((left C R H g h).host x ((κ, γ), t)) F =
    avg (((sums C R H g).under (toHeld R _) h).host x t) fun r => F (r.1, (κ, γ.next g R κ x r.1), r.2) :=
  (avg_under ..).trans ((val_map ..).trans (val_guarding g R κ ((sums C R H g).under (toHeld R _) h).host
    (fun _ _ _ => (held_host ..).trans ((val_mapped ..).trans (sums_reads ..))) ..))
theorem left_fin (o γ d s c) : (left C R H g h).fin o ((κ, γ), d, (κ, s), c) = avg (fixed g (Up.Held.forging o κ.table.pk γ.freed))
    fun b => PMF.pure (b && decide (R.Short κ (added κ.table s.e) ∧ R.Exact κ)) true :=
  (val_pure ..).trans ((val_pure ..).trans (flooded_fin ..))
theorem right_fin (o d s k u n) : (right C R H g h).fin o (d, s, (k, u), n) = fixed g (Up.Held.forging o k.1.pk n.freed) true :=
  (val_pure ..).trans ((val_pure ..).trans (fin_on ..))
theorem left_stays : Stays (left C R H g h) fun s => ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2 :=
  (Stays.under (M := shown (sums C R H g) (·.1.1)) (sums_stay R H g) (Release.passing (toHeld R _) _) h).under (Pass.guard R) _
theorem left_lost (o) (s : (left C R H g h).σ) (d : ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2) : (left C R H g h).fin o s = 0 := by
  obtain ⟨γ, b, ⟨κ, s⟩, c⟩ := s
  refine (val_pure ..).trans ((val_pure ..).trans ((flooded_fin ..).trans ?_))
  rcases d with d | d
  exacts [by simp [show ¬ R.Exact κ from d, avg], by simp [d.2, avg]]
theorem signer_first (F) : avg (signer C R H g).first F = avg (fixed g (Two.Up.start E)) fun κ => F (κ.table.toPublic,
    (tableOf g κ.table.toPublic, Held.State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Freed.start) := by
  have e : Two.Sign.start E = (fun κ => (κ.table.toPublic, κ.k, E.key κ.x)) <$> Two.Up.start E := rfl
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) ((congrArg _ e).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ℝ≥0∞) := (reads_marked C g).yields f
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
variable {C R}
theorem guarded_le (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (B) : (left C R H g h).worth B ≤ (right C R H g h).worth B := by
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) ((first_under ..).trans (signer_first ..)).symm)
  obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_)
    (val_start R g h _ (signer_reads R H g · 0 0) ..).symm)
  refine (val_pure ..).trans_le ?_
  by_cases ex : R.Exact κ
  swap; · exact ((left_stays C R H g h).zero (left_lost C R H g h) _ _ (.inl ex)).trans_le zero_le
  refine val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Joined C R H g κ γ a b) _ (left_lost C R H g h)
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, 0, .start, rfl, by rw [table]; rfl,
      .start, .start, fun _ _ e => e.elim nofun nofun, .start, List.Subset.refl _⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, zs, n, rfl, rfl, -, -, -, -, sub⟩
    refine (left_fin ..).trans_le (le_of_le_of_eq (le_trans ?_ ((Graupel.fair E).1 g o _ _ _ sub)) (right_fin ..).symm)
    rw [pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex pk l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
variable (C R)
def leftPart : Up.Part ((Pass.guard R).comp ((Release.passing (toHeld R _) (Proof.Up.Keys E)).comp ((Pass.asks R C H given).comp
    (floods (Sign.Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits)))))) (laws (Sign.Top.dist E) (Held.cells S)) :=
  have : IsEmpty (Pass.guard R).Z := inferInstanceAs (IsEmpty Empty)
  (sidePart (asksPart R C H _ given) _).bare _
def rightPart : Up.Part ((toHeld R _).comp ((toSign R C H Sign.Output).comp (tokens C E))) (laws (Sign.Top.dist E) (Held.cells S)) :=
  have : IsEmpty (toSign R C H Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  sidePart ((Up.Part.self (tokens C E)).bare _) _
theorem inner_eq (t) : Game.fix _ ((sidePart (asksPart R C H (SumRequest.ideal (2 ^ C.bits)) given)
    (Release.passing (toHeld R _) (Proof.Up.Keys E))).pull t) = (shown (sums C R H fun z => t (.inl z)) (·.1.1)).under
      (Release.passing (toHeld R _) _) fun z => t (.inr z) :=
  (side_eq ..).trans (congrArg (Up.Fix.under · (Release.passing (toHeld R _) (Proof.Up.Keys E)) fun z => t (.inr z))
    (asks_eq R C H _ given fun z => t (.inl z)))
theorem left_eq (t) : Game.fix _ ((leftPart C R H).pull t) = left C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans ((congrArg _ (funext fun e => e.elim)).trans
    (congrArg (Up.Fix.under · (Pass.guard R) fun e => e.elim) (inner_eq C R H t)))
theorem right_eq (t) : Game.fix _ ((rightPart C R H).pull t) = right C R H (fun z => t (.inl z)) fun z => t (.inr z) :=
  (fix_comp ..).trans (congrArg (Up.Fix.under · (toHeld R _) _) ((fix_comp ..).trans (congrArg _ (funext fun e => e.elim))))
theorem _root_.Graupel.Turns.Whole.Pass.known_holds : Pass.Known := fun C H E S R eK a r B => by
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Sign.Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  rw [caller, ← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' (leftPart C R H) (rightPart C R H) B B fun t => ?_
  rw [left_eq, right_eq]
  exact guarded_le H _ _ r.fits r.base.tries B
end Graupel.Turns.Whole.Pass.Below
