import Graupel.Proof.OneMore.EndUnseen
import Graupel.Statement.OneMore.Tally
open Common.Hop Graupel.OneMore
/-! # Graupel: below the layer drop, a forgery sits at an unwritten point with a fixed share of its chance -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
open Graupel.OneMore (Tally tallying drop)
open Common (Layer Nothing)
section
variable {Q Z α β σ υ I Q' α' : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type}
/-- In each run under the host h, with any answers to side calls, the output and the host's state meet P. -/
def Sure (h : (x : Q) → σ → PMF (R x × σ)) (P : α → σ → Prop) : Prog (Q ⊕ Z) (Two R V) α → σ → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Sure h P (k b) s
  | .ask (.inl x) k, s => ∀ r ∈ (h x s).support, Sure h P (k r.1) r.2
  | .ask (.inr _) k, s => ∀ v, Sure h P (k v) s
variable {h : (x : Q) → σ → PMF (R x × σ)}
theorem Sure.bind {P : β → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {f : α → Prog (Q ⊕ Z) (Two R V) β} {s}
    (u : Sure h (fun a s => Sure h P (f a) s) p s) : Sure h P (p >>= f) s := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => rcases x with x | z; exacts [fun r m => ih r.1 (u r m), fun v => ih v (u v)]
theorem Sure.mono {P P' : α → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {s} (u : Sure h P p s) (e : ∀ a s, P a s → P' a s) :
    Sure h P' p s := by
  induction p generalizing s with
  | ret a => exact e _ _ u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => rcases x with x | z; exacts [fun r m => ih r.1 (u r m), fun v => ih v (u v)]
theorem Sure.serve {H : (x : Q') → υ → Prog (Q ⊕ Z) (Two R V) (R' x × υ)} {J : υ → σ → Prop}
    (step : ∀ x m s, J m s → Sure h (fun r s => J r.2 s) (H x m) s) (p : Prog Q' R' α) :
    ∀ m s, J m s → Sure h (fun r s => J r.2 s) (p.serve H m) s := by
  induction p with
  | ret a => exact fun _ _ j => j
  | draw q k ih => exact fun m s j b => ih b m s j
  | ask x k ih => exact fun m s j => Sure.bind ((step x m s j).mono fun r s' j' => ih r.1 r.2 s' j')
theorem Sure.support (ν : (z : Z) → PMF (V z)) {P : α → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {s} (u : Sure h P p s) :
    ∀ r ∈ (lawWith h (aside ν p) s).support, P r.1 r.2 := by
  have all (T) : ∀ r ∈ (lawWith h (p.serve (keeps ν) T) s).support, P r.1.1 r.2 := by
    induction p generalizing s T with
    | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact u
    | draw q k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (u b) T r m
    | ask x k ih =>
      intro r m
      rcases x with x | z
      · obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b.1 (u b hb) T r m
      · replace m : r ∈ (lawWith h (keeps ν (.inr z) T >>= fun y => (k y.1).serve (keeps ν) y.2) s).support := m
        simp only [keeps] at m; split at m
        · exact ih _ (u _) T r m
        · obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (u b) _ r m
  intro r m
  rw [aside, Lock.with_map, PMF.mem_support_map_iff] at m
  obtain ⟨y, m, rfl⟩ := m
  exact all _ y m
/-- A program that gives the value a and leaves the state as it is. -/
theorem Sure.of {P : β → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {f : α → Prog (Q ⊕ Z) (Two R V) β} {s a}
    (y : Yields (Sure h P · s) p a) (u : Sure h P (f a) s) : Sure h P (p >>= f) s := (y f).mpr u
theorem Sure.at {P : α → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {s a} (y : Yields (Sure h P · s) p a) (u : P a s) :
    Sure h P p s := bind_pure p ▸ (y pure).mpr u
end
theorem yields_after {Z β ρ δ X : Type} {V : Z → Type} (C : Caps) {ev : Over V β ρ δ → X} {hash} {v : Bytes → Out}
    (h : ∀ y, Yields ev (hash y) (v y)) (pk : PK) {t : Tally} {y : Open} {m} (lt : t.count < C.tries) (e : y.m = some m) (r) :
    Yields ev (t.after C hash pk (.use (.moment y)) (some r)) (let p := y.cells pk.A (muOf v pk m) r.1
      { t with count := t.count + 1, picks := update t.picks y.τ ((firstGood (ballsOf v fun j => v (p j))).map p) }) := by
  simp only [Tally.after, e, Option.elim, if_pos lt]
  exact (yields_digest h _ _).bind ((Yields.each fun j => h _).bind ((yields_balls h _).bind (.pure _)))
variable (C : Caps) {E : Engine} (G : (z : Inner) → z.Ans) (k : Plain)

/-! ## The notes of the layer are those of the game -/
def dropHash (y : Bytes) : Over Inner.Ans (Fin 8) Unit Out := call (Sum.inl (Call.ora (Sum.inl (Base.h y))))
theorem watched_hash (s : Full E) (y) : watched C E G k (.ora (.inl (.h y))) s = .pure (seen G (vis s.1.2) y, s) := by
  rw [watched, answers, serve_ora, show (twin C E true k).ora s.1.2 (.inl (.h y)) = read call (vis s.1.2) y from rfl,
    ((yields_vis G _ y).map _).fixed, PMF.pure_map]; rfl
theorem yields_drop {δ : Type} (P : δ → Full E → Prop) (s : Full E) (y) :
    Yields (Sure (watched C E G k) P · s) (dropHash y) (seen G (vis s.1.2) y) := fun f => propext (by
  show (∀ r ∈ (watched C E G k (.ora (.inl (.h y))) s).support, Sure _ P (f r.1) r.2) ↔ _
  simp only [watched_hash, PMF.mem_support_pure_iff, forall_eq])
structure Agrees (m : PK × Tally) (s : Full E) : Prop where
  (key : m.1 = k.pk) (tame : Tame s) (owned : ∀ z, s.2.own z = none → s.1.2.1 z = none)
  (count : m.2.count ≤ s.1.1.used.length) (locked : m.2.locked = s.2.locked)
  picks : take 64 (truth G k.pk.encode) ∈ s.1.1.mus ∨ m.2.picks = s.2.picks
theorem owned_step (x s) (h : ∀ z, s.2.own z = none → s.1.2.1 z = none) :
    ∀ r ∈ (watched C E G k x s).support, ∀ z, r.2.2.own z = none → r.2.1.2.1 z = none := fun r hr z u => by
  obtain ⟨-, -, ⟨-, b, c, -⟩ | ⟨y, m, w, q, b, -, -, -, -, -, c, d⟩⟩ := watched_moves C E G k x s r hr
  · exact b ▸ h z (c ▸ u)
  · rw [d] at u; simp only [Ghost.opened, Owners.put] at u
    split_ifs at u with n
    exact (c.1 z n).1.trans (h z u)
/-- After a moment, the points show values whose first good challenge is the pick. -/
theorem shown_pick (good : Apart k.pk.A) {x : Open} {b m} (s : Full E) (h : Ready C x s.1.1 b) (e : x.m = some m) :
    ∀ r ∈ (watched C E G k (.use (.moment x)) s).support, ∀ v ∈ r.1, let y := x.cells k.pk.A (muOf (seen G (vis s.1.2)) k.pk m) v.1
      r.2.2.picks = update s.2.picks x.τ ((firstGood (ballsOf (seen G (vis r.2.1.2)) fun j => seen G (vis r.2.1.2) (y j))).map y) := by
  intro r hr
  by_contra n
  let bad (r : InReply (.use (.moment x)) × Full E) : ℝ≥0∞ := if ∀ v ∈ r.1, let y := x.cells k.pk.A (muOf (seen G (vis s.1.2)) k.pk m) v.1
    r.2.2.picks = update s.2.picks x.τ ((firstGood (ballsOf (seen G (vis r.2.1.2)) fun j => seen G (vis r.2.1.2) (y j))).map y) then 0 else 1
  have one {f out T} (q) (hq : q ∈ (after k.pk.A k.T f (ballsOf (seen G (vis s.1.2)) f) out).support)
      (a : vis T = (vis s.1.2).put (x.cells k.pk.A (muOf (seen G (vis s.1.2)) k.pk m) q.1) f) :
      bad (next E k s (muOf (seen G (vis s.1.2)) k.pk m) q T) ≤ 0 := by
    refine (if_pos ?_).le
    rintro _ ⟨⟩
    simp only [next, Ghost.opened, a, SetAt.seen_put _ _ _ _ _ _ good, SetAt.balls_put, ← after_held q hq, Option.map_map]
    rfl
  have zero : avg (watched C E G k (.use (.moment x)) s) bad = 0 := by
    rw [avg_opened C E G k good s h e]
    refine add_eq_zero.2 ⟨mul_eq_zero.2 (.inr (le_antisymm ?_ zero_le)), mul_eq_zero.2 (.inr (le_antisymm ?_ zero_le))⟩
    · exact (avg_le_avg fun o _ => (avg_le_avg fun u _ => (avg_le_avg fun q hq => one q hq
        (vis_first _ _ (cells_inj good ..) ..)).trans (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
    · exact (avg_le_avg fun o _ => (avg_le_avg fun q hq => one q hq (vis_erase ..)).trans (avg_const ..).le).trans (avg_const ..).le
  have := ENNReal.tsum_eq_zero.1 zero r
  rw [show bad r = 1 from if_neg n, mul_one] at this
  exact hr this
theorem tally_step (good : Apart k.pk.A) (x m s) (j : Agrees G k m s) :
    Sure (watched C E G k) (fun r s => Agrees G k r.2 s) (tallying C dropHash x m) s := by
  intro r hr
  obtain ⟨tame, sub⟩ := tame_step C E G k x s j.tame r hr
  have own := owned_step C G k x s j.owned r hr
  obtain ⟨⟨-, -, lock, -⟩, up, move⟩ := watched_moves C E G k x s r hr
  obtain ⟨pk, t⟩ := m
  obtain rfl : pk = k.pk := j.key
  refine Sure.bind (f := fun a => pure (r.1, k.pk, a)) ?_
  obtain ⟨-, -, -, same, calm⟩ | ⟨y, m, w, q, b, rfl, e, u, ready, a, c, d⟩ := move
  · have keep (l) (e : l = r.2.2.locked) : Agrees G k (k.pk, { t with locked := l }) r.2 :=
      ⟨rfl, tame, own, j.count.trans up, e, j.picks.imp (sub ·) (·.trans same.symm)⟩
    obtain ⟨r, s'⟩ := r
    rcases x with _ | _ | y | y
    · exact keep _ (j.locked.trans lock.symm)
    · exact keep _ (j.locked.trans lock.symm)
    · rcases r with _ | v
      · exact keep _ (j.locked.trans lock.symm)
      · obtain e | e := calm y rfl
        swap; · cases e
        simp only [Tally.after, e, Option.elim, ite_self]
        exact keep _ (j.locked.trans lock.symm)
    · cases r
      exacts [keep _ (j.locked.trans lock.symm), keep _ ((congrArg (_ :: ·) j.locked).trans lock.symm)]
  · have shown := shown_pick C G k good s ready e r hr
    obtain ⟨r, s'⟩ := r
    obtain rfl := eq_of_heq u
    have lt : t.count < C.tries := j.count.trans_lt ready.2.2.2
    refine Sure.at (yields_after C (yields_drop C G k _ s') k.pk lt e _) ?_
    show Agrees G k (k.pk, _) s'
    refine ⟨rfl, tame, own, ?_, j.locked.trans lock.symm, ?_⟩
    · show t.count + 1 ≤ s'.1.1.used.length
      rw [show s'.1.1 = _ from a]; exact Nat.succ_le_succ j.count
    · refine or_iff_not_imp_left.2 fun n => ?_
      rw [show s'.2.picks = _ from shown _ rfl, mu_free G tame.cells _ n, mu_free G j.tame.cells _ fun v => n (sub v),
        ← j.picks.resolve_left fun v => n (sub v)]
/-- The point of the output was picked by no attempt whose lock answered. -/
def Off (o : Output) (s : Full E) : Prop := Tame s ∧ (∀ z, s.2.own z = none → s.1.2.1 z = none) ∧
  (take 64 (truth G k.pk.encode) ∈ s.1.1.mus ∨ ∀ f ∈ o, ∀ τ ∈ s.2.locked, s.2.picks τ ≠ some (point (seen G (vis s.1.2)) k.pk f))
variable (E) in
def outset : Full E := ((.start, fun _ => none, fun _ => none), ⟨fun _ => none, fun _ => none, []⟩)
theorem dropped (good : Apart k.pk.A) (key : (⟨k.given.1, k.given.2.1, high k.given.2.2⟩ : PK) = k.pk) (B) :
    ∀ r ∈ (lawWith (watched C E G k) ((drop C).run B k.given) (outset E)).support, Off G k r.1 r.2 := by
  refine Sure.support _ ?_
  show Sure _ _ ((B k.given).serve (tallying C dropHash) (⟨k.given.1, k.given.2.1, high k.given.2.2⟩, .start) >>= fun r =>
    (drop C).last r.1 r.2) _
  refine Sure.bind ((Sure.serve (J := Agrees G k) (tally_step C G k good) _ _ _
    ⟨key, ⟨fun _ h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim⟩, fun _ _ => rfl, le_rfl, rfl, .inr rfl⟩).mono ?_)
  rintro ⟨_ | f, pk, t⟩ s j
  · exact ⟨j.tame, j.owned, .inr nofun⟩
  obtain rfl : pk = k.pk := j.key
  refine .of (yields_recompute (yields_drop C G k _ s) _ _ _) ⟨j.tame, j.owned, j.picks.imp_right fun e g hg τ l p => ?_⟩
  dsimp only at hg; split_ifs at hg with c
  · cases hg; exact c.1 ⟨τ, j.locked ▸ l, e ▸ p⟩
  · cases hg

/-! ## The share of unwritten points -/
variable (E)
def anywhere := event E G k fun _ _ => True
def unwrittenAt := event E G k fun s z => s.1.2.1 z = none
theorem last_split (o s) (h : Off G k o s) : anywhere E G k o s ≤
    (∑' τ, hit E G k false τ true o s + ∑' τ, hit E G k true τ true o s) + unwrittenAt E G k o s := by
  rw [anywhere, event]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨f, rfl, valid, n, -⟩ := w
  by_cases e : s.1.2.1 (point (seen G (vis s.1.2)) k.pk f) = none
  · exact le_add_left (if_pos ⟨f, rfl, valid, n, e⟩).ge
  obtain ⟨τ, own⟩ := Option.ne_none_iff_exists'.1 (mt (h.2.1 _) e)
  have e' := Option.isSome_iff_ne_none.2 e
  refine le_add_right ?_
  by_cases l : τ ∈ s.2.locked
  · exact le_add_left (le_trans (by exact (if_pos ⟨f, rfl, valid, n, own, ⟨l, (h.2.2.resolve_left
      (off_key G h.1.cells k.pk ▸ n :)) f rfl τ l⟩, e'⟩).ge) (ENNReal.le_tsum τ))
  · exact le_add_right (le_trans (by exact (if_pos ⟨f, rfl, valid, n, own, l, e'⟩).ge) (ENNReal.le_tsum τ))
theorem hits_le (o s) : ∑' τ, hit E G k false τ false o s + ∑' τ, hit E G k true τ false o s ≤ unwrittenAt E G k o s := by
  rw [← ENNReal.tsum_add]
  by_cases w : ∃ late τ, hit E G k late τ false o s ≠ 0
  swap; · simp only [fun l τ => not_not.1 fun n => w ⟨l, τ, n⟩, add_zero, tsum_zero, zero_le]
  obtain ⟨late, τ, w⟩ := w
  obtain ⟨f, rfl, valid, n, own, l, e⟩ : Won _ _ _ _ o := by_contra fun c => w (if_neg c)
  have one (l τ') (ne : τ' ≠ τ) : hit E G k l τ' false (some f) s = 0 :=
    if_neg fun ⟨_, e', u⟩ => by cases e'; exact ne (Option.some.inj (u.2.2.1.symm.trans own))
  rw [tsum_eq_single τ fun τ' ne => by rw [one _ _ ne, one _ _ ne, add_zero]]
  rw [unwrittenAt, event, if_pos ⟨f, rfl, valid, n, Option.not_isSome_iff_eq_none.1 (by simp [e])⟩]
  have most (l) : hit E G k l τ false (some f) s ≤ 1 := by
    unfold hit event; generalize Won _ _ _ _ _ = P; split_ifs; exacts [le_rfl, zero_le]
  by_cases m : τ ∈ s.2.locked
  · rw [show hit E G k false τ false (some f) s = 0 from event_zero fun _ u => u.2.1 m, zero_add]; exact most _
  · rw [show hit E G k true τ false (some f) s = 0 from event_zero fun _ u => m u.2.1.1, add_zero]; exact most _
theorem watched_le (good : SetAt.Good k.pk.A) (luck : Lucky G) (key : (⟨k.given.1, k.given.2.1, high k.given.2.2⟩ : PK) = k.pk) (B) :
    val (watched C E G k) (anywhere E G k) ((drop C).run B k.given) (outset E) ≤
      .ofReal unseen * val (watched C E G k) (unwrittenAt E G k) ((drop C).run B k.given) (outset E) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  refine (avg_le_avg fun r hr => last_split E G k _ _ (dropped C G k good.2 key B r hr)).trans ?_
  generalize (drop C).run B k.given = p
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, avg_add, avg_add, avg_tsum, avg_tsum]
  refine add_le_add ((add_le_add (ENNReal.tsum_le_tsum fun τ => early_le C E G k τ good p _ fun _ e => by cases e)
    (ENNReal.tsum_le_tsum fun τ => late_le C E G k τ good luck p _ ⟨fun _ h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim⟩ fun _ e => by cases e)).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [val]
  rw [← avg_tsum, ← avg_tsum, ← avg_add]
  exact avg_le_avg fun r _ => hits_le E G k _ _
end Graupel.Proof.Sign.Once
