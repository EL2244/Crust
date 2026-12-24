import Graupel.Proof.LastMessage.EndRoute
import Graupel.Proof.LastMessage.EndUnseen
import Graupel.Proof.Release.SignBase
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: the advance coin of an attempt stays unseen until its lock opens

A forgery at a point that an attempt wrote last, on a value μ that was not released, is about as likely for each value of
the attempt's advance coin as the coin itself. A call of the lock that releases nothing has a uniform reply. -/
noncomputable section
namespace Graupel.Release.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul muOf length_muOf)
open Graupel.Lock (Stage)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

/-! ## General steps -/
section
variable {Q Z α β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} {τ : Name}
/-- A comparison of two laws along a relation may also use what holds on their supports. -/
theorem avg_on {p : PMF α} {q : PMF β} {c : ℝ≥0∞} (Rel : α → β → Prop)
    (h : ∀ F F', (∀ a b, Rel a b → F a ≤ F' b) → avg p F ≤ c * avg q F') {F F'}
    (u : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → F a ≤ F' b) : avg p F ≤ c * avg q F' := by
  refine (avg_le_avg fun a ha => (if_pos ha).ge).trans ((h (fun a => if a ∈ p.support then F a else 0)
    (fun b => if b ∈ q.support then F' b else ⊤) fun a b r => ?_).trans
      (mul_le_mul_right (avg_le_avg fun b hb => (if_pos hb).le) _))
  split_ifs with ha hb
  exacts [u a ha b hb r, le_top, zero_le, zero_le]
variable (n : Freed) {t u t' u' : Tries β} (x : Sign.Call Z γ)
theorem next_freed : n.freed ⊆ (n.next t u x).freed := by
  rcases x with _ | _ | x | x <;> simp only [Freed.next] <;> (try split) <;> (try split_ifs) <;>
    first | exact List.Subset.refl _ | exact List.subset_cons_self ..
theorem next_mu (old : t.stage τ ≠ .new) : (n.next t u x).mu τ = n.mu τ := by
  rcases x with _ | _ | x | x <;> simp only [Freed.next] <;> (try split) <;> (try split_ifs) <;>
    first | rfl | exact update_of_ne (by rintro rfl; exact old ‹_›) ..
theorem next_off (same : ∀ τ', τ' ≠ τ → t.stage τ' = t'.stage τ') (old : t.stage τ ≠ .new) (old' : t'.stage τ ≠ .new)
    (m : u.mus = u'.mus) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) : n.next t u x = n.next t' u' x := by
  rcases x with _ | _ | x | x
  · rfl
  · rfl
  · by_cases e : x.τ = τ
    · subst e; simp only [Freed.next]
    · simp only [Freed.next, same _ e, m]
  · simp only [Freed.next, same _ (hx x rfl)]
theorem serve_stage (c : Sign.Code R V β γ ρ σ) (C pk s) (old : t.stage τ ≠ .new) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) :
    Leaves (fun r => r.2.1.stage τ = t.stage τ) (c.serve C pk x (t, s)) := by
  rcases x with z | x | x | x
  · exact leaves_map _ fun _ => rfl
  · rw [serve_more]; exact leaves_map _ fun r => by cases r <;> rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact rfl
    obtain ⟨b, h⟩ := h
    have n : τ ≠ x.τ := fun e => old (e ▸ h.2.1)
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact leaves_map _ fun _ => update_of_ne n ..
    | some m' =>
      rw [serve_opens _ _ _ _ h m]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => update_of_ne n ..
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact leaves_map _ fun _ => update_of_ne (hx x rfl).symm ..
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; exact rfl
theorem unlocked_shut (C) (up : (z : Sign.Inner) → Prog Q R z.Ans) {x h h'} (r : ¬ Sign.Released x h) (r' : ¬ Sign.Released x h') :
    unlocked C up true x h = unlocked C up true x h' := by
  simp only [unlocked, r, r', if_false, not_false_eq_true, and_self, if_true]
end

/-! ## The game with the last writer of each point and the record of released values -/
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) (k : Sign.Plain)
abbrev Tracked := Full E × Freed
def tracked (x : Sign.Call Sign.Inner (Fin 8)) (s : Tracked E) : PMF (InReply x × Tracked E) :=
  (watched C E G k x s.1).map fun r => (r.1, r.2, s.2.next s.1.1.1 r.2.1.1 x)
/-- The attempt τ wrote the point last, with the advance coin d, and the μ of the point was not released. -/
def hit (τ : Name) (d : Bool) (o : Sign.Output) (s : Tracked E) :=
  event E G k (fun t z => t.2.1 z = some τ ∧ z.take 64 ∉ s.2.freed ∧ (t.1.2.1 z).isSome = d) o s.1
variable (τ : Name)
/-- An attempt that is open writes no further point. -/
theorem watched_old (x s) (old : s.1.1.stage τ ≠ .new) : ∀ r ∈ (watched C E G k x s).support, r.2.1.1.stage τ ≠ .new ∧
    ∀ z, r.2.2.1 z = some τ → s.2.1 z = some τ ∧ (s.1.2.1 z = none → r.2.1.2.1 z = none) := fun r hr => by
  obtain ⟨-, a, ⟨-, b, c⟩ | ⟨y, m, w, o, d, b, rfl, -, ready, -, e, e'⟩⟩ := watched_moves C E G k x s r hr
  · exact ⟨a τ old, fun z u => ⟨c ▸ u, b ▸ id⟩⟩
  · refine ⟨a τ old, fun z u => ?_⟩
    rw [e'] at u; rw [e]; unfold Owners.put at u
    split_ifs at u with c
    · cases u; exact (old ready.2.1).elim
    · exact ⟨u, moved_off c⟩
theorem watched_stage (x s) (old : s.1.1.stage τ ≠ .new) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) :
    ∀ r ∈ (watched C E G k x s).support, r.2.1.1.stage τ = s.1.1.stage τ := fun r hr => by
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Core.support_fixed G (serve_stage x _ C _ s.1.2 old hx) r' hr'
theorem hit_dead (p s) (old : s.1.1.1.stage τ ≠ .new) (h : ∀ z, s.1.2.1 z = some τ → s.1.1.2.1 z = none ∨ z.take 64 ∈ s.2.freed) :
    val (tracked C E G k) (hit E G k τ true) p s = 0 := by
  refine SetAt.val_dead (fun s : Tracked E => ¬ (s.1.1.1.stage τ ≠ .new ∧ ∀ z, s.1.2.1 z = some τ →
    s.1.1.2.1 z = none ∨ z.take 64 ∈ s.2.freed)) (fun x s h r hr => not_not.2 ?_) (fun _ _ h => event_zero fun z u => ?_) p s
    (not_not.2 ⟨old, h⟩)
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b⟩ := watched_old C E G k τ x s.1 (not_not.1 h).1 r' hr'
    exact ⟨a, fun z u => ((not_not.1 h).2 z (b z u).1).imp (b z u).2 fun c => next_freed _ x c⟩
  · have := u.2.2; rw [((not_not.1 h).2 z u.1).resolve_right u.2.1] at this; cases this

/-! ## Two states that differ in the coin of τ alone -/
/-- Both attempts are over, or both wait for the lock and that of the second never opens. -/
def Mute : Stage (Vec 5 Fq) → Stage (Vec 5 Fq) → Prop
  | .ready .., .ready n a z => ∀ x, ¬ Sign.Released x (n, a, z)
  | .over, .over => True
  | _, _ => False
variable {E} in
structure Twins (s s' : Tracked E) : Prop where
  (twin : Twin τ s.1 s'.1) (same : s.2 = s'.2) (mute : Mute (s.1.1.1.stage τ) (s'.1.1.1.stage τ))
  (named : ∀ z, s.1.2.1 z = some τ → z.take 64 = s.2.mu τ)
theorem twins_step (x) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) (s s' : Tracked E) (F F') (h : Twins τ s s')
    (u : ∀ r t t', Twins τ t t' → F (r, t) ≤ F' (r, t')) : avg (tracked C E G k x s) F ≤ avg (tracked C E G k x s') F' := by
  rw [tracked, tracked, Core.avg_map, Core.avg_map, ← one_mul (avg (watched C E G k x s'.1) _)]
  refine avg_on (fun a b => a.1 = b.1 ∧ Twin τ a.2 b.2) (fun F F' u => (twin_step C E G k τ x hx _ _ F F' h.twin
    fun r t t' w => u _ _ ⟨rfl, w⟩).trans_eq (one_mul _).symm) ?_
  rintro ⟨r, t⟩ ht ⟨_, t'⟩ ht' ⟨rfl, w⟩
  refine u _ _ _ ⟨w, h.same ▸ next_off _ x h.twin.stage h.twin.old h.twin.old' w.mus hx, ?_, fun z e => ?_⟩
  · exact watched_stage C E G k τ x _ h.twin.old hx _ ht ▸ watched_stage C E G k τ x _ h.twin.old' hx _ ht' ▸ h.mute
  · exact (h.named z ((watched_old C E G k τ x _ h.twin.old _ ht).2 z e).1).trans (next_mu _ x h.twin.old).symm
theorem twins_lock (y : Close) (s s' : Tracked E) (F F') (h : Twins y.τ s s')
    (u : ∀ r t t', Twins y.τ t t' → F (r, t) ≤ F' (r, t')) (dead : ∀ r t, t.1.1.1.stage y.τ ≠ .new →
      (∀ z, t.1.2.1 z = some y.τ → z.take 64 ∈ t.2.freed) → F (r, t) = 0) :
    avg (tracked C E G k (.use (.lock y)) s) F ≤ avg (tracked C E G k (.use (.lock y)) s') F' := by
  obtain ⟨⟨⟨t, s⟩, w⟩, n⟩ := s; obtain ⟨⟨⟨t', s'⟩, _⟩, _⟩ := s'
  obtain ⟨⟨hb, hu, hm, hs, old, old', hv, rfl, flag⟩, rfl, mute, named⟩ := h
  dsimp only at hb hu hm hs old old' hv flag mute named
  cases e : t.stage y.τ <;> cases e' : t'.stage y.τ <;> rw [e, e'] at mute <;> try exact mute.elim
  · rename_i c a z c' a' z'
    simp only [tracked, watched, End.answers, serve_lock _ _ _ _ e, serve_lock _ _ _ _ e', fixed_map, Core.avg_map, Freed.next, e, e',
      if_neg (mute y), owning]
    by_cases r : Sign.Released y (c, a, z)
    · refine ((avg_le_avg fun v _ => (dead _ _ (update_ne (a := .over) nofun old) fun z u => ?_).le).trans (avg_const ..).le).trans zero_le
      rw [if_pos r, named z u]; exact List.mem_cons_self
    · rw [if_neg r, show (twin C E true k).closes y (c, a, z) = (twin C E true k).closes y (c', a', z') from
        unlocked_shut C call r (mute y)]
      refine avg_le_avg fun v _ => u _ _ _ ⟨⟨hb, hu, hm, fun τ' ne => ?_, update_ne nofun old, update_ne nofun old', hv, rfl, flag⟩,
        rfl, ?_, named⟩
      · exact (update_of_ne ne ..).trans ((hs _ ne).trans (update_of_ne ne ..).symm)
      · simp only [Tries.closed, update_self]; trivial
  · simp only [tracked, watched, End.answers, serve_locked (t := t) (y := y) _ _ _ _ (e ▸ nofun),
      serve_locked (t := t') (y := y) _ _ _ _ (e' ▸ nofun), fixed_pure, Core.avg_map, avg_pure, Freed.next, e, e', owning]
    exact u _ _ _ ⟨⟨hb, hu, hm, hs, old, old', hv, rfl, flag⟩, rfl, by simp only [e, e']; trivial, named⟩
theorem twins_le (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) : ∀ s s', Twins τ s s' →
    val (tracked C E G k) (hit E G k τ true) p s ≤ val (tracked C E G k) (hit E G k τ false) p s' := by
  induction p with
  | ret o =>
    intro s s' h
    rw [val_ret, val_ret, hit, hit, event, event, ← h.twin.seen, ← h.twin.mus, ← h.twin.ghost, ← h.same]
    split_ifs with a b
    exacts [le_rfl, (b (a.imp fun f u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1,
      by rw [h.twin.flag _ u.2.2.2.1]; rfl⟩)).elim, zero_le, le_rfl]
  | draw q f ih => intro s s' h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' h
  | ask x f ih =>
    intro s s' h
    rw [val_ask, val_ask]
    by_cases hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ
    · exact twins_step C E G k τ x hx s s' _ _ h fun r t t' => ih r t t'
    · obtain ⟨y, rfl, rfl⟩ : ∃ y, x = .use (.lock y) ∧ y.τ = τ := by simpa using hx
      exact twins_lock C E G k y s s' _ _ h (fun r t t' => ih r t t') fun r t old c =>
        hit_dead C E G k y.τ _ t old fun z u => .inr (c z u)

/-! ## One attempt -/
theorem after_mute (smooth : Smooth k.pk.A) (x : Open) (b o c) {F F' : Vec 6 Fq × Option Held → ℝ≥0∞}
    (h : ∀ w a a', a.map (·.2.1.v) = a'.map (·.2.1.v) → Mute (staged a) (staged a') → F (w, a) ≤ F' (w, a')) :
    avg (after k.pk.A k.T o c (outcome E k x b true)) F ≤
      .ofReal phi * .ofReal phi * avg (after k.pk.A k.T o c (outcome E k x b false)) F' := by
  refine avg_on (fun a a' => a.1 = a'.1 ∧ a.2.map (·.2.1.v) = a'.2.map (·.2.1.v))
    (fun F F' u => after_le E k smooth x b o c fun w a a' e => u _ _ ⟨rfl, e⟩) ?_
  rintro ⟨w, a⟩ - ⟨_, a'⟩ ha ⟨rfl, e⟩
  refine h w a a' e ?_
  rw [after_rejecting, rejecting] at ha
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at ha
  obtain ⟨_, -, _, ha, -, rfl⟩ := ha
  cases j : firstGood c <;> rw [j] at ha
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    cases a; exacts [trivial, nomatch e]
  · obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    cases a; exacts [(nomatch e), fun y r => nomatch ((released_iff ..).1 r).2]
theorem hit_le (smooth : Smooth k.pk.A) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    ∀ s, (∀ z, s.1.2.1 z ≠ some τ) →
      val (tracked C E G k) (hit E G k τ true) p s ≤ End.odds * val (tracked C E G k) (hit E G k τ false) p s := by
  induction p with
  | ret o => intro s h; rw [val_ret, hit, event_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s h
  | ask x f ih =>
    intro s h
    rw [val_ask, val_ask, tracked, Core.avg_map, Core.avg_map]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      refine avg_le_avg fun r hr => ih r.1 _ fun z => ?_
      obtain ⟨-, -, ⟨-, -, c⟩ | ⟨y, m, w, o, d, b, rfl, e, ready, -, -, c⟩⟩ := watched_moves C E G k x s.1 r hr
      · exact c ▸ h z
      · show r.2.2.1 z ≠ _
        rw [c]; unfold Owners.put; split_ifs
        exacts [fun u => hx ⟨y, b, m, rfl, Option.some.inj u, ready, e⟩, h z]
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have a := most_pos; have a' := most_lt
    have cell {c z} (u : s.1.2.1.put c y.τ z = some y.τ) : ∃ j, c j = z := by_contra fun n => h z ((if_neg n).symm.trans u)
    have blank {c o z} (u : s.1.2.1.put c y.τ z = some y.τ) : (moved false s.1.1.2 c o).1 z = none := if_pos (cell u)
    rw [avg_opened C E G k s.1 ready e, avg_opened C E G k s.1 ready e]
    dsimp only
    rw [avg_coin a.le a'.le, avg_coin a.le a'.le]
    refine weigh ?_ ((avg_le_avg fun o _ => (avg_le_avg fun r _ => (hit_dead C E G k y.τ _ _ ?_ fun z u => .inl ?_).le).trans
        (avg_const ..).le).trans (avg_const ..).le)
    rotate_left; · exact (update_self ..).trans_ne (staged_ne _)
    · exact blank u
    rw [← avg_mul]
    refine avg_le_avg fun o _ => after_mute E k smooth y b o _ fun w q q' l mute => ?_
    dsimp only
    rw [l]
    refine twins_le C E G k y.τ _ _ _ ⟨⟨rfl, rfl, rfl, fun τ' n => ?_, ?_, ?_, ?_, rfl, fun z => blank⟩,
      rfl, ?_, fun z u => ?_⟩
    · exact (update_of_ne n ..).trans (update_of_ne n ..).symm
    · exact (update_self ..).trans_ne (staged_ne _)
    · exact (update_self ..).trans_ne (staged_ne _)
    · rw [vis_moved, vis_moved]
    · simpa only [Tries.opened, update_self] using mute
    · obtain ⟨j, rfl⟩ := cell u
      simp only [Freed.next, ready.2.1, update_self]
      exact List.take_left' (length_muOf ..)
end Graupel.Release.End
