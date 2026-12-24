import Graupel.Proof.OneMore.EndQuiet
import Graupel.Proof.Release.EndTwin
import Graupel.Proof.Strong.Release.SignBase
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: a signature at a point that is not spent sits at an unwritten point with a fixed share of its chance

An attempt whose lock did not open keeps its advance coin unseen, since a call of the lock that releases nothing has a
uniform reply. An attempt whose lock opened wrote its picked point alone, apart from the case in which the true hash gave
no good challenge. -/
noncomputable section
namespace Graupel.Release.Marks.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Sign.Once hiding hit twin_le early_le late_le hit_blank hit_never last_split hits_le anywhere val_le_one
  pickAt
open Graupel.Release.End (avg_on Mute unlocked_shut after_mute serve_stage)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add muOf length_muOf)
open Common (length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

/-! ## The record -/
section
variable {Z β γ ρ : Type} {V : Z → Type} {τ : Name} (n : Points) {A : Mat} {t u t' u' : Tries β} (x : Sign.Call Z γ) (r : x.Reply V ρ)
theorem next_freed (τ) (m : τ ∈ (n.next A t u x r).freed) :
    τ ∈ n.freed ∨ ∃ y c a z, x = .use (.lock y) ∧ y.τ = τ ∧ t.stage τ = .ready c a z := by
  rcases x with _ | _ | x | x
  · exact .inl m
  · exact .inl m
  · cases r <;> exact .inl m
  simp only [Points.next, Points.used] at m
  split at m
  swap; · exact .inl m
  split_ifs at m
  swap; · exact .inl m
  exact (List.mem_cons.1 m).symm.imp_right fun e => ⟨x, _, _, _, rfl, e.symm, by rw [e]; assumption⟩
theorem freed_next : n.freed ⊆ (n.next A t u x r).freed := by
  rcases x with _ | _ | x | x
  · exact List.Subset.refl _
  · exact List.Subset.refl _
  · cases r <;> exact List.Subset.refl _
  simp only [Points.next, Points.used]
  split
  · split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]
  · exact List.Subset.refl _
variable (τ) in
/-- The records agree, apart from the point of τ if late fails. -/
def Close (late : Bool) (n n' : Points) : Prop := n.freed = n'.freed ∧ ∀ τ', τ' ≠ τ ∨ late → n.point τ' = n'.point τ'
variable {n} {n' : Points} {late : Bool}
theorem Close.next (h : Close τ late n n') (before : ∀ τ', τ' ≠ τ ∨ late → t.stage τ' = t'.stage τ')
    (later : ∀ τ', τ' ≠ τ ∨ late → u.stage τ' = u'.stage τ') (m : u.mus = u'.mus)
    (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ ∨ late) : Close τ late (n.next A t u x r) (n'.next A t' u' x r) := by
  rcases x with _ | _ | x | x
  · exact h
  · exact h
  · rcases r with _ | w
    · exact h
    refine ⟨h.1, fun τ' c => ?_⟩
    simp only [Points.next, Points.used]
    by_cases e : τ' = x.τ
    · rw [e, update_self, update_self, m, later _ (e ▸ c)]
    · rw [update_of_ne e, update_of_ne e, h.2 _ c]
  simp only [Points.next, Points.used, ← before _ (hx x rfl)]
  split
  · split_ifs; exacts [⟨congrArg (_ :: ·) h.1, h.2⟩, h]
  · exact h
theorem Close.spent (h : Close τ late n n') (free : late ∨ τ ∉ n.freed) : n.Spent = n'.Spent := by
  have same (τ') (m : τ' ∈ n.freed) : n.point τ' = n'.point τ' := h.2 _ (free.symm.imp_left fun c e => c (e ▸ m))
  funext z
  exact propext ⟨fun ⟨τ', a, b⟩ => ⟨τ', h.1 ▸ a, (same _ a).symm.trans b⟩, fun ⟨τ', a, b⟩ => ⟨τ', h.1 ▸ a, (same _ (h.1 ▸ a)).trans b⟩⟩
end

/-! ## The game with its notes and the record -/
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) (k : Sign.Plain)
abbrev Tracked := Once.Full E × Points
def tracked (x : Sign.Call Sign.Inner (Fin 8)) (s : Tracked E) : PMF (InReply x × Tracked E) :=
  (Once.watched C E G k x s.1).map fun r => (r.1, r.2, s.2.next k.pk.A s.1.1.1 r.2.1.1 x r.1)
/-- An event on the chosen signature. -/
def eventOn (P : Tracked E → Bytes → Prop) (o : Sign.Output) (s : Tracked E) : ℝ≥0∞ :=
  Once.event E G k (fun _ => P s) (s.2.chosen (seen G (vis s.1.1.2)) k.pk o) s.1
/-- The attempt τ named the point last, and d says whether the point is written. If late holds, the lock of τ opened and τ
picked another point. Otherwise the lock did not open. -/
def hit (late : Bool) (τ : Name) (d : Bool) := eventOn E G k fun s z => s.1.2.own z = some τ ∧
  (if late then τ ∈ s.2.freed ∧ s.1.2.picks τ ≠ some z else τ ∉ s.2.freed) ∧ (s.1.1.2.1 z).isSome = d
variable {E G k} in
theorem on_zero {P o s} (h : ∀ z, ¬ P s z) : eventOn E G k P o s = 0 := if_neg fun ⟨_, _, u⟩ => h _ u.2.2
variable {C E G k} in
theorem mem_tracked {x s r} (h : r ∈ (tracked C E G k x s).support) : ∃ q ∈ (Once.watched C E G k x s.1).support,
    r = (q.1, q.2, s.2.next k.pk.A s.1.1.1 q.2.1.1 x q.1) :=
  let ⟨q, a, b⟩ := (PMF.mem_support_map_iff ..).1 h; ⟨q, a, b.symm⟩
variable (τ : Name)
theorem hit_freed (d p s) (h : τ ∈ s.2.freed) : val (tracked C E G k) (hit E G k false τ d) p s = 0 :=
  SetAt.val_dead (fun s : Tracked E => τ ∉ s.2.freed) (fun x s h r hr => not_not.2 (by
    obtain ⟨q, -, rfl⟩ := mem_tracked hr; exact freed_next _ x _ (not_not.1 h)))
    (fun _ _ h => on_zero fun _ u => h u.2.1) p s (not_not.2 h)
theorem hit_never (d p s) (done : s.1.1.1.stage τ = .over) (h : τ ∉ s.2.freed) :
    val (tracked C E G k) (hit E G k true τ d) p s = 0 := by
  refine SetAt.val_dead (fun s : Tracked E => ¬ (s.1.1.1.stage τ = .over ∧ τ ∉ s.2.freed)) (fun x s h r hr => not_not.2 ?_)
    (fun _ _ h => on_zero fun _ u => (not_not.1 h).2 u.2.1.1) p s (not_not.2 ⟨done, h⟩)
  obtain ⟨done, h⟩ := not_not.1 h
  obtain ⟨q, hq, rfl⟩ := mem_tracked hr
  refine ⟨(Once.watched_moves C E G k x s.1 q hq).1.2.1 τ done, fun m => (next_freed _ x _ τ m).elim h ?_⟩
  rintro ⟨_, _, _, _, -, -, e⟩
  cases done.symm.trans e
theorem hit_blank (late p s) (old : s.1.1.1.stage τ ≠ .new) (h : Blank τ late s.1.1.2.1 s.1.2) :
    val (tracked C E G k) (hit E G k late τ true) p s = 0 := by
  refine SetAt.val_dead (fun s : Tracked E => ¬ (s.1.1.1.stage τ ≠ .new ∧ Blank τ late s.1.1.2.1 s.1.2))
    (fun x s h r hr => not_not.2 ?_) (fun _ _ h => on_zero fun z u => ?_) p s (not_not.2 ⟨old, h⟩)
  · obtain ⟨old, h⟩ := not_not.1 h
    obtain ⟨r', hr', rfl⟩ := mem_tracked hr
    obtain ⟨⟨a, -⟩, -, ⟨-, b, c, d, -⟩ | ⟨y, m, w, q, b, rfl, -, -, ready, -, e, e'⟩⟩ := Once.watched_moves C E G k x s.1 r' hr'
    · exact ⟨a τ old, fun z u v => b ▸ h z (c ▸ u) (d ▸ v)⟩
    · exact ⟨a τ old, e' ▸ h.other (fun n => old (n ▸ ready.2.1)) fun z c => (e.1 z c).1⟩
  · have := u.2.2
    rw [(not_not.1 h).2 z u.1 fun l => by have := u.2.1; rw [if_pos l] at this; exact this.2] at this; cases this

/-! ## Two states that show the same -/
variable {E} in
structure Twins (late : Bool) (s s' : Tracked E) : Prop where
  (twin : Once.Twin τ late s.1 s'.1) (close : Close τ late s.2 s'.2) (mute : late ∨ Mute (s.1.1.1.stage τ) (s'.1.1.1.stage τ))
theorem watched_stage (x s) (old : s.1.1.stage τ ≠ .new) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) :
    ∀ r ∈ (Once.watched C E G k x s).support, r.2.1.1.stage τ = s.1.1.stage τ := fun r hr => by
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Core.support_fixed G (serve_stage x _ C _ s.1.2 old hx) r' hr'
theorem twins_step (good : Sign.Apart k.pk.A) (late : Bool) (x) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ ∨ late)
    (s s' : Tracked E) (F F') (h : Twins τ late s s') (u : ∀ r t t', Twins τ late t t' → F (r, t) ≤ F' (r, t')) :
    avg (tracked C E G k x s) F ≤ avg (tracked C E G k x s') F' := by
  rw [tracked, tracked, Core.avg_map, Core.avg_map, ← one_mul (avg (Once.watched C E G k x s'.1) _)]
  refine avg_on (fun a b => a.1 = b.1 ∧ Once.Twin τ late a.2 b.2) (fun F F' u => (Once.twin_step C E G k τ good late x _ _
    (fun y e => (hx y e).imp_right .inl) F F' h.twin fun r t t' w => u _ _ ⟨rfl, w⟩).trans_eq (one_mul _).symm) ?_
  rintro ⟨r, t⟩ ht ⟨_, t'⟩ ht' ⟨rfl, w⟩
  refine u _ _ _ ⟨w, h.close.next x r h.twin.stage w.stage w.mus hx, or_iff_not_imp_left.2 fun early => ?_⟩
  have hx' (y e) := (hx y e).resolve_right early
  exact watched_stage C E G k τ x _ h.twin.old hx' _ ht ▸ watched_stage C E G k τ x _ h.twin.old' hx' _ ht' ▸
    h.mute.resolve_left early
theorem twins_lock (y : Sign.Close) (s s' : Tracked E) (F F') (h : Twins y.τ false s s')
    (u : ∀ r t t', Twins y.τ false t t' → F (r, t) ≤ F' (r, t')) (dead : ∀ r t, y.τ ∈ t.2.freed → F (r, t) = 0) :
    avg (tracked C E G k (.use (.lock y)) s) F ≤ avg (tracked C E G k (.use (.lock y)) s') F' := by
  obtain ⟨⟨⟨t, s⟩, w⟩, n⟩ := s; obtain ⟨⟨⟨t', s'⟩, w'⟩, n'⟩ := s'
  obtain ⟨⟨hb, hu, hm, hs, old, old', done, hv, ho, hl, hp, flag⟩, close, mute⟩ := h
  replace mute := mute.resolve_left nofun
  dsimp only at hb hu hm hs old old' done hv ho hl hp flag mute close
  cases e : t.stage y.τ <;> cases e' : t'.stage y.τ <;> rw [e, e'] at mute <;> try exact mute.elim
  · rename_i c a z c' a' z'
    simp only [tracked, Once.watched, Once.answers, serve_lock _ _ _ _ e, serve_lock _ _ _ _ e', fixed_map, Core.avg_map,
      Points.next, Points.used, e, e', if_neg (mute y), Once.noted]
    by_cases r : Sign.Released y (c, a, z)
    · refine ((avg_le_avg fun v _ => (dead _ _ ?_).le).trans (avg_const ..).le).trans zero_le
      rw [if_pos r]; exact List.mem_cons_self
    · rw [if_neg r, show (Once.twin C E true k).closes y (c, a, z) = (Once.twin C E true k).closes y (c', a', z') from
        unlocked_shut C call r (mute y)]
      refine avg_le_avg fun v _ => u _ _ _ ⟨⟨hb, hu, hm, fun τ' ne => ?_, update_ne nofun old, update_ne nofun old',
        fun _ => update_self .., hv, ho, congrArg (_ :: ·) hl, hp, flag⟩, close, .inr ?_⟩
      · have ne := ne.resolve_right nofun
        exact (update_of_ne ne ..).trans ((hs _ (.inl ne)).trans (update_of_ne ne ..).symm)
      · simp only [Tries.closed, update_self]; trivial
  · simp only [tracked, Once.watched, Once.answers, serve_locked (t := t) (y := y) _ _ _ _ (e ▸ nofun),
      serve_locked (t := t') (y := y) _ _ _ _ (e' ▸ nofun), fixed_pure, Core.avg_map, avg_pure, Points.next, Points.used, e, e',
      Once.noted]
    exact u _ _ _ ⟨⟨hb, hu, hm, hs, old, old', done, hv, ho, hl, hp, flag⟩, close, .inr (by simp only [e, e']; trivial)⟩
theorem twins_le (good : Sign.Apart k.pk.A) (late : Bool) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    ∀ s s', Twins τ late s s' →
    val (tracked C E G k) (hit E G k late τ true) p s ≤ val (tracked C E G k) (hit E G k late τ false) p s' := by
  induction p with
  | ret o =>
    intro s s' h
    rw [val_ret, val_ret, hit, hit, eventOn, eventOn, Once.event, Once.event, ← h.twin.seen, ← h.twin.mus]
    by_cases a : Won (seen G (vis s.1.1.2)) k.pk s.1.1.1.mus (fun z => s.1.2.own z = some τ ∧
      (if late then τ ∈ s.2.freed ∧ s.1.2.picks τ ≠ some z else τ ∉ s.2.freed) ∧ (s.1.1.2.1 z).isSome = true)
      (s.2.chosen (seen G (vis s.1.1.2)) k.pk o)
    swap; · rw [if_neg a]; exact zero_le
    rw [if_pos a]
    obtain ⟨f, e, v, c, d, g, -⟩ := a
    have same : s.2.Spent = s'.2.Spent := h.close.spent (by cases late; exacts [.inr g, .inl rfl])
    refine (if_pos ⟨f, by rwa [Points.chosen, ← same], v, c, h.twin.own ▸ d, ?_, ?_⟩).ge
    · cases late
      exacts [h.close.1 ▸ g, h.close.1 ▸ h.twin.picks rfl ▸ g]
    · rw [h.twin.flag _ (h.twin.own ▸ d) fun l => ?_]; · rfl
      rw [if_pos l] at g; exact h.twin.picks l ▸ g.2
  | draw q f ih => intro s s' h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' h
  | ask x f ih =>
    intro s s' h
    rw [val_ask, val_ask]
    by_cases hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ ∨ late
    · exact twins_step C E G k τ good late x hx s s' _ _ h fun r t t' => ih r t t'
    · obtain ⟨y, rfl, rfl, rfl⟩ : ∃ y, x = .use (.lock y) ∧ y.τ = τ ∧ late = false := by simpa using hx
      exact twins_lock C E G k y s s' _ _ h (fun r t t' => ih r t t') fun r t => hit_freed C E G k y.τ _ _ t

/-! ## An attempt whose lock did not open -/
theorem early_le (good : SetAt.Good k.pk.A) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    ∀ s, (∀ z, s.1.2.own z ≠ some τ) →
    val (tracked C E G k) (hit E G k false τ true) p s ≤ End.odds * val (tracked C E G k) (hit E G k false τ false) p s := by
  induction p with
  | ret o => intro s h; rw [val_ret, hit, on_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s h
  | ask x f ih =>
    intro s h
    rw [val_ask, val_ask, tracked, Core.avg_map, Core.avg_map]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      exact avg_le_avg fun r hr => ih r.1 _ (other_keeps C E G k τ hx h r hr)
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have blank {c q o} : Blank y.τ false (erase s.1.1.2.1 c, s.1.1.2.2.put c o).1 (s.1.2.opened y.τ c q) := fun z u _ =>
      if_pos (owned_cell h u)
    have old (mu q) : (s.1.1.1.opened y mu q).stage y.τ ≠ .new := (update_self ..).trans_ne (staged_ne _)
    rw [Once.avg_opened C E G k good.2 s.1 ready e, Once.avg_opened C E G k good.2 s.1 ready e]
    dsimp only
    refine weigh ?_ ((avg_le_avg fun o _ => (avg_le_avg fun r _ => (hit_blank C E G k y.τ false _ _ (old _ _) blank).le).trans
        (avg_const ..).le).trans (avg_const ..).le)
    rw [← avg_mul]
    refine le_of_le_of_eq ?_ (avg_swap (seen G (vis s.1.1.2)) _)
    refine avg_le_avg fun o _ => avg_le_avg fun u _ => after_mute E k good.1 y b _ _ fun w q q' l mute => ?_
    simp only [Once.next, l]
    have off (τ') (n : τ' ≠ y.τ ∨ false = true) (mu) : (s.1.1.1.opened y mu q).stage τ' = (s.1.1.1.opened y mu q').stage τ' :=
      have n := n.resolve_right nofun
      (update_of_ne n ..).trans (update_of_ne n ..).symm
    refine twins_le C E G k y.τ good.2 false _ _ _ ⟨⟨rfl, rfl, rfl, (off · · _), old _ _, old _ _, fun v => ?_, ?_, rfl, rfl, nofun,
      blank⟩, Close.next (n := s.2) (n' := s.2) (.use (.moment y)) _ ⟨rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) (off · · _) rfl nofun,
      .inr (by simpa only [Tries.opened, update_self] using mute)⟩
    · replace v := (update_self ..).symm.trans v
      refine (update_self ..).trans ?_
      rcases q with _ | q
      · cases q'; exacts [rfl, nomatch l]
      · cases v
    · rw [vis_first _ _ (cells_inj good.2 ..), vis_erase]

/-! ## An attempt whose lock opened -/
variable {E} in
structure Calm (s : Tracked E) : Prop where
  (tame : Tame s.1) (owned : ∀ z, s.1.2.own z = none → s.1.1.2.1 z = none) (freed : ∀ τ ∈ s.2.freed, s.1.1.1.stage τ ≠ .new)
  (fresh : ∀ τ, s.1.1.1.stage τ = .new → s.1.2.picks τ = none) (point : s.2.point = s.1.2.picks)
theorem calm_step (x s) (h : Calm s) : ∀ r ∈ (tracked C E G k x s).support, Calm r.2 := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := mem_tracked hr'
  obtain ⟨⟨old, -⟩, -, move⟩ := Once.watched_moves C E G k x s.1 r hr
  refine ⟨(tame_step C E G k x s.1 h.tame r hr).1, owned_step C G k x s.1 h.owned r hr, fun τ m => old τ
    ((next_freed _ x _ τ m).elim (h.freed τ) fun ⟨_, _, _, _, _, _, e⟩ => e.trans_ne nofun), fun τ new => ?_, ?_⟩
  · have was : s.1.1.1.stage τ = .new := by_contra fun n => old τ n new
    obtain ⟨-, -, -, same, -⟩ | ⟨y, m, w, q, b, rfl, -, -, -, a, -, d⟩ := move
    · exact same ▸ h.fresh τ was
    · have ne : τ ≠ y.τ := by
        rintro rfl
        exact staged_ne q ((update_self y.τ _ s.1.1.1.stage).symm.trans ((congrArg (·.stage y.τ) a).symm.trans new))
      exact (congrArg (·.picks τ) d).trans ((update_of_ne ne ..).trans (h.fresh τ was))
  obtain ⟨-, -, -, same, calm⟩ | ⟨y, m, w, q, b, rfl, -, u, -, a, -, d⟩ := move
  · refine Eq.trans ?_ (h.point.trans same.symm)
    obtain ⟨r, s'⟩ := r
    rcases x with _ | _ | y | y
    · rfl
    · rfl
    · rcases r with _ | v
      · rfl
      obtain e | e := calm y rfl
      swap; · cases e
      obtain ⟨q, hq, c⟩ := (PMF.mem_support_map_iff ..).1 hr
      by_cases ready : ∃ b, Ready C y s.1.1.1 b
      swap
      · rw [Once.answers, serve_refused _ _ _ _ (not_exists.1 ready)] at hq
        cases (PMF.mem_support_pure_iff ..).1 hq; cases c
      obtain ⟨b, ready⟩ := ready
      rw [Once.answers, serve_split _ _ _ _ ready e, fixed_map] at hq
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
      cases c
      simp only [Points.next, Points.used, Tries.shut, update_self, pickAt]
      rw [← h.fresh _ ready.2.1, ← h.point, update_eq_self]
    · simp only [Points.next, Points.used]; split
      exacts [by split_ifs <;> rfl, rfl]
  · obtain ⟨r, s'⟩ := r
    obtain rfl := eq_of_heq u
    dsimp only at a d ⊢
    simp only [Points.next, Points.used, a, d, Tries.opened, update_self, List.headD_cons, Ghost.opened, h.point]
    exact congrArg _ (by cases q <;> rfl)
theorem val_le_one {late d} (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) (s) :
    val (tracked C E G k) (hit E G k late τ d) p s ≤ 1 :=
  Hyb.avg_le_one _ fun _ => by
    unfold hit eventOn Once.event; generalize Won _ _ _ _ _ = P; split_ifs; exacts [le_rfl, zero_le]
theorem late_le (good : SetAt.Good k.pk.A) (luck : Lucky G) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    ∀ s, Calm s → (∀ z, s.1.2.own z ≠ some τ) →
    val (tracked C E G k) (hit E G k true τ true) p s ≤ End.odds * val (tracked C E G k) (hit E G k true τ false) p s := by
  induction p with
  | ret o => intro s _ h; rw [val_ret, hit, on_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s t h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s t h
  | ask x f ih =>
    intro s calm h
    rw [val_ask, val_ask]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      refine avg_le_avg fun r hr => ih r.1 r.2 (calm_step C E G k x s calm r hr) ?_
      obtain ⟨q, hq, rfl⟩ := mem_tracked hr
      exact other_keeps C E G k τ hx h q hq
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have old (mu q) : (s.1.1.1.opened y mu q).stage y.τ ≠ .new := (update_self ..).trans_ne (staged_ne _)
    have balls (u) : ballsOf (seen G (vis s.1.1.2)) u = ballsOf (truth G) u := funext fun j =>
      congrArg sampleInBall (off G calm.tame.cells (by rw [length_take48]; decide))
    have inj (mu w) := cells_inj good.2 y mu w
    rw [tracked, Core.avg_map, Core.avg_map, Once.avg_opened C E G k good.2 s.1 ready e, Once.avg_opened C E G k good.2 s.1 ready e]
    dsimp only
    generalize muOf (seen G (vis s.1.1.2)) k.pk m = mu
    generalize hv : seen G (vis s.1.1.2) = v at balls
    have one {o u j j' w q} (a : firstGood (ballsOf v o) = some j) (a' : firstGood (ballsOf v u) = some j')
        (l : Option.map (·.2.1.pick) q = some j') : Blank y.τ true (first v s.1.1.2.1 (y.cells k.pk.A mu w) o u)
        (s.1.2.opened y.τ (y.cells k.pk.A mu w) (Option.map (fun h : Held => y.cells k.pk.A mu w h.2.1.pick) q)) := fun z c d => by
      obtain ⟨i, rfl⟩ := owned_cell h c
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 l
      rw [first_both a a', update_of_ne fun n => d rfl ((update_self ..).trans (congrArg some n.symm)), erase_at]
    rw [mul_add, ← mul_assoc, mul_comm End.odds, mul_assoc]
    refine add_le_add (mul_le_mul_right (fall_le (v := v) (by simp only [balls]; exact luck)
      (fun o u => Hyb.avg_le_one _ fun _ => val_le_one ..) (fun o u c => ?_) fun o u u' a a' n => ?_) _)
      ((mul_le_mul_right ((avg_le_avg fun o _ => (avg_le_avg fun r _ =>
        (hit_blank C E G k y.τ true _ _ (old _ _) fun z u _ => if_pos (owned_cell h u)).le).trans (avg_const ..).le).trans
        (avg_const ..).le) _).trans ((mul_zero _).trans_le zero_le))
    · refine le_antisymm ((avg_le_avg fun r hr => le_of_eq ?_).trans (avg_const ..).le) zero_le
      have held := after_held r hr
      rcases a : firstGood (ballsOf v o) with _ | j
      · rw [swap_else (.inl a), a, Option.map_eq_none_iff] at held
        have shut : (s.1.1.1.opened y mu r.2).stage y.τ = .over := (update_self ..).trans (by rw [held]; rfl)
        exact hit_never C E G k y.τ _ _ _ shut fun l => calm.freed _ l ready.2.1
      · obtain ⟨j', a'⟩ := Option.ne_none_iff_exists'.1 (c.resolve_left (a.trans_ne nofun))
        rw [(swap_both a a').1, (swap_both a a').2] at held
        exact hit_blank C E G k y.τ true _ _ (old _ _) (one a a' held)
    · obtain ⟨j, a⟩ := Option.ne_none_iff_exists'.1 a
      obtain ⟨j', a'⟩ := Option.ne_none_iff_exists'.1 a'
      rw [swap_else (o := swap v o u) (.inr n)]
      refine avg_le_avg fun r hr => ?_
      have held := after_held r hr
      rw [(swap_both a a').1, (swap_both a a').2] at held
      simp only [Once.next]
      refine twins_le C E G k y.τ good.2 true _ _ _ ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, old _ _, old _ _, id, ?_, rfl, rfl,
        fun _ => rfl, one a a' held⟩, ⟨rfl, fun _ _ => rfl⟩, .inl rfl⟩
      rw [vis_first _ _ (inj ..), vis_first _ _ (inj ..), swap_else (o := swap v o u) (.inr n)]

/-! ## The share of unwritten points -/
def anywhere := eventOn E G k fun s z => ¬ s.2.Spent z
def unwritten := eventOn E G k fun s z => s.1.1.2.1 z = none
theorem last_split (o s) (h : Calm s) : anywhere E G k o s ≤
    (∑' τ, hit E G k false τ true o s + ∑' τ, hit E G k true τ true o s) + unwritten E G k o s := by
  rw [anywhere, eventOn, Once.event]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨f, c, valid, n, new⟩ := w
  by_cases e : s.1.1.2.1 (point (seen G (vis s.1.1.2)) k.pk f) = none
  · exact le_add_left (if_pos ⟨f, c, valid, n, e⟩).ge
  obtain ⟨τ, own⟩ := Option.ne_none_iff_exists'.1 (mt (h.owned _) e)
  have e' := Option.isSome_iff_ne_none.2 e
  refine le_add_right ?_
  by_cases l : τ ∈ s.2.freed
  · exact le_add_left (le_trans (by exact (if_pos ⟨f, c, valid, n, own, ⟨l, fun p => new ⟨τ, l, h.point ▸ p⟩⟩, e'⟩).ge) (ENNReal.le_tsum τ))
  · exact le_add_right (le_trans (by exact (if_pos ⟨f, c, valid, n, own, l, e'⟩).ge) (ENNReal.le_tsum τ))
theorem hits_le (o s) : ∑' τ, hit E G k false τ false o s + ∑' τ, hit E G k true τ false o s ≤ unwritten E G k o s := by
  rw [← ENNReal.tsum_add]
  by_cases w : ∃ late τ, hit E G k late τ false o s ≠ 0
  swap; · simp only [fun l τ => not_not.1 fun n => w ⟨l, τ, n⟩, add_zero, tsum_zero, zero_le]
  obtain ⟨late, τ, w⟩ := w
  obtain ⟨f, c, valid, n, own, l, e⟩ : Won _ _ _ _ _ := by_contra fun c => w (if_neg c)
  have one (l τ') (ne : τ' ≠ τ) : hit E G k l τ' false o s = 0 :=
    if_neg fun ⟨_, e', u⟩ => by cases c.symm.trans e'; exact ne (Option.some.inj (u.2.2.1.symm.trans own))
  rw [tsum_eq_single τ fun τ' ne => by rw [one _ _ ne, one _ _ ne, add_zero]]
  rw [unwritten, eventOn, Once.event, if_pos ⟨f, c, valid, n, Option.not_isSome_iff_eq_none.1 (by simp [e])⟩]
  have most (l) : hit E G k l τ false o s ≤ 1 := by
    unfold hit eventOn Once.event; generalize Won _ _ _ _ _ = P; split_ifs; exacts [le_rfl, zero_le]
  by_cases m : τ ∈ s.2.freed
  · rw [show hit E G k false τ false o s = 0 from on_zero fun _ u => u.2.1 m, zero_add]; exact most _
  · rw [show hit E G k true τ false o s = 0 from on_zero fun _ u => m u.2.1.1, add_zero]; exact most _
theorem tracked_le (good : SetAt.Good k.pk.A) (luck : Lucky G) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (tracked C E G k) (anywhere E G k) p (Once.outset E, .start) ≤
      .ofReal unseen * val (tracked C E G k) (unwritten E G k) p (Once.outset E, .start) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  have calm : Calm (Once.outset E, Points.start) :=
    ⟨⟨fun _ h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim⟩, fun _ _ => rfl, nofun, fun _ _ => rfl, rfl⟩
  refine (val_le_rel (h' := tracked C E G k) (fin' := fun o s =>
    (∑' τ, hit E G k false τ true o s + ∑' τ, hit E G k true τ true o s) + unwritten E G k o s)
    (fun s s' => s = s' ∧ Calm s) (fun o s _ e => e.1 ▸ last_split E G k o s e.2)
    (fun x s _ F F' e i => ?_) p _ _ ⟨rfl, calm⟩).trans ?_
  · obtain ⟨rfl, e⟩ := e
    exact avg_le_avg fun r hr => i _ _ _ ⟨rfl, calm_step C E G k x s e r hr⟩
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, val, avg_add, avg_add, avg_tsum, avg_tsum]
  refine add_le_add ((add_le_add (ENNReal.tsum_le_tsum fun τ => early_le C E G k τ good p _ fun _ e => by cases e)
    (ENNReal.tsum_le_tsum fun τ => late_le C E G k τ good luck p _ calm fun _ e => by cases e)).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [val]
  rw [← avg_tsum, ← avg_tsum, ← avg_add]
  exact avg_le_avg fun r _ => hits_le E G k _ _
end Graupel.Release.Marks.End
