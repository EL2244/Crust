import Graupel.Adaptive.Whole.Proof.SignDecode
import Graupel.Adaptive.Whole.Proof.SignFix
open Common.Hop
/-! # Graupel under adaptive corruption: from late names to the static simulator -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Proof.Sign.Boxed (serve_split serve_opens serve_late serve_ready)
open Graupel.Lock (Stage with_map with_call with_bind with_sample)
open Common.Hop.Key (avg_bind' avg_mono avg_add lateCall shownAt)
open Common (Game)
open scoped ENNReal
set_option maxRecDepth 8000
variable {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} {C : Caps} {E : Engine}

theorem avg_leaves {α : Type} (g : (x : Q) → R x) {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) {F F' : α → ℝ≥0∞}
    (h : ∀ a, P a → F a ≤ F' a) : avg (fixed g p) F ≤ avg (fixed g p) F' := by
  induction p with
  | ret a => exact (avg_pure ..).trans_le ((h a l).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact (avg_bind' ..).trans_le ((avg_mono _ fun b => ih b (l b)).trans_eq (avg_bind' ..).symm)
  | ask x k ih => exact ih _ (l _)
/-- The tries of the static rules, in which an attempt is over once its lock is given. -/
def closed (L : Name → Bool) (t : Tries β) : Tries β := { t with stage := fun τ => if L τ then .over else t.stage τ }
/-- A challenge was picked. -/
def Ready (t : Tries β) (τ : Name) : Prop := ∃ c a z, t.stage τ = .ready c a z
/-- 2^8 z, once a challenge is picked. -/
def target (t : Tries β) (τ : Name) : Fine := match t.stage τ with | .ready _ _ z => raised z | _ => 0
/-- The reply v to the call y shows a pick for the attempt τ. -/
def Picks : (y : Sign.Call Z γ) → y.Reply V ρ → Name → Prop
  | .use (.moment x), v, τ => τ = x.τ ∧ (v.bind (·.2)).isSome
  | _, _, _ => False
theorem closed_moment (c : Code R V β γ ρ σ) (pk x) (t : Tries β) (s) {L : Name → Bool} (h : L x.τ → Ready t x.τ) :
    c.serve C pk (.use (.moment x)) (closed L t, s) = (fun r => (r.1, closed L r.2.1, r.2.2)) <$> c.serve C pk (.use (.moment x)) (t, s) := by
  by_cases o : ∃ b, Boxed.Opens C t x b
  · obtain ⟨b, o⟩ := o
    have n : ¬ L x.τ := fun l => by obtain ⟨_, _, _, e⟩ := h l; rw [o.2.1] at e; cases e
    have o' : Boxed.Opens C (closed L t) x b := ⟨o.1, (if_neg n).trans o.2.1, o.2.2⟩
    have up (y) : update (closed L t).stage x.τ y = fun τ => if L τ then .over else update t.stage x.τ y τ := funext fun τ => by
      by_cases e : τ = x.τ
      · subst e; rw [update_self, if_neg n, update_self]
      · rw [update_of_ne e, update_of_ne e]; rfl
    cases m : x.m with
    | none => rw [serve_split _ _ o m, serve_split _ _ o' m, up, Functor.map_map]; rfl
    | some _ => simp only [serve_opens _ _ o m, serve_opens _ _ o' m, up, _root_.map_bind, Functor.map_map]; rfl
  · rw [serve_late _ _ o, serve_late (t := closed L t) _ _ fun ⟨b, o'⟩ => o ⟨b, o'.1, ?_, o'.2.2⟩]; · rfl
    have := o'.2.1
    simp only [closed] at this
    split at this
    · cases this
    · exact this
theorem plain_moves (c : Code R Sign.Inner.Ans β (Fin 8) Unit σ) (pk) {y} (p : Plain y) (t : Tries β) (s) :
    Leaves (fun r => (∀ τ, Ready t τ → r.2.1.stage τ = t.stage τ) ∧ ∀ τ, Ready r.2.1 τ ↔ Ready t τ ∨ Picks y r.1 τ)
      (c.serve C pk y (t, s)) := by
  rcases y with z | x | x | x
  · exact leaves_map _ fun _ => ⟨fun _ _ => rfl, fun _ => (or_iff_left id).symm⟩
  · exact leaves_map _ fun r => by cases r <;> exact ⟨fun _ _ => rfl, fun _ => (or_iff_left id).symm⟩
  swap; · exact p.elim
  by_cases o : ∃ b, Boxed.Opens C t x b
  swap
  · rw [serve_late _ _ o]; exact ⟨fun _ _ => rfl, fun _ => (or_iff_left fun h => nomatch h.2).symm⟩
  obtain ⟨b, o⟩ := o
  have n : ¬ Ready t x.τ := fun ⟨_, _, _, e⟩ => by rw [o.2.1] at e; cases e
  have key (w) (a : Option Held) (u m) : (∀ τ, Ready t τ → update t.stage x.τ (Boxed.after a) τ = t.stage τ) ∧
      ∀ τ, Ready { t with used := u, stage := update t.stage x.τ (Boxed.after a), mus := m } τ ↔ Ready t τ ∨
        Picks (V := Sign.Inner.Ans) (ρ := Unit) (.use (.moment x) : Sign.Call Inner (Fin 8)) (some (w, a.map (·.2.1.v))) τ := by
    refine ⟨fun τ r => update_of_ne (fun e : τ = x.τ => n (e ▸ r)) .., fun τ => ?_⟩
    by_cases e : τ = x.τ
    · subst e; cases a <;> simp [Ready, Picks, Boxed.after, o.2.1]
    · simp only [Ready, Picks, update_of_ne e, e, false_and, or_false]
  cases m : x.m with
  | none => rw [serve_split _ _ o m]; exact leaves_map _ fun w => key w none ..
  | some _ => rw [serve_opens _ _ o m]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun r => key r.1 r.2.1 ..

/-- The state of the static game with its record. -/
abbrev Low (E : Engine) := (Holder × Tries E.Block × Cover) × Freed
/-- That state, for a state of the signer with strings. -/
def lowered (s : State Holder E.Block Cover) : Low E := ((s.1, closed s.2.2.locked s.2.1.1, s.2.1.2), s.2.2.record)
/-- The state of the layer late follows the tries t and the strings n. -/
structure Tracks (t : Tries β) (n : Strings) (L : Late) : Prop where
  picked : ∀ τ, L.picked τ ↔ Ready t τ
  sealed : ∀ τ, (L.sealed τ).map (·.1) = (n.sealed τ).map (·.1)
  shown : L.shown = n.shown
  locked : L.locked = n.locked
  ready : ∀ τ, L.sealed τ ≠ none → Ready t τ
  after : ∀ τ, n.locked τ → L.sealed τ ≠ none
  known : ∀ τ, (∀ j, L.fixed τ j ≠ none → j ∈ L.shown τ) ∨ L.z τ = target t τ
/-- The relation between the two runs. -/
def Joins (s : State Holder E.Block Cover × List (Handle × Key)) (r : Late × Low E) (d : Name → Party) : Prop :=
  r.2 = lowered s.1 ∧ Tracks s.1.2.1.1 s.1.2.2 r.1 ∧ Led s.2 r.1 d
variable (C E) in
/-- The static rules with the record, in the game where a shut lock shows nothing. -/
abbrev lowHost := Release.noting C (code C E .hidden) (·.pk)
theorem low_plain {y} (p : Plain y) (s : State Holder E.Block Cover) (h : ∀ τ, s.2.2.locked τ → Ready s.2.1.1 τ) :
    lowHost C E y (lowered s) = (fun r => (r.1, lowered r.2)) <$> noting C (quiet C E) (·.pk) y s := by
  rw [lowHost, Release.noting_eq, noting, Functor.map_map]
  rcases y with z | x | x | x
  · simp only [Code.serve, Functor.map_map]; rfl
  · refine (Functor.map_map ..).trans (Eq.trans (congrArg (· <$> _) (funext fun r => ?_)) (Functor.map_map ..).symm)
    cases r <;> rfl
  · refine (congrArg _ (closed_moment (quiet C E s.1) s.1.pk x s.2.1.1 s.2.1.2 (h _))).trans ((Functor.map_map ..).trans
      (congrArg (· <$> _) (funext fun r => congrArg (fun n => (r.1, (s.1, closed s.2.2.locked r.2.1, r.2.2), n)) ?_)))
    simp only [Release.Freed.next, lowered, closed, Strings.note]
    split_ifs with l
    · obtain ⟨_, _, _, e⟩ := h _ l; rw [e]
    · rfl
  · exact p.elim
variable (G : (z : Inner) → z.Ans) (K : Handle → Key)
variable (C E) in
/-- The law of a program of the layer late. -/
abbrev lower {α : Type} (p : Prog (Sign.Call Inner (Fin 8) ⊕ Empty) (Two Sign.InReply Nothing) α) (u : Low E) : PMF (α × Low E) :=
  lawWith (fun y u => fixed G (Boxed.down (lowHost C E) y u)) p u
section
variable {s : State Holder E.Block Cover} {l : List (Handle × Key)} {L : Late} {d : Name → Party}
  (tr : Tracks s.2.1.1 s.2.2 L) (g : Led l L d)
include tr g
theorem late_plain {y} (p : Plain y) (upd : Sign.InReply y → Late) (hu : ∀ v, upd v = { L with picked := (upd v).picked } ∧
    ∀ τ, (upd v).picked τ ↔ L.picked τ ∨ Picks y v τ) (F : Masks → Sign.InReply y × _ → ℝ≥0∞) (F' : Sign.InReply y × _ → ℝ≥0∞)
    (h : ∀ r s' t' d', Joins s' t' d' → avg (unif Masks) (fun U => F (fitted (target s'.1.2.1.1) t'.1 d' U) (r, s')) ≤ F' (r, t')) :
    avg (unif Masks) (fun U => avg ((beneath (joined G K (fitted (target s.2.1.1) L d U)) (lateCall Eq)
      ((noting C (quiet C E) (·.pk) y s).via side) l).map fun r => (r.1.1, r.1.2, r.2)) (F (fitted (target s.2.1.1) L d U))) ≤
    avg ((lower C E G (.ask (.inl y) fun v => .ret (v, upd v)) (lowered s)).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  have e : lower C E G (.ask (.inl y) fun v => .ret (v, upd v)) (lowered s) =
      (fixed G (lowHost C E y (lowered s))).map fun r => ((r.1, upd r.1), r.2) := rfl
  rw [e, low_plain p s fun τ l => tr.ready τ (tr.after τ l)]
  simp only [beneath_plain _ _ _ _ p]
  simp only [noting, fixed_map, avg_push]
  rw [mean_swap]
  refine avg_leaves G (plain_moves (quiet C E s.1) s.1.pk p s.2.1.1 s.2.1.2) fun r ⟨a, b⟩ => ?_
  obtain ⟨u, v⟩ := hu r.1
  have same (τ) (y : Ready s.2.1.1 τ) : target r.2.1 τ = target s.2.1.1 τ := by rw [target, target, a τ y]
  have fit (U) : fitted (target r.2.1) (upd r.1) d U = fitted (target s.2.1.1) L d U := funext fun i => by
    rw [u]
    simp only [fitted, free]
    split
    · rw [same _ (tr.ready _ (by simp [*]))]
    · rfl
  refine le_of_eq_of_le (congrArg _ (funext fun U => congrArg (F · _) (fit U).symm))
    (h r.1 ((s.1, r.2, s.2.2.note s.2.1.1 r.2.1 y), l) (upd r.1, _) d ⟨rfl, ?_, ?_⟩)
  · rw [u]
    refine ⟨fun τ => by rw [v, b, tr.picked], tr.sealed, tr.shown, tr.locked, fun τ n => (b τ).2 (.inl (tr.ready τ n)), tr.after,
      fun τ => ?_⟩
    by_cases y : Ready s.2.1.1 τ
    · exact (tr.known τ).imp_right fun e => e.trans (same τ y).symm
    · exact .inl fun j n => (n (g.empty τ (by_contra fun e => y (tr.ready τ e)) j)).elim
  · rw [u]; exact ⟨g.lists, g.lead, g.empty⟩
omit tr in
theorem late_ask (U τ j sd) : beneath (joined G K (fitted (target s.2.1.1) L d U)) (lateCall Eq)
    (call (Sum.inl (Keyed.Call.ask sd (τ, j))) : Over Fine) l = .pure (match L.fixed τ j with
      | some p => if sd = p.1 then p.2 else maskAt G τ j sd
      | none => maskAt G τ j sd, l) := by
  refine (with_call ..).trans ?_
  show fixed _ (second (Hop.Key.rd sd (τ, j) l (shownAt Eq l sd (τ, j)))) = _
  rcases f : l.find? (fun p => decide (p.2 = sd ∧ p.1 = (τ, j))) with _ | q
  · rw [shownAt, show l.find? _ = none by convert f]
    refine congrArg (fun y => PMF.pure (y, l)) ?_
    split
    · rename_i p e
      refine (if_neg fun i => List.find?_eq_none.1 f ((τ, j), sd) ((g.lists ..).2 ?_) (by simp)).symm
      rw [e, i]; rfl
    · rfl
  · obtain ⟨q2, q1⟩ := of_decide_eq_true (List.find?_some (p := fun p : Handle × Key => decide (p.2 = sd ∧ p.1 = (τ, j))) f)
    obtain ⟨p, e, i⟩ := Option.map_eq_some_iff.1 ((g.lists q.1 q.2).1 (List.mem_of_find?_eq_some f))
    rw [shownAt, show l.find? _ = some q by convert f, Option.map_some, q1]
    rw [q1] at e
    refine congrArg (fun y => PMF.pure (y, l)) ?_
    simp only [joined, fitted, free, e, i.trans q2, if_true, reduceCtorEq, and_false, if_false]
    split <;> rfl
omit tr g in
theorem late_show (g h) : beneath g (lateCall Eq) (showing h) l = shows h l := by
  refine (with_call ..).trans ?_
  show fixed g (second (lateCall Eq (.show h) l)) = _
  simp only [lateCall, shows]
  rw [show (l.find? fun x => @decide (x.1 = h) (propDecidable _)) = l.find? (·.1 = h) by congr!]
  cases l.find? (·.1 = h) <;> rfl
omit tr g in
theorem late_all (g τ) (js : List Party) : ∀ sd l, beneath g (lateCall Eq) (showAll τ js sd) l = showsAll τ js sd l := by
  induction js with
  | nil => exact fun _ _ => rfl
  | cons j js ih =>
    intro sd l
    refine (with_bind ..).trans ?_
    rw [with_map, show lawWith _ _ _ = _ from late_show g (τ, j), PMF.bind_map]
    exact congrArg _ (funext fun r => ih ..)
variable (C E) in
/-- The step of the layer late on a call of the last round. -/
abbrev lateRound (x : Round) (L : Late) : Prog (Sign.Call Inner (Fin 8) ⊕ Empty) (Two Sign.InReply Nothing) (x.Reply C × Late) :=
  (late C E).host (.round x) L
theorem late_seal (τ H) (F : Masks → (Option Fine × Strings) × _ → ℝ≥0∞) (F' : (Option Fine × Late) × _ → ℝ≥0∞)
    (h : ∀ r n' l' L' d', Tracks s.2.1.1 n' L' → Led l' L' d' →
      avg (unif Masks) (fun U => F (fitted (target s.2.1.1) L' d' U) ((r, n'), l')) ≤ F' ((r, L'), lowered (s.1, s.2.1, n'))) :
    avg (unif Masks) (fun U => avg (beneath (joined G K (fitted (target s.2.1.1) L d U)) (lateCall Eq)
      (keyed C E s.2.1.1.stage (.seal τ H) s.2.2) l) (F (fitted (target s.2.1.1) L d U))) ≤
    avg (lower C E G (lateRound C E (.seal τ H) L) (lowered s)) F' := by
  have iff : L.sealed τ = none ↔ s.2.2.sealed τ = none := by
    rw [← Option.map_eq_none_iff (f := (·.1)), tr.sealed, Option.map_eq_none_iff]
  by_cases y : Seals s.2.1.1.stage s.2.2 τ H
  swap
  · have e : lateRound C E (.seal τ H) L = .ret (none, L) :=
      if_neg fun n => y ⟨(tr.picked τ).1 n.1, iff.1 n.2.1, n.2.2⟩
    rw [keyed_unsealed E y, e]
    exact (congrArg _ (funext fun U => avg_pure ..)).trans_le ((h none _ l L d tr g).trans_eq (avg_pure ..).symm)
  have e : lateRound C E (.seal τ H) L = .draw (unif Fine) fun Z =>
      .ret (some Z, { L with sealed := update L.sealed τ (some (H, Z)) }) := if_pos ⟨(tr.picked τ).2 y.1, iff.2 y.2.1, y.2.2⟩
  obtain ⟨⟨c, a, z, r⟩, o, i, hi⟩ := y
  have o' := iff.2 o
  have masks (U : Masks) : beneath (joined G K U) (lateCall Eq) (each 128 fun j => if j ∈ H then masking (τ, j) else pure 0) l =
      .pure (fun j => if j ∈ H then U (own τ j) else 0, l) := with_each fun j => by split; exacts [with_call .., rfl]
  have bare (U k x) : fitted (target s.2.1.1) L d U ((τ, k), x) = U (own τ k) := by simp only [fitted, free, o', g.empty τ o']; rfl
  have zs : target s.2.1.1 τ = raised z := by rw [target, r]
  rw [e]
  simp only [keyed, r, o, if_pos (show H.Nonempty from ⟨i, hi⟩), with_map, masks, PMF.pure_map, avg_pure, bare]
  rw [avg_again (own τ i) fun U => Equiv.subRight (raised z + ∑ k ∈ H.erase i, U (own τ k))]
  refine le_of_le_of_eq (avg_mono _ fun Z => le_of_eq_of_le (congrArg _ (funext fun U => ?_))
    (h (some Z) { s.2.2 with sealed := update s.2.2.sealed τ (some (H, 0)) } l { L with sealed := update L.sealed τ (some (H, Z)) }
      (update d τ i) ⟨tr.picked, fun υ => ?_, tr.shown, tr.locked, fun υ n => ?_, fun υ n => ?_, tr.known⟩
      ⟨g.lists, fun υ H' Z' e => ?_, fun υ e => ?_⟩)) (avg_push _ (fun Z => ((some Z, _), lowered s)) F').symm
  · have off (k) (n : k ≠ i) (y) : update U (own τ i) y (own τ k) = U (own τ k) :=
      update_of_ne (fun q => n (by cases q; rfl)) ..
    have e1 : fitted (target s.2.1.1) L d (update U (own τ i) (Z - (raised z + ∑ k ∈ H.erase i, U (own τ k)))) =
        fitted (target s.2.1.1) { L with sealed := update L.sealed τ (some (H, Z)) } (update d τ i) U := by
      refine funext fun ⟨⟨υ, k⟩, x⟩ => ?_
      by_cases a : υ = τ
      · subst a
        rw [bare, fitted_at (update_self ..), update_self]
        simp only [free, g.empty υ o', and_true, Option.map_none, Option.getD_none, zs]
        split
        · subst k; rw [update_self, sub_sub]
        · exact off k ‹_› _
      · have far (k) (y) : update U (own τ i) y (own υ k) = U (own υ k) := update_of_ne (fun q => a (by cases q; rfl)) ..
        simp only [fitted, free, update_of_ne a, far]
    have e2 : raised z + ∑ j, (if j ∈ H then update U (own τ i) (Z - (raised z + ∑ k ∈ H.erase i, U (own τ k))) (own τ j) else 0) =
        Z := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← add_sum_erase _ _ hi, update_self,
        sum_congr rfl fun k n => off k (ne_of_mem_erase n) _]
      abel
    rw [Equiv.subRight_apply, e1, e2]
  all_goals by_cases a : υ = τ
  · subst a; simp only [update_self]; rfl
  · simp only [update_of_ne a]; exact tr.sealed υ
  · exact a ▸ ⟨_, _, _, r⟩
  · exact tr.ready υ (by simpa only [update_of_ne a] using n)
  · subst a; simp
  · simpa only [update_of_ne a] using tr.after υ n
  · subst a
    obtain ⟨rfl, rfl⟩ : H = H' ∧ Z = Z' := by simpa using e
    rw [update_self]; exact ⟨hi, fun n => (n (g.empty υ o' i)).elim⟩
  · simp only [update_of_ne a] at e ⊢; exact g.lead υ H' Z' e
  · subst a; simp at e
  · exact g.empty υ (by simpa only [update_of_ne a] using e)
theorem late_string (τ j) (F : Masks → (Option Key × Strings) × _ → ℝ≥0∞) (F' : (Option Key × Late) × _ → ℝ≥0∞)
    (h : ∀ r n' l' L' d', Tracks s.2.1.1 n' L' → Led l' L' d' →
      avg (unif Masks) (fun U => F (fitted (target s.2.1.1) L' d' U) ((r, n'), l')) ≤ F' ((r, L'), lowered (s.1, s.2.1, n'))) :
    avg (unif Masks) (fun U => avg (beneath (joined G K (fitted (target s.2.1.1) L d U)) (lateCall Eq)
      (keyed C E s.2.1.1.stage (.string τ j) s.2.2) l) (F (fitted (target s.2.1.1) L d U))) ≤
    avg (lower C E G (lateRound C E (.string τ j) L) (lowered s)) F' := by
  have stay : avg (unif Masks) (fun U => avg (PMF.pure ((none, s.2.2), l)) (F (fitted (target s.2.1.1) L d U))) ≤
      avg (PMF.pure ((none, L), lowered s)) F' := by simpa only [avg_pure] using h none _ l L d tr g
  have same := tr.sealed τ
  rcases e : L.sealed τ with _ | ⟨H, Z⟩ <;> rcases e' : s.2.2.sealed τ with _ | ⟨H', sd⟩ <;> rw [e, e'] at same <;> cases same <;>
    simp only [keyed, lateRound, late, e, e', ← tr.shown]
  · exact stay
  split; swap
  · exact stay
  rename_i ok
  obtain ⟨m, k, mk, sk⟩ := ok
  simp only [with_map, late_show, avg_push]
  refine (fix_step g e m (fun all => (tr.known τ).resolve_left fun a => sk (a k (all k mk)))
    (fun U r => F U ((some r.1, { s.2.2 with shown := update L.shown τ (insert j (L.shown τ)) }), r.2))
    (fun L' => F' (((L'.fixed τ j).map (·.1), { L' with shown := update L.shown τ (insert j (L.shown τ)) }), lowered s))
    fun L' l' d' n g' a b => ?_).trans_eq (avg_push ..).symm
  rw [b]
  refine h (some n) _ l' { L' with shown := update L.shown τ (insert j (L.shown τ)) } d' ?_ ⟨g'.lists, g'.lead, g'.empty⟩
  rw [a.1]
  refine ⟨tr.picked, tr.sealed, rfl, tr.locked, tr.ready, tr.after, fun υ => (tr.known υ).imp_left fun u i n => ?_⟩
  show i ∈ update L.shown τ (insert j (L.shown τ)) υ
  rcases a.2 υ i with q | ⟨rfl, rfl, -⟩
  · have := u i (q ▸ n)
    by_cases v : υ = τ
    · subst v; rw [update_self]; exact mem_insert_of_mem this
    · rwa [update_of_ne v]
  · rw [update_self]; exact mem_insert_self ..
omit tr g in
variable (C E) in
/-- The end of that step on a call lock, for what the symbols decode to. -/
def answering (τ : Name) (l' : Fin P4) (S H' H : Finset Party) (Z : Fine) (s : Late) :
    Option (Key × Fine) → Prog (Sign.Call Inner (Fin 8) ⊕ Empty) (Two Sign.InReply Nothing) (Option (Centres C) × Late)
  | none => .draw (unif (Centres C)) fun Y => .ret (some Y, s)
  | some (sd, masked) => .ask (.inl (.ora (.inl (.hide τ 0 sd)))) fun m =>
    .draw (H'.sort.foldlM (fun s j => Late.fix s τ H Z j) { s with z := update s.z τ (masked - m) }) fun s' =>
      .draw (noise C E l') fun Y => .ret (some (Y + encoded C S H' fun j => ((s'.fixed τ j).getD 0).1), s')
omit tr g in
/-- The static reply to the layer's request for a lock. -/
def reply (C : Caps) (τ : Name) (l' : Fin P4) (h : Held) : PMF ((Fin 1280 → Lock.Symbol) × Fine) :=
  fixed G (unlocked C call true (asking τ l') h)
omit tr g in
/-- The symbols of a lock that opens. -/
def symbols (C : Caps) (τ : Name) (l' : Fin P4) (sd : Key) : PMF (Fin 1280 → Lock.Symbol) := placed C ((asking τ l').ask sd) 0
omit tr g in
theorem reply_open {τ l' h} (op : Opens h l') : reply G C τ l' h = (unif Key).bind fun sd =>
    (symbols C τ l' sd).map (·, raised h.2.2 + maskAt G τ 0 sd) := by
  have op' : Sign.Released (asking τ l') h := op
  simp only [reply, unlocked, op', if_true, not_true, and_false, if_false]
  rfl
omit tr g in
theorem reply_shut {τ l' h} (op : ¬ Opens h l') : reply G C τ l' h =
    (unif (Fin 1280 → Lock.Symbol)).bind fun y => (unif Fine).map (y, ·) := by
  have op' : ¬ Sign.Released (asking τ l') h := op
  simp only [reply, unlocked, op', if_false, not_false_eq_true, and_self, if_true]
  exact PMF.bind_const (unif Key) ((unif (Fin 1280 → Lock.Symbol)).bind fun y => (unif Fine).map (y, ·))
attribute [local irreducible] decoded in
theorem late_lock (τ l' S H) (F : Masks → (Option (Centres C) × Strings) × _ → ℝ≥0∞) (F' : (Option (Centres C) × Late) × _ → ℝ≥0∞)
    (one : ∀ U r, F U r ≤ 1) (h : ∀ r n' l' L' d', Tracks s.2.1.1 n' L' → Led l' L' d' →
      avg (unif Masks) (fun U => F (fitted (target s.2.1.1) L' d' U) ((r, n'), l')) ≤ F' ((r, L'), lowered (s.1, s.2.1, n'))) :
    avg (unif Masks) (fun U => avg (beneath (joined G K (fitted (target s.2.1.1) L d U)) (lateCall Eq)
      (keyed C E s.2.1.1.stage (.lock τ l' S H) s.2.2) l) (F (fitted (target s.2.1.1) L d U))) ≤
    avg (lower C E G (lateRound C E (.lock τ l' S H) L) (lowered s)) F' + (2 ^ 960)⁻¹ := by
  have same := tr.sealed τ
  by_cases y : Locks s.2.1.1.stage s.2.2 τ H
  swap
  · have e : lateRound C E (.lock τ l' S H) L = .ret (none, L) := by
      simp only [lateRound, late]
      split
      · rename_i e
        obtain ⟨p, e', q⟩ := Option.map_eq_some_iff.1 (same.symm.trans (congrArg _ e))
        exact if_neg fun n => y ⟨tr.ready τ (by simp [e]), p, e', tr.locked ▸ n.1, q ▸ n.2⟩
      · rfl
    rw [keyed_unlocked E y, e]
    exact le_add_right ((congrArg _ (funext fun U => avg_pure ..)).trans_le ((h none _ l L d tr g).trans_eq (avg_pure ..).symm))
  obtain ⟨⟨c, a, z, r⟩, ⟨H₀, sd₀⟩, o, ok⟩ := y
  obtain ⟨⟨H₁, Z⟩, e, q⟩ := Option.map_eq_some_iff.1 (same.trans (congrArg _ o))
  obtain rfl : H₀ = H₁ := q.symm
  have zs : target s.2.1.1 τ = raised z := by rw [target, r]
  let n' := s.2.2.lock τ (Opens (c, a, z) l')
  let L₁ : Late := { L with locked := update L.locked τ true }
  have tr₁ : Tracks s.2.1.1 n' L₁ := ⟨tr.picked, tr.sealed, tr.shown, congrArg (update · τ true) tr.locked, tr.ready, fun υ u => by
    by_cases v : υ = τ
    · subst v; simp [L₁, e]
    · exact tr.after υ (by simpa only [n', Strings.lock, update_of_ne v] using u), tr.known⟩
  have low : fixed G (lowHost C E (.use (.lock (asking τ l'))) (lowered s)) =
      (reply G C τ l' (c, a, z)).map fun y => (some y, lowered (s.1, s.2.1, n')) := by
    have r' : (closed s.2.2.locked s.2.1.1).stage τ = .ready c a z := (if_neg ok.1).trans r
    rw [lowHost, Release.noting_eq, fixed_map]
    refine (congrArg (fun p => PMF.map _ (fixed G p)) (serve_ready (x := asking τ l') _ _ r')).trans ?_
    rw [fixed_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => congrArg (some y, ·) (Prod.ext (congrArg (fun f => (s.1,
      ({ s.2.1.1 with stage := f } : Tries E.Block), s.2.1.2)) (funext fun υ => ?_)) ?_))
    · by_cases v : υ = τ
      · subst v; simp [asking, n', Strings.lock]
      · simp [asking, n', Strings.lock, v, closed]
    · simp only [Release.Freed.next, lowered, asking, r']
      exact if_congr Iff.rfl rfl rfl
  have gap {α : Type} (p : PMF α) (bad : α → Prop) (x : ℝ≥0∞) (φ : α → ℝ≥0∞) (x1 : x ≤ 1) (good : ∀ y, ¬ bad y → x ≤ φ y)
      (few : mean p (fun y => ind (bad y)) ≤ (2 ^ 960)⁻¹) : x ≤ avg p φ + (2 ^ 960)⁻¹ := by
    refine le_trans ?_ (add_le_add le_rfl few)
    refine ((avg_const p x).symm.trans_le (avg_mono _ fun y => ?_)).trans_eq (avg_add ..)
    by_cases b : bad y
    · rw [ind_pos b]; exact x1.trans le_add_self
    · exact le_add_right (good y b)
  have asks : lateRound C E (.lock τ l' S H) L = .ask (.inl (.use (.lock (asking τ l')))) fun y =>
      answering C E τ l' S H H₀ Z L₁ (y.bind fun y => (decoded y.1).map (·, y.2)) := by
    simp only [lateRound, late, e, if_pos (show ¬ L.locked τ ∧ H ⊆ H₀ from tr.locked ▸ ok)]; rfl
  have right : avg (lower C E G (lateRound C E (.lock τ l' S H) L) (lowered s)) F' =
      avg (reply G C τ l' (c, a, z)) fun y =>
        avg (lower C E G (answering C E τ l' S H H₀ Z L₁ ((decoded y.1).map (·, y.2))) (lowered (s.1, s.2.1, n'))) F' := by
    rw [asks]; exact (avg_bind' ..).trans ((congrArg (avg · _) low).trans (avg_push ..))
  simp only [keyed, r, o, if_pos ok]
  rw [right]
  by_cases op : Opens (c, a, z) l'
  · simp only [if_pos op, reply_open G op, with_map, with_bind, late_all, with_sample, avg_bind', avg_push]
    refine ((avg_const (unif Key) _).symm.trans_le (avg_mono _ fun sd => ?_)).trans_eq ((avg_add ..).trans
      (congrArg _ (avg_const ..)))
    refine gap (symbols C τ l' sd) (decoded · ≠ some sd) _ _ (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one ..)
      (fun y good => ?_) (decodes.1 C τ l' sd)
    have dec : decoded y = some sd := Classical.not_not.1 good
    rw [dec]
    let L₂ : Late := { L₁ with z := update L₁.z τ (raised z + maskAt G τ 0 sd - maskAt G τ 0 sd) }
    have fit : fitted (target s.2.1.1) L d = fitted (target s.2.1.1) L₂ d := funext₂ fun U i => by simp only [fitted, free, L₂, L₁]
    rw [fit]
    have g₂ : Led l L₂ d := ⟨g.lists, g.lead, g.empty⟩
    have e₂ : L₂.sealed τ = some (H₀, Z) := e
    have z₂ : L₂.z τ = target s.2.1.1 τ := by simp [L₂, zs]
    have main := fix_all H.sort (fun j m => ok.2 ((mem_sort _).1 m)) 0 g₂ e₂ z₂
      (fun U r => avg (noise C E l') fun Y => F U ((some (Y + encoded C S H r.1), n'), r.2))
      fun L' => avg (noise C E l') fun Y => F' ((some (Y + encoded C S H fun j => ((L'.fixed τ j).getD 0).1), L'),
        lowered (s.1, s.2.1, n'))
    refine le_of_le_of_eq (main fun L' l' d' sd' g' a b => ?_) ?_
    · rw [mean_swap, encoded_congr S H (sd := fun j => ((L'.fixed τ j).getD 0).1) (sd' := sd') fun j m => by
        have := b j
        rw [if_pos ((mem_sort _).2 m)] at this
        obtain ⟨p, e, i⟩ := Option.map_eq_some_iff.1 this
        rw [e]; exact i]
      refine avg_mono _ fun Y => h _ n' l' L' d' ?_ g'
      rw [a.1]
      refine ⟨tr₁.picked, tr₁.sealed, tr₁.shown, tr₁.locked, tr₁.ready, tr₁.after, fun υ => ?_⟩
      by_cases v : υ = τ
      · subst v; exact .inr (by simp [L₂, zs])
      · exact (tr.known υ).imp (fun u i n => u i (((a.2 υ i).resolve_right fun q => v q.1) ▸ n))
          fun u => (update_of_ne v ..).trans u
    · have law : lower C E G (answering C E τ l' S H H₀ Z L₁ (some (sd, raised z + maskAt G τ 0 sd))) (lowered (s.1, s.2.1, n')) =
          (H.sort.foldlM (fun s j => Late.fix s τ H₀ Z j) L₂).bind fun L' => (noise C E l').map fun Y =>
            ((some (Y + encoded C S H fun j => ((L'.fixed τ j).getD 0).1), L'), lowered (s.1, s.2.1, n')) := PMF.pure_bind ..
      rw [Option.map_some, law]
      simp only [avg_bind', avg_push]
  · simp only [if_neg op, reply_shut G op, with_map, with_sample, avg_bind', avg_push]
    refine gap _ (decoded · ≠ none) _ _ (mean_le_one _ fun _ => mean_le_one _ fun _ => one ..) (fun y good => ?_) decodes.2
    refine (avg_const (unif Fine) _).symm.trans_le (avg_mono _ fun w => ?_)
    have dec : decoded y = none := Classical.not_not.1 good
    rw [dec, mean_swap]
    exact (avg_mono _ fun Y => h (some Y) n' l L₁ d tr₁ ⟨g.lists, g.lead, g.empty⟩).trans_eq (avg_push ..).symm
end
theorem late_step (x) (s : State Holder E.Block Cover × List (Handle × Key)) (t : Late × Low E) (d)
    (F : Masks → InReply C x × _ → ℝ≥0∞) (F' : InReply C x × _ → ℝ≥0∞) (j : Joins s t d) (one : ∀ U r, F U r ≤ 1)
    (h : ∀ r s' t' d', Joins s' t' d' → avg (unif Masks) (fun U => F (fitted (target s'.1.2.1.1) t'.1 d' U) (r, s')) ≤ F' (r, t')) :
    avg (unif Masks) (fun U => avg ((beneath (joined G K (fitted (target s.1.2.1.1) t.1 d U)) (lateCall Eq) (naming C E x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2)) (F (fitted (target s.1.2.1.1) t.1 d U))) ≤
    avg ((lower C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)) F' + (2 ^ 960)⁻¹ := by
  obtain ⟨s, l⟩ := s
  obtain ⟨L, _⟩ := t
  obtain ⟨rfl, tr, g⟩ := j
  have still (y : Sign.Call Inner (Fin 8)) (v : Sign.InReply y) (n : ∀ τ, ¬ Picks y v τ) :
      L = { L with picked := L.picked } ∧ ∀ τ, L.picked τ ↔ L.picked τ ∨ Picks y v τ := ⟨rfl, fun τ => (or_iff_left (n τ)).symm⟩
  rcases x with ((y | ⟨τ, i, sd⟩) | c) | x | x | x
  · exact le_add_right (late_plain G K tr g (y := .ora (.inl (.h y))) trivial (fun _ => L) (fun v => still _ v fun _ => id) F F' h)
  · simp only [naming, with_map, late_ask G K g, PMF.pure_map, avg_pure]
    refine le_add_right ((h _ (s, l) (L, lowered s) d ⟨rfl, tr, g⟩).trans_eq ?_)
    have pass : lower C E G (.ask (.inl (.ora (.inl (.hide τ i sd)))) fun v => .ret (v, L)) (lowered s) =
        .pure ((maskAt G τ i sd, L), lowered s) := PMF.pure_bind ..
    simp only [late]
    rcases L.fixed τ i with _ | ⟨sd', m⟩
    · dsimp only
      rw [pass, PMF.pure_map, avg_pure]
    · dsimp only
      split
      · rw [show lower C E G (.ret (m, L)) (lowered s) = .pure ((m, L), lowered s) from rfl, PMF.pure_map, avg_pure]
      · rw [pass, PMF.pure_map, avg_pure]
  · exact le_add_right (late_plain G K tr g (y := .ora (.inr c)) trivial (fun _ => L) (fun v => still _ v fun _ => id) F F' h)
  · exact le_add_right (late_plain G K tr g (y := .more x) trivial (fun _ => L) (fun v => still _ v fun _ => id) F F' h)
  · refine le_add_right (late_plain G K tr g (y := .use (.moment x)) trivial
      (fun v => if (v.bind (·.2)).isSome then { L with picked := update L.picked x.τ true } else L) (fun v => ?_) F F' h)
    by_cases p : (v.bind (·.2)).isSome
    · rw [if_pos p]
      refine ⟨rfl, fun τ => ?_⟩
      by_cases e : τ = x.τ
      · subst e; simp [Picks, p]
      · simp [Picks, e]
    · rw [if_neg p]; exact still (.use (.moment x)) v fun _ n => p n.2
  · simp only [naming, with_map, avg_push]
    have h' (r : x.Reply C) (n' l' L' d') (a : Tracks s.2.1.1 n' L') (b : Led l' L' d') :=
      h r ((s.1, s.2.1, n'), l') (L', lowered (s.1, s.2.1, n')) d' ⟨rfl, a, b⟩
    rcases x with ⟨τ, H⟩ | ⟨τ, i⟩ | ⟨τ, l', S, H⟩
    · exact le_add_right (late_seal G K tr g τ H (fun U r => F U (r.1.1, (s.1, s.2.1, r.1.2), r.2))
        (fun r => F' (r.1.1, r.1.2, r.2)) h')
    · exact le_add_right (late_string G K tr g τ i (fun U r => F U (r.1.1, (s.1, s.2.1, r.1.2), r.2))
        (fun r => F' (r.1.1, r.1.2, r.2)) h')
    · exact late_lock G K tr g τ l' S H (fun U r => F U (r.1.1, (s.1, s.2.1, r.1.2), r.2))
        (fun r => F' (r.1.1, r.1.2, r.2)) (fun _ _ => one ..) h'
theorem late_diagonal {U U' : Masks} (e : ∀ h, U (h, h) = U' (h, h)) {α : Type} (p : Over α) (l) :
    beneath (joined G K U) (lateCall Eq) p l = beneath (joined G K U') (lateCall Eq) p l := by
  refine congrArg (lawWith · p l) (funext₂ fun y l => ?_)
  rcases y with (⟨n, x⟩ | ⟨h, _, rfl⟩ | h) | (_ | _)
  · show fixed _ (second (Hop.Key.rd n x l (shownAt Eq l n x))) = fixed _ (second (Hop.Key.rd n x l (shownAt Eq l n x)))
    rcases f : shownAt Eq l n x with _ | h
    · rfl
    obtain ⟨q, f', rfl⟩ := Option.map_eq_some_iff.1 f
    obtain rfl : q.1 = x := by simpa using (by simpa using List.find?_some f' : _ ∧ _).2
    exact congrArg (fun y => PMF.pure (y, l)) (e _)
  · exact congrArg (fun y => PMF.pure (y, l)) (e _)
  · exact ((with_call ..).symm.trans (late_show _ h)).trans ((with_call ..).symm.trans (late_show _ h)).symm
  all_goals rfl
omit G K
variable (C E) (rel : Bool)
/-- The static game with the record, for both counts. -/
def recorded : Game Given Sign.InReply Output := .on Sign.Inner.dist
  ((fun k => (k.given, (k, .start, fun _ => none), .start)) <$> sample (holders E)) (lowHost C E)
  fun o s => (code C E .hidden s.1.1).forges s.1.1.pk o (if rel then Release.read s else s.1.2)
theorem recorded_eq (B) : (recorded C E rel).chance B = (hidden C E rel).chance B := by
  cases rel
  · refine (SetAt.on_live _ Prod.fst (fun _ => True) (fun g => ?_) (fun g x t _ => ?_) (fun g o t => ?_)
      (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) B).symm
    · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
    · rw [lowHost, Release.noting, fixed_map, PMF.map_comp]; exact (PMF.map_id _).symm
    · simp only [decide_true, Bool.and_true, id_map']; rfl
  · simp only [hidden, recorded, Release.tried, decide_true, Bool.and_true, id_map', if_true]
theorem late_le (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Fine).chance ((toKeys C E rel).run B) ≤
      (hidden C E rel).chance ((late C E).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) [] (lateCall Eq) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, box_chance, ← recorded_eq, recorded]
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((Boxed.bare_on (fun e => e.elim) (late C E).first (late C E).host (late C E).last
    _ _ _ B).trans (chance_on ..)).symm)
  rw [show (n / 2 ^ 960 : ℝ) = (n * (2 ^ 960)⁻¹ : ℝ≥0∞).toReal by simp [div_eq_mul_inv]]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) (lazy_add _ fun G => ?_)
  rw [fixed_drawn, mean_swap, Lock.fixed_play]
  refine mean_le _ fun K _ => ?_
  simp only [fixed_box]
  rw [mean_swap]
  refine ((avg_mono _ fun k => ?_).trans_eq (avg_add _ _ fun _ => n * (2 ^ 960)⁻¹)).trans_eq
    (congrArg₂ _ (avg_push ..).symm (avg_const ..))
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) ((mean_le_val (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lower C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true)
    (fin' := fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true)
    Joins (fun s t d => fitted (target s.1.2.1.1) t.1 d) _ (fun _ _ => PMF.coe_le_one ..) (fun o s t d j => ?_) (late_step G K)
    (B k.given) n ((k, (.start, fun _ => none), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) 0 (b _)
    ⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩).trans_eq (congrArg (· + _) (Lock.val_congr (fun x t => ?_) (fun _ _ => rfl) ..)))
  · refine Lock.val_congr (fun x s => congrArg _ (late_diagonal G K ?_ ..)) (fun _ _ => rfl) ..
    exact fun _ => rfl
  · rw [j.1]; cases rel <;> exact le_rfl
  · exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
omit C E rel in
set_option exponentiation.threshold 1000 in
theorem hop10 : Hop10 := fun C E rel B n b => by
  have near := keysApart Key Handle Handle (fun _ => Fine) Eq (fun _ => unif Fine) ((toKeys C E rel).run B) (Gains.counted n)
    (fun _ _ _ a b => a.trans b.symm) ((Pass.meets _ _ _ _ _).1 _ _ fun i => by
      convert keys_calls C E rel B n b i using 2 with x
      · cases x <;> rfl
      · omega)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.counted, card, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at near
  have a := near_le near (Hop.chance_nonneg ..) (add_nonneg (Hop.chance_nonneg ..) (by positivity))
  have c := early_le C E rel B
  have d := late_le C E rel B n b
  rw [mul_one_div] at a
  linarith
end Graupel.Falls.Signer
