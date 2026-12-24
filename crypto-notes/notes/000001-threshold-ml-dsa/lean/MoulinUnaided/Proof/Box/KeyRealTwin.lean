import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.BasePlus
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Stage.Waits : Stage G → Prop | .made .. | .resharing .. => True | _ => False
def Stage.recast (g : Conversion Fp → Conversion Fp) : Stage G → Stage G
  | .made m t => .made (g m) t
  | .resharing k m => .resharing k (g m)
  | x => x
abbrev Casts (G : Setup) := ℕ → Party G → Conversion Fp → Conversion Fp
def State.recast (s : State G) (g : Casts G) : State G :=
  { s with place := fun r j => ⟨(s.place r j).seen, (s.place r j).stage.recast (g r j)⟩ }
def State.Counted (s : State G) : Prop :=
  s.runs.length = s.made + s.batches + s.reshares ∧ s.made ≤ G.R ∧ s.batches ≤ G.B ∧ s.reshares ≤ G.Rh
structure State.Calm (s s' : State G) : Prop where
  counted : s.Counted → s'.Counted
  made : s'.made = s.made
  hands : s'.reshares = s.reshares
  leads : ∀ r j, s.Leads r j → s'.Leads r j
  waits : ∀ r j, s'.Leads r j → (s'.place r j).stage.Waits → s.Leads r j ∧ (s.place r j).stage.Waits

namespace KeyReal
variable {O : Table} {s : State G} {g : Casts G} {r : ℕ} {j : Party G} {u : Run G} {α β : Type}
theorem recast_still {x : Stage G} (h : ¬ x.Waits) (f) : x.recast f = x := by cases x <;> first | rfl | exact (h trivial).elim
theorem recast_id (x : Stage G) : x.recast id = x := by cases x <;> rfl
theorem recast_waits (x : Stage G) (f) : (x.recast f).Waits ↔ x.Waits := by cases x <;> rfl
theorem calm_refl (s : State G) : s.Calm s := ⟨id, rfl, rfl, fun _ _ => id, fun _ _ a b => ⟨a, b⟩⟩
def Sure (O : Table) (p : X α) (P : α → Prop) : Prop := ∀ a ∈ (fixed O p).support, P a
theorem sure_pure {a : α} {P : α → Prop} (h : P a) : Sure O (pure a) P :=
  fun _ e => (PMF.mem_support_pure_iff ..).1 e ▸ h
theorem sure_bind {p : X α} {f : α → X β} {P : β → Prop} (h : ∀ a, Sure O (f a) P) : Sure O (p >>= f) P := fun b e => by
  rw [fixed_bind] at e
  obtain ⟨a, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
  exact h a b e
theorem sure_map {p : X α} {f : α → β} {P : β → Prop} (h : Sure O p fun a => P (f a)) : Sure O (f <$> p) P := fun b e => by
  rw [fixed_map] at e
  obtain ⟨a, e', rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  exact h a e'
def Wrote (s : State G) (g : Casts G) (s' s'' : State G) : Prop := s'' = s'.recast g ∧ s.Calm s' ∧ s'.tosses = s.tosses
def Twin (O : Table) (s : State G) (g : Casts G) (p p' : X (Option (Msg × State G))) : Prop :=
  fixed O p' = (fixed O p).map (Option.map fun o => (o.1, o.2.recast g)) ∧ Sure O p fun o => ∀ x ∈ o, s.Calm x.2 ∧ x.2.tosses = s.tosses
def Twins (O : Table) (s : State G) (g : Casts G) (p p' : X (α × State G)) : Prop :=
  fixed O p' = (fixed O p).map (fun o => (o.1, o.2.recast g)) ∧ Sure O p fun o => s.Calm o.2 ∧ o.2.tosses = s.tosses
theorem twin_none : Twin O s g (pure none) (pure none) := ⟨(PMF.pure_map (Option.map _) none).symm, sure_pure nofun⟩
theorem twin_some {m : Msg} {s' s''} (h : Wrote s g s' s'') : Twin O s g (pure (some (m, s'))) (pure (some (m, s''))) :=
  ⟨by rw [h.1, fixed_pure, fixed_pure, PMF.pure_map]; rfl, sure_pure fun _ e => Option.some.inj e ▸ h.2⟩
theorem twin_test {m : Msg} {s' s''} {e : Prop} {i i' : Decidable e} (h : Wrote s g s' s'') :
    Twin O s g (pure (@ite _ e i (some (m, s')) none)) (pure (@ite _ e i' (some (m, s'')) none)) := by
  by_cases x : e
  · rw [if_pos x, if_pos x]; exact twin_some h
  · rw [if_neg x, if_neg x]; exact twin_none
theorem twin_ite {p p'} {e : Prop} {i i' : Decidable e} (h : Twin O s g p p') :
    Twin O s g (@ite _ e i p (pure none)) (@ite _ e i' p' (pure none)) := by
  by_cases x : e
  · rw [if_pos x, if_pos x]; exact h
  · rw [if_neg x, if_neg x]; exact twin_none
theorem twin_bind (p : X α) {f f'} (h : ∀ a, Twin O s g (f a) (f' a)) : Twin O s g (p >>= f) (p >>= f') :=
  ⟨by rw [fixed_bind, fixed_bind, PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), sure_bind fun a => (h a).2⟩
theorem twins_pure {a : α} {s' s''} (h : Wrote s g s' s'') : Twins O s g (pure (a, s')) (pure (a, s'')) :=
  ⟨by rw [h.1, fixed_pure, fixed_pure, PMF.pure_map], sure_pure h.2⟩
theorem twins_bind (p : X β) {f f' : β → X (α × State G)} (h : ∀ a, Twins O s g (f a) (f' a)) :
    Twins O s g (p >>= f) (p >>= f') :=
  ⟨by rw [fixed_bind, fixed_bind, PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), sure_bind fun a => (h a).2⟩
theorem wrote_refl : Wrote s g s (s.recast g) := ⟨rfl, calm_refl s, rfl⟩
theorem twins_inRun {f f' : Run G → X (Option (Msg × State G))} (h : ∀ u, s.runs[r]? = some u → Twin O s g (f u) (f' u)) :
    Twins O s g (s.inRun r f) ((s.recast g).inRun r f') := by
  have t : Twin O s g (s.runs[r]?.elim (pure none) f) (s.runs[r]?.elim (pure none) f') := by
    cases hu : s.runs[r]? with
    | none => exact twin_none
    | some u => exact h u hu
  refine ⟨?_, sure_map fun o e => ?_⟩
  · rw [State.inRun, State.inRun, fixed_tried, fixed_tried, show (s.recast g).runs = s.runs from rfl, t.1, PMF.map_comp,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  · cases o with
    | none => exact (wrote_refl (g := g)).2
    | some x => exact t.2 _ e x rfl
theorem twins_inWave {c : ℕ} {f f' : Run G → Request G → X (Option (Msg × State G))} (h : ∀ u a, Twin O s g (f u a) (f' u a)) :
    Twins O s g (s.inRequest c f) ((s.recast g).inRequest c f') := by
  rw [State.inRequest, State.inRequest, show (s.recast g).requests = s.requests from rfl]
  cases s.requests[c]? with
  | none => exact twins_pure wrote_refl
  | some a => exact twins_inRun fun u _ => h u a

theorem put_recast {a : PartyRun G} (h : ¬ a.stage.Waits) : (s.recast g).put r j a = (s.put r j a).recast g := by
  refine congrArg (fun m => { s with place := m }) (funext₂ fun r' j' => ?_)
  by_cases hr : r' = r
  · subst hr
    by_cases hj : j' = j
    · subst hj; simp only [State.put, update_self, recast_still h]
    · simp only [State.put, update_self, update_of_ne hj, State.recast]
  · simp only [State.put, update_of_ne hr, State.recast]
theorem put_waits {a : PartyRun G} (h : ¬ a.stage.Waits) {r' j'} (w : ((s.put r j a).place r' j').stage.Waits) :
    ¬ (r' = r ∧ j' = j) ∧ (s.place r' j').stage.Waits := by
  by_cases hr : r' = r
  · subst hr
    by_cases hj : j' = j
    · subst hj; rw [State.put_member] at w; exact absurd w h
    · exact ⟨fun e => hj e.2, by simpa only [State.put, update_self, update_of_ne hj] using w⟩
  · exact ⟨fun e => hr e.1, by simpa only [State.put, update_of_ne hr] using w⟩
theorem wrote_put {a : PartyRun G} (h : ¬ a.stage.Waits) (w t rc rp m) :
    Wrote s g { s.put r j a with requests := w, tags := t, stored := rc, reports := rp, met := m }
      { (s.recast g).put r j a with requests := w, tags := t, stored := rc, reports := rp, met := m } :=
  ⟨by rw [put_recast h]; rfl, ⟨id, rfl, rfl, fun _ _ => id, fun _ _ l x => ⟨l, (put_waits h x).2⟩⟩, rfl⟩
theorem wrote_wave (w t) : Wrote s g { s with requests := w, tags := t } { s.recast g with requests := w, tags := t } :=
  ⟨rfl, ⟨id, rfl, rfl, fun _ _ => id, fun _ _ a b => ⟨a, b⟩⟩, rfl⟩

theorem twin_after (L y yq k) : Twin O s g (s.after r j u L y yq k) ((s.recast g).after r j u L y yq k) := by
  cases k with
  | rho => exact twin_bind _ fun _ => twin_bind _ fun _ => twin_some (wrote_put id ..)
  | tee => exact twin_test (wrote_put id ..)
  | serve => exact twin_some (wrote_put id ..)
  | weights => exact twin_bind _ fun _ => twin_some (wrote_put id ..)
  | tie => exact twin_test (wrote_put id ..)
theorem twin_step (e : (s.recast g).place r j = s.place r j) (x) :
    Twin O s g (s.step r j u x) ((s.recast g).step r j u x) := by
  unfold State.step
  rw [e]
  dsimp only
  split
  · exact twin_some (wrote_put id ..)
  · exact twin_some (wrote_put id ..)
  · exact twin_some (wrote_put id ..)
  · exact twin_some (wrote_put id ..)
  · exact twin_test (wrote_put id ..)
  · exact twin_ite (twin_after ..)
  · exact twin_test (wrote_put id ..)
  · exact twin_ite (twin_bind _ fun _ => twin_some (wrote_put id ..))
  · exact twin_some (wrote_put id ..)
  · exact twin_none
theorem step_waits (w : (s.place r j).stage.Waits) {x : Item G} (h : ∀ d dw a, x ≠ .sums d dw a) :
    s.step r j u x = pure none := by
  unfold State.step
  dsimp only
  split <;> first | rfl | exact absurd rfl (h _ _ _) | simp_all only [Stage.Waits]
theorem follow_waits (w : (s.place r j).stage.Waits) (L) : s.follow r j u L = pure none := by
  unfold State.follow
  split <;> first | rfl | simp_all only [Stage.Waits]
theorem member_still (h : ¬ (s.place r j).stage.Waits) : (s.recast g).place r j = s.place r j :=
  congrArg (PartyRun.mk _) (recast_still h _)
theorem twin_follow (L) : Twin O s g (s.follow r j u L) ((s.recast g).follow r j u L) := by
  by_cases w : (s.place r j).stage.Waits
  · rw [follow_waits w, follow_waits ((recast_waits ..).2 w)]; exact twin_none
  unfold State.follow
  rw [member_still w]
  split
  · exact twin_ite (twin_bind _ fun _ => twin_some (wrote_put id ..))
  · exact twin_test (wrote_put id ..)
  · exact twin_none
theorem twin_turn (c a x) : Twin O s g (s.turn u c a x) ((s.recast g).turn u c a x) := by
  unfold State.turn
  dsimp only
  split
  · refine twin_bind _ fun _ => ?_
    split_ifs
    · exact twin_some (wrote_wave ..)
    · exact twin_some (wrote_wave ..)
  · exact twin_some (wrote_wave ..)
  · exact twin_some (wrote_wave ..)
  · exact twin_none
theorem twin_unpad (c a) : Twin O s g (pure (s.unpad u c a)) (pure ((s.recast g).unpad u c a)) := by
  unfold State.unpad
  split
  · exact twin_test (wrote_wave ..)
  · exact twin_test (wrote_wave ..)
  · exact twin_test (wrote_wave ..)
  · exact twin_none

def began (s : State G) (u : Run G) (st : Party G → Stage G) : State G := (s.start u (fun _ => ⟨0, fun _ => none, 0⟩) st).2
theorem began_recast {g' : Casts G} (h : ∀ r ≠ s.runs.length, g' r = g r) {st st' : Party G → Stage G}
    (e : ∀ j, st' j = (st j).recast (g' s.runs.length j)) : began (s.recast g) u st' = (began s u st).recast g' := by
  refine congrArg (fun m => { began s u st with place := m }) (funext₂ fun r j => ?_)
  by_cases hr : r = s.runs.length
  · subst hr
    simp only [began, State.start, State.recast, update_self, e]
    split_ifs <;> rfl
  · simp only [began, State.start, State.recast, update_of_ne hr, h r hr]
theorem start_leads {s' : State G} (h : s'.runs = s.runs ++ [u]) (l : s.Leads r j) : s'.Leads r j :=
  let ⟨v, e, x⟩ := l; ⟨v, h ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, x⟩
theorem began_old {st} (hr : r ≠ s.runs.length) (l : (began s u st).Leads r j) :
    s.Leads r j ∧ (began s u st).place r j = s.place r j := by
  obtain ⟨v, e, x⟩ := l
  have lt : r < (s.runs ++ [u]).length := (List.getElem?_eq_some_iff.1 e).1
  rw [List.length_append, List.length_singleton] at lt
  exact ⟨⟨v, (List.getElem?_append_left (by omega)).symm.trans e, x⟩, congrFun (update_of_ne hr _ _) j⟩
theorem twins_batch (P key nb x) : Twins O s g (answer (.batch P key nb x) s) (answer (.batch P key nb x) (s.recast g)) := by
  rw [answer, answer, show (s.recast g).canBatch P key nb x = s.canBatch P key nb x from rfl]
  cases hc : s.canBatch P key nb x with
  | none => exact twins_pure wrote_refl
  | some y =>
    have lt : s.batches < G.B := by
      simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨_, -, _, -, h, -⟩ := hc
      exact h.1
    refine twins_bind _ fun o => twins_bind _ fun A => twins_bind _ fun ⟨π, π'⟩ => twins_bind _ fun dth => twins_pure
      ⟨?_, ⟨fun c => ?_, rfl, rfl, fun _ _ => start_leads rfl, fun r j l w => ?_⟩, rfl⟩
    · refine began_recast (s := { s with batches := s.batches + 1 }) (fun _ _ => rfl) fun j => ?_
      split_ifs <;> rfl
    · obtain ⟨a, b, -, d⟩ := c
      exact ⟨by show (s.runs ++ [_]).length = s.made + (s.batches + 1) + s.reshares; rw [List.length_append, a]; simp; omega,
        b, lt, d⟩
    · by_cases hr : r = s.runs.length
      · subst hr
        simp only [update_self] at w
        split_ifs at w <;> exact w.elim
      · have o := began_old (s := { s with batches := s.batches + 1 }) hr l
        exact ⟨o.1, (congrArg (·.stage.Waits) o.2).mp w⟩
theorem twins_plain (x : Call G) (coin : ∀ ρ v, x ≠ .toss ρ v) (make : ∀ N, x ≠ .keygen N) (hand : ∀ P k N, x ≠ .reshare P k N)
    (first : ∀ r j d dw a, x = .net r j (.sums d dw a) → (s.recast g).place r j = s.place r j) :
    Twins O s g (answer x s) (answer x (s.recast g)) := by
  cases x with
  | ora z => exact twins_bind (call z) fun _ => twins_pure wrote_refl
  | look => exact twins_pure wrote_refl
  | toss => exact absurd rfl (coin _ _)
  | keygen => exact absurd rfl (make _)
  | reshare => exact absurd rfl (hand _ _ _)
  | batch => exact twins_batch ..
  | relay => exact twins_inRun fun _ _ => twin_follow _
  | turn => exact twins_inWave fun _ _ => twin_turn ..
  | unpad => exact twins_inWave fun _ _ => twin_unpad ..
  | net r j y =>
    refine twins_inRun fun u _ => ?_
    by_cases e : (s.recast g).place r j = s.place r j
    · exact twin_step e y
    have w : (s.place r j).stage.Waits := by_contra fun n => e (member_still n)
    have n (d dw a) : y ≠ .sums d dw a := fun h => e (first r j d dw a (by rw [h]))
    rw [step_waits w n, step_waits ((recast_waits ..).2 w) n]
    exact twin_none
end KeyReal
end MoulinUnaided.Box
