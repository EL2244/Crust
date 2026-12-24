import Sylvanite.Proof.Impl.ReduceSpongeSteps
import Sylvanite.Proof.Math.Cost.Erase
import Sylvanite.Proof.Math.Cost.Tree
import Sylvanite.Proof.Math.Final.Basic
/-! The simulator code takes time linear in the number of calls. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Model Leak Impl _root_.Sylvanite.Comp
variable {α : Type}

namespace Sim
open _root_.Sylvanite.Shake (State Cap lanes)

@[simp] theorem ofArr_toArr (x : State) : ofArr (toArr x) = x :=
  lanes.symm_apply_eq.2 (funext fun i => congrArg UScalar.bv (arrayOf_get 25#usize _ i i.2))

theorem exec_eq {m : Result α} {P} (h : WP.spec m P) (t d) :
    ∃ a, P a ∧ exec m t d = (fun _ => a) <$> tick t.length := by
  obtain ⟨a, rfl, ha⟩ := WP.spec_imp_exists h
  exact ⟨a, ha, by simp [exec, Option.ofResult]⟩

/-- A tick counts `a`, and a hash call on `b` counts `u b`. -/
abbrev wT (a : ℕ) (u : Bytes → ℕ) : ℕ ⊕ Bytes → ℕ := Sum.elim (a * ·) u

variable {l a : ℕ} {u : Bytes → ℕ} {U : ℕ}

theorem tick_bound (n) : (tick n).Bound (wT a u) (a * n) fun _ => True :=
  Bound.ask (w := wT a u) (.inl n)
theorem draw_bound (n) : (draw n).Bound (wT a u) (a * n) fun _ => True := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact (tick_bound 1).bind (m := a * n) (fun _ _ _ => ih.map _ fun _ _ => trivial) (by ring_nf; rfl)
theorem exec_bound {m : Result α} {P} (h : WP.spec m P) {t n} (ht : Sm Big t n) (d) :
    (exec m t d).Bound (wT a u) (a * n) P := by
  obtain ⟨x, hx, e⟩ := exec_eq h t d
  exact e ▸ ((tick_bound _).mono (Nat.mul_le_mul_left _ ht.1) fun _ h => h).map _ fun _ _ => hx

theorem answer_bound (hl : 136 * l ≤ Usize.max) (hu : ∀ b, b.length < 136 * l → u b ≤ U) (q s)
    (h : ∃ t, Rep l s t) :
    (answer q s).Bound (wT a u) (a * 296000 + 748 * (a * l) + U) fun o => ∃ t, Rep l o.2 t := by
  obtain ⟨t, h⟩ := h
  have loose : ∀ f : State → State × State, (draw 25 >>= fun v => (lanes.symm v, ·) <$>
      record s (f (lanes.symm v)).1 (f (lanes.symm v)).2).Bound (wT a u) (a * 204025)
      fun o => ∃ t, Rep l o.2 t := fun f =>
    (draw_bound 25).bind (fun _ _ => (exec_bound (record_spec h ..) (record_steps ..) _).map _
      fun _ h => ⟨_, h⟩) (by omega)
  cases q with
  | fwd x =>
    refine (tick_bound 50).bind (fun _ _ => (exec_bound (probe_spec h hl _) (probe_steps h hl _) _).bind
      (m := a * 240000 + 136 * (a * l) + U) (fun o ho => ?_) le_rfl)
      (by rw [mul_add, mul_left_comm]; omega)
    cases o with
    | Known y => exact ⟨t, h⟩
    | Loose => exact (loose (x, ·)).mono (by omega) fun _ h => h
    | Extend p m =>
      obtain ⟨-, n, -, hp, -, hm⟩ := ho
      refine Bound.bind (n := a * 17 + 136 * (a * l) + U) (P := fun _ => True) ?_ (fun _ _ => (draw_bound 8).bind
        (fun _ _ => (exec_bound (extend_spec h _ _ _ _ hp) (extend_steps' ..) _).map _
          fun _ h => ⟨_, h⟩) le_rfl) (by omega)
      cases m with
      | none => exact (draw_bound 17).mono (by omega) fun _ h => h
      | some m =>
        have e := hm m rfl
        have := hu (bytesV m.val) (by simpa [bytesV] using e)
        have := Nat.mul_le_mul_left a e.le
        exact (tick_bound _).bind (fun _ _ => Bound.ask (w := wT a u) (.inr _))
          (by rw [mul_left_comm] at this; rw [mul_add]; dsimp only [Sum.elim_inr]; omega)
  | inv y =>
    refine (tick_bound 50).bind (fun _ _ => (exec_bound (back_spec h _) (back_steps ..) _).bind
      (m := a * 204025) (fun o _ => ?_) le_rfl) (by omega)
    cases o with
    | some x => exact ⟨t, h⟩
    | none => exact loose (·, y)

/-- The state of `emul` holds `t`. -/
def Holds (l : ℕ) (s : Option sponge.Sim) (t : Sponge.Tab Block Cap) : Prop :=
  s.elim (t = Shake.sponge.start) (Rep l · t)

/-- The steps of one call. -/
abbrev steps (l : ℕ) : ℕ := 330000 + 748 * l

theorem bound_adv {G : Type} {RG : G → Type} (d : Usize) (hl : 136 * d.val ≤ Usize.max)
    (hu : ∀ b, b.length < 136 * d.val → u b ≤ U) {v : G → ℕ} {A : timedP.Adv G RG α} {T P}
    (h : A.Bound (Sum.elim (Sum.elim (Sum.elim (a * ·) fun _ => a * steps d.val + U) u) v) T P) :
    ((emul d).adv A).Bound (Sum.elim (wT a u) v) T P := by
  refine (Bound.sim' (fun s => ∃ t, Holds d.val s t) ?_ h ⟨_, show Holds _ none _ from rfl⟩).map _ fun _ h => h.1
  have al : ∀ {β} {c : timed.Prog β} {n P}, c.Bound (wT a u) n P →
      (alone c : timed.Adv G RG β).Bound (Sum.elim (wT a u) v) n P := fun h =>
    Bound.subst (w := wT a u) (fun q => Comp.Cost.ask (w := Sum.elim (wT a u) v) (.inl q)) h
  rintro (((n | q) | b) | g) s hs
  · exact al ((tick_bound n).map _ fun _ _ => hs)
  · refine al (Bound.bind (n := a * 34000) (P := fun s => ∃ t, Rep d.val s t) ?_
      (fun s hs => (answer_bound hl hu q s hs).map _ fun _ h => h)
      (by dsimp only [Sum.elim_inl, Sum.elim_inr]; rw [mul_add, mul_left_comm]; omega))
    cases s with
    | none => exact (exec_bound (start_spec d (by omega)) (start_steps d) _).mono le_rfl fun _ h => ⟨_, h⟩
    | some s => exact hs
  · exact al ((Bound.ask (w := wT a u) (.inr b)).map _ fun _ _ => hs)
  · exact (Bound.ask (w := Sum.elim (wT a u) v) (.inr g)).map _ fun _ _ => hs

/-- **Time.** Each call of the permutation costs the adversary with the simulator built in at most
`330000 + 748 l` steps and one hash call on fewer than `136 l` bytes. -/
theorem time_adv {G : Type} {RG : G → Type} (d : Usize) (hl : 136 * d.val ≤ Usize.max)
    (hu : ∀ b, b.length < 136 * d.val → u b ≤ U) {v : G → ℕ} {A : timedP.Adv G RG α} {T}
    (h : A.Cost (Sum.elim (Sum.elim (Sum.elim (fun n => n) fun _ => 330000 + 748 * d.val + U) u) v) T) :
    ((emul d).adv A).Cost (Sum.elim (Sum.elim (fun n => n) u) v) T := by
  have := (bound_adv (a := 1) d hl hu (.of_cost (by simpa only [one_mul] using h))).cost
  simpa only [wT, one_mul] using this

theorem cheap (d : Usize) : (emul d).Cheap 1 := by
  have tk : ∀ n, (tick n).Cost (Sum.elim timed.cost fun _ => 1) 0 := fun n =>
    Comp.Cost.ask (w := Sum.elim timed.cost fun _ => 1) (.inl n)
  have dr : ∀ n, (draw n).Cost (Sum.elim timed.cost fun _ => 1) 0 := fun n => by
    induction n with
    | zero => exact .pure ..
    | succ n ih => exact (tk 1).bind (m := 0) fun _ => .sample _ _ _ fun _ => ih.map _
  rintro (n | q) s
  · exact (tk n).map _
  refine Cost.bind (n := 0) (m := 1) (by cases s; exacts [(tk _).map _, .pure ..]) fun s => .map ?_ _
  rcases q with x | y
  · refine (tk _).bind (m := 1) fun _ => ((tk _).map _).bind (m := 1) ?_
    rintro (y | _ | ⟨p, _ | m⟩)
    · exact .pure ..
    · exact (dr _).bind (m := 1) fun _ => (((tk _).map _).map _).mono zero_le_one
    · exact (dr _).bind (m := 1) fun _ => (dr _).bind (m := 1) fun _ =>
        (((tk _).map _).map _).mono zero_le_one
    · exact ((tk _).bind fun _ => cost_hon (Comp.Cost.ask _)).bind (m := 0) fun _ =>
        (dr _).bind (m := 0) fun _ => ((tk _).map _).map _
  · refine (tk _).bind (m := 1) fun _ => ((tk _).map _).bind (m := 1) ?_
    rintro (_ | x)
    exacts [(dr _).bind (m := 1) fun _ => (((tk _).map _).map _).mono zero_le_one, .pure ..]

end Sim
end Sylvanite.Cost
