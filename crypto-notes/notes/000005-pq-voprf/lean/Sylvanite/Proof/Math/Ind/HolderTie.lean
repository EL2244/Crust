import Sylvanite.Proof.Defs.Lemmas.Math.Ind.HolderTie
import Sylvanite.Proof.Math.Ind.HolderLaws
import Sylvanite.Proof.Math.Ind.Tie
/-! Over `core`, the holder and its simulator show the same. -/
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme Final.Cl Privacy Function
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type}
  {S : Scheme Q R Leak} {X : S.ClientSim} {e : Bool} {H : ∀ q, R q} {lim : ℕ} {shows : Bool}

theorem lift_unmap {α β γ} {Φ : α → β → Prop} {ε} {p : PMF α} {v : γ → β} {ν : PMF γ}
    (h : Lift Φ ε p (ν.map v)) : Lift (fun a c => Φ a (v c)) ε p ν := fun f g hf hfg => by
  have := h f (fun b => ⨆ a, ⨆ _ : Φ a b, f a) hf fun a b hab => le_iSup₂_of_le a hab le_rfl
  rw [ex_map] at this
  exact this.trans (add_le_add (ex_mono _ fun c _ => iSup₂_le fun a hab => hfg a c hab) le_rfl)

/-! ### What `core` may do -/

theorem may_load {l d o} (h : May H (core X e ⊤ (.load l) d) o) : o.2.sessions = d.sessions ∧
    (∃ k, o.2.keys = d.keys ++ k) ∧ ∀ r, o.1.2 = some r → r ∈ o.2.keys.map Prod.fst := by
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩ <;> simp only [core, May] at h
  · simp only [eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨⟨l, _ | k⟩, -, rfl⟩ := h <;> simp
  · split_ifs at h with c
    · simp only [eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨⟨l, k⟩, -, rfl⟩ := h
      refine ⟨rfl, ⟨[], by simp⟩, fun r' x => ?_⟩
      obtain ⟨-, y⟩ := Option.filter_eq_some_iff.1 x
      exact of_decide_eq_true y ▸ c
    · cases (PMF.mem_support_pure_iff ..).1 h; simp

theorem may_start (hX : SimLaws X H) {r t lens d o} (h : May H (core X e ⊤ (.start r t lens) d) o) :
    o.2.keys = d.keys ∧ ∃ u, o.2.sessions = d.sessions ++ [u] ∧ ∀ st, u = some st → XFine H lens.length st := by
  simp only [core, May] at h
  split at h
  · simp only [eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨⟨l, _ | ⟨req, st⟩⟩, m, rfl⟩ := h
    · exact ⟨rfl, _, rfl, nofun⟩
    · exact ⟨rfl, _, rfl, fun _ x => by cases x; exact hX.devs _ _ _ _ _ _ m⟩
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, _, rfl, nofun⟩

theorem may_finish (hX : SimLaws X H) {j resp d o} (h : May H (core X e ⊤ (.finish j resp) d) o) :
    o.2.keys = d.keys ∧ o.2.sessions.length = d.sessions.length ∧
    (∀ (i : ℕ) st n, o.2.sessions[i]? = some (some st) → (∀ st, d.sessions[i]? = some (some st) → XFine H n st) →
      XFine H n st) ∧
    ∀ ds n, o.1.2 = some ds → (∀ st, d.sessions[j]? = some (some st) → XFine H n st) → e →
      ds = List.replicate n X.one := by
  simp only [core, May] at h
  split at h
  · rename_i st hj
    rw [if_neg (by simp)] at h
    simp only [eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨⟨⟨l, v⟩, st'⟩, m, rfl⟩ := h
    refine ⟨rfl, by simp, fun i s n x f => ?_, fun ds n x f c => ?_⟩
    · rw [List.getElem?_set] at x
      split_ifs at x
      · cases x
        intro r' l d s' m'
        cases hX.once st resp _ _ m r' _ s' m'
      · exact f s x
    · obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 x
      simp [c, ← f st hj resp l v st' m]
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, fun i st n x f => f st x, nofun⟩

/-! ### The relation -/

abbrev RSt := (ℕ → List Bytes) × Held (List Bytes) ℕ
abbrev bare (s : RSt) : A := (s.1, s.2.forget)

variable (H shows) in
/-- The numbers that a client holds name its keys and sessions, and if `shows` holds its outputs are the values. -/
structure Linked (c : Back X) (s : RSt) : Prop where
  key : ∀ r k, s.2.keys r = some k → c.1.1[k]? = some (some r) ∧ r ∈ c.2.keys.map Prod.fst
  sent : ∀ i j r t, s.2.phase i = .sent j r t → c.1.2[j]? = some (r, t, s.1 i) ∧ r ∈ c.2.keys.map Prod.fst
  got : ∀ i r t y, s.2.phase i = .got r t y → r ∈ c.2.keys.map Prod.fst ∧
    (shows → y = (s.1 i).map (valueAt X H c.2.keys r t X.one))

theorem Linked.mono {c c' : Back X} {s} (g : Linked H shows c s) {a b k} (x : c'.1.1 = c.1.1 ++ a)
    (y : c'.1.2 = c.1.2 ++ b) (z : c'.2.keys = c.2.keys ++ k) : Linked H shows c' s := by
  have m : ∀ {r}, r ∈ c.2.keys.map Prod.fst → r ∈ c'.2.keys.map Prod.fst := fun h => by
    rw [z, List.map_append]; exact List.mem_append_left _ h
  have l : ∀ {β} {u v : List β} {i : ℕ} {w}, u[i]? = some w → (u ++ v)[i]? = some w := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  refine ⟨fun r k h => ⟨x ▸ l (g.key r k h).1, m (g.key r k h).2⟩,
    fun i j r t h => ⟨y ▸ l (g.sent i j r t h).1, m (g.sent i j r t h).2⟩, fun i r t v h => ?_⟩
  obtain ⟨p, q⟩ := g.got i r t v h
  exact ⟨m p, by rwa [z, valueAt_append p]⟩

variable (H) in
structure Level (c : Back X) (h : ℕ × ℕ) : Prop where
  loads : h.1 = c.1.1.length
  starts : h.2 = c.1.2.length
  len : c.2.sessions.length = c.1.2.length
  fine : ∀ (j : ℕ) st a, c.2.sessions[j]? = some (some st) → c.1.2[j]? = some a → XFine H a.2.2.length st

section
variable {α κ : Type} (s : Held α κ)
@[simp] theorem forget_job (c p b) : (s.job c p b).forget = s.forget.job c p.forget b := by
  ext k <;> simp [Held.forget, apply_ite Phase.forget]
@[simp] theorem forget_key (r p k) : (s.key r p k).forget = s.forget.key r p (k.map fun _ => ()) := by
  ext i <;> simp [Held.forget, apply_ite (Option.map _)]
theorem forget_restart : s.restart.forget = s.forget.restart := by
  ext1 i <;> simp [Held.forget, Held.restart]
  cases s.phase i <;> rfl
theorem forget_renew : s.renew.forget = s.forget.renew := by
  have : ∀ c, (s.phase c).forget.isSent = (s.phase c).isSent := fun c => by cases s.phase c <;> rfl
  simp only [Held.forget, Held.renew, this]
theorem key_self (r) : s.key r (s.pinned r) (s.keys r) = s := by ext1 k <;> simp +contextual
end

theorem Linked.job {c : Back X} {x s} (g : Linked H shows c (x, s)) (i) {p} (b)
    (a : ∀ j r t, p = .sent j r t → c.1.2[j]? = some (r, t, x i) ∧ r ∈ c.2.keys.map Prod.fst)
    (d : ∀ r t y, p = .got r t y → r ∈ c.2.keys.map Prod.fst ∧
      (shows → y = (x i).map (valueAt X H c.2.keys r t X.one))) : Linked H shows c (x, s.job i p b) := by
  refine ⟨g.key, fun k j r t h => ?_, fun k r t y h => ?_⟩ <;> simp only [job_phase] at h <;>
    split_ifs at h with w
  exacts [w ▸ a j r t h, g.sent k j r t h, w ▸ d r t y h, g.got k r t y h]

theorem Linked.setKey {c : Back X} {x s} (g : Linked H shows c (x, s)) (r p) {k}
    (a : ∀ i, k = some i → c.1.1[i]? = some (some r) ∧ r ∈ c.2.keys.map Prod.fst) :
    Linked H shows c (x, s.key r p k) := by
  refine ⟨fun r' i h => ?_, g.sent, g.got⟩
  simp only [key_keys] at h
  split_ifs at h with w
  exacts [w ▸ a i h, g.key r' i h]

/-- What one step must keep. -/
def After (H : ∀ q, R q) (shows : Bool) (c : Back X) (o : (((List Leak × Option (List Bytes)) × RSt × ℕ × ℕ)) × Back X)
    (o' : ((List Leak × Option (List Bytes)) × A × ℕ) × Blinded S.CK X.St) : Prop :=
  o.1.1 = o'.1.1 ∧ bare o.1.2.1 = o'.1.2.1 ∧ o.1.2.2.2 = o'.1.2.2 ∧ o.2.2 = o'.2 ∧ Level H o.2 o.1.2.2 ∧
    Linked H shows o.2 o.1.2.1 ∧ ∃ a b k, o.2.1.1 = c.1.1 ++ a ∧ o.2.1.2 = c.1.2 ++ b ∧ o.2.2.keys = c.2.keys ++ k

theorem After.still {c : Back X} {h out s a} (l : Level H c h) (g : Linked H shows c s) (x : bare s = a) :
    After H shows c ((out, s, h), c) ((out, a, h.2), c.2) :=
  ⟨rfl, x, rfl, rfl, l, g, [], [], [], by simp, by simp, by simp⟩

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The simulator's step with its update applied. -/
noncomputable abbrev applied (lim : ℕ) (shows : Bool) (m : Mode) (i : In) (a : A) (j : ℕ) :
    (rom Q R).Adv (Core X.Dev) (Core.Ans Leak) ((List Leak × Option (List Bytes)) × A × ℕ) :=
  (fun o : Res Leak m.Upd => (o.1, put m o.2.1 a, o.2.2)) <$> sim lim shows X.one m i (get lim shows m a) j

theorem narrow {m i} (p : Mode.admits m i) (a : A) (j) : (∃ c, m = .own c ∧ i = .collect c) ∨
    (∀ c, i ≠ .collect c) ∧ applied (X := X) lim shows m i a j = applied lim shows .wire i a j := by
  obtain ⟨x, s⟩ := a
  cases m <;> cases i <;> simp only [Mode.admits] at p <;> try exact .inr ⟨nofun, rfl⟩
  all_goals first
    | exact .inl ⟨_, rfl, p ▸ rfl⟩
    | refine .inr ⟨nofun, ?_⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := p
    simp only [applied, sim, get, Functor.map_map, put]
  all_goals cases s.phase _ <;> rfl

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem load_step {c : Back X} {h x s} (l : Level H c h) (g : Linked H shows c (x, s)) (ld r) (p : Bool) :
    Lift (After H shows c) 0 (((core X e ⊤ (.load ld) c.2).eval H).map fun o =>
      (((o.1.1, o.1.2.map ([·])), (x, if o.1.2 = some r then s.key r p (some h.1) else s), h.1 + 1, h.2),
        (c.1.1 ++ [o.1.2], c.1.2), o.2))
      (((core X e ⊤ (.load ld) c.2).eval H).map fun o => (((o.1.1, o.1.2.map ([·])),
        put (.key r) (if o.1.2 = some r then (p, true) else (s.pinned r, (s.keys r).isSome)) (bare (x, s)), h.2), o.2)) := by
  refine Lift.of_map _ _ _ fun o m => ?_
  obtain ⟨u, ⟨k, v⟩, w⟩ := may_load m
  have g' : Linked H shows ((c.1.1 ++ [o.1.2], c.1.2), o.2) (x, s) := g.mono (b := []) rfl (by simp) v
  refine ⟨rfl, ?_, rfl, rfl, ⟨by simp [l.loads], l.starts, u ▸ l.len, u ▸ l.fine⟩, ?_, _, [], k, rfl, by simp, v⟩
  · split_ifs
    · simp [put]
    · have := key_self s.forget r
      cases z : s.keys r <;> simp_all [put]
  · split_ifs with z
    · exact g'.setKey _ _ fun i y => by cases y; exact ⟨by simp [l.loads, z], w r z⟩
    · exact g'

def Steps (H : ∀ q, R q) (e : Bool) (lim : ℕ) (shows : Bool) (c : Back X) (h : ℕ × ℕ) (s : RSt) (m : Mode)
    (i : In) : Prop :=
  Lift (After H shows c) 0 ((flat (back X e) (step lim shows i s h) c).eval H)
    ((flat (core X e ⊤) (applied lim shows m i (bare s) h.2) c.2).eval H)

section
variable (hX : SimLaws X H) (he : shows → e) {c : Back X} {k j x s} (l : Level H c (k, j))
  (g : Linked H shows c (x, s))
include l g

theorem validate_step (pk r f) : Steps H e lim shows c (k, j) (x, s) .wire (.validate pk r f) := by
  simp only [Steps, step, applied, sim, get, simKey, Functor.map_map, forget_pinned, forget_keys,
    Option.isSome_map]
  simp only [flat_map, flat_call, back_load, eval_map, PMF.map_comp]
  exact load_step l g _ r _

theorem load_step' (sh r) : Steps H e lim shows c (k, j) (x, s) .wire (.load sh r) := by
  simp only [Steps, step, applied, sim, get, simKey, Functor.map_map, forget_pinned, forget_keys,
    Option.isSome_map]
  split_ifs with z
  · refine Lift.pure (.still l g ?_)
    have := key_self s.forget r
    cases z : s.keys r <;> simp_all [put]
  · simp only [Functor.map_map, flat_map, flat_call, back_load, eval_map]
    exact load_step l g _ r _

theorem pin_step (r) : Steps H e lim shows c (k, j) (x, s) .wire (.pin r) := by
  simp only [Steps, step, applied, sim, get, simKey, map_pure, forget_keys,
    Option.isSome_map]
  refine Lift.pure (.still l (g.setKey _ _ fun i => g.key r i) ?_)
  cases z : s.keys r <;> simp [put]

include hX in
theorem blind_step (i r t f) : Steps H e lim shows c (k, j) (x, s) .wire (.blind i r t f) := by
  have keep : ∀ i, s.forget.job i (s.phase i).forget (i ∈ s.counted) = s.forget := fun i => job_self s.forget i
  simp only [Steps, step, applied, sim, get, Functor.map_map, forget_keys,
    Option.isSome_map, forget_phase, forget_room, forget_counted]
  have stop : Lift (After H shows c) 0 (PMF.pure ((([], none), (x, s), k, j), c))
      (PMF.pure ((([], none), (x, s.forget.job i (s.phase i).forget (i ∈ s.counted)), j), c.2)) :=
    Lift.pure (.still l g (by rw [keep]))
  cases p : s.phase i <;> cases q : s.keys r <;> cases w : s.room lim i <;> rw [p] at stop <;>
    try exact stop
  rename_i v
  cases f with
  | some took => exact Lift.pure (.still l (g.job _ _ nofun nofun) (by simp [put, Phase.forget]))
  | none =>
    obtain ⟨y, z⟩ := g.key r v q
    have y' : c.1.1.getD v none = some r := by simp [y]
    simp only [simJob, Phase.forget, Option.isSome_some, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      if_false, Functor.map_map, flat_map, flat_call, back_start, eval_map]
    rw [y']
    refine Lift.of_map _ _ _ fun o m => ?_
    obtain ⟨u, a, b, d⟩ := may_start hX m
    have g' : Linked H shows ((c.1.1, c.1.2 ++ [(r, t, x i)]), o.2) (x, s) :=
      g.mono (a := []) (k := []) (by simp) rfl (by simp [u])
    have hj : j = c.1.2.length := l.starts
    refine ⟨rfl, ?_, rfl, rfl, ⟨l.loads, by simp [hj], by simp [b, l.len], fun j' st a' y z => ?_⟩,
      g'.job _ _ (fun _ _ _ y => ?_) fun _ _ _ y => ?_, [], _, [], by simp, rfl, by simp [u]⟩
    · cases o.1.2 <;> simp [put, Phase.forget]
    · simp only [b, List.getElem?_append, l.len] at y z
      split_ifs at y z
      · exact l.fine _ _ _ y z
      · obtain ⟨-, rfl⟩ := List.getElem?_singleton ▸ z |> Option.ite_none_right_eq_some.1 |>.imp id Option.some.inj
        obtain ⟨-, y⟩ := List.getElem?_singleton ▸ y |> Option.ite_none_right_eq_some.1
        simpa using d st (Option.some.inj y)
    · split_ifs at y; cases y; exact ⟨by simp [hj], u ▸ z⟩
    · split_ifs at y

include hX he in
theorem finalize_step (i resp f) : Steps H e lim shows c (k, j) (x, s) .wire (.finalize i resp f) := by
  have keep : ∀ i, s.forget.job i (s.phase i).forget (i ∈ s.counted) = s.forget := fun i => job_self s.forget i
  simp only [Steps, step, applied, sim, get, Functor.map_map, forget_keys,
    Option.isSome_map, forget_phase, forget_room, forget_counted]
  have stop : Lift (After H shows c) 0 (PMF.pure ((([], none), (x, s), k, j), c))
      (PMF.pure ((([], none), (x, s.forget.job i (s.phase i).forget (i ∈ s.counted)), j), c.2)) :=
    Lift.pure (.still l g (by rw [keep]))
  rcases p : s.phase i with _ | ⟨v, r, t⟩ | _ | _ <;> rw [p] at stop
  rotate_left 2
  · exact stop
  · exact stop
  · exact stop
  obtain ⟨y, z⟩ := g.sent _ _ _ _ p
  have y' : c.1.2.getD v default = (r, t, x i) := by simp [y]
  simp only [simJob, Phase.forget, Functor.map_map, flat_map, flat_call, eval_map, eval_back_finish hX,
    PMF.map_comp, y']
  refine Lift.of_map _ _ _ fun o m => ?_
  obtain ⟨u, a, b, d⟩ := may_finish hX m
  have g' : Linked H shows (c.1, o.2) (x, s) := g.mono (a := []) (b := []) (k := []) (by simp) (by simp) (by simp [u])
  have l' : Level H (c.1, o.2) (k, j) :=
    ⟨l.loads, l.starts, a.trans l.len, fun j st a y z => b j st _ y fun st y => l.fine _ _ _ y z⟩
  obtain ⟨⟨lk, _ | ds⟩, o⟩ := o
  · exact ⟨rfl, by simp [put, Phase.forget], rfl, rfl, l', g'.job _ _ nofun nofun, [], [], [], by simp, by simp,
      by simpa using u⟩
  · refine ⟨rfl, by simp [put, Phase.forget], rfl, rfl, l', g'.job _ _ nofun ?_, [], [], [], by simp, by simp,
      by simpa using u⟩
    rintro _ _ _ ⟨⟩
    refine ⟨u ▸ z, fun w => ?_⟩
    rw [d ds _ rfl (fun st w => l.fine _ _ _ w y) (he w), outputsAt]
    exact List.ext_getElem (by simp) (by simp)

theorem drop_step (i f) : Steps H e lim shows c (k, j) (x, s) .wire (.drop i f) := by
  have keep : ∀ i, s.forget.job i (s.phase i).forget (i ∈ s.counted) = s.forget := fun i => job_self s.forget i
  simp only [Steps, step, applied, sim, get, Functor.map_map, forget_keys,
    Option.isSome_map, forget_phase, forget_room, forget_counted]
  have stop : Lift (After H shows c) 0 (PMF.pure ((([], none), (x, s), k, j), c))
      (PMF.pure ((([], none), (x, s.forget.job i (s.phase i).forget (i ∈ s.counted)), j), c.2)) :=
    Lift.pure (.still l g (by rw [keep]))
  cases p : s.phase i <;> rw [p] at stop
  exacts [stop, Lift.pure (.still l (g.job _ _ nofun nofun) (by simp [put, Phase.forget])), stop, stop]

theorem restart_step : Steps H e lim shows c (k, j) (x, s) .wire (.restart) := by
  simp only [Steps, step, applied, sim, get, map_pure]
  refine Lift.pure (.still l ⟨nofun, fun i j r t y => ?_, fun i r t v y => g.got i r t v ?_⟩
    (by simp [put, forget_restart]))
  all_goals revert y; simp only [Held.restart]; cases s.phase i <;> simp [Phase.lost]

theorem renew_step : Steps H e lim shows c (k, j) (x, s) .wire (.renew) := by
  simp only [Steps, step, applied, sim, get, map_pure]
  exact Lift.pure (.still l ⟨g.key, g.sent, g.got⟩ (by simp [put, forget_renew]))

end

theorem wire_step (hX : SimLaws X H) (he : shows → e) {c : Back X} {h s} (l : Level H c h)
    (g : Linked H shows c s) {i} (n : ∀ c, i ≠ .collect c) : Steps H e lim shows c h s .wire i := by
  cases i
  exacts [validate_step l g _ _ _, load_step' l g _ _, pin_step l g _, blind_step hX l g _ _ _ _,
    finalize_step hX he l g _ _ _, drop_step l g _ _, restart_step l g, renew_step l g, (n _ rfl).elim]

theorem own_step (hX : SimLaws X H) {c : Back X} {h s} (l : Level H c h) (g : Linked H shows c s) (i) :
    Lift (After H shows c) 0 ((flat (back X e) (step lim shows (.collect i) s h) c).eval H)
      ((flat (core X e ⊤) (applied lim shows (.own i) (.collect i) (bare s) h.2) c.2).eval H) := by
  obtain ⟨x, s⟩ := s
  simp only [step, applied, get, forget_phase]
  have stop : Lift (After H shows c) 0 (PMF.pure ((([], none), (x, s), h), c))
      (PMF.pure ((([], none), put (.own i) (s.phase i).forget (bare (x, s)), h.2), c.2)) :=
    Lift.pure (.still l g (by simp only [put]; rw [← forget_phase, update_eq_self]))
  rcases p : s.phase i with _ | _ | ⟨r, t, y⟩ | _ <;> rw [p] at stop
  rotate_left 3
  · exact stop
  · exact stop
  · exact stop
  have a : bare (x, s.job i .over (i ∈ s.counted)) = put (.own i) .over (bare (x, s)) := by
    simp only [put, bare, Prod.mk.injEq, true_and]
    ext k <;> simp +contextual [Phase.forget, update_apply]
  cases shows
  · exact Lift.pure (.still l (g.job _ _ nofun nofun) a)
  · have := eval_values (e := e) hX ⊤ c.2 (fun v => (r, t, X.one, v)) (x i)
    simp only [sim, Phase.forget, if_true, flat_map, eval_map, show Comp.eval H _ = _ from this, PMF.pure_map,
      ← (g.got _ _ _ _ p).2 rfl]
    exact Lift.pure (.still l (g.job _ _ nofun nofun) a)

theorem upd_abs (s : ℕ → RSt) (n) {v a} (h : bare v = a) :
    update (fun n => bare (s n)) n a = fun k => bare (update s n v k) :=
  funext fun k => by by_cases w : k = n <;> simp [w, h]

theorem upd_all {s : ℕ → RSt} {P : RSt → Prop} (h : ∀ k, P (s k)) {n v} (p : P v) (k) : P (update s n v k) := by
  by_cases w : k = n <;> simp [w, h, p]

theorem abs_tell (u) (s : RSt) : bare (tell u s) = tell u (bare s) := by
  simp only [tell, forget_phase]
  cases s.2.phase u.1 <;> rfl

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Linked.tell {c : Back X} {s} (g : Linked H shows c s) (u) : Linked H shows c (tell u s) := by
  unfold Holder.tell
  split
  · rename_i p
    have ne : ∀ {k q}, s.2.phase k = q → q ≠ .fresh → k ≠ u.1 := fun a b c => b (a ▸ c ▸ p)
    exact ⟨g.key, fun k j r t y => by simpa [ne y nofun] using g.sent k j r t y,
      fun k r t v y => by simpa [ne y nofun] using g.got k r t v y⟩
  · exact g

theorem tied (hX : ∀ H, SimLaws X H) (he : shows → e) :
    Tied X e (machine lim shows) (leak lim shows) (simulator lim shows X.one) (fun _ => 0) fun _ => 0 := by
  refine .exactly (fun H s t => s.2.2 = t.2 ∧ t.1.1 = (fun n => bare (s.1.1 n)) ∧ s.1.2.2 = t.1.2 ∧
    Level H s.2 s.1.2 ∧ ∀ n, Linked H shows s.2 (s.1.1 n)) ?_ ?_ ?_ ?_ ?_
  · exact fun H => ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, by simp⟩, fun _ => ⟨nofun, nofun, nofun⟩⟩
  · rintro H s h c a y d ⟨rfl, rfl, rfl, -⟩ n m; rfl
  · rintro H s h c a y d ⟨rfl, rfl, rfl, l, g⟩ n u
    exact ⟨rfl, upd_abs s n (abs_tell ..), rfl, l, upd_all g ((g n).tell _)⟩
  · rintro H s h c a y d p x; exact Lift.pure ⟨rfl, p⟩
  · rintro H s h c a y d n m i ⟨rfl, rfl, rfl, l, g⟩ p
    have : Lift (After H shows c) 0 ((flat (back X e) (step lim shows i (s n) h) c).eval H)
        ((flat (core X e ⊤) (applied lim shows m i (bare (s n)) h.2) c.2).eval H) := by
      rcases narrow (X := X) (lim := lim) (shows := shows) p (bare (s n)) h.2 with ⟨k, rfl, rfl⟩ | ⟨w, z⟩
      exacts [own_step (hX H) l (g n) k, z ▸ wire_step (hX H) he l (g n) w]
    simp only [simulator, flat_map, eval_map] at this ⊢
    refine Lift.map_right ((lift_unmap this).mono ?_ le_rfl)
    rintro o o' ⟨a, b, u, v, l', g', _, _, _, x, y, z⟩
    exact ⟨a, v, upd_abs s n b, u, l', upd_all (fun k => (g k).mono x y z) g'⟩

end Sylvanite.Ind.Holder
