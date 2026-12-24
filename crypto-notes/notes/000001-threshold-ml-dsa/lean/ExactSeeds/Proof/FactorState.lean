import ExactSeeds.Proof.Plan
import ExactSeeds.Proof.FactorTools
/-! # One attempt split off from a run: the two states

An outer state holds all attempts, with no hidden data at attempt `k`. An inner state holds that one attempt. This file
ties the two states and glues them into the state of the whole run. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common Online
open LowerBounds.Exact (law Plain)
variable {δ ε α β γ : Type}

/-- The outer state has a gap at attempt `k` alone, and the inner state holds that attempt once it exists. The outer
state may have closed it. -/
structure Tied (k : ℕ) (so : State (Option δ)) (si : State ε) : Prop where
  log : si.log ⊆ so.log
  other : ∀ a r, so.attempts[a]? = some r → a ≠ k → r.hidden ≠ none
  before : so.attempts.length ≤ k → si.attempts = []
  here : ∀ r, so.attempts[k]? = some r → r.hidden = none ∧
    ∃ h st, si.attempts = [⟨h, st, r.msg⟩] ∧ (r.stage = .closed ∨ st = r.stage)

variable (ι : ε → δ) (d : ε)
/-- The hidden data of the inner attempt. -/
def fill (si : State ε) : δ := ι ((si.attempts.head?.map Rec.hidden).getD d)
/-- The state of the whole run. -/
def glue (so : State (Option δ)) (si : State ε) : State δ :=
  ⟨so.attempts.map fun r => ⟨r.hidden.getD (fill ι d si), r.stage, r.msg⟩, so.log⟩

variable {k a : ℕ} {so : State (Option δ)} {si si' : State ε} {st : Stage} {m : Bytes} {more : Log}
theorem glue_get : (glue ι d so si).attempts[a]? =
    so.attempts[a]?.map fun r => ⟨r.hidden.getD (fill ι d si), r.stage, r.msg⟩ := List.getElem?_map
theorem glue_length : (glue ι d so si).attempts.length = so.attempts.length := List.length_map _
theorem glue_log : (glue ι d so si).log = so.log := rfl
theorem fill_one {h : ε} {l : Log} : fill ι d ⟨[⟨h, st, m⟩], l⟩ = ι h := rfl
theorem glue_put (o : Option δ) :
    glue ι d (so.put a ⟨o, st, m⟩ more) si = (glue ι d so si).put a ⟨o.getD (fill ι d si), st, m⟩ more := by
  simp only [glue, State.put, List.map_set]
theorem glue_append (o : Option δ) : glue ι d ⟨so.attempts ++ [⟨o, st, m⟩], so.log⟩ si =
    ⟨(glue ι d so si).attempts ++ [⟨o.getD (fill ι d si), st, m⟩], so.log⟩ := by
  simp only [glue, List.map_append, List.map_cons, List.map_nil]
/-- A change of the inner state shows at attempt `k` alone. -/
theorem glue_put_here (T : Tied k so si) : glue ι d (so.put k ⟨none, st, m⟩ more) si' =
    (glue ι d so si).put k ⟨fill ι d si', st, m⟩ more := by
  rw [glue_put]
  simp only [glue, State.put, Option.getD_none, State.mk.injEq, and_true]
  refine List.ext_getElem? fun a => ?_
  by_cases ha : k = a
  · subst ha; simp only [List.getElem?_set_self', List.getElem?_map]; cases so.attempts[k]? <;> rfl
  · simp only [List.getElem?_set_ne ha, List.getElem?_map]
    cases hr : so.attempts[a]? with
    | none => rfl
    | some r =>
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 (T.other a r hr (Ne.symm ha))
      simp only [Option.map_some, hh, Option.getD_some]
theorem glue_before (T : Tied k so si) (hk : so.attempts.length = k) : glue ι d so si' = glue ι d so si := by
  simp only [glue, State.mk.injEq, and_true]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hr
  have : a < so.attempts.length := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 (T.other a r ha (by omega))
  simp only [hh, Option.getD_some]

variable {ι d}
theorem tied_nil : Tied k (⟨[], []⟩ : State (Option δ)) (⟨[], []⟩ : State ε) :=
  ⟨List.Subset.refl _, by simp, fun _ => rfl, by simp⟩
namespace Tied
/-- A record with a gap is the one at `k`, and the inner state holds it at the same stage unless it is closed. -/
theorem gap (T : Tied k so si) (e : so.attempts[a]? = some ⟨none, st, m⟩) (hs : st ≠ .closed) :
    a = k ∧ ∃ h l, si = ⟨[⟨h, st, m⟩], l⟩ := by
  obtain rfl : a = k := by by_contra hn; exact T.other a _ e hn rfl
  obtain ⟨-, h, st', e', c | rfl⟩ := T.here _ e
  · exact absurd c hs
  · exact ⟨rfl, h, si.log, by rw [← e']⟩
theorem ne (T : Tied k so si) {h : δ} (e : so.attempts[a]? = some ⟨some h, st, m⟩) : a ≠ k := by
  rintro rfl; exact absurd (T.here _ e).1 (by simp)
theorem put_other (T : Tied k so si) (ha : a ≠ k) (h : δ) : Tied k (so.put a ⟨some h, st, m⟩ more) si := by
  refine ⟨fun x hx => List.mem_append_right _ (T.log hx), fun b r e hb => ?_, fun l => T.before (by simpa [State.put] using l),
    fun r e => T.here r (by simpa only [State.put, List.getElem?_set_ne ha] using e)⟩
  by_cases hab : a = b
  · subst hab
    simp only [State.put, List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff] at e
    obtain ⟨_, _, rfl⟩ := e; simp
  · exact T.other b r (by simpa only [State.put, List.getElem?_set_ne hab] using e) hb
theorem put_here (T : Tied k so si) {r} (e : so.attempts[k]? = some r) (h : ε) :
    Tied k (so.put k ⟨none, st, m⟩ more) ⟨[⟨h, st, m⟩], more ++ si.log⟩ := by
  have hk : k < so.attempts.length := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun x hx => ?_, fun b r e hb => ?_, fun l => ?_, fun r e => ?_⟩
  · exact List.mem_append.2 ((List.mem_append.1 hx).imp id fun y => T.log y)
  · exact T.other b r (by simpa only [State.put, List.getElem?_set_ne hb.symm] using e) hb
  · simp only [State.put, List.length_set] at l; omega
  · simp only [State.put, List.getElem?_set_self hk, Option.some.injEq] at e
    subst e; exact ⟨rfl, h, st, rfl, .inr rfl⟩
theorem close (T : Tied k so si) {r} (e : so.attempts[a]? = some r) : Tied k (so.put a { r with stage := .closed }) si := by
  have hk : a < so.attempts.length := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨T.log, fun b r' e' hb => ?_, fun l => T.before (by simpa [State.put] using l), fun r' e' => ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [State.put, List.getElem?_set_self hk, Option.some.injEq] at e'
      subst e'; exact T.other a r e hb
    · exact T.other b r' (by simpa only [State.put, List.getElem?_set_ne hab] using e') hb
  · by_cases hab : a = k
    · subst hab
      simp only [State.put, List.getElem?_set_self hk, Option.some.injEq] at e'
      subst e'
      obtain ⟨h0, h, st, e1, -⟩ := T.here r e
      exact ⟨h0, h, st, e1, .inl rfl⟩
    · exact T.here r' (by simpa only [State.put, List.getElem?_set_ne hab] using e')
theorem get_append {l : List (Rec β)} {x r : Rec β} (e : (l ++ [x])[a]? = some r) :
    l[a]? = some r ∨ (a = l.length ∧ r = x) := by
  rcases lt_or_ge a l.length with h | h
  · exact .inl (by rwa [List.getElem?_append_left h] at e)
  · rw [List.getElem?_append_right h, List.getElem?_singleton] at e
    split at e
    · exact .inr ⟨by omega, (Option.some.inj e).symm⟩
    · cases e
theorem append_other (T : Tied k so si) (hk : so.attempts.length ≠ k) (h : δ) :
    Tied k ⟨so.attempts ++ [⟨some h, st, m⟩], so.log⟩ si := by
  refine ⟨T.log, fun b r e hb => ?_, fun l => T.before (by simp at l; omega), fun r e => ?_⟩
  · rcases get_append e with e | ⟨-, rfl⟩
    · exact T.other b r e hb
    · simp
  · rcases get_append e with e | ⟨e, -⟩
    · exact T.here r e
    · exact absurd e.symm hk
theorem append_here (T : Tied k so si) (hk : so.attempts.length = k) (h : ε) :
    Tied k ⟨so.attempts ++ [⟨none, st, m⟩], so.log⟩ ⟨[⟨h, st, m⟩], si.log⟩ := by
  refine ⟨T.log, fun b r e hb => ?_, fun l => by simp at l; omega, fun r e => ?_⟩
  · rcases get_append e with e | ⟨e, -⟩
    · exact T.other b r e hb
    · exact absurd (e.trans hk) hb
  · rcases get_append e with e | ⟨-, rfl⟩
    · have := (List.getElem?_eq_some_iff.1 e).1; omega
    · exact ⟨rfl, h, st, rfl, .inr rfl⟩
end Tied

variable (k ι d)
/-- The run on two states is the run on the glued state, and it ends in tied states. -/
def Matches (p : Plain ((β × State (Option δ)) × State ε)) (p' : Plain (β × State δ)) : Prop :=
  (fun r => (r.1.1, glue ι d r.1.2 r.2)) <$> p = p' ∧ Leaves (fun r => Tied k r.1.2 r.2) p
variable {k ι d}
theorem Matches.pure {b : β} {s : State δ} (T : Tied k so si) (e : glue ι d so si = s) :
    Matches ι d k (pure ((b, so), si)) (pure (b, s)) := ⟨by rw [← e]; rfl, T⟩
theorem Matches.after (p : Plain γ) {f : γ → Plain ((β × State (Option δ)) × State ε)} {f' : γ → Plain (β × State δ)}
    (h : ∀ c, Matches ι d k (f c) (f' c)) : Matches ι d k (p >>= f) (p >>= f') :=
  ⟨by rw [map_bind]; exact congrArg _ (funext fun c => (h c).1), leaves_seq p fun c => (h c).2⟩
theorem Matches.bind {p : Plain ((γ × State (Option δ)) × State ε)} {p' : Plain (γ × State δ)} (hp : Matches ι d k p p')
    {f : (γ × State (Option δ)) × State ε → Plain ((β × State (Option δ)) × State ε)} {f' : γ × State δ → Plain (β × State δ)}
    (h : ∀ c so si, Tied k so si → Matches ι d k (f ((c, so), si)) (f' (c, glue ι d so si))) :
    Matches ι d k (p >>= f) (p' >>= f') := by
  refine ⟨?_, factor_leaves_bind hp.2 fun r hr => (h r.1.1 r.1.2 r.2 hr).2⟩
  rw [← hp.1, map_bind, bind_map_left]
  exact bind_congr_leaves hp.2 fun r hr => (h r.1.1 r.1.2 r.2 hr).1
end ExactSeeds.Proof
