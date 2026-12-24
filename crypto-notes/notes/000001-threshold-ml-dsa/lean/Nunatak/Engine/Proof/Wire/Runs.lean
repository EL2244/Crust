import Nunatak.Engine.Proof.Wire.Keys
/-! # The runs of the engine, as the link reads them

What holds of each run (`RunOk`), what holds of all runs while no slip came (`Good`), and how the views of the links move in
one step (`Moved`). -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {L : ℕ} (C : Code F M L) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
  (keys : Party → PairKey)

/-- The laws of the code on a body sent after the bodies `prev`. -/
def Lawful (p : Plan) (i : Signer) (prev : List (Body F)) (b : Body F) : Prop :=
  C.dec p i (placeAfter prev) (C.enc p i (placeAfter prev) b) = some b ∧
  (C.enc p i (placeAfter prev) b).length = (C.enc p i (placeAfter prev) b.shape).length ∧
  (C.enc p i (placeAfter prev) b).length + 32 ≤ L
/-- What holds of each run. -/
structure RunOk (r : Run F M) : Prop where
  ok : r.plan.Ok
  honest : ¬ c.At r.plan.roles (roleOf r.me)
  named : r.sid.isSome → r.other.isSome
  gs : r.gs.isSome = r.st.part.isSome
  part : r.st.part.isSome → r.sid.isSome
  empty : r.st.part = none → r.st.mine = [] ∧ r.st.theirs = []
  le : r.st.mine.length + r.me.val ≤ r.st.theirs.length + 1
  sync : r.st.part.isSome → r.st.failed = false → r.st.mine.filterMap (·.fin) = [] →
    r.st.mine.length + r.me.val = r.st.theirs.length + 1
  law : ∀ j (hj : j < r.st.mine.length), Lawful C r.plan r.me (r.st.mine.take j) r.st.mine[j]
/-- What holds of a run among the others while no slip came. -/
structure RunLive (z : RState F M) (st : RandState F M) (r : Run F M) : Prop where
  names : ∀ sd, r.sid = some sd → (∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names) ∧ KeyRead c Fpr keys z st r.plan.roles sd
  bodies : ¬ c.At r.plan.roles (roleOf (1 - r.me)) → r.st.theirs = [] ∨
    ∃ r' ∈ z.runs, r'.sid = r.sid ∧ r'.me = 1 - r.me ∧ r.st.theirs <+: r'.st.mine
/-- No two runs have the same fresh bytes. -/
def Owns (z : RState F M) : Prop := ∀ (i j : ℕ) (r r' : Run F M), z.runs[i]? = some r → z.runs[j]? = some r' → r.own = r'.own → i = j
/-- What holds of the engine's state. -/
structure Good (z : RState F M) (st : RandState F M) : Prop where
  run : ∀ r ∈ z.runs, RunOk C c r
  live : z.slips = [] → Keys z st ∧ Owns z ∧ ∀ r ∈ z.runs, RunLive c Fpr keys z st r
variable {C c Fpr keys}
theorem KeyRead.mono {z z' : RState F M} {st st' : RandState F M} {roles sd} (k : KeyRead c Fpr keys z st roles sd)
    (f : z.forgerKeys ⊆ z'.forgerKeys) (g : Grows st st') : KeyRead c Fpr keys z' st' roles sd :=
  ⟨fun h => g.read (k.1 h), fun h => f (k.2 h)⟩
theorem Good.ext {z z' : RState F M} {st st' : RandState F M} (g : Good C c Fpr keys z st) (e : Ext z st z' st') :
    Good C c Fpr keys z' st' := by
  refine ⟨e.runs ▸ g.run, fun l => ?_⟩
  obtain ⟨k, o, a⟩ := g.live (e.live l)
  refine ⟨e.keys l k, by unfold Owns; rw [e.runs]; exact o, fun r hr => ?_⟩
  rw [e.runs] at hr
  exact ⟨fun sd h => ⟨((a r hr).names sd h).1.imp fun rq m => ⟨m.1, e.names m.2⟩, ((a r hr).names sd h).2.mono e.forger e.grows⟩,
    e.runs ▸ (a r hr).bodies⟩
theorem Good.names {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {r : Run F M} (hr : r ∈ z.runs) {rq sd}
    (h1 : r.request = some rq) (h2 : r.sid = some sd) (l : z.slips = []) : (rq, sd) ∈ z.names := by
  obtain ⟨rq', e, m⟩ := (((g.live l).2.2 r hr).names sd h2).1
  rw [h1] at e; cases e; exact m
theorem request_plan {r : Run F M} {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split <;> rfl
/-- Two runs with one name have one plan, and with one role they are one run. -/
theorem Good.one {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (l : z.slips = []) {i j : ℕ} {r r' : Run F M} {sd : Sid}
    (hi : z.runs[i]? = some r) (hj : z.runs[j]? = some r') (h : r.sid = some sd) (h' : r'.sid = some sd) :
    r.plan = r'.plan ∧ (r.me = r'.me → i = j) := by
  obtain ⟨k, o, a⟩ := g.live l
  obtain ⟨rq, e, m⟩ := ((a r (List.mem_of_getElem? hi)).names sd h).1
  obtain ⟨rq', e', m'⟩ := ((a r' (List.mem_of_getElem? hj)).names sd h').1
  have q : rq = rq' := k.one _ m _ m' rfl
  refine ⟨by rw [← request_plan e, ← request_plan e', q], fun me => o i j r r' hi hj ?_⟩
  unfold Run.request at e e'
  obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x', -, e'⟩ := Option.map_eq_some_iff.1 e'
  rw [← me, ← q, ← e] at e'
  by_cases h0 : r.me = 0
  · rw [if_pos h0, if_pos h0] at e'; exact (congrArg Request.n₁ e').symm
  · rw [if_neg h0, if_neg h0] at e'; exact (congrArg Request.n₂ e').symm
/-- A run replaced by a later form of itself. -/
theorem Good.setRun {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {i : ℕ} {r r' : Run F M}
    (hi : z.runs[i]? = some r) (own : r'.own = r.own) (me : r'.me = r.me) (sid : r.st.mine ≠ [] → r'.sid = r.sid)
    (mine : r.st.mine <+: r'.st.mine) (ok : RunOk C c r') (lv : z.slips = [] → RunLive c Fpr keys z st r') :
    Good C c Fpr keys (z.setRun i r') st := by
  have hl : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have mem : ∀ x ∈ (z.setRun i r').runs, x = r' ∨ x ∈ z.runs := fun x hx => (List.mem_or_eq_of_mem_set hx).symm
  have lift : ∀ x, RunLive c Fpr keys z st x → RunLive c Fpr keys (z.setRun i r') st x := fun x a => ⟨a.names, fun h => by
    by_cases e0 : x.st.theirs = []
    · exact .inl e0
    obtain ⟨y, hy, e1, e2, e3⟩ := (a.bodies h).resolve_left e0
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    by_cases e : j = i
    · subst e; rw [hi] at hj; cases hj
      refine .inr ⟨r', List.mem_set hl _, ?_, me.trans e2, e3.trans mine⟩
      rw [sid fun n => e0 (List.prefix_nil.1 (n ▸ e3)), e1]
    · exact .inr ⟨y, List.mem_of_getElem? (l := z.runs.set i r') (by rw [List.getElem?_set_ne (Ne.symm e), hj]), e1, e2, e3⟩⟩
  refine ⟨fun x hx => (mem x hx).elim (fun e => e ▸ ok) (g.run x), fun l => ?_⟩
  obtain ⟨k, o, a⟩ := g.live l
  refine ⟨⟨k.one, k.noted, k.nodup, k.apart⟩, fun j j' x x' hj hj' e => ?_,
    fun x hx => (mem x hx).elim (fun e => e ▸ lift _ (lv l)) fun hx => lift x (a x hx)⟩
  have back : ∀ (j : ℕ) (x : Run F M), (z.setRun i r').runs[j]? = some x → ∃ y, z.runs[j]? = some y ∧ y.own = x.own := fun j x h => by
    by_cases e : i = j
    · subst e; rw [RState.setRun, List.getElem?_set_self hl] at h; cases h; exact ⟨r, hi, own.symm⟩
    · rw [RState.setRun, List.getElem?_set_ne e] at h; exact ⟨x, h, rfl⟩
  obtain ⟨y, hy, e1⟩ := back j x hj
  obtain ⟨y', hy', e2⟩ := back j' x' hj'
  exact o j j' y y' hy hy' (by rw [e1, e2, e])
/-- A new run. -/
theorem Good.append {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {r : Run F M} (ok : RunOk C c r)
    (lv : z.slips = [] → RunLive c Fpr keys z st r ∧ ∀ x ∈ z.runs, x.own ≠ r.own) :
    Good C c Fpr keys { z with runs := z.runs ++ [r] } st := by
  have lift : ∀ x, RunLive c Fpr keys z st x → RunLive c Fpr keys { z with runs := z.runs ++ [r] } st x := fun x a =>
    ⟨a.names, fun h => (a.bodies h).imp_right fun ⟨y, hy, e⟩ => ⟨y, List.mem_append_left _ hy, e⟩⟩
  refine ⟨fun x hx => (List.mem_append.1 hx).elim (g.run x) fun e => List.mem_singleton.1 e ▸ ok, fun l => ?_⟩
  obtain ⟨k, o, a⟩ := g.live l
  refine ⟨⟨k.one, k.noted, k.nodup, k.apart⟩, fun j j' x x' hj hj' e => ?_, fun x hx => (List.mem_append.1 hx).elim
    (fun hx => lift x (a x hx)) fun e => List.mem_singleton.1 e ▸ lift _ (lv l).1⟩
  have back : ∀ (j : ℕ) (x : Run F M), (z.runs ++ [r])[j]? = some x → z.runs[j]? = some x ∨ (j = z.runs.length ∧ x = r) := fun j x h => by
    by_cases e : j < z.runs.length
    · rw [List.getElem?_append_left e] at h; exact .inl h
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
      split at h
      · cases h; exact .inr ⟨by omega, rfl⟩
      · cases h
  rcases back j x hj with h | ⟨h, rfl⟩ <;> rcases back j' x' hj' with h' | ⟨h', rfl⟩
  · exact o j j' x x' h h' e
  · exact absurd e ((lv l).2 x (List.mem_of_getElem? h))
  · exact absurd e.symm ((lv l).2 x' (List.mem_of_getElem? h'))
  · omega

/-! ## Views -/
/-- The view of run `i`. -/
def vw (z : RState F M) (i : ℕ) : Option (View F) := z.runs[i]?.bind Run.view
/-- A later view of the same link. -/
structure Later (v v' : View F) : Prop where
  sid : v'.sid = v.sid
  me : v'.me = v.me
  plan : v'.plan = v.plan
  gs : v'.gs = v.gs
  mine : v.mine <+: v'.mine
  theirs : v.theirs <+: v'.theirs
  live : v'.live → v.live
theorem Later.refl (v : View F) : Later v v := ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, id⟩
/-- How the views move in one step, in which run `i` sends a body if `out` holds. -/
structure Moved (z z' : RState F M) (i : ℕ) (out : Prop) : Prop where
  fwd : ∀ j v, vw z j = some v → ∃ v', vw z' j = some v' ∧ Later v v'
  bwd : ∀ j v', vw z' j = some v' → ∀ n < v'.mine.length,
    (∃ v, vw z j = some v ∧ n < v.mine.length) ∨ (j = i ∧ out ∧ n + 1 = v'.mine.length)
  new : out → ∃ v', vw z' i = some v' ∧ v'.theirs.length + 1 = v'.mine.length + v'.me.val ∧ v'.mine ≠ [] ∧
    (∀ v, vw z i = some v → v.mine.length < v'.mine.length) ∧
    v'.theirs.length ≤ ((vw z i).map (·.theirs.length)).getD 0 + 1
theorem Moved.of_eq {z z' : RState F M} (e : ∀ j, vw z' j = vw z j) (i : ℕ) : Moved z z' i False :=
  ⟨fun j v h => ⟨v, (e j).trans h, .refl v⟩, fun j v h _ hn => .inl ⟨v, (e j).symm.trans h, hn⟩, False.elim⟩
theorem vw_runs {z z' : RState F M} (e : z'.runs = z.runs) (j : ℕ) : vw z' j = vw z j := by unfold vw; rw [e]
theorem Moved.runs {z₀ z z' z₁ : RState F M} {i out} (m : Moved z z' i out) (e : z.runs = z₀.runs) (e' : z₁.runs = z'.runs) :
    Moved z₀ z₁ i out := by
  have a := vw_runs e; have b := vw_runs e'
  exact ⟨by simpa only [a, b] using m.fwd, by simpa only [a, b] using m.bwd, by simpa only [a, b] using m.new⟩
theorem vw_set {z : RState F M} {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (r' : Run F M) (j : ℕ) :
    vw (z.setRun i r') j = if j = i then r'.view else vw z j := by
  unfold vw RState.setRun
  split
  · subst j; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1]; rfl
  · rename_i e; rw [List.getElem?_set_ne (Ne.symm e)]
theorem vw_append (z : RState F M) {r : Run F M} (h : r.view = none) (j : ℕ) :
    vw { z with runs := z.runs ++ [r] } j = vw z j := by
  unfold vw
  by_cases e : j < z.runs.length
  · rw [List.getElem?_append_left e]
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton, List.getElem?_eq_none (by omega)]
    split <;> simp [h]
theorem Moved.set {z : RState F M} {i : ℕ} {r r' : Run F M} (hi : z.runs[i]? = some r) {out : Prop}
    (fwd : ∀ v, r.view = some v → ∃ v', r'.view = some v' ∧ Later v v')
    (bwd : ∀ v', r'.view = some v' → ∀ n < v'.mine.length, (∃ v, r.view = some v ∧ n < v.mine.length) ∨ (out ∧ n + 1 = v'.mine.length))
    (new : out → ∃ v', r'.view = some v' ∧ v'.theirs.length + 1 = v'.mine.length + v'.me.val ∧ v'.mine ≠ [] ∧
      (∀ v, r.view = some v → v.mine.length < v'.mine.length) ∧ v'.theirs.length ≤ (r.view.map (·.theirs.length)).getD 0 + 1) :
    Moved z (z.setRun i r') i out := by
  have e : vw z i = r.view := by simp [vw, hi]
  refine ⟨fun j v h => ?_, fun j v' h n hn => ?_, fun o => ?_⟩
  · rw [vw_set hi]; split
    · subst j; exact fwd v (e ▸ h)
    · exact ⟨v, h, .refl v⟩
  · rw [vw_set hi] at h; split at h
    · subst j; rw [e]; exact (bwd v' h n hn).imp_right fun x => ⟨rfl, x⟩
    · exact .inl ⟨v', h, hn⟩
  · rw [vw_set hi, if_pos rfl, e]; exact new o
theorem view_some {r : Run F M} {v : View F} (h : r.view = some v) : r.sid = some v.sid ∧ r.gs = some v.gs ∧ v.me = r.me ∧
    v.plan = r.plan ∧ v.mine = r.st.mine ∧ v.theirs = r.st.theirs ∧ v.live = (!r.st.failed && !r.done) := by
  unfold Run.view at h
  split at h
  · cases h; simp_all
  · cases h
theorem view_of {r : Run F M} {sd gs} (h1 : r.sid = some sd) (h2 : r.gs = some gs) :
    r.view = some ⟨sd, r.me, r.plan, gs, r.st.mine, r.st.theirs, !r.st.failed && !r.done⟩ := by
  unfold Run.view; rw [h1, h2]
theorem view_none {r : Run F M} (h : r.gs = none) : r.view = none := by
  unfold Run.view; rw [h]; split <;> simp_all
/-- A change of a run's state alone, which keeps its bodies or adds to them. -/
theorem Moved.state {z : RState F M} {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (st' : RunState F M) (d : Bool)
    {out : Prop} (theirs : r.st.theirs <+: st'.theirs) (cap : st'.theirs.length ≤ r.st.theirs.length + 1)
    (live : (!st'.failed && !d) → (!r.st.failed && !r.done))
    (mine : (¬ out ∧ st'.mine = r.st.mine) ∨ (out ∧ r.view.isSome ∧ (∃ b, st'.mine = r.st.mine ++ [b]) ∧
      st'.theirs.length = r.st.mine.length + r.me.val)) :
    Moved z (z.setRun i { r with st := st', done := d }) i out := by
  have vv : ∀ v, r.view = some v → Run.view { r with st := st', done := d } =
      some { v with mine := st'.mine, theirs := st'.theirs, live := !st'.failed && !d } := fun v h => by
    obtain ⟨a, b, c, d, -⟩ := view_some h
    rw [view_of (r := { r with st := st', done := _ }) a b, c, d]
  have nn : r.view = none → Run.view { r with st := st', done := d } = none := fun h => by
    unfold Run.view at h ⊢; split at h <;> simp_all
  have pre : r.st.mine <+: st'.mine := by
    rcases mine with ⟨-, e⟩ | ⟨-, -, ⟨b, e⟩, -⟩ <;> rw [e]
    exact List.prefix_append _ _
  refine Moved.set hi (fun v h => ?_) (fun v' h n hn => ?_) fun o => ?_
  · obtain ⟨-, -, -, -, a, b, c⟩ := view_some h
    exact ⟨_, vv v h, rfl, rfl, rfl, rfl, a ▸ pre, b ▸ theirs, c ▸ live⟩
  · rcases e : r.view with _ | v
    · rw [nn e] at h; cases h
    obtain ⟨-, -, -, -, a, -⟩ := view_some e
    rw [vv v e] at h; cases h
    rcases mine with ⟨-, e'⟩ | ⟨o, -, ⟨b, e'⟩, -⟩
    · exact .inl ⟨v, rfl, by simpa [a, e'] using hn⟩
    · by_cases hn' : n < r.st.mine.length
      · exact .inl ⟨v, rfl, a ▸ hn'⟩
      · exact .inr ⟨o, by simp [e'] at hn ⊢; omega⟩
  · rcases mine with ⟨no, -⟩ | ⟨-, sm, ⟨b, e'⟩, cnt⟩
    · exact absurd o no
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 sm
    obtain ⟨-, -, m, -, a, b', -⟩ := view_some e
    refine ⟨_, vv v e, by simp [e', cnt, m]; omega, by simp [e'], fun w hw => ?_, by simpa [e, b'] using cap⟩
    rw [e] at hw; cases hw; simp [a, e']
end Nunatak.Engine.Wire
