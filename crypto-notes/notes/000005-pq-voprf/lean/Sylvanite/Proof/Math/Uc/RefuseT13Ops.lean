import Sylvanite.Proof.Math.Uc.RefuseT13Run
/-! What each operation of the desk does. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.T13
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A}

/-- The part of the desk and of the world that the count depends on. -/
structure View (S : Scheme Q (fun _ => A) Leak) where
  sessions : List (Option Decoy)
  won : List (Triple × Bytes)
  keys : List (Option (S.SK × Bytes))
  masters : Log ℕ fun _ => Bytes
  cks : List (Option S.CK)
  started : ℕ
  sts : List (Option S.St)
  corrupt : List ℕ
  seen : List Triple
  cnt : ℕ → Bytes → ℕ
  given : List Triple

def view (s : Desk Q O F × Wd S) : View S :=
  ⟨s.1.sessions, s.1.won, s.2.sv.keys, s.2.sv.masters, s.2.cl.keys, s.2.cl.sessions.length, s.2.sts,
    s.2.book.corrupt, s.2.book.seen, s.2.book.cnt, s.2.book.given⟩

/-- The server accepts `y` at `p`. -/
def Valid (H : Q → A) (keys : List (Option (S.SK × Bytes))) (p : Triple) (y : Bytes) : Prop :=
  ∃ sk pk l, keys[p.1]? = some (some (sk, pk)) ∧ Mem H (S.verify sk p.2.1 p.2.2 y) (l, true)

variable {T : Tools Q A F Leak} {s : Desk Q O F × Wd S}

abbrev Does (H : Q → A) (P : Shape S C O F) (bytes : O → Bytes) (T : Tools Q A F Leak) (q : Op Q F)
    (s : Desk Q O F × Wd S) (o : q.Ans A O Leak × (Desk Q O F × Wd S)) : Prop :=
  Run H (opH P bytes T) (op q) s o

theorem does_iff {q o} : Does H P bytes T q s o ↔
    Run H (world S) (desk P bytes T q s.1) s.2 ((o.1, o.2.1), o.2.2) := run_call.trans mem_opH

theorem mem_onKey {β} {sv : S.Servers} {i} {d : β} {c o} (h : Mem H (S.onKey sv i d c) o) :
    o.2 = sv ∧ (o.1 = d ∨ ∃ sk pk, sv.keys[i]? = some (some (sk, pk)) ∧ Mem H (c sk pk) o.1) := by
  unfold onKey at h
  split at h
  · rename_i k e
    obtain ⟨a, m, rfl⟩ := mem_map.1 h
    exact ⟨rfl, .inr ⟨k.1, k.2, e, m⟩⟩
  · cases mem_pure.1 h; exact ⟨rfl, .inl rfl⟩

variable {w w' : Wd S} {d : Desk Q O F}

theorem run_check {i t x y r} (h : Run H (world S) (srv (.check i t x y)) w (r, w')) :
    view (d, w') = view (d, w) ∧ (r.2 = true → Valid H w.sv.keys (i, t, x) y) := by
  simp only [srv, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨o, m, rfl, rfl⟩ := h
  rw [servers] at m
  obtain ⟨e, m⟩ := mem_onKey m
  refine ⟨by simp [view, e, note], fun v => ?_⟩
  rcases m with m | ⟨sk, pk, k, m⟩
  · simp [m] at v
  · obtain ⟨⟨l, b⟩, m, e⟩ := mem_map.1 m
    rw [← e] at v; cases v
    exact ⟨sk, pk, l, k, m⟩

theorem run_checks {i t} {l : List (Bytes × Bytes)} {ok} (h : Run H (world S)
    (every (l.map fun xy => Prod.snd <$> srv (.check i t xy.1 xy.2))) w (ok, w')) :
    view (d, w') = view (d, w) ∧ (ok = true → ∀ xy ∈ l, Valid H w.sv.keys (i, t, xy.1) xy.2) := by
  induction l generalizing w ok with
  | nil => simp only [List.map_nil, every_nil, run_pure', Prod.mk.injEq] at h; simp [h.2]
  | cons a l ih =>
    simp only [List.map_cons, every_cons, run_bind, run_map, run_pure', Prod.mk.injEq] at h
    obtain ⟨b, w₁, ⟨r, m, rfl⟩, c, w₂, m', rfl, rfl⟩ := h
    obtain ⟨e, v⟩ := run_check (d := d) m
    obtain ⟨e', v'⟩ := ih m'
    have k : w₁.sv.keys = w.sv.keys := congrArg View.keys e
    refine ⟨e'.trans e, fun z => ?_⟩
    simp only [Bool.and_eq_true] at z
    simpa using ⟨v z.1, fun a b m => k ▸ v' z.2 (a, b) m⟩

/-- The effect of an answered request on the book. -/
def View.answer (v : View S) (r : Triple) : View S :=
  { v with
    seen := if r ∈ v.seen then v.seen else r :: v.seen
    cnt := fun i t => v.cnt i t + if r ∉ v.seen ∧ (i, t) = (r.1, r.2.1) then 1 else 0 }

theorem run_eval {i t req r} (h : Run H (world S) (srv (.eval i t req)) w (r, w')) :
    (r.2 = none ∧ view (d, w') = view (d, w)) ∨ ∃ a sk pk l, r.2 = some a ∧
      w.sv.keys[i]? = some (some (sk, pk)) ∧ Mem H (S.blindEval sk t req) (l, some a) ∧
      view (d, w') = (view (d, w)).answer (i, t, S.reqId req) := by
  simp only [srv, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨o, m, rfl, rfl⟩ := h
  rw [servers] at m
  obtain ⟨e, m⟩ := mem_onKey m
  cases z : o.1.2 with
  | none => exact .inl ⟨rfl, by simp [view, e, note, z]⟩
  | some a =>
    rcases m with m | ⟨sk, pk, k, m⟩
    · simp [m] at z
    obtain ⟨⟨l, b⟩, m, e'⟩ := mem_map.1 m
    rw [← e'] at z; cases z
    refine .inr ⟨a, sk, pk, l, rfl, k, m, ?_⟩
    simp only [view, e, note, ← e', Option.isSome_some, if_true, Book.answer, View.answer]
    by_cases c : (i, t, S.reqId req) ∈ w.book.seen <;> simp [c]

theorem run_finish {j resp r} (h : Run H (world S) (cli (.finish j resp)) w (r, w'))
    (n : w.sts.length = w.cl.sessions.length) : view (d, w') = view (d, w) := by
  simp only [cli, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨o, m, rfl, rfl⟩ := h
  have : o.2.keys = w.cl.keys ∧ o.2.sessions.length = w.cl.sessions.length := by
    rw [clients] at m
    split at m
    · split at m
      · cases mem_pure.1 m; exact ⟨rfl, rfl⟩
      · obtain ⟨a, -, m⟩ := mem_bind.1 m
        cases mem_pure.1 m; simp
    · cases mem_pure.1 m; exact ⟨rfl, rfl⟩
  simp [view, this, n, List.drop_eq_nil_of_le this.2.le]

theorem run_start {k t xs r} (h : Run H (world S) (cli (.start k t xs)) w (r, w'))
    (n : w.sts.length = w.cl.sessions.length) : ∃ o : Option S.St,
    view (d, w') = { view (d, w) with started := w.cl.sessions.length + 1, sts := w.sts ++ [o] } ∧
    ∀ req, r.2 = some req → ∃ ck st l, w.cl.keys[k]? = some (some ck) ∧ o = some st ∧
      Mem H (S.blind ck t xs) (l, some (req, st)) := by
  simp only [cli, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨o, m, rfl, rfl⟩ := h
  rw [clients] at m
  split at m
  · rename_i ck e
    obtain ⟨⟨l, a⟩, m₁, m⟩ := mem_bind.1 m
    cases mem_pure.1 m
    refine ⟨a.map Prod.snd, by cases a <;> simp [view, n], fun req z => ?_⟩
    rcases a with _ | ⟨r, st⟩
    · cases z
    · cases z; exact ⟨ck, st, l, e, rfl, m₁⟩
  · cases mem_pure.1 m
    exact ⟨none, by simp [view, n], fun _ z => nomatch z⟩

theorem run_lookup {n y d'} (h : Run H (world S) (lookup n d) w ((y, d'), w')) :
    view (d', w') = view (d, w) := by
  simp only [lookup, run_map, run_coin, Prod.mk.injEq] at h
  obtain ⟨a, ⟨-, rfl⟩, -, rfl⟩ := h
  rfl

variable {o}

theorem does_test {p ref v} {o} (h : Does H P bytes T (.test p ref v) s o) : view o.2 = view s ∧
    (o.1 = true → Valid H s.2.sv.keys p (bytes (P.split (H (P.last (ref, p.2.1, p.2.2, v)))).1)) := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_bind, run_pub, run_map, mem_ask, Prod.mk.injEq] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, r, m, rfl, rfl⟩ := h
  exact run_check m

theorem does_out {p δ n} {o} (h : Does H P bytes T (.out p δ n) s o) : view o.2 = view s :=
  run_lookup (does_iff.1 h)

theorem does_last {q n} {o} (h : Does H P bytes T (.last q n) s o) : view o.2 = view s := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_bind, run_pub, run_map, mem_ask] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨y, d'⟩, m, e⟩ := h
  cases e
  exact run_lookup m

theorem does_upkeep {i} {o} (h : Does H P bytes T (.srv (.upkeep i)) s o) : view o.2 = view s := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, srv, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨_, ⟨o, m, rfl, rfl⟩, -, rfl⟩ := h
  rw [servers] at m
  simp [view, (mem_onKey m).1, note]

theorem does_corrupt {i} {o} (h : Does H P bytes T (.srv (.corrupt i)) s o) :
    ∃ c, view o.2 = { view s with corrupt := c } ∧ c ⊆ i :: (view s).corrupt := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, srv, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨_, ⟨o, m, rfl, rfl⟩, -, rfl⟩ := h
  rw [servers] at m
  simp only [view, (mem_onKey m).1, note]
  split_ifs
  exacts [⟨_, rfl, List.Subset.refl _⟩, ⟨_, rfl, List.subset_cons_self ..⟩]

theorem does_finish' {j resp} {o} (h : Does H P bytes T (.cli (.finish j resp)) s o)
    (n : (view s).sts.length = (view s).started) : view o.2 = view s := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, Prod.mk.injEq] at h
  obtain ⟨_, m, -, rfl⟩ := h
  exact run_finish m n

theorem does_load {l} {o} (h : Does H P bytes T (.cli (.load l)) s o)
    (n : (view s).sts.length = (view s).started) : ∃ ck, view o.2 = { view s with cks := (view s).cks ++ [ck] } ∧
    ∀ pk r, l = .full pk r → ∃ l', Mem H (S.validate pk r) (l', ck) := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, cli, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨_, ⟨o, m, rfl, rfl⟩, -, rfl⟩ := h
  dsimp only [view] at n
  cases l with
  | full pk r =>
    obtain ⟨⟨l, k⟩, m₁, m⟩ := mem_bind.1 m
    cases mem_pure.1 m
    exact ⟨k, by simp [view, n], fun _ _ e => by cases e; exact ⟨l, m₁⟩⟩
  | short sh r =>
    rw [clients] at m
    split at m
    · cases mem_pure.1 m; exact ⟨none, by simp [view, n], fun _ _ e => nomatch e⟩
    · obtain ⟨⟨l, k⟩, m₁, m⟩ := mem_bind.1 m
      cases mem_pure.1 m
      exact ⟨k, by simp [view, n], fun _ _ e => nomatch e⟩

theorem does_key (hL : Laws U bytes H) {src} {o} (h : Does H P bytes T (.srv (.key src)) s o)
    (hm : ∀ e ∈ (view s).masters, e.2 ∈ S.master.support) : ∃ k ms,
    view o.2 = { view s with keys := (view s).keys ++ [k], masters := ms } ∧
    (∀ e ∈ ms, e.2 ∈ S.master.support) ∧ o.1.2 = k.map (fun k => (k.2, S.ref k.1)) ∧
    ∀ a ∈ k, Made S H a.1 a.2 := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, srv, run_call, world, mem_map, Prod.mk.injEq] at h
  obtain ⟨_, ⟨o, m, rfl, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨⟨seed, sv⟩, m₁, m⟩ := mem_bind.1 m
  have : sv.keys = s.2.sv.keys ∧ (∀ e ∈ sv.masters, e.2 ∈ S.master.support) ∧
      ∀ x ∈ seed, x ∈ S.seed.support := by
    rcases src with _ | ⟨j, lb⟩
    · obtain ⟨a, g, e⟩ := mem_map.1 m₁
      cases e; exact ⟨rfl, hm, by simpa using mem_coin.1 g⟩
    · unfold newSeed at m₁
      dsimp only at m₁
      split at m₁
      · cases mem_pure.1 m₁; exact ⟨rfl, hm, by simp⟩
      obtain ⟨⟨mk, ms⟩, a, m₁⟩ := mem_bind.1 m₁
      obtain ⟨sd, a', m₁⟩ := mem_bind.1 m₁
      cases mem_pure.1 m₁
      have : mk ∈ S.master.support ∧ ∀ e ∈ ms, e.2 ∈ S.master.support := by
        rcases mem_support_ro _ (mem_coin.1 a) with ⟨g, e⟩ | ⟨-, g, e⟩
        · dsimp only at e g; exact ⟨hm _ (Log.mem_of_get g), e ▸ hm⟩
        · dsimp only at e g; subst e; exact ⟨g, by simpa using ⟨g, hm⟩⟩
      obtain ⟨x, hx, g⟩ := hL.derive _ this.1 lb
      exact ⟨rfl, this.2, by simpa [a'.of_gives g] using hx⟩
  rcases seed with _ | seed
  · cases mem_pure.1 m
    exact ⟨none, _, by simp [view, note, this.1], this.2.1, rfl, by simp⟩
  · obtain ⟨⟨l, k⟩, m₂, m⟩ := mem_bind.1 m
    cases mem_pure.1 m
    exact ⟨k, _, by simp [view, note, this.1], this.2.1, rfl, fun a ha =>
      ⟨seed, this.2.2 _ rfl, l, by cases ha; exact m₂⟩⟩

theorem does_start' {k t xs} {o} (h : Does H P bytes T (.cli (.start k t xs)) s o)
    (n : (view s).sts.length = (view s).started) : ∃ st, view o.2 = { view s with
      sessions := (view s).sessions ++ [none], started := (view s).started + 1, sts := (view s).sts ++ [st] } := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk, run_map, Prod.mk.injEq] at h
  obtain ⟨_, m, -, rfl⟩ := h
  obtain ⟨st, e, -⟩ := run_start (d := s.1) m n
  simp only [view, View.mk.injEq] at e ⊢
  exact ⟨st, by simp [e]⟩

theorem length_draw {n} {l : List O} (h : l ∈ (draw O n).support) : l.length = n := by
  induction n generalizing l with
  | zero => simp_all [draw]
  | succ n ih =>
    simp only [draw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨y, -, l', m, rfl⟩ := h
    simp [ih m]

theorem does_start {i pk k t lens} {o} (h : Does H P bytes T (.start i pk k t lens) s o)
    (n : (view s).sts.length = (view s).started) : ∃ (xs : List Bytes) (st : Option S.St),
    view o.2 = { view s with
      sessions := (view s).sessions ++ [o.1.2.map fun req => { i, pk, tag := t, req, lens, inputs := xs }]
      started := (view s).started + 1, sts := (view s).sts ++ [st] } ∧
    ∀ req, o.1.2 = some req → xs.length = S.nOut ∧ ∃ ck st' l, (view s).cks[k]? = some (some ck) ∧
      st = some st' ∧ Mem H (S.blind ck t xs) (l, some (req, st')) := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk] at h
  split at h
  · simp only [run_bind, run_map, run_coin, Prod.mk.injEq] at h
    obtain ⟨_, _, ⟨ys, ⟨y, rfl⟩, rfl⟩, r, m, rfl, rfl⟩ := h
    obtain ⟨st, e, g⟩ := run_start (d := s.1) m n
    simp only [view, View.mk.injEq] at e ⊢
    exact ⟨_, st, by simp [e], fun req z => ⟨by simp [length_draw y], g req z⟩⟩
  · simp only [run_map, Prod.mk.injEq] at h
    obtain ⟨r, m, rfl, rfl⟩ := h
    obtain ⟨st, e, -⟩ := run_start (d := s.1) m n
    simp only [view, View.mk.injEq] at e ⊢
    exact ⟨[], st, by simp [e], fun _ z => nomatch z⟩

variable (S) in
/-- The sessions with this key, tag and prefix learn the honest response. -/
def mark (i : ℕ) (t req a : Bytes) (o : Option Decoy) : Option Decoy :=
  o.map fun e => if e.is S i t req then { e with honest := some a } else e

theorem does_eval {i t req} {o} (h : Does H P bytes T (.srv (.eval i t req)) s o) :
    (view o.2 = view s ∧ (o.1.2 = none ∨ ∃ e, some e ∈ (view s).sessions ∧ e.is S i t req ∧ e.forged)) ∨
    ∃ a sk pk l, o.1.2 = some a ∧ (∀ e, some e ∈ (view s).sessions → e.is S i t req → ¬ e.forged) ∧
      (view s).keys[i]? = some (some (sk, pk)) ∧ Mem H (S.blindEval sk t req) (l, some a) ∧
      view o.2 = { (view s).answer (i, t, S.reqId req) with
        sessions := (view s).sessions.map (mark S i t req a) } := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk] at h
  split at h
  · rename_i e z
    simp only [run_map, run_pub, Prod.mk.injEq] at h
    obtain ⟨r, ⟨-, rfl⟩, -, rfl⟩ := h
    have a := List.find?_some z
    simp only [Bool.and_eq_true] at a
    exact .inl ⟨rfl, .inr ⟨e, List.reduceOption_mem_iff.1 (List.mem_of_find?_eq_some z), a⟩⟩
  · rename_i z
    simp only [run_map, Prod.mk.injEq] at h
    obtain ⟨r, m, rfl, rfl⟩ := h
    rcases run_eval (d := s.1) m with ⟨y, e⟩ | ⟨a, sk, pk, l, y, k, m, e⟩
    · exact .inl ⟨by simpa [y] using e, .inl y⟩
    refine .inr ⟨a, sk, pk, l, y, fun e he hi hf => ?_, k, m, ?_⟩
    · simpa [hi, hf] using List.find?_eq_none.1 z e (List.reduceOption_mem_iff.2 he)
    · rw [← e]; simp only [y, Option.elim]; rfl

theorem does_finish {j resp} {o} (h : Does H P bytes T (.finish j resp) s o)
    (n : (view s).sts.length = (view s).started) :
    (o.1.2 = none ∧ view o.2 = view s) ∨ ∃ e, (view s).sessions[j]? = some (some e) ∧
    (((o.1.2 = none ∨ (e.honest.isSome ∧ ¬ e.done)) ∧ view o.2 = { view s with
        sessions := (view s).sessions.set j (some { e with done := true }) }) ∨
     (e.honest = none ∧ ∃ ys : List Bytes, ys.length = e.inputs.length ∧
        (∀ xy ∈ e.inputs.zip ys, Valid H (view s).keys (e.i, e.tag, xy.1) xy.2) ∧
        view o.2 = { view s with
          sessions := (view s).sessions.set j (some { e with honest := resp, forged := true, done := true })
          won := (e.inputs.zip ys).map (fun xy => ((e.i, e.tag, xy.1), xy.2)) ++ (view s).won }) ∨
     (e.honest = none ∧ (∀ d ∈ o.1.2, ∃ δ ∈ d, δ ≠ 1) ∧
       (view o.2 = { view s with sessions := (view s).sessions.set j (some { e with done := true }) } ∨
        ∃ a sk pk l, (view s).keys[e.i]? = some (some (sk, pk)) ∧
          Mem H (S.blindEval sk e.tag e.req) (l, some a) ∧
          view o.2 = { (view s).answer (e.i, e.tag, S.reqId e.req) with
            sessions := (view s).sessions.set j (some { e with honest := a, done := true }) }))) := by
  obtain ⟨b, d, w⟩ := o
  replace h := does_iff.1 h
  simp only [desk] at h
  split at h
  swap
  · simp only [run_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩
  rename_i e z
  refine .inr ⟨e, Option.join_eq_some_iff.1 z, ?_⟩
  obtain ⟨⟨l, ys⟩, w₁, m, h⟩ := run_bind.1 h
  have e₁ := run_finish (d := s.1) m n
  dsimp only at h
  split at h
  swap
  · simp only [run_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨.inl rfl, by rw [← e₁]; rfl⟩
  rename_i ys z'
  have nd : ¬ e.done := by simpa using (Option.filter_eq_some_iff.1 z').2
  split at h
  · rename_i a ha
    simp only [run_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨.inr ⟨by simp [ha], nd⟩, by rw [← e₁]; rfl⟩
  rename_i ha
  have ha : e.honest = none := Option.eq_none_iff_forall_ne_some.2 ha
  obtain ⟨ok, w₂, m₂, h⟩ := run_bind.1 h
  obtain ⟨e₂, v⟩ := run_checks (d := s.1) m₂
  have k₁ : w₁.sv.keys = (view s).keys := congrArg View.keys e₁
  have e₃ := e₂.trans e₁
  split at h
  · rename_i c
    simp only [run_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inr (.inl ⟨ha, ys, c.2, k₁ ▸ v c.1, by rw [← e₃]; rfl⟩)
  simp only [run_map, Prod.mk.injEq] at h
  obtain ⟨r, m₃, rfl, rfl⟩ := h
  refine .inr (.inr ⟨ha, fun d hd => ?_, ?_⟩)
  · cases hd
    cases z : (r.2.map (T.ratio resp)).filter fun d => ∃ δ ∈ d, δ ≠ 1 with
    | none => simp
    | some d => simpa using (Option.filter_eq_some_iff.1 z).2
  rcases run_eval (d := s.1) m₃ with ⟨y, e₄⟩ | ⟨a, sk, pk, l, y, k, m, e₄⟩
  · exact .inl (by rw [← e₃, ← e₄, y, ← ha]; rfl)
  · exact .inr ⟨a, sk, pk, l, congrArg View.keys e₃ ▸ k, m, by rw [← e₃, ← e₄, y]; rfl⟩

end Sylvanite.Final.Uc.T13
