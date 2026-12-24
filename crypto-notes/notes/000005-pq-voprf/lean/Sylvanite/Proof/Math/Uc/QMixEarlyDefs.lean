import Sylvanite.Proof.Math.Uc.QMixCost
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-! The real world with keys made first, on both sides of the wrapper. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Early
open Quantum Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α β : Type} {free : Q → Prop} (S : Scheme Q R Leak)

/-- Which keys exist, and each accepted reference with the keys that existed then. -/
abbrev Ghost := List Bool × List (Bytes × List Bool)

def note : ∀ q : Call free, q.Ans R Leak → Ghost → Ghost
  | .key _, r, g => (g.1 ++ [r.2.isSome], g.2)
  | .cli (.load _), r, g => (g.1, r.2.toList.map (·, g.1) ++ g.2)
  | _, _, g => g

/-- The clients run in place; the servers are called. -/
noncomputable def cliH {M : Model Q R} (lim : ℕ∞) : ∀ q : Call free, S.Clients × Ghost →
    M.Adv Srv (Srv.Ans Leak) (q.Ans R Leak × (S.Clients × Ghost))
  | .hash q _, s => (·, s) <$> alone (hon (ask q))
  | .key src, s => (fun r => (r, s.1, note (R := R) (free := free) (.key src) r s.2)) <$>
      call (RG := Srv.Ans Leak) (.key src)
  | .corrupt i, s => (·, s) <$> call (RG := Srv.Ans Leak) (.corrupt i)
  | .upkeep i, s => (·, s) <$> call (RG := Srv.Ans Leak) (.upkeep i)
  | .eval i t r, s => (·, s) <$> call (RG := Srv.Ans Leak) (.eval i t r)
  | .value i t x, s => (·, s) <$> call (RG := Srv.Ans Leak) (.value i t x)
  | .check i t x y, s => (·, s) <$> call (RG := Srv.Ans Leak) (.check i t x y)
  | .cli q, s => (fun o => (o.1, o.2, note (R := R) (free := free) (.cli q) o.1 s.2)) <$>
      alone (hon (S.clients lim q s.1))

abbrev Left := (S.Clients × Ghost) × S.Servers

/-- Clients beside the servers h. -/
noncomputable def left (h : ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)) (lim : ℕ∞) :
    ∀ q : Call free, Left S → Comp Q R (q.Ans R Leak × Left S)
  | .hash q _, s => (·, s) <$> ask q
  | .key src, s => (fun o => (o.1, (s.1.1, note (R := R) (free := free) (.key src) o.1 s.1.2), o.2)) <$>
      h (.key src) s.2
  | .corrupt i, s => (fun o => (o.1, s.1, o.2)) <$> h (.corrupt i) s.2
  | .upkeep i, s => (fun o => (o.1, s.1, o.2)) <$> h (.upkeep i) s.2
  | .eval i t r, s => (fun o => (o.1, s.1, o.2)) <$> h (.eval i t r) s.2
  | .value i t x, s => (fun o => (o.1, s.1, o.2)) <$> h (.value i t x) s.2
  | .check i t x y, s => (fun o => (o.1, s.1, o.2)) <$> h (.check i t x y) s.2
  | .cli q, s => (fun o => (o.1, (o.2, note (R := R) (free := free) (.cli q) o.1 s.1.2), s.2)) <$>
      S.clients lim q s.1.1

theorem serve_cliH {M : Model Q R} (h) (lim : ℕ∞) (Z : Env M free Leak α) (s t) :
    serve h (wrap (cliH S lim) Z s) t =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (left S h lim) Z (s, t) :=
  serve_wrap_of _ _ _ (fun q s => by cases q <;> simp [cliH, left, Functor.map_map]) Z s t

/-- The servers whose keys are ks. -/
noncomputable abbrev pre (ks : List S.Minted) := S.fresh.preset (ks[·]?)

/-- What the calls of key return. -/
def shown (ks : List S.Minted) : List (Given Leak) :=
  ks.map fun k => ([k.1], k.2.map fun k => (k.2, S.ref k.1))

/-- A client accepted the reference of key i before that key existed. -/
def Named (i : ℕ) (r : Bytes) (g : Ghost) : Prop := ∃ e ∈ g.2, e.1 = r ∧ e.2[i]? ≠ some true

def Bad (u : ℕ) (ks : List S.Minted) (s : Left S) : Prop :=
  u < s.2.keys.length ∨ ∃ i x k, ks[i]? = some x ∧ x.2 = some k ∧ Named i (S.ref k.1) s.1.2

variable [DecidableEq Q]

abbrev Right := (Inside.real S).State × S.Servers × S.Clients

/-- A call passed on. -/
noncomputable def fwd (q : Call free) (f : q.Ans R Leak → β × (Inside.real S).State) (s : Right S) :
    Comp Q R (β × Right S) := (fun o => ((f o.1).1, (f o.1).2, o.2)) <$> parties S ⊤ q s.2

noncomputable def pass (l : Load) (s : Right S) : Comp Q R ((List Leak × Option Bytes) × Right S) :=
  fwd S (free := free) (.cli (.load l)) (fun r => (r,
    { s.1 with held := s.1.held ++ [r.2.map fun _ => .inl s.1.loads], loads := s.1.loads + 1 })) s

noncomputable def live (s : Right S) (i : ℕ) (q : Call free) (d : q.Ans R Leak) :
    Comp Q R (q.Ans R Leak × Right S) :=
  if (s.1.live.getD i none).isSome then fwd S q (·, s.1) s else pure (d, s)

/-- The wrapper with the real client, over the parties. -/
noncomputable def right (made : List (Given Leak)) (lim : ℕ∞) : ∀ q : Call free, Right S →
    Comp Q R (q.Ans R Leak × Right S)
  | .hash q _, s => (·, s) <$> ask q
  | .key src, s =>
    let r := if src.any (· ∈ s.1.labels) then ([], none) else made.getD s.1.live.length ([], none)
    pure (r, { s.1 with live := s.1.live ++ [r.2], labels := src.toList ++ s.1.labels }, s.2)
  | .corrupt i, s => live S s i (.corrupt i) none
  | .upkeep i, s => live S s i (.upkeep i) ([], none)
  | .eval i t req, s => live S s i (.eval i t req) ([], none)
  | .value i t x, s => live S s i (.value i t x) ([], none)
  | .check i t x y, s => live S s i (.check i t x y) ([], false)
  | .cli (.load (.full pk ref)), s => S.validate pk ref >>= fun o =>
    match o.2 with
    | none => pure (([o.1], none), { s.1 with held := s.1.held ++ [none] }, s.2)
    | some ck =>
      if S.cref ck ∉ Inside.refs made then pure (([o.1], some (S.cref ck)),
        { s.1 with held := s.1.held ++ [some (.inr ck)], valid := S.cref ck :: s.1.valid }, s.2)
      else if s.1.live.any (·.any (·.2 = S.cref ck)) then
        pass S (free := free) (.full pk (some (S.cref ck))) s
      else pure (([o.1], none), { s.1 with held := s.1.held ++ [none], early := true }, s.2)
  | .cli (.load (.short sh ref)), s =>
    if ref ∈ Inside.refs made then pass S (free := free) (.short sh ref) s
    else if ref ∉ s.1.valid then pure (([], none), { s.1 with held := s.1.held ++ [none] }, s.2) else
    (fun o => (([o.1], o.2.map S.cref), { s.1 with held := s.1.held ++ [o.2.map .inr] }, s.2)) <$>
      S.stored sh ref
  | .cli (.start k t xs), s =>
    match s.1.held[k]?.join with
    | none => pure (([], none), { s.1 with sessions := s.1.sessions ++ [none] }, s.2)
    | some (.inl k') => fwd S (free := free) (.cli (.start k' t xs)) (fun r => (r, { s.1 with
        sessions := s.1.sessions ++ [r.2.map fun _ => .inl s.1.starts], starts := s.1.starts + 1 })) s
    | some (.inr ck) => (fun o => (([o.1], o.2.map Prod.fst),
        { s.1 with
          sessions := s.1.sessions ++ [o.2.map fun r => .inr r.2]
          asked := (ck, t, xs) :: s.1.asked }, s.2)) <$> S.blind ck t xs
  | .cli (.finish j resp), s =>
    match s.1.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.1.rejected then pure (([], none), s) else
      match e with
      | .inl j' => fwd S (free := free) (.cli (.finish j' resp)) (fun r => (r,
          { s.1 with rejected := s.1.rejected + if r.2.isSome then 0 else 1 })) s
      | .inr st => (fun o => (([o.1.1], o.1.2), { s.1 with
          sessions := s.1.sessions.set j (some (.inr o.2))
          rejected := s.1.rejected + if o.1.2.isSome then 0 else 1 }, s.2)) <$> S.finalize st resp

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

theorem run_real (made) (c : Comp Q R β) (s : (Inside.real S).State) (h : s.patch = []) :
    (Inside.real S).run (M := M) (free := free) made c s = (·, s) <$> alone (hon c) := by
  have : ∀ T, c.sim ((Inside.real S).look made s.patch) T = (·, T) <$> c := by
    induction c with
    | pure a => exact fun _ => rfl
    | sample p k ih => exact fun T => congrArg (Comp.sample p) (funext fun b => ih b T)
    | query q k ih =>
      intro T
      rw [sim_query, h]
      exact congrArg (Comp.query q) (funext fun r => h ▸ ih r T)
  simp [Inside.run, this, Functor.map_map]

theorem overQuery_nil (q : Query R M) : overQuery [] q = q := by
  obtain ⟨a, -, -, -, -⟩ := q; simp [overQuery, Log.get]; funext w; cases a w <;> rfl

theorem _root_.Sylvanite.Comp.run_sim_congr {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} (g : ∀ q, τ → PMF (R' q × τ)) (J : σ → Prop)
    (e : ∀ q s, J s → (∀ t, (h q s).run g t = (h' q s).run g t) ∧ Leaves (fun o => J o.2) (h' q s))
    (c : Comp Q R α) {s} (hs : J s) (t) : (c.sim h s).run g t = (c.sim h' s).run g t := by
  induction c generalizing s t with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, run_sample, ih _ hs]
  | query q k ih =>
    rw [sim_query, sim_query, run_bind, run_bind, (e q s hs).1]
    exact bind_congr_support _ fun o ho => ih _ ((e q s hs).2.run g t o ho) _

theorem answer_right (made lim) (q : Call free) (s : Right S) (hp : s.1.patch = []) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> serve (parties S ⊤)
      ((Inside.real S).answer (M := M) made lim q s.1) s.2 = hon (right S made lim q s) := by
  obtain ⟨s, t⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tg, xs⟩ | ⟨j, r⟩
  · simp [Inside.answer, right, Inside.out, parties, Functor.map_map]
  · rfl
  iterate 5
    simp only [Inside.answer, right, Inside.onLive, live]
    split_ifs
    · simp [Inside.out, fwd, Functor.map_map]
    · rfl
  · simp only [Inside.answer, right, run_real S made _ s hp, bind_map_left, serve_bind, serve_alone,
      hon_bind, map_bind]
    congr 1; funext ⟨l, o⟩
    simp only [Inside.sort]
    rcases o with _ | ck
    · rfl
    · dsimp only; split_ifs
      · simp [Inside.pass, pass, Inside.out, fwd, Functor.map_map]
      all_goals rfl
  · simp only [Inside.answer, right, run_real S made _ s hp]
    split_ifs
    · simp [Inside.pass, pass, Inside.out, fwd, Functor.map_map]
    · simp [map_def]
    · rfl
  · simp only [Inside.answer, right]
    rcases s.held[k]?.join with _ | k' | ck
    · rfl
    · simp [Inside.out, fwd, Functor.map_map]
    · simp only [run_real S made _ s hp]
      simp [Inside.real, Functor.map_map]; rfl
  · simp only [Inside.answer, right]
    rcases s.sessions[j]?.join with _ | j' | st
    · rfl
    · dsimp only; split_ifs
      · rfl
      · simp [Inside.out, fwd, Functor.map_map]
    · dsimp only; split_ifs
      · rfl
      · simp only [run_real S made _ s hp]
        simp [Inside.real, Functor.map_map]; rfl

theorem right_leaves (made lim) (q : Call free) (s : Right S) :
    Leaves (fun o => o.2.1.patch = s.1.patch ∧ o.2.1.table = s.1.table) (right S made lim q s) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tg, xs⟩ | ⟨j, r⟩ <;>
    simp only [right, live, pass, fwd]
  case cli.load.full =>
    refine .bind _ fun o => ?_
    split
    · exact .pure ⟨rfl, rfl⟩
    · split_ifs <;> first | exact .pure ⟨rfl, rfl⟩ | exact .map _ fun _ => ⟨rfl, rfl⟩
  all_goals
    repeat' split
    all_goals first | exact .pure ⟨rfl, rfl⟩ | exact .map _ fun _ => ⟨rfl, rfl⟩

theorem _root_.Sylvanite.Comp.Leaves.subst {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α : Type}
    {p : α → Prop} {c : Comp Q R α} (h : Leaves p c) (g : ∀ q, Comp Q' R' (R q)) :
    Leaves p (c.subst g) := by
  induction h with
  | pure a => exact .pure a
  | query _ ih => exact .bind _ ih
  | sample _ ih => exact .sample ih

theorem serve_step {τ} (g : ∀ q, τ → PMF (SumR (qrom R M).RE R q × τ)) (made lim)
    (Z : Env (qrom R M) free Leak α) (t u) :
    (serve (parties S ⊤) (Z.sim ((Inside.real S).step made lim) {}) t).run g u =
      ((fun o => ((o.1, o.2.1), o.2.2)) <$> serve (right S made lim) Z ({}, t)).run g u := by
  unfold serve
  erw [sim_sim, run_map, run_map]
  congr 1
  refine run_sim_congr g (fun s : Right S => s.1.patch = [] ∧ s.1.table = []) ?_ Z ⟨rfl, rfl⟩ u
  rintro (((J | q) | q) | q) ⟨s, t⟩ ⟨hp, ht⟩
  · exact ⟨fun _ => rfl, .map _ fun _ => ⟨hp, ht⟩⟩
  · refine ⟨fun u => ?_, .map _ fun _ => ⟨hp, ht⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, p, tb, _, _⟩ := s
    dsimp only at hp ht; subst hp ht
    have : (M.D.toList.filter ((Inside.real S).foreign (Inside.refs made))) = [] := by
      simp [Inside.real]
    simp only [Inside.step, this, readAll]
    erw [coin_bind, sim_sample, map_def, sample_bind, run_sample, run_pure, PMF.pure_bind]
    erw [overQuery_nil]
    rfl
  · refine ⟨fun u => ?_, .map _ fun _ => ⟨hp, ht⟩⟩
    simp only [Inside.step, run_real S made _ s hp]
    rfl
  · refine ⟨fun u => congrArg (·.run g u) (answer_right S made lim q (s, t) hp), ?_⟩
    have := (right_leaves S made lim q (s, t)).subst
      fun q => Comp.ask (Q := (qrom R M).E ⊕ Q) (R := SumR (qrom R M).RE R) (.inr q)
    rwa [hp, ht] at this

/-- What the comparison needs under a fixed function. -/
structure Laws (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk r) o
  repin : ∀ pk r l ck, Gives H (S.validate pk r) (l, some ck) →
    Gives H (S.validate pk (some (S.cref ck))) (l, some ck)

end Sylvanite.Final.Uc.Early
