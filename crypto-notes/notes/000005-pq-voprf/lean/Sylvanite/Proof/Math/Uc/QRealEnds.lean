import Sylvanite.Proof.Math.Uc.QRealDefs
import Sylvanite.Proof.Math.Final.ClientDev
import Sylvanite.Proof.Math.Final.Early
/-! The two ends of the middle world: it is the protocol, and its clients can be simulated. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ} {lim : ℕ∞} {α β γ τ St : Type}
  {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}

namespace Ends

/-- What alienAdv notes. -/
def alienNote : ∀ q : Call (fun _ : Q => False), q.Ans R Leak → List (Option Bytes) × Bool →
    List (Option Bytes) × Bool
  | .key _, r, s => (s.1 ++ [r.2.map Prod.snd], s.2)
  | .cli (.load _), r, s => (s.1, s.2 || r.2.any fun k => some k ∉ s.1)
  | _, _, s => s

variable {b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St))}
  {f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)}

abbrev Pair (S : Scheme Q R Leak) (St : Type) := S.Servers × Final.Clients S.CK St

variable (b f) in
noncomputable def aliens (lim : ℕ∞) (q : Call fun _ : Q => False) (s : (List (Option Bytes) × Bool) × Pair S St) :
    Comp Q R (q.Ans R Leak × (List (Option Bytes) × Bool) × Pair S St) :=
  (fun o => (o.1, alienNote q o.1 s.1, o.2)) <$> mixed S (b := b) (f := f) lim q s.2

structure Rel (s : Mid × Pair S St) (r : (List (Option Bytes) × Bool) × Pair S St) : Prop where
  st : s.2 = r.2
  refs : s.1.f.keys = r.1.1
  alien : s.1.m.alien = r.1.2
  keys : s.1.f.keys = r.2.1.keys.map (·.map fun k => S.ref k.1)
  held : s.1.f.held = r.2.2.keys.map (·.map S.cref)
  sess : s.1.f.sessions.map Option.isSome = r.2.2.sessions.map Option.isSome
  rej : s.1.f.rejected = r.2.2.rejected

variable (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ))

/-- The oracle under a fixed function. -/
noncomputable def fx (q : M.E ⊕ Q) (s : τ) : PMF (SumR M.RE R q × τ) := (M.at H e s).step q s

theorem run_hb (c : Comp Q R β) (k : β → M.Prog γ) (t : τ) :
    ((hon c : M.Prog β) >>= k).run (fx H e) t =
      (c.eval H).bind fun a => (k a).run (fx H e) t := by
  refine (run_bind (fx H e) (hon c : M.Prog β) k t).trans ?_
  rw [show (hon c : M.Prog β).run (fx H e) t = _ from at_hon H e t c t, PMF.bind_map]; rfl

variable {cl : ∀ q : Cli (List Bytes), Final.Clients S.CK St → Comp Q R (q.Ans Leak × Final.Clients S.CK St)}

/-- The program changes no state. -/
def Idle (c : M.Adv Both (BothR Leak) β) : Prop := ∀ (St : Type) cl (s : Pair S St),
  ∃ c' : Comp Q R β, serve (both S.servers cl) c s = hon ((·, s) <$> c')

theorem Idle.pure (a : β) : Idle (S := S) (M := M) (.pure a) := fun _ _ _ => ⟨.pure a, rfl⟩
theorem Idle.hon (c : Comp Q R β) : Idle (S := S) (M := M) (alone (hon c)) :=
  fun _ _ _ => ⟨c, by simp⟩
theorem Idle.bind {c : M.Adv Both (BothR Leak) β} {k : β → M.Adv Both (BothR Leak) γ}
    (h : Idle (S := S) c) (hk : ∀ a, Idle (S := S) (k a)) : Idle (S := S) (c >>= k) := fun St cl s => by
  obtain ⟨c', h⟩ := h St cl s
  choose k' hk using fun a => hk a St cl s
  exact ⟨c' >>= k', by simp [h, hk]⟩
theorem Idle.map {c : M.Adv Both (BothR Leak) β} (h : Idle (S := S) c) (g : β → γ) :
    Idle (S := S) (g <$> c) := h.bind fun _ => .pure _
theorem Idle.mapM {l : List β} {k : β → M.Adv Both (BothR Leak) γ} (h : ∀ a, Idle (S := S) (k a)) :
    Idle (S := S) (l.mapM k) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _

theorem idle_value (i t x) : Idle (S := S) (M := M) (toS (.value i t x)) := fun _ _ s => by
  simp only [toS, serve_call, both, servers, onKey]
  split
  · exact ⟨_, by rw [Functor.map_map]⟩
  · exact ⟨.pure _, rfl⟩

theorem idle_values (i t xs) : Idle (S := S) (M := M) (values i t xs) :=
  .mapM fun _ => Idle.map (idle_value _ _ _) _

variable {H e t₀}

theorem Idle.left {c : M.Adv Both (BothR Leak) β} (h : Idle (S := S) c) {δ} {Ψ : _ → δ → Prop}
    {k : β × Pair S St → M.Prog γ} {s t} {p : PMF δ}
    (hk : ∀ a, Lift Ψ 0 ((k (a, s)).run (fx H e) t) p) :
    Lift Ψ 0 ((serve (both S.servers cl) c s >>= k).run (fx H e) t) p := by
  obtain ⟨c', h⟩ := h St cl s
  rw [h, run_hb, eval_map, PMF.bind_map]
  exact Lift.bind_left fun a _ => hk a

theorem same {c : Comp Q R β} {δ} {Ψ : _ → δ × τ → Prop} {k : β → M.Prog γ} {k' : β → M.Prog δ} {t}
    (hk : ∀ a, May H c a → Lift Ψ 0 ((k a).run (fx H e) t) ((k' a).run (fx H e) t)) :
    Lift Ψ 0 (((hon c : M.Prog β) >>= k).run (fx H e) t)
      (((hon c : M.Prog β) >>= k').run (fx H e) t) := by
  rw [run_hb, run_hb]; exact Lift.bind_same _ hk

theorem touch_fold (l : List Bytes) (g : Bytes → Triple) (s : Mid) :
    (l.foldl (fun s x => s.touch (g x)) s).f = s.f ∧
      (l.foldl (fun s x => s.touch (g x)) s).m.alien = s.m.alien := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih => exact ih _

theorem sS (q) (s : Pair S St) : serve (M := M) (both S.servers cl) (toS q) s =
    hon (S.servers q s.1) >>= fun o => .pure (o.1, o.2, s.2) := by
  simp only [toS, serve_call, both, hon_map]; rfl
theorem sC (q) (s : Pair S St) : serve (M := M) (both S.servers cl) (toC q) s =
    hon (cl q s.2) >>= fun o => .pure (o.1, s.1, o.2) := by
  simp only [toC, serve_call, both, hon_map]; rfl

theorem viaS (q) {sv : S.Servers} {c : Final.Clients S.CK St} {δ} {Ψ : _ → δ × τ → Prop} {k : _ → M.Prog γ}
    {k' : _ → M.Prog δ} {t} (hk : ∀ a, May H (S.servers q sv) a → Lift Ψ 0
      ((k (a.1, a.2, c)).run (fx H e) t) ((k' a).run (fx H e) t)) :
    Lift Ψ 0 ((serve (both S.servers cl) (toS q) (sv, c) >>= k).run (fx H e) t)
      (((hon (S.servers q sv) : M.Prog _) >>= k').run (fx H e) t) := by
  rw [sS, bind_assoc']; exact same hk

theorem viaC (q) {sv : S.Servers} {c : Final.Clients S.CK St} {δ} {Ψ : _ → δ × τ → Prop} {k : _ → M.Prog γ}
    {k' : _ → M.Prog δ} {t} (hk : ∀ a, May H (cl q c) a → Lift Ψ 0
      ((k (a.1, sv, a.2)).run (fx H e) t) ((k' a).run (fx H e) t)) :
    Lift Ψ 0 ((serve (both S.servers cl) (toC q) (sv, c) >>= k).run (fx H e) t)
      (((hon (cl q c) : M.Prog _) >>= k').run (fx H e) t) := by
  rw [sC, bind_assoc']; exact same hk

theorem srv_key {src sv o} (h : May H (S.servers (.key src) sv) o) :
    o.2.keys.map (·.map fun k => S.ref k.1) =
      sv.keys.map (·.map fun k => S.ref k.1) ++ [o.1.2.map Prod.snd] := by
  simp only [May, servers, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨_ | sd, s⟩, h1, h⟩ := h <;> have := newSeed_keys h1
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; simp_all
  · simp only [eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨l, k⟩, -, h⟩ := h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    cases k <;> simp_all

theorem onKey_none {sv : S.Servers} {i} (h : sv.keys[i]?.join = none) (d : β) (c) :
    S.onKey sv i d c = .pure (d, sv) := by
  unfold onKey; split
  · simp_all
  · rfl

theorem cli_load {T : Scheme Q R Leak} {ld} {c : T.Clients} {o} (h : May H (T.clients ⊤ (.load ld) c) o) :
    o.2.keys.map (·.map T.cref) = c.keys.map (·.map T.cref) ++ [o.1.2] ∧ o.2.sessions = c.sessions ∧
      o.2.rejected = c.rejected := by
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩ <;> simp only [May, clients] at h
  · simp at h; obtain ⟨a, b, -, rfl⟩ := h; simp
  · split_ifs at h <;> simp at h
    · obtain ⟨a, b, -, rfl⟩ := h; simp
    · subst h; simp

theorem cli_start {T : Scheme Q R Leak} {k t xs} {c : T.Clients} {o}
    (h : May H (T.clients ⊤ (.start k t xs) c) o) :
    o.2.keys = c.keys ∧ o.2.sessions.map Option.isSome = c.sessions.map Option.isSome ++ [o.1.2.isSome] ∧
      o.2.rejected = c.rejected ∧ (c.keys[k]?.join = none → o.1.2 = none) := by
  simp only [May, clients] at h
  split at h <;> simp at h
  · obtain ⟨a, b, -, rfl⟩ := h; simp_all
  · subst h; simp

theorem cli_finish {T : Scheme Q R Leak} {j r} {c : T.Clients} {o} (hj : c.sessions[j]?.join ≠ none)
    (h : May H (T.clients ⊤ (.finish j r) c) o) :
    o.2.keys = c.keys ∧ o.2.sessions.map Option.isSome = (c.sessions.map Option.isSome).set j true ∧
      o.2.rejected = c.rejected + if o.1.2.isSome then 0 else 1 := by
  simp only [May, clients] at h
  split at h
  · simp at h; obtain ⟨a, b, _, -, rfl⟩ := h; simp
  · next n =>
    rcases e : c.sessions[j]? with _ | _ | ⟨a, st⟩
    exacts [by simp [e] at hj, by simp [e] at hj, (n _ _ e).elim]

abbrev Good {β} (o : (β × Mid × Pair S St) × τ) (o' : (β × (List (Option Bytes) × Bool) × Pair S St) × τ) :=
  o.1.1 = o'.1.1 ∧ Rel o.1.2 o'.1.2 ∧ o.2 = o'.2

theorem done {a : β} {s : Mid × Pair S St} {r} {t : τ} (h : Rel s r) : Lift Good 0
    ((Comp.pure (a, s) : M.Prog _).run (fx H e) t)
    ((Comp.pure (a, r) : M.Prog _).run (fx H e) t) := Lift.pure ⟨rfl, h, rfl⟩

variable (K b f lim H e) in
def Step (q : Call fun _ : Q => False) (s : Mid) (sv : S.Servers) (c : Final.Clients S.CK St) (t : τ) : Prop := Lift Good 0
    ((through (M := M) (mid K false lim)
      (fun q s => hon (both S.servers ((S.reclient St b f).clients ⊤) q s)) q (s, sv, c)).run
        (fx H e) t)
    ((hon (aliens b f lim q ((s.f.keys, s.m.alien), sv, c)) : M.Prog _).run (fx H e) t)

section
variable {s : Mid} {sv : S.Servers} {c : Final.Clients S.CK St} {t : τ}
  (h3 : s.f.keys = sv.keys.map (·.map fun k => S.ref k.1)) (h4 : s.f.held = c.keys.map (·.map S.cref))
  (h5 : s.f.sessions.map Option.isSome = c.sessions.map Option.isSome) (h6 : s.f.rejected = c.rejected)
include h3

theorem ky (i : ℕ) : s.f.keys[i]?.join = none → sv.keys[i]?.join = none := by
  rw [h3, List.getElem?_map]; rcases sv.keys[i]? with _ | _ | _ <;> simp

include h4 h5 h6
theorem step_key (src) : Step (M := M) K lim b f H e (.key src) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  simp only [serve_map, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  exact done ⟨rfl, rfl, rfl, (congrArg (· ++ [a.1.2.map Prod.snd]) h3).trans (srv_key ha).symm, h4, h5, h6⟩

theorem step_corrupt (i) : Step (M := M) K lim b f H e (.corrupt i) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  split_ifs with a
  · simp only [servers, onKey_none (ky h3 _ a)]; exact done base
  simp only [serve_map, serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  have st : a.2 = sv := onKey_state (by simpa only [May, servers] using ha)
  obtain ⟨a, _⟩ := a
  subst st
  exact done ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩

theorem step_upkeep (i) : Step (M := M) K lim b f H e (.upkeep i) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  split_ifs with a
  · simp only [servers, onKey_none (ky h3 _ a)]; exact done base
  simp only [serve_map, serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  have st : a.2 = sv := onKey_state (by simpa only [May, servers] using ha)
  obtain ⟨a, _⟩ := a
  subst st
  exact done ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩

theorem step_eval (i tg x) : Step (M := M) K lim b f H e (.eval i tg x) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  split_ifs with a
  · simp only [servers, onKey_none (ky h3 _ a)]; exact done base
  simp only [serve_map, serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  have st : a.2 = sv := onKey_state (by simpa only [May, servers] using ha)
  obtain ⟨a, _⟩ := a
  subst st
  rcases a with ⟨l, _ | a⟩
  · exact done base
  · refine done ?_
    dsimp only; split <;> (try split_ifs) <;> exact ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩

theorem step_value (i tg x) : Step (M := M) K lim b f H e (.value i tg x) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  split_ifs with a
  · simp only [servers, onKey_none (ky h3 _ a)]; exact done base
  simp only [serve_map, serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  have st : a.2 = sv := onKey_state (by simpa only [May, servers] using ha)
  obtain ⟨a, _⟩ := a
  subst st
  exact done ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩

theorem step_check (i tg x y) : Step (M := M) K lim b f H e (.check i tg x y) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  split_ifs with a
  · simp only [servers, onKey_none (ky h3 _ a)]; exact done base
  simp only [serve_map, serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaS _ fun a ha => ?_
  have st : a.2 = sv := onKey_state (by simpa only [May, servers] using ha)
  obtain ⟨a, _⟩ := a
  subst st
  exact done ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩

theorem step_load (ld) : Step (M := M) K lim b f H e (.cli (.load ld)) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  rw [show (S.reclient St b f).clients lim (.load ld) c = (S.reclient St b f).clients ⊤ (.load ld) c by
    cases ld <;> rfl]
  simp only [serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaC (.load ld) fun a ha => ?_
  obtain ⟨a1, a2, a3⟩ := cli_load ha
  have k : ∀ s' : Mid, s'.f.keys = s.f.keys → s'.f.held = s.f.held ++ [a.1.2] →
      s'.f.sessions = s.f.sessions → s'.f.rejected = s.f.rejected →
      Rel (s', sv, a.2) ((s.f.keys, s'.m.alien), sv, a.2) := fun s' e1 e2 e3 e4 =>
    ⟨rfl, e1, rfl, e1.trans h3, e2.trans ((congrArg (· ++ [a.1.2]) h4).trans a1.symm),
      (congrArg _ e3).trans (h5.trans (congrArg _ a2.symm)), e4.trans (h6.trans a3.symm)⟩
  split
  · simp only [serve_bind, bind_assoc']
    exact Idle.left (.hon _) fun d => done (k _ rfl rfl rfl rfl)
  · exact done (k _ rfl rfl rfl rfl)

theorem step_start (k tg xs) : Step (M := M) K lim b f H e (.cli (.start k tg xs)) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  have en : ∀ a, May H ((S.reclient St b f).clients ⊤ (.start k tg xs) c) a → ∀ s' : Mid,
      s'.f.keys = s.f.keys → s'.m.alien = s.m.alien → s'.f.held = s.f.held →
      s'.f.sessions = s.f.sessions ++
        [s.f.held[k]?.join.bind fun ref => a.1.2.map (⟨ref, tg, ·, xs, true⟩)] →
      s'.f.rejected = s.f.rejected → Rel (s', sv, a.2) ((s.f.keys, s.m.alien), sv, a.2) := by
    intro a ha s' e1 e2 e3 e4 e5
    obtain ⟨a1, a2, a3, a4⟩ := cli_start ha
    refine ⟨rfl, e1, e2, e1.trans h3, by simp only [e3, a1, h4], ?_, by simp only [e5, a3, h6]⟩
    simp only [e4, a2, List.map_append, h5, h4, List.getElem?_map]
    rcases e : c.keys[k]? with _ | _ | _ <;> simp_all
  have cl : (S.reclient St b f).clients lim (.start k tg xs) c =
    (S.reclient St b f).clients ⊤ (.start k tg xs) c := rfl
  rw [cl]
  split
  swap
  by_cases ok : (!K.okLens (xs.map List.length)) = true
  rotate_left
  rw [if_neg ok]
  rotate_right
  rw [if_pos ok]
  rotate_left
  · simp only [serve_bind, serve_map, serve_coin, hon_map]
    simp only [map_def, bind_assoc', pure_bind', coin_bind, run_sample]
    refine Lift.bind_left fun xs' _ => ?_
    refine viaC (.start k tg xs) fun a ha => ?_
    obtain ⟨⟨l, _ | req⟩, c'⟩ := a
    · exact done (en _ ha _ rfl rfl rfl rfl rfl)
    · simp only [serve_bind, bind_assoc']
      exact Idle.left (idle_values _ _ _) fun _ => done (en _ ha _ rfl rfl rfl rfl rfl)
  all_goals
    simp only [serve_map, hon_map]
    simp only [map_def, bind_assoc', pure_bind']
    refine viaC (.start k tg xs) fun a ha => ?_
    exact done (en _ ha _ rfl rfl rfl rfl rfl)

theorem step_finish (j resp) : Step (M := M) K lim b f H e (.cli (.finish j resp)) s sv c t := by
  unfold Step
  rw [through_serve]
  have base : Rel (s, sv, c) ((s.f.keys, s.m.alien), sv, c) := ⟨rfl, rfl, rfl, h3, h4, h5, h6⟩
  simp only [mid, aliens, mixed, alienNote, Bool.false_eq_true, if_false]
  have hj : (s.f.sessions[j]?.join).isSome = (c.sessions[j]?.join).isSome := by
    have := congrArg (·[j]?) h5
    simp only [List.getElem?_map] at this
    rcases e1 : s.f.sessions[j]? with _ | _ | _ <;> rcases e2 : c.sessions[j]? with _ | _ | _ <;> simp_all
  split
  · next n =>
    rcases e2 : c.sessions[j]? with _ | _ | _ <;> simp only [n, e2] at hj <;> simp only [clients, e2]
    exacts [done base, done base, by simp at hj]
  next ss n =>
  have nn : c.sessions[j]?.join ≠ none := fun x => by simp [n, x] at hj
  split_ifs with a
  · have : (S.reclient St b f).clients lim (.finish j resp) c = .pure (([], none), c) := by
      simp only [clients, ← h6, if_pos a]; split <;> rfl
    rw [this]; exact done base
  have : (S.reclient St b f).clients lim (.finish j resp) c =
      (S.reclient St b f).clients ⊤ (.finish j resp) c := by
    simp only [clients, ← h6, if_neg a]; simp
  rw [this]
  simp only [serve_bind, hon_map]
  simp only [map_def, bind_assoc', pure_bind']
  refine viaC _ fun o ho => ?_
  obtain ⟨a1, a2, a3⟩ := cli_finish nn ho
  have en : ∀ s' : Mid, s'.f.keys = s.f.keys → s'.m.alien = s.m.alien → s'.f.held = s.f.held →
      s'.f.sessions = s.f.sessions.set j (some { ss with isOpen := false }) →
      s'.f.rejected = s.f.rejected + (if o.1.2.isSome then 0 else 1) →
      Rel (s', sv, o.2) ((s.f.keys, s.m.alien), sv, o.2) := fun s' e1 e2 e3 e4 e5 =>
    ⟨rfl, e1, e2, e1.trans h3, by simp only [e3, a1, h4], by simp only [e4, a2, List.map_set, h5]; rfl,
      by simp only [e5, a3, h6]⟩
  obtain ⟨⟨l, _ | ys⟩, c'⟩ := o <;> rcases s.sessions.lookup j with _ | w
  iterate 3 exact done (en _ rfl rfl rfl rfl rfl)
  dsimp only
  split <;> simp only [serve_bind, bind_assoc', pure_def, pure_bind'] <;>
    refine Idle.left (idle_values _ _ _) fun _ => done (en _ ?_ ?_ ?_ ?_ ?_) <;>
    simp only [touch_fold] <;> rfl
end

theorem step (q) {s r} (t : τ) (h : Rel s r) : Lift Good 0
    ((through (M := M) (mid K false lim)
      (fun q s => hon (both S.servers ((S.reclient St b f).clients ⊤) q s)) q s).run (fx H e) t)
    ((hon (aliens b f lim q r) : M.Prog _).run (fx H e) t) := by
  obtain ⟨s, sv, c⟩ := s
  obtain ⟨⟨refs, fl⟩, _⟩ := r
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  · exact h.elim
  · exact step_key h3 h4 h5 h6 _
  · exact step_corrupt h3 h4 h5 h6 _
  · exact step_upkeep h3 h4 h5 h6 _
  · exact step_eval h3 h4 h5 h6 _ _ _
  · exact step_value h3 h4 h5 h6 _ _ _
  · exact step_check h3 h4 h5 h6 _ _ _ _
  · exact step_load h3 h4 h5 h6 _
  · exact step_start h3 h4 h5 h6 _ _ _
  · exact step_finish h3 h4 h5 h6 _ _

omit [Fintype O] [Nonempty O] in
theorem drive_at (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) {G σ} {RG : G → Type}
    (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    drive (M := M) g A s = drive (M := M.at H e t) g A s := by
  unfold drive; congr 1; funext q s; cases q <;> rfl

variable (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)
include h

theorem mid_noted : Lift (fun o o' => o.1.1 = o'.1 ∧ o.1.2.m.alien = o'.2.1.2 ∧ o.2 = o'.2.2) 0
    (midRun K ((S.reclient St b f).clients ⊤) false lim Z)
    (M.run (serve (aliens b f lim) Z (([], false), {}, {}))) := by
  unfold midRun
  rw [midAdv, serve_wrap, serve_eq_drive, run_map']
  refine Lift.map_left (h.avg.lift fun H _ τ e t => ?_)
  rw [drive_at H e t, drive_at H e t]
  refine run_lift_of (M := M.at H e t) fun t' => ?_
  refine (drive_lift (M := M.at H e t) Rel (fun q s s' t h => ?_) Z ?_ t').mono
    (fun _ _ x => ⟨x.1, x.2.1.alien, x.2.1.st⟩) le_rfl
  · exact step (M := M) (H := H) (e := e) q t h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit h [Fintype O] [Nonempty O] in
theorem noted_mixed (n) (s) : (fun o => (o.1, o.2.2)) <$> serve (aliens b f lim) Z (n, s) =
    serve (mixed S (b := b) (f := f) lim) Z s := by
  rw [serve_eq_drive, serve_eq_drive]
  exact (Cl.drive_map_state Prod.snd (fun q s => by simp [aliens]) Z (n, s)).symm

/-! ### Costs -/

omit h in
theorem cost_mid {w : (M.E ⊕ Q) ⊕ Both → ℕ} {a cv cs : ℕ} (ha : ∀ q, w (.inl (.inr q)) = a)
    (hag : ∀ pk t r x, (K.again pk t r x).QBound cEval) (hsh : ∀ pk, (S.shorten pk).QBound cLoad)
    (hv : ∀ i t x, w (.inr (.inl (.value i t x))) ≤ cv) (hk : ∀ i t x y, w (.inr (.inl (.check i t x y))) ≤ cv)
    (hs : ∀ k t x, w (.inr (.inr (.start k t x))) ≤ cs) {c : ℕ} (q : Call fun _ : Q => False)
    (hc : match q with
      | .hash .. => True
      | .key src => w (.inr (.inl (.key src))) ≤ c
      | .corrupt i => w (.inr (.inl (.corrupt i))) ≤ c
      | .upkeep i => w (.inr (.inl (.upkeep i))) ≤ c
      | .eval i t r => w (.inr (.inl (.eval i t r))) ≤ c ∧ a * cEval ≤ c
      | .value .. => cv ≤ c
      | .check .. => cv ≤ c
      | .cli (.load l) => w (.inr (.inr (.load l))) + a * cLoad ≤ c
      | .cli (.start ..) => cs + S.nOut * cv ≤ c
      | .cli (.finish j r) => w (.inr (.inr (.finish j r))) + (S.nOut * cv + S.nOut * cv) ≤ c)
    (dec : Bool) (s : Mid) : (mid (M := M) K dec lim q s).Cost w c := by
  have hon' : ∀ {β} {p : Comp Q R β} {n}, p.QBound n →
      (alone (hon p) : M.Adv Both (BothR Leak) β).Cost w (a * n) := fun hp =>
    Cost.subst (w := fun q => w (.inl q)) (fun q => Cost.ask _)
      (Cost.subst (fun q => (Cost.ask _).mono (by simp [ha])) (Cost.smul a hp))
  have vals : ∀ i t xs, (values (M := M) (Leak := Leak) i t (List.take S.nOut xs)).Cost w (S.nOut * cv) :=
    fun _ _ _ => (cost_mapM (n := cv) (fun _ => Cost.map ((Cost.ask _).mono (hv ..)) _) _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le ..))
  have chk : ∀ e ys, (checks (M := M) (Leak := Leak) S.nOut e ys).Cost w (S.nOut * cv) :=
    fun _ _ => Cost.map ((cost_mapM (n := cv) (fun _ => Cost.map ((Cost.ask _).mono (hk ..)) _) _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le ..))) _
  have st : ∀ k t x, (toC (M := M) (Leak := Leak) (.start k t x)).Cost w cs :=
    fun _ _ _ => (Cost.ask _).mono (hs ..)
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (l | _ | _) <;> simp only [mid] at hc ⊢
  · exact h.elim
  · exact Cost.map ((Cost.ask _).mono hc) _
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono hc) _]
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono hc) _]
  · split; · exact .pure ..
    split
    · exact (Cost.map ((hon' (hag ..)).mono hc.2) _).bind (m := 0) fun r => by split <;> exact .pure ..
    · exact ((Cost.ask _).mono hc.1).bind (m := 0) fun r => by split <;> exact .pure ..
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono ((hv ..).trans hc)) _]
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono ((hk ..).trans hc)) _]
  · refine ((Cost.ask _).bind (m := a * cLoad) fun r => ?_).mono hc
    split
    · refine (hon' ?_).bind (m := 0) fun _ => .pure ..
      cases l; exacts [.pure .., (hsh _).map _]
    · exact .pure ..
  · split; · exact Cost.map ((st ..).mono (le_self_add.trans hc)) _
    split; · exact Cost.map ((st ..).mono (le_self_add.trans hc)) _
    rw [bind_map_left]
    refine ((Cost.coin _ 0).bind fun _ => (st ..).bind (m := S.nOut * cv) fun r => ?_).mono
      (by simpa using hc)
    split
    · exact (vals ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  · split; · exact .pure ..
    split; · exact .pure ..
    refine ((Cost.ask _).bind (m := S.nOut * cv + S.nOut * cv) fun r => ?_).mono hc
    split
    · exact .pure ..
    · exact .pure ..
    have one := fun i t xs (k : _ → _ × Mid) =>
      ((vals i t xs).bind (m := 0) fun v => Cost.pure (k v : (List Leak × Option (List Bytes)) × Mid) 0).mono
        (show _ ≤ S.nOut * cv + S.nOut * cv by omega)
    split
    · exact one ..
    · split
      · exact (chk ..).bind fun _ => (vals ..).bind (m := 0) fun _ => .pure ..
      · exact one ..

omit h [Fintype O] [Nonempty O] in
theorem cost_off {X : Type} {RX : X → Type} {c : Comp X RX β} {w v : X → ℕ} {n}
    (h₁ : c.Cost w n) (h₀ : c.Cost v 0) {X' : Type} {RX' : X' → Type} {σ} {g : ∀ x, σ → Comp X' RX' (RX x × σ)}
    {w' : X' → ℕ} (hg : ∀ x s, v x = 0 → (g x s).Cost w' (w x)) (s) : (c.sim g s).Cost w' n := by
  induction h₁ generalizing s with
  | pure a n => exact .pure ..
  | query q k n _ ih =>
    obtain ⟨e, hk⟩ := h₀.of_query
    exact (hg q s (by omega)).bind fun o => ih _ ((hk _).mono (by omega)) _
  | sample p k n _ ih => exact .sample _ _ _ fun x => ih x (h₀.of_sample x) s

theorem mid_bound (hZ : Bound Z qH u qU qE qV qL qS qF) (dec : Bool) :
    EnvBound (Prod.fst <$> absorb S.servers (midAdv K dec lim Z) {})
      (tMid S.nOut cKey cLoad cEval cVal qH u qU qE qV qL qS qF) qL qS qF := by
  have cl : ∀ {w : Cli (List Bytes) → ℕ} {v n} (cs), (∀ k t x, w (.start k t x) = cs) →
      (∀ q, v (.cli q) = w q) → Calls Z v n →
      Calls (Prod.fst <$> absorb S.servers (midAdv K dec lim Z) {}) w n := fun cs e e' hw => by
    refine (absorb_calls _ (Calls.wrap (fun q s => ?_) hw _) _).map _
    refine cost_mid (a := 0) (cv := 0) (cs := cs) (fun _ => rfl) h.again h.costs.shorten (by simp) (by simp)
      (by simp [e]) q ?_ dec s
    rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp [e, e']
  refine ⟨Cost.map ?_ _, cl 0 (fun _ _ _ => rfl) (fun _ => rfl) hZ.load,
    cl 1 (fun _ _ _ => rfl) (fun _ => rfl) hZ.start,
    cl 0 (fun _ _ _ => rfl) (fun _ => rfl) hZ.finish⟩
  have h₀ : Calls (midAdv K dec lim Z) (Sum.elim (fun q => q.wSession + q.wFinish) fun _ => 0) 0 := by
    refine Calls.wrap (fun q s => ?_) (Calls.zero Z) _
    refine cost_mid (a := 0) (cv := 0) (cs := 0) (fun _ => rfl) h.again h.costs.shorten (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl) (by simp) q ?_ dec s
    rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp [Srv.wSession, Srv.wFinish]
  have h₁ : (midAdv K dec lim Z).Cost (Sum.elim (Sum.elim M.cost fun _ => 1)
      (Sum.elim (wServe cKey cEval cVal) fun _ => 0))
      (tMid S.nOut cKey cLoad cEval cVal qH u qU qE qV qL qS qF) := by
    have := (hZ.hash.add ((((hZ.key.smul (cKey + 1)).add (hZ.upkeep.smul cKey)).add
      (hZ.eval.smul cEval)).add (hZ.value.smul cVal))).add (((hZ.load.smul cLoad).add
      (hZ.start.smul (S.nOut * cVal))).add (hZ.finish.smul (2 * S.nOut * cVal)))
    rw [midAdv, wrap_eq]
    refine (Cost.sim ?_ this _).mono (le_of_eq (by unfold tMid; ring))
    rintro (q | q) s
    · exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
    refine cost_mid (a := 1) (cv := cVal) (cs := 0) (fun _ => rfl) h.again h.costs.shorten ?_ ?_ (by simp)
      q ?_ dec s
    iterate 2 simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck]
    rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;>
      simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck,
        Cli.wLoad, Cli.wStart, Cli.wFinish] <;> nlinarith
  rw [absorb, wrap_eq]
  refine cost_off h₁ h₀ ?_ _
  rintro (q | q | q) s e
  · exact Cost.map (Cost.ask ..) _
  · simp only [Sum.elim_inr, Sum.elim_inl] at e
    exact Hashes.hon (cost_servers h.costs q _ (by omega) (by omega))
  · exact (Hashes.call _).map _

end Ends
open Ends
variable (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)
include h

theorem real_mid (E : α → Prop) : Pr (real S lim Z) E ≤
    Pr (midRun K (S.clients ⊤) false lim Z) (fun o => E o.1.1 ∧ o.1.2.m.alien = false) +
      alienAdv S lim Z := by
  have l := (mid_noted (b := S.blind) (f := S.finalize) (lim := lim) (Z := Z) h).symm.pr_le
    (E := fun o => E o.1 ∧ o.2.1.2 = false) (E' := fun o => E o.1.1 ∧ o.1.2.m.alien = false)
    fun a b x y => ⟨x.1 ▸ y.1, x.2.1 ▸ y.2⟩
  have a : alienAdv S lim Z = Pr (M.run (serve (aliens S.blind S.finalize lim) Z (([], false), {}, {})))
      (fun o => o.2.1.2 = true) := by
    rw [alienAdv, ← pr_true_eq]
    erw [real_mixed S (b := S.blind) (f := S.finalize), serve_map,
      serve_wrap_of _ _ (aliens S.blind S.finalize lim)]
    · simp only [Functor.map_map, run_map', Privacy.Pr_map]
    · rintro (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) s
      · exact h.elim
      all_goals simp [aliens, alienNote]
  erw [real_mixed S (b := S.blind) (f := S.finalize), ← noted_mixed ([], false)]
  rw [a, Functor.map_map, run_map', Privacy.Pr_map]
  refine le_trans ?_ (add_le_add (l.trans_eq (add_zero _)) le_rfl)
  exact (Privacy.Pr_mono _ fun o _ x => by cases o.2.1.2 <;> simp [x]).trans (Privacy.Pr_or ..)

theorem dev_le : Pr (dummyRun K C lim Z) (fun o => Dev o.2.2) ≤ altAdv S C lim Z := by
  have l := (mid_noted (S := S) (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize) (lim := lim) (Z := Z) h).pr_le (E := fun o => Dev o.2.2) (E' := fun o => Dev o.2.2.2)
    fun a b x y => x.2.2 ▸ y
  refine (l.trans_eq (add_zero _)).trans_eq ?_
  unfold altAdv devAdv
  erw [serve_asClientEnv S (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize), ← noted_mixed ([], false)]
  erw [Functor.map_map, run_map', Privacy.Pr_map]; rfl

omit h in
theorem midRun_fst {b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St))}
    {f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)} (dec : Bool) :
    (midRun K ((S.reclient St b f).clients ⊤) dec lim Z).map Prod.fst =
      (S.reclient St b f).withClients ⊤ (Prod.fst <$> absorb S.servers (midAdv K dec lim Z) {}) := by
  rw [withClients, serve_map, serve_absorb, Functor.map_map, Functor.map_map, run_map']; rfl

theorem mid_marked : (midRun K ((S.simulated C false).clients ⊤) false lim Z).map Prod.fst =
    (dummyRun K C lim Z).map Prod.fst := by
  refine (midRun_fst (S := S) (b := (S.simulated C false).blind) (f := (S.simulated C false).finalize) false).trans
    (Eq.trans ?_ (midRun_fst (S := S) (b := (S.simulated C.marked false).blind)
      (f := (S.simulated C.marked false).finalize) false).symm)
  symm
  refine Cl.map_eq h.avg (fun _ s s' => s' = S.unmark C s) (fun H _ q s _ e => e ▸ ?_) _
    (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
  refine (S.client_step (S.simulated C.marked false).blind (S.simulated C.marked false).finalize
    (S.simulated C false).blind (S.simulated C false).finalize (fun o => (o.1, o.2.1))
    (fun _ => False) H ⊤ ?_ ?_ q s).mono (fun _ _ x => x.resolve_left (by simp)) le_rfl
  · intro k t x
    simp only [simulated, ClientSim.marked, Functor.map_map]
    congr 1; funext o; rcases o with ⟨l, _ | o⟩ <;> rfl
  · rintro ⟨b, st, fl⟩ r
    simp only [simulated, ClientSim.marked, bind_map_left, eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l, _ | d⟩, st'⟩ -
    · exact Lift.pure (.inr ⟨rfl, rfl⟩)
    · simp only [eval_bind]
      exact Lift.bind_same _ fun _ _ => Lift.pure (.inr ⟨rfl, rfl⟩)

end Sylvanite.Final.Uc.Wrap
