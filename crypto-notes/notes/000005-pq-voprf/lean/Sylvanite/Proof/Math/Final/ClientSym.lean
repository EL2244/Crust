import Sylvanite.Spec.Lemmas.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.ClientDefs
/-! In the world of simulated clients with one key per reference, the challenge bit is hidden. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {S : Scheme Q R Leak} (X : S.ClientSim)

theorem HonestLaws.sim {reply again H} (h : S.HonestLaws X reply again H) : SimLaws X H :=
  ⟨h.names.det, h.devs, h.once⟩

abbrev Info (S : Scheme Q R Leak) := S.CK × Bytes × List Bytes
abbrev SimCanon := Canon S.CK (Info S × X.St)

open Classical in
/-- The value of `X.fn` under `H`. -/
noncomputable def fnAt (H : ∀ q, R q) (ck : S.CK) (d : X.Dev) (t x : Bytes) : Bytes :=
  if h : ∃ y, Gives H (X.fn ck d t x) y then h.choose.getD [] else []

/-- The exact outputs of a session. -/
noncomputable def exactOut (H : ∀ q, R q) (a : Info S) : List Bytes :=
  a.2.2.map (fnAt X H a.1 X.one a.2.1)

variable {X} {H : ∀ q, R q} (hX : SimLaws X H) {e : Bool} {lim : ℕ∞}

noncomputable def simOuts (X : S.ClientSim) (H : ∀ q, R q) (e : Bool) (a : Info S)
    (d : List X.Dev) : List Bytes :=
  (a.2.2.zip d).map fun xd => fnAt X H a.1 (if e then X.one else xd.2) a.2.1 xd.1

theorem simOuts_exact {a : Info S} {d : List X.Dev} (h : d.length = a.2.2.length) :
    simOuts X H true a d = exactOut X H a := by
  have : (a.2.2.zip d).map Prod.fst = a.2.2 := List.map_fst_zip h.ge
  rw [exactOut]; conv_rhs => rw [← this, List.map_map]
  rfl

theorem eval_mapM {ι β : Type} {c : ι → Comp Q R β} {v : ι → β} (h : ∀ i, Gives H (c i) (v i))
    (l : List ι) : Gives H (l.mapM c) (l.map v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mapM_cons]
    simp only [Gives, eval_bind, h i, ih, PMF.pure_bind, pure_def, eval_pure, List.map_cons]

def simBl (X : S.ClientSim) (ck : S.CK) (t : Bytes) (xs : List Bytes) :
    Comp Q R (Leak × Option (Bytes × Info S × X.St)) := (S.simulated X true).blind ck t xs
def simFin (X : S.ClientSim) (e : Bool) (st : Info S × X.St) (r : Bytes) :
    Comp Q R ((Leak × Option (List Bytes)) × Info S × X.St) := (S.simulated X e).finalize st r

theorem eval_simBl (ck : S.CK) (t xs) : (simBl X ck t xs).eval H =
    ((X.start ck t (xs.map List.length)).eval H).map
      (Prod.map id (Option.map fun o => (o.1, (ck, t, xs), o.2))) := eval_map ..

include hX in
theorem eval_finalize (a : Info S) (st : X.St) (r : Bytes) :
    (simFin X e (a, st) r).eval H = ((X.finish st r).eval H).map fun o =>
      ((o.1.1, o.1.2.map (simOuts X H e a)), a, o.2) := by
  simp only [simFin, simulated, eval_bind]
  congr; funext ⟨⟨l, d⟩, st⟩
  cases d with
  | none => rfl
  | some d =>
    have := eval_mapM (H := H) (c := fun xd : Bytes × X.Dev =>
      (·.getD []) <$> X.fn a.1 (if e then X.one else xd.2) a.2.1 xd.1)
      (v := fun xd => fnAt X H a.1 (if e then X.one else xd.2) a.2.1 xd.1) (fun xd => by
        have h := hX.det a.1 (if e then X.one else xd.2) a.2.1 xd.1
        rw [Gives, eval_map, h.choose_spec, PMF.pure_map, fnAt, dif_pos h]) (a.2.2.zip d)
    simp only [eval_bind]
    rw [this, PMF.pure_bind]; rfl

/-- The key, tag and inputs of session `j`. -/
def info (s : SimCanon X) (j : ℕ) : Option (Info S) := (s.sessions[j]?.bind id).map (·.2.1)

/-- An accepted response has `n` deviations. -/
def XFine (H : ∀ q, R q) (n : ℕ) (st : X.St) : Prop :=
  ∀ resp l d st', May H (X.finish st resp) ((l, some d), st') → d.length = n

def AllFine (H : ∀ q, R q) (s : SimCanon X) : Prop :=
  ∀ x, some x ∈ s.sessions → XFine H x.2.1.2.2.length x.2.2

/-- The two worlds have the same references, key table, count of rejections and simulator state in each session;
the key, tag and inputs of a session may differ. In both, an accepted response has one deviation per input. -/
structure Twin (H : ∀ q, R q) (s s' : SimCanon X) : Prop where
  refs : s.refs = s'.refs
  tbl : s.tbl = s'.tbl
  rej : s.rejected = s'.rejected
  xs : s.sessions.map (Option.map (·.2.2)) = s'.sessions.map (Option.map (·.2.2))
  fine : AllFine H s
  fine' : AllFine H s'

theorem Twin.len {s s' : SimCanon X} (h : Twin H s s') : s.sessions.length = s'.sessions.length := by
  simpa using congrArg List.length h.xs

theorem Twin.key {s s' : SimCanon X} (h : Twin H s s') {k k'}
    (e : s.refs.getD k none = s.refs.getD k' none) : s.key k = s'.key k' := by
  rw [Canon.key, Canon.key, ← h.refs, ← h.tbl, e]

abbrev simCanon (X : S.ClientSim) (e : Bool) (lim : ℕ∞) (q : Cli (List Bytes)) (s : SimCanon X) :
    Comp Q R (q.Ans Leak × SimCanon X) := (S.client (simBl X) (simFin X e)).canon lim q s

theorem withCanon_sim (A : Env M Leak α) : (S.simulated X e).withCanon lim A =
    M.run (Prod.fst <$> serve (simCanon X e lim) A {}) := rfl

/-- The output and the simulator's final states. -/
noncomputable def canonSt (X : S.ClientSim) (e : Bool) (lim : ℕ∞) (A : Env M Leak α) :
    PMF (α × List (Option X.St)) :=
  M.run ((fun o => (o.1, o.2.sessions.map (Option.map (·.2.2)))) <$>
    serve ((S.simulated X e).canon lim) A {})

def xsOf (s : SimCanon X) : List (Option X.St) := s.sessions.map (Option.map (·.2.2))

theorem canonSt_sim (A : Env M Leak α) : canonSt X e lim A =
    M.run ((fun o => (o.1, xsOf o.2)) <$> serve (simCanon X e lim) A {}) := rfl

theorem twin_load (l : Load) {s s' : SimCanon X} (h : Twin H s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ Twin H o.2 o'.2 ∧ o.2.refs = s.refs ++ [o.1.2] ∧
      o.2.sessions = s.sessions ∧ o'.2.sessions = s'.sessions) 0
      ((simCanon X e lim (.load l) s).eval H) ((simCanon X e lim (.load l) s').eval H) := by
  obtain ⟨a, b, c, d, f, f'⟩ := h
  cases l with
  | full pk r =>
    simp only [simCanon, canon, eval_map]
    exact Lift.of_map _ _ _ fun o _ => ⟨rfl, ⟨by simp [a], by simp [b], c, d, f, f'⟩, rfl, rfl, rfl⟩
  | short sh r =>
    simp only [simCanon, canon, ← b]
    split_ifs
    · simp only [eval_map]
      exact Lift.of_map _ _ _ fun o _ => ⟨rfl, ⟨by simp [a], rfl, c, d, f, f'⟩, rfl, rfl, rfl⟩
    · exact Lift.pure ⟨rfl, ⟨by simp [a], rfl, c, d, f, f'⟩, rfl, rfl, rfl⟩

/-- One session was added, on key `k`, tag `t` and inputs `xs`. -/
def Started (s : SimCanon X) (k : ℕ) (t : Bytes) (xs : List Bytes) (n : SimCanon X) : Prop :=
  n.refs = s.refs ∧ n.tbl = s.tbl ∧ ∃ u, n.sessions = s.sessions ++ [u] ∧
    ∀ x, u = some x → s.key k = some x.2.1.1 ∧ x.2.1.2 = (t, xs)

theorem AllFine.snoc {s n : SimCanon X} (h : AllFine H s) {u} (e : n.sessions = s.sessions ++ [u])
    (hu : ∀ x, u = some x → XFine H x.2.1.2.2.length x.2.2) : AllFine H n := by
  intro x hx
  rw [e, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (h x) fun e => hu x e.symm

include hX in
theorem twin_start {k k' t xs xs'} {s s' : SimCanon X} (h : Twin H s s') (hk : s.key k = s'.key k')
    (hl : SameLengths xs xs') :
    Lift (fun o o' => o.1 = o'.1 ∧ Twin H o.2 o'.2 ∧ Started s k t xs o.2 ∧ Started s' k' t xs' o'.2) 0
      ((simCanon X e lim (.start k t xs) s).eval H)
      ((simCanon X e lim (.start k' t xs') s').eval H) := by
  obtain ⟨a, b, c, d, f, f'⟩ := h
  simp only [simCanon, canon]
  rw [← hk]
  cases e1 : s.key k with
  | none =>
    exact Lift.pure ⟨rfl, ⟨a, b, c, by simp [d], f.snoc rfl (by simp), f'.snoc rfl (by simp)⟩,
      ⟨rfl, rfl, _, rfl, by simp⟩, ⟨rfl, rfl, _, rfl, by simp⟩⟩
  | some ck =>
    simp only [eval_simBl, eval_map, PMF.map_comp]
    rw [← show xs.map List.length = xs'.map List.length from hl]
    refine Lift.of_map _ _ _ ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩ ho
    · exact ⟨rfl, ⟨a, b, c, by simp [d], f.snoc rfl (by simp), f'.snoc rfl (by simp)⟩,
        ⟨rfl, rfl, _, rfl, by simp⟩, ⟨rfl, rfl, _, rfl, by simp⟩⟩
    · have g := hX.devs ck t _ l req st ho
      have l2 : xs'.length = xs.length := by simpa using (congrArg List.length hl).symm
      refine ⟨rfl, ⟨a, b, c, by simp [d], f.snoc rfl ?_, f'.snoc rfl ?_⟩,
        ⟨rfl, rfl, _, rfl, ?_⟩, ⟨rfl, rfl, _, rfl, ?_⟩⟩ <;> rintro x ⟨rfl⟩
      · intro r l d s m; simpa using g r l d s m
      · intro r l d s m; simpa [l2] using g r l d s m
      · exact ⟨e1, rfl⟩
      · exact ⟨hk ▸ e1, rfl⟩

/-- Session `j` was finished with result `y`. -/
def Finished (H : ∀ q, R q) (e : Bool) (s : SimCanon X) (j : ℕ) (y : Option (List Bytes))
    (n : SimCanon X) : Prop :=
  n.refs = s.refs ∧ n.tbl = s.tbl ∧ n.sessions.length = s.sessions.length ∧
    (∀ i, info n i = info s i) ∧
    ∀ v, y = some v → ∃ a, info s j = some a ∧ (e = true → v = exactOut X H a)

theorem Finished.refl (s : SimCanon X) (j) : Finished H e s j none s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, by simp⟩

include hX in
theorem finished_set {s : SimCanon X} (f : AllFine H s) {j r a i st o}
    (hj : s.sessions[j]? = some (some (a, i, st))) (ho : May H (X.finish st r) o) (n : ℕ) :
    let s₁ : SimCanon X := { s with sessions := s.sessions.set j (some (a, i, o.2)), rejected := n }
    AllFine H s₁ ∧ Finished H e s j (o.1.2.map (simOuts X H e i)) s₁ := by
  refine ⟨fun x hx => ?_, rfl, rfl, by simp, fun k => ?_, fun v hv => ⟨i, by simp [info, hj], ?_⟩⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact f x hx
    · cases hx
      intro r' l d s' m
      cases hX.once st r o.1 o.2 ho r' _ s' m
  · simp only [info, List.getElem?_set]
    split_ifs with c c'
    · subst c; simp [hj]
    · subst c; rw [List.getElem?_eq_none (by omega)]
    · rfl
  · rintro rfl
    obtain ⟨⟨l, _ | d⟩, st'⟩ := o
    · cases hv
    · cases hv
      exact simOuts_exact (f _ (List.mem_of_getElem? hj) r l d st' ho)

include hX in
theorem twin_finish (j r) {s s' : SimCanon X} (h : Twin H s s') :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2.isSome = o'.1.2.isSome ∧ Twin H o.2 o'.2 ∧
      Finished H e s j o.1.2 o.2 ∧ Finished H e s' j o'.1.2 o'.2) 0
      ((simCanon X e lim (.finish j r) s).eval H) ((simCanon X e lim (.finish j r) s').eval H) := by
  have hj := congrArg (·[j]?) h.xs
  simp only [List.getElem?_map] at hj
  have stop : Lift (fun o o' : (List Leak × Option (List Bytes)) × SimCanon X =>
      o.1.1 = o'.1.1 ∧ o.1.2.isSome = o'.1.2.isSome ∧ Twin H o.2 o'.2 ∧
      Finished H e s j o.1.2 o.2 ∧ Finished H e s' j o'.1.2 o'.2) 0
      (PMF.pure (([], none), s)) (PMF.pure (([], none), s')) :=
    Lift.pure ⟨rfl, rfl, h, .refl .., .refl ..⟩
  simp only [simCanon, canon]
  rcases e1 : s.sessions[j]? with _ | _ | ⟨a, i, st⟩ <;>
    rcases e2 : s'.sessions[j]? with _ | _ | ⟨a', i', st'⟩ <;> rw [e1, e2] at hj <;>
    simp only [Option.map, reduceCtorEq, Option.some.injEq] at hj
  · exact stop
  · exact stop
  · subst hj
    simp only [← h.rej]
    split_ifs
    · exact stop
    · simp only [eval_map]
      rw [eval_finalize hX, eval_finalize hX, PMF.map_comp, PMF.map_comp]
      refine Lift.of_map _ _ _ fun o ho => ?_
      have p := finished_set hX (e := e) h.fine e1 ho
      have p' := finished_set hX (e := e) h.fine' e2 ho
      exact ⟨rfl, by simp, ⟨h.refs, h.tbl, by simp, by simp [List.map_set, h.xs], (p _).1, (p' _).1⟩,
        (p _).2, (p' _).2⟩

theorem Twin.init : Twin (X := X) H {} {} :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Info of the sessions after one more was started. -/
theorem Started.info {s n : SimCanon X} {k t xs} (h : Started s k t xs n) :
    n.sessions.length = s.sessions.length + 1 ∧ (∀ j, j ≠ s.sessions.length → info n j = info s j) ∧
    ∀ a, info n s.sessions.length = some a → s.key k = some a.1 ∧ a.2 = (t, xs) := by
  obtain ⟨-, -, u, e, hu⟩ := h
  refine ⟨by simp [e], fun j hj => ?_, fun a ha => ?_⟩
  · simp only [Scheme.info, e]
    rcases lt_or_gt_of_ne hj with c | c
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
  · simp only [Scheme.info, e, List.getElem?_concat_length, Option.bind_some, id] at ha
    obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact hu x rfl

theorem info_lt {s : SimCanon X} {j a} (h : info s j = some a) : j < s.sessions.length := by
  by_contra c
  simp [info, List.getElem?_eq_none (not_lt.1 c)] at h

theorem Started.key {s n : SimCanon X} {k t xs} (h : Started s k t xs n) (k') :
    n.key k' = s.key k' := by rw [Canon.key, Canon.key, h.1, h.2.1]

theorem bind0 {α β α' β' : Type} {Φ : α → β → Prop} {Ψ : α' → β' → Prop} {p p'} {k : α → PMF α'}
    {k' : β → PMF β'} (h : Lift Φ 0 p p')
    (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b → Lift Ψ 0 (k a) (k' b)) :
    Lift Ψ 0 (p.bind k) (p'.bind k') := by simpa using h.bind hk

section games
variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hXs : ∀ H, ok H → SimLaws X H)

section comp
variable {σ : Type} (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ))

def lrC (b : Bool) : ∀ q : Cli Sides, Refs × σ → Comp Q R (q.Ans Leak × Refs × σ)
  | .load l, s => (fun o => (o.1, s.1 ++ [o.1.2], o.2)) <$> h (.load l) s.2
  | .start k₀ t (x₀, k₁, x₁), s => if ¬ Fair s.1 k₀ k₁ x₀ x₁ then .pure (([], none), s) else
      (fun o => (o.1, s.1, o.2)) <$> h (.start (if b then k₁ else k₀) t (if b then x₁ else x₀)) s.2
  | .finish j r, s => (fun o => ((o.1.1, o.1.2.map fun _ => []), s.1, o.2)) <$> h (.finish j r) s.2

theorem serve_lr (b) (A : M.Adv (Cli Sides) (Cli.Ans Leak) α) (s : σ) :
    Prod.fst <$> serve h (Prod.fst <$> wrap (leftRight b) A []) s =
      Prod.fst <$> serve (lrC h b) A ([], s) := by
  rw [serve_map, serve_wrap_of _ h (lrC h b)]
  · simp
  · rintro (l | ⟨k₀, t, x₀, k₁, x₁⟩ | ⟨j, r⟩) s <;> simp only [leftRight, lrC, loadRef]
    · simp
    · split_ifs <;> simp [map_def]
    · simp

abbrev PState := Refs × (ℕ → Option (List Bytes))

def pairsC (b : Bool) : ∀ q : Pop2, PState × σ → Comp Q R (q.Ans Leak × PState × σ)
  | .load l, s => (fun o => (o.1, (s.1.1 ++ [o.1.2], s.1.2), o.2)) <$> h (.load l) s.2
  | .req k₀ k₁ t x₀ x₁, s =>
    if ¬ Fair s.1.1 k₀ k₁ x₀ x₁ then .pure ((([], none), ([], none)), s) else
    h (.start (if b then k₁ else k₀) t (if b then x₁ else x₀)) s.2 >>= fun o =>
    (fun o' => ((o.1, o'.1), s.1, o'.2)) <$>
      h (.start (if b then k₀ else k₁) t (if b then x₀ else x₁)) o.2
  | .fin j second r, s => (fun o =>
      let y := if o.1.2.isSome then Function.update s.1.2 (2 * j + second.toNat) o.1.2 else s.1.2
      ((o.1.1, o.1.2.isSome, inOrder b (y (2 * j)) (y (2 * j + 1))), (s.1.1, y), o.2)) <$>
      h (.finish (2 * j + second.toNat) r) s.2

theorem serve_pairs {β} (f : σ → β) (b) (A : M.Adv Pop2 (Pop2.Ans Leak) α) (s : σ) :
    (fun o => (o.1, f o.2)) <$> serve h (Prod.fst <$> wrap (pairs b) A ([], fun _ => none)) s =
      (fun o => (o.1, f o.2.2)) <$> serve (pairsC h b) A (([], fun _ => none), s) := by
  rw [serve_map, serve_wrap_of _ h (pairsC h b)]
  · simp
  · rintro (l | ⟨k₀, k₁, t, x₀, x₁⟩ | ⟨j, c, r⟩) s <;> simp only [pairs, pairsC, loadRef]
    · simp
    · split_ifs <;> simp [map_def]
    · simp [map_def]
end comp

include hM hXs

/-- Request privacy in the simulated world. -/
theorem priv_canon (A : M.Adv (Cli Sides) (Cli.Ans Leak) α) :
    (S.simulated X e).withCanon lim (Prod.fst <$> wrap (leftRight false) A []) =
      (S.simulated X e).withCanon lim (Prod.fst <$> wrap (leftRight true) A []) := by
  rw [withCanon_sim, withCanon_sim, serve_lr, serve_lr]
  refine map_eq hM (fun H (s s' : Refs × SimCanon X) => Twin H s.2 s'.2 ∧ s.1 = s.2.refs ∧ s'.1 = s.1)
    ?_ A (fun _ _ => ⟨.init, rfl, rfl⟩) fun _ _ _ _ _ _ => rfl
  rintro H o (l | ⟨k₀, t, x₀, k₁, x₁⟩ | ⟨j, r⟩) ⟨_, s⟩ ⟨_, s'⟩ ⟨h, g, g'⟩ <;>
    dsimp only at h g g' <;> subst g g' <;> simp only [lrC]
  · simp only [eval_map]
    refine Lift.map_iff ((twin_load l h).mono ?_ le_rfl)
    rintro a b ⟨p, q, r, -⟩
    exact ⟨p, q, r.symm, by rw [p]⟩
  · by_cases c : Fair s.refs k₀ k₁ x₀ x₁
    · rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
      simp only [eval_map]
      refine Lift.map_iff ((twin_start (hXs H o) h (h.key c.2.1) c.2.2).mono ?_ le_rfl)
      rintro a b ⟨p, q, r, -⟩
      exact ⟨p, q, r.1.symm, rfl⟩
    · rw [if_pos c, if_pos c]; exact Lift.pure ⟨rfl, h, rfl, rfl⟩
  · simp only [eval_map]
    refine Lift.map_iff ((twin_finish (hXs H o) j r h).mono ?_ le_rfl)
    rintro ⟨⟨l, y⟩, a⟩ ⟨⟨l', y'⟩, b⟩ ⟨p, p', q, r, -⟩
    refine ⟨Prod.ext p ?_, q, r.1.symm, rfl⟩
    cases y <;> cases y' <;> simp_all

omit hM hXs in
/-- The recorded outputs are exact. -/
def Exact (H : ∀ q, R q) (s : SimCanon X) (y : ℕ → Option (List Bytes)) : Prop :=
  ∀ j v, y j = some v → ∃ a, info s j = some a ∧ v = exactOut X H a

omit hM hXs in
theorem Exact.of_info {s n : SimCanon X} {y} (h : Exact H s y)
    (e : ∀ j a, info s j = some a → info n j = some a) : Exact H n y :=
  fun j v hv => (h j v hv).imp fun a p => ⟨e j a p.1, p.2⟩

omit hM hXs in
theorem Started.keeps {s n : SimCanon X} {k t xs} (h : Started s k t xs n) (j a)
    (e : Scheme.info s j = some a) : Scheme.info n j = some a :=
  (h.info.2.1 j (info_lt e).ne).trans e

omit hM hXs in
theorem Exact.finish {s n : SimCanon X} {y j o} (h : Exact H s y) (f : Finished H true s j o n) :
    Exact H n (if o.isSome then Function.update y j o else y) := by
  have h' := h.of_info (n := n) fun j a e => (f.2.2.2.1 j).trans e
  split_ifs
  · intro i v hv
    by_cases c : i = j
    · subst c
      rw [Function.update_self] at hv
      obtain ⟨a, p, q⟩ := f.2.2.2.2 v hv
      exact ⟨a, (f.2.2.2.1 i).trans p, q rfl⟩
    · rw [Function.update_of_ne c] at hv; exact h' i v hv
  · exact h'

omit hM hXs in
theorem isSome_update {y y' : ℕ → Option (List Bytes)} (h : ∀ j, (y j).isSome = (y' j).isSome) {j}
    {o o' : Option (List Bytes)} (e : o.isSome = o'.isSome) (i) :
    ((if o.isSome then Function.update y j o else y) i).isSome =
      ((if o'.isSome then Function.update y' j o' else y') i).isSome := by
  rw [← e]
  split_ifs
  · by_cases c : i = j
    · subst c; simpa using e
    · simpa [Function.update_of_ne c] using h i
  · exact h i

omit hM hXs in
/-- The sessions of a pair are swapped between the worlds. -/
def Swapped (s s' : SimCanon X) : Prop := ∀ j a b,
  (info s (2 * j) = some a → info s' (2 * j + 1) = some b → a = b) ∧
  (info s (2 * j + 1) = some a → info s' (2 * j) = some b → a = b)

/-- POPRIV2 in the exact simulated world. -/
theorem pop2_canonSt (A : M.Adv Pop2 (Pop2.Ans Leak) α) :
    canonSt X true lim (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)) =
      canonSt X true lim (Prod.fst <$> wrap (pairs true) A ([], fun _ => none)) := by
  rw [canonSt_sim, canonSt_sim, serve_pairs _ xsOf, serve_pairs _ xsOf]
  refine map_eq hM (fun H (s s' : PState × SimCanon X) => Twin H s.2 s'.2 ∧ s.1.1 = s.2.refs ∧
      s'.1.1 = s.1.1 ∧ Even s.2.sessions.length ∧ Swapped s.2 s'.2 ∧ Exact H s.2 s.1.2 ∧
      Exact H s'.2 s'.1.2 ∧ ∀ j, (s.1.2 j).isSome = (s'.1.2 j).isSome)
    ?_ A (fun _ _ => ⟨.init, rfl, rfl, by simp, fun _ _ _ => by simp [info], fun _ _ h => (by cases h),
      fun _ _ h => (by cases h),
      fun _ => rfl⟩) fun _ _ _ _ _ h => congrArg _ h.1.xs
  rintro H o (l | ⟨k₀, k₁, t, x₀, x₁⟩ | ⟨j, c, r⟩) ⟨⟨_, y⟩, s⟩ ⟨⟨_, y'⟩, s'⟩
    ⟨h, g, g', ev, sw, ex, ex', is⟩ <;>
    dsimp only at h g g' ev sw ex ex' is <;> subst g g' <;> simp only [pairsC]
  · simp only [eval_map]
    refine Lift.map_iff ((twin_load l h).mono ?_ le_rfl)
    rintro a b ⟨p, q, r, u, u'⟩
    have i : ∀ j, info a.2 j = info s j := fun j => by simp only [info, u]
    have i' : ∀ j, info b.2 j = info s' j := fun j => by simp only [info, u']
    exact ⟨p, q, r.symm, by rw [p], u ▸ ev, fun j => by simpa only [i, i'] using sw j,
      ex.of_info fun j _ e => (i j).trans e, ex'.of_info fun j _ e => (i' j).trans e, is⟩
  · by_cases c : Fair s.refs k₀ k₁ x₀ x₁
    swap
    · rw [if_pos c, if_pos c]; exact Lift.pure ⟨rfl, h, rfl, rfl, ev, sw, ex, ex', is⟩
    rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
    simp only [eval_bind, eval_map]
    refine bind0 (twin_start (hXs H o) h (h.key c.2.1) c.2.2) ?_
    rintro a - b - ⟨p, q, r, r'⟩
    refine Lift.map_iff ((twin_start (hXs H o) q (q.key (r.1 ▸ c.2.1.symm)) c.2.2.symm).mono ?_ le_rfl)
    rintro a₂ b₂ ⟨p₂, q₂, r₂, r₂'⟩
    obtain ⟨n, hn⟩ := ev
    obtain ⟨l1, i1, k1⟩ := r.info
    obtain ⟨l2, i2, k2⟩ := r₂.info
    obtain ⟨l1', i1', k1'⟩ := r'.info
    obtain ⟨l2', i2', k2'⟩ := r₂'.info
    have hl := h.len
    refine ⟨by rw [p, p₂], q₂, (r₂.1.trans r.1).symm, rfl, ⟨n + 1, by dsimp only; omega⟩, ?_,
      ex.of_info fun j _ e => r₂.keeps _ _ (r.keeps _ _ e),
      ex'.of_info fun j _ e => r₂'.keeps _ _ (r'.keeps _ _ e), is⟩
    intro j u v
    by_cases cj : j = n
    · subst cj
      constructor <;> intro eu ev
      · rw [i2 _ (by omega), show 2 * j = s.sessions.length by omega] at eu
        rw [show 2 * j + 1 = b.2.sessions.length by omega] at ev
        have e1 := k1 u eu; have e2 := k2' v ev
        rw [r'.key, ← h.key rfl] at e2
        exact Prod.ext (Option.some.inj (e1.1.symm.trans e2.1)) (e1.2.trans e2.2.symm)
      · rw [show 2 * j + 1 = a.2.sessions.length by omega] at eu
        rw [i2' _ (by omega), show 2 * j = s'.sessions.length by omega] at ev
        have e1 := k2 u eu; have e2 := k1' v ev
        rw [r.key, h.key rfl] at e1
        exact Prod.ext (Option.some.inj (e1.1.symm.trans e2.1)) (e1.2.trans e2.2.symm)
    · rw [i2 _ (by omega), i1 _ (by omega), i2 _ (by omega), i1 _ (by omega), i2' _ (by omega),
        i1' _ (by omega), i2' _ (by omega), i1' _ (by omega)]
      exact sw j u v
  · simp only [eval_map]
    refine Lift.map_iff ((twin_finish (hXs H o) _ r h).mono ?_ le_rfl)
    rintro a b ⟨p, p', q, f, f'⟩
    have e1 := ex.finish f
    have e2 := ex'.finish f'
    have i := isSome_update is (j := 2 * j + c.toNat) p'
    have sw' : Swapped a.2 b.2 := fun j => by simpa only [f.2.2.2.1, f'.2.2.2.1] using sw j
    refine ⟨Prod.ext p (Prod.ext p' ?_), q, f.1.symm, rfl, f.2.2.1 ▸ ev, sw', e1, e2, i⟩
    dsimp only at e1 e2 i ⊢
    generalize (if a.1.2.isSome then _ else y) = z at e1 i
    generalize (if b.1.2.isSome then _ else y') = z' at e2 i
    have i0 := i (2 * j); have i1 := i (2 * j + 1)
    rcases a0 : z (2 * j) with _ | v0 <;> rcases a1 : z (2 * j + 1) with _ | v1 <;>
      rcases b0 : z' (2 * j) with _ | w0 <;> rcases b1 : z' (2 * j + 1) with _ | w1 <;>
      simp only [a0, a1, b0, b1, Option.isSome, reduceCtorEq, Bool.false_eq_true] at i0 i1 <;>
      try rfl
    obtain ⟨u0, c0, rfl⟩ := e1 _ _ a0
    obtain ⟨u1, c1, rfl⟩ := e1 _ _ a1
    obtain ⟨t0, d0, rfl⟩ := e2 _ _ b0
    obtain ⟨t1, d1, rfl⟩ := e2 _ _ b1
    rw [(sw' j _ _).1 c0 d1, (sw' j _ _).2 c1 d0]; rfl

end games
end Sylvanite.Final.Scheme
