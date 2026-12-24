import Stateless.Proof.Sessions.Eager
import Gyre.Party.Proof.SeedTools
/-! # The simulator's item tags drawn at the start

The simulator draws the item tags of a label when the label's first session for attempts passes step 5, and keeps them.
Each label is drawn at most once, so the simulator has the law of one that reads the tags of every label from a table
drawn before the run (`simulatorE`). Above a host that draws nothing, that simulator draws nothing either, so each of its
steps has one value (`stepSim`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-! ## Results of programs -/
section Leaves
variable {Q α β γ : Type} {R : Q → Type}

theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h

theorem leaves_mono {P P' : α → Prop} (h : ∀ a, P a → P' a) {p : Prog Q R α} (hp : Leaves P p) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem leaves_foldlM {f : β → γ → Prog Q R β} {P : β → Prop} (hf : ∀ b c, P b → Leaves P (f b c)) (l : List γ)
    (b : β) (hb : P b) : Leaves P (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons c l ih => rw [List.foldlM_cons]; exact leaves_bind (hf b c hb) fun b' hb' => ih b' hb'
end Leaves

section Held
variable (H : Bytes → Out) (pk : PK) (J : Party) (n : Named)

/-- The requests for a nonce keep the item tags and the book. -/
theorem leaves_needNonce (msg : Bytes) (st : SimState) (ν : Index) (P : SimState → Prop)
    (hP : ∀ st' : SimState, st'.held = st.held → st'.book = st.book → P st') :
    Leaves P (needNonce H pk n msg st ν) := by
  rw [needNonce]
  by_cases hc : (st.g (label (muOf H pk msg)) ν).isSome = true
  · rw [if_pos hc]; exact hP st rfl rfl
  · rw [if_neg hc]; exact leaves_bind (P := fun _ => True) (fun _ => trivial) fun g _ => hP _ rfl rfl

set_option maxRecDepth 100000 in
/-- The requests for the attempts of a nonce keep the item tags and the book. -/
theorem leaves_needAttempts (S : Session) (st : SimState) (ν : Index) (P : SimState → Prop)
    (hP : ∀ st' : SimState, st'.held = st.held → st'.book = st.book → P st') :
    Leaves P (needAttempts H pk n S st ν) := by
  rw [needAttempts]
  by_cases hc : ∃ ν' ≥ ν, (S.items ν').isSome = true
  · rw [if_pos hc]
    refine leaves_bind (P := fun st' : SimState => st'.held = st.held ∧ st'.book = st.book)
      (leaves_needNonce H pk n _ _ _ _ fun st' h1 h2 => ⟨h1, h2⟩) fun st1 h1 => ?_
    refine leaves_mono (fun st' h => hP st' h.1 h.2)
      (leaves_foldlM (P := fun st' : SimState => st'.held = st.held ∧ st'.book = st.book) (fun st2 a h2 => ?_) _ st1 h1)
    split
    · exact leaves_bind (P := fun _ => True) (fun _ => trivial) fun y _ => h2
    · exact h2
  · rw [if_neg hc]; exact hP st rfl rfl
end Held
section Steps
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (f : (k : Key) → KeyVal k)

/-- The simulator above the host that reads the table `f`, as a law of one step. -/
def simLaw (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) :
    PMF (y.Reply × SimState × (Listed.State × Env.closed.σ)) :=
  (lawWith (hostTab H A s J N pk t f) (simulator H A pk t J n U y u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The simulator with its item tags read from `Hd`, above the host that reads the table `f`, as a law of one step. -/
def simTab (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) :
    PMF (y.Reply × SimState × (Listed.State × Env.closed.σ)) :=
  (lawWith (hostTab H A s J N pk t f) (simulatorE H A pk t J n U Hd y u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)

/-- The items whose tags the simulator holds. -/
def usedItems (u : SimState × (Listed.State × Env.closed.σ)) : Set (Dig × Item) := {x | u.1.held x.1 x.2 ≠ none}
/-- The items whose tags a step draws: the items whose masks a session for attempts that starts reads, which have none yet. -/
def newItems : Ask → SimState × (Listed.State × Env.closed.σ) → Set (Dig × Item)
  | .attempts S, u => if Starts H pk J u.1.book S then
      {x | x.1 = S.label H pk ∧ S.Reads x.2 ∧ u.1.held x.1 x.2 = none} else ∅
  | _, _ => ∅
end Steps

/-- A table of item tags by label and item. -/
abbrev Tab := Dig × Item → Party → Poly → Tag
/-- The same table by label, verifier, item and polynomial. -/
def hdOfTab (T : Tab) : Dig → Party → Item → Poly → Tag := fun l W i p => T (l, i) W p
/-- The two forms of a table. -/
def tabEquiv : Tab ≃ (Dig → Party → Item → Poly → Tag) where
  toFun := hdOfTab
  invFun Hd x W p := Hd x.1 W x.2 p
  left_inv T := rfl
  right_inv Hd := rfl

/-- The simulator's state after the new items whose masks a session reads take the draws `fr`. -/
def lazyHeld (S : Session) (l : Dig) (st : SimState) (fr : {i // S.Reads i ∧ st.held l i = none} → Party → Poly → Tag) :
    SimState :=
  { st with held := update st.held l fun i => if h : S.Reads i ∧ st.held l i = none then some (fr ⟨i, h⟩) else st.held l i }

theorem addHeld_tab (S : Session) (l : Dig) (st : SimState) (T : Tab) :
    addHeld S l st (hdAt (hdOfTab T) l) = lazyHeld S l st fun x => T (l, x.1) := by
  simp only [addHeld, lazyHeld]
  refine congrArg (fun h => { st with held := update st.held l h }) (funext fun i => ?_)
  split_ifs <;> rfl

section Equal
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (f : (k : Key) → KeyVal k)

set_option maxRecDepth 100000 in
/-- The requests of a session for attempts keep the item tags and the book. -/
theorem leaves_foldAttempts (S : Session) (st : SimState) :
    Leaves (fun st' : SimState => st'.held = st.held ∧ st'.book = st.book)
      ((List.finRange 1024).foldlM (needAttempts H pk n S) st) :=
  leaves_foldlM (fun st1 ν h1 => leaves_needAttempts H pk n S st1 ν _ fun _ e1 e2 => ⟨e1.trans h1.1, e2.trans h1.2⟩)
    _ st ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- The requests of a session for nonces keep the item tags and the book. -/
theorem leaves_foldNonces (S : Session) (st : SimState) :
    Leaves (fun st' : SimState => st'.held = st.held ∧ st'.book = st.book)
      ((List.finRange 1024).foldlM (fun st ν => if (S.items ν).isSome then needNonce H pk n S.msg st ν else pure st) st) :=
  leaves_foldlM (fun st1 ν h1 => by
      split
      · exact leaves_needNonce H pk n _ st1 ν _ fun st' e1 e2 => ⟨e1.trans h1.1, e2.trans h1.2⟩
      · exact h1) _ st ⟨rfl, rfl⟩

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- A step of the simulator is a step of the simulator that reads a uniform table of item tags. -/
theorem simLaw_eq (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) :
    simLaw H A s J N pk t n U f y u = (unif Tab).bind fun T => simTab H A s J N pk t n U f (hdOfTab T) y u := by
  rcases u with ⟨st, L⟩
  rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
  · have e : (fun T => simTab H A s J N pk t n U f (hdOfTab T) (.nonces S) (st, L)) =
        fun _ => simLaw H A s J N pk t n U f (.nonces S) (st, L) := funext fun T => rfl
    rw [e, PMF.bind_const]
  · by_cases hs : Starts H pk J st.book S
    · refine ext_mean fun φ => ?_
      rw [mean_bind]
      simp only [simLaw, simTab, simulator, simulatorE, needValues, needValuesE, if_pos hs, mean_map, lawWith_seq,
        mean_bind, lawWith_sample, lawWith_pure, mean_pure, addHeld_tab]
      conv_rhs => rw [mean_comm]
      refine mean_congr _ fun r _ => ?_
      exact (Gyre.Party.Seeds.mean_unif_comp (f := fun x : {i // S.Reads i ∧ r.1.held (S.label H pk) i = none} =>
        (S.label H pk, x.1)) (fun a b h => Subtype.ext (Prod.mk.inj h).2) _).symm
    · have e : (fun T => simTab H A s J N pk t n U f (hdOfTab T) (.attempts S) (st, L)) =
          fun _ => simLaw H A s J N pk t n U f (.attempts S) (st, L) := funext fun T => by
        simp only [simTab, simLaw, simulatorE, simulator, needValuesE, needValues, if_neg hs]; rfl
      rw [e, PMF.bind_const]
  all_goals
    rw [show (fun T : Tab => simTab H A s J N pk t n U f (hdOfTab T) _ (st, L)) =
      fun _ => simLaw H A s J N pk t n U f _ (st, L) from
        funext fun T => by simp only [simTab, simLaw, simulatorE, simulator, needValuesE, needValues]; rfl, PMF.bind_const]
end Equal

section Fresh
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (f : (k : Key) → KeyVal k)

/-- The step of the simulator after its requests: the answer, and the book. -/
def finish (y : Ask) (st : SimState) : y.Reply × SimState :=
  ((respond H A pk t J (listedValues H A J n U st) (heldOf st) y st.book).1,
    { st with book := (respond H A pk t J (listedValues H A J n U st) (heldOf st) y st.book).2 })

set_option maxRecDepth 100000 in
theorem simTab_attempts (Hd : Dig → Party → Item → Poly → Tag) (S : Session) (u : SimState × (Listed.State × Env.closed.σ))
    (hs : Starts H pk J u.1.book S) :
    simTab H A s J N pk t n U f Hd (.attempts S) u =
      (lawWith (hostTab H A s J N pk t f) ((List.finRange 1024).foldlM (needAttempts H pk n S) u.1) u.2).bind fun r =>
        PMF.pure ((finish H A J pk t n U (.attempts S) (addHeld S (S.label H pk) r.1 (hdAt Hd (S.label H pk)))).1,
          (finish H A J pk t n U (.attempts S) (addHeld S (S.label H pk) r.1 (hdAt Hd (S.label H pk)))).2, r.2) := by
  simp only [simTab, simulatorE, needValuesE, if_pos hs, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map, finish]

theorem addHeld_keeps (S : Session) (l : Dig) (st : SimState) (v : Item → Party → Poly → Tag) (x : Dig × Item)
    (hx : st.held x.1 x.2 ≠ none) : (addHeld S l st v).held x.1 x.2 ≠ none := by
  simp only [addHeld]
  by_cases e : x.1 = l
  · rw [e, update_self]; rw [e] at hx
    split_ifs with h
    · exact Option.some_ne_none _
    · exact hx
  · rw [update_of_ne e]; exact hx

theorem addHeld_reads (S : Session) (l : Dig) (st : SimState) (v : Item → Party → Poly → Tag) (i : Item)
    (hi : S.Reads i) : (addHeld S l st v).held l i ≠ none := by
  simp only [addHeld, update_self]
  split_ifs with h
  · exact Option.some_ne_none _
  · intro h0; exact h ⟨hi, h0⟩

set_option maxRecDepth 100000 in
/-- Every step of the simulator keeps the items whose tags it holds, and a session for attempts that starts adds the
items whose masks it reads. -/
theorem leaves_simulatorE (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (st : SimState) :
    Leaves (fun r : y.Reply × SimState => (∀ x : Dig × Item, st.held x.1 x.2 ≠ none → r.2.held x.1 x.2 ≠ none) ∧
      ∀ S, y = .attempts S → Starts H pk J st.book S → ∀ i, S.Reads i → r.2.held (S.label H pk) i ≠ none)
      (simulatorE H A pk t J n U Hd y st) := by
  unfold simulatorE
  refine leaves_bind (P := fun st' : SimState => (∀ x : Dig × Item, st.held x.1 x.2 ≠ none → st'.held x.1 x.2 ≠ none) ∧
      ∀ S, y = .attempts S → Starts H pk J st.book S → ∀ i, S.Reads i → st'.held (S.label H pk) i ≠ none) ?_ fun st' h => h
  rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
  · simp only [needValuesE]
    split
    · exact leaves_mono (fun st' h => ⟨fun x hx => by rw [h.1]; exact hx, fun S' e => by cases e⟩)
        (leaves_foldNonces H pk n S st)
    · exact ⟨fun x hx => hx, fun S' e => by cases e⟩
  · simp only [needValuesE]
    split
    · refine leaves_bind (leaves_foldAttempts H pk n S st) fun st1 h1 => ?_
      refine ⟨fun x hx => addHeld_keeps S _ st1 _ x (by rw [h1.1]; exact hx), fun S' e _ i hi => ?_⟩
      cases e
      exact addHeld_reads S _ st1 _ i hi
    · rename_i hs
      exact ⟨fun x hx => hx, fun S' e h => by cases e; exact absurd h hs⟩
  all_goals exact ⟨fun x hx => hx, fun S' e => by cases e⟩
end Fresh

section Run
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (f : (k : Key) → KeyVal k)

set_option maxRecDepth 100000 in
/-- A step that starts no session for attempts reads no item tags. -/
theorem simTab_eq_simLaw (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (u : SimState × (Listed.State × Env.closed.σ))
    (hy : ∀ S, y = .attempts S → ¬ Starts H pk J u.1.book S) :
    simTab H A s J N pk t n U f Hd y u = simLaw H A s J N pk t n U f y u := by
  rcases u with ⟨st, L⟩
  rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
  · simp only [simTab, simLaw, simulatorE, simulator, needValuesE, needValues]; rfl
  · have hs := hy S rfl
    simp only [simTab, simLaw, simulatorE, simulator, needValuesE, needValues, if_neg hs]; rfl
  all_goals simp only [simTab, simLaw, simulatorE, simulator, needValuesE, needValues]; rfl

set_option maxRecDepth 100000 in
theorem reads_newItems (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) (T T' : Tab)
    (h : ∀ x ∈ newItems H J pk y u, T x = T' x) :
    simTab H A s J N pk t n U f (hdOfTab T) y u = simTab H A s J N pk t n U f (hdOfTab T') y u := by
  by_cases hy : ∀ S, y = .attempts S → ¬ Starts H pk J u.1.book S
  · rw [simTab_eq_simLaw H A s J N pk t n U f _ y u hy, simTab_eq_simLaw H A s J N pk t n U f _ y u hy]
  push Not at hy
  obtain ⟨S, rfl, hs⟩ := hy
  rw [simTab_attempts H A s J N pk t n U f _ S u hs, simTab_attempts H A s J N pk t n U f _ S u hs]
  refine bind_congr_support _ fun r hr => ?_
  have hheld : r.1.held = u.1.held := (lawWith_leaves (leaves_foldAttempts H pk n S u.1) u.2 r hr).1
  have e : addHeld S (S.label H pk) r.1 (hdAt (hdOfTab T) (S.label H pk)) =
      addHeld S (S.label H pk) r.1 (hdAt (hdOfTab T') (S.label H pk)) := by
    simp only [addHeld]
    refine congrArg (fun h => { r.1 with held := update r.1.held (S.label H pk) h }) (funext fun i => ?_)
    by_cases hi : S.Reads i ∧ r.1.held (S.label H pk) i = none
    · rw [if_pos hi, if_pos hi]
      have hx : (S.label H pk, i) ∈ newItems H J pk (.attempts S) u := by
        simp only [newItems, if_pos hs, Set.mem_setOf_eq, true_and]
        exact ⟨hi.1, by rw [← hheld]; exact hi.2⟩
      have := h _ hx
      exact congrArg some (funext fun W => funext fun p => congrFun (congrFun this W) p)
    · rw [if_neg hi, if_neg hi]
  rw [e]

theorem grows_newItems (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) (T : Tab)
    (r : y.Reply × SimState × (Listed.State × Env.closed.σ))
    (hr : r ∈ (simTab H A s J N pk t n U f (hdOfTab T) y u).support) :
    usedItems u ∪ newItems H J pk y u ⊆ usedItems r.2 := by
  rw [simTab, PMF.mem_support_map_iff] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  have hp := lawWith_leaves (leaves_simulatorE H A J pk t n U (hdOfTab T) y u.1) u.2 r0 h0
  intro x hx
  rcases hx with hx | hx
  · exact hp.1 x hx
  · rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
    all_goals simp only [newItems, Set.mem_empty_iff_false] at hx
    split_ifs at hx with hc
    · obtain ⟨e1, e2, -⟩ := hx
      show r0.1.2.held x.1 x.2 ≠ none
      rw [e1]; exact hp.2 S rfl hc x.2 e2
    · exact hx.elim

set_option synthInstance.maxSize 2048 in
/-- **The simulator's item tags drawn at the start.** A run under the simulator has the law of a run under the simulator
that reads the item tags of every label and item from one uniform table. -/
theorem sim_eager {α : Type} (p : Prog Ask Ask.Reply α) (u : SimState × (Listed.State × Env.closed.σ)) :
    (unif (Dig → Party → Item → Poly → Tag)).bind (fun Hd => lawWith (simTab H A s J N pk t n U f Hd) p u) =
      lawWith (simLaw H A s J N pk t n U f) p u := by
  rw [← Common.unif_map_equiv tabEquiv, PMF.bind_map]
  exact Stateless.lawWith_fresh (K := Dig × Item) (V := fun _ => Party → Poly → Tag) usedItems (newItems H J pk)
    (fun T => simTab H A s J N pk t n U f (hdOfTab T)) (simLaw H A s J N pk t n U f)
    (fun y u => by
      rw [Set.disjoint_left]
      intro x hx hu
      rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
      all_goals simp only [newItems, Set.mem_empty_iff_false] at hx
      split_ifs at hx with hc
      · exact hu hx.2.2
      · exact hx)
    (fun y u T T' h => reads_newItems H A s J N pk t n U f y u T T' h)
    (fun y u T r hr => grows_newItems H A s J N pk t n U f y u T r hr)
    (fun y u => simLaw_eq H A s J N pk t n U f y u) p u
end Run

section NoDraws
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (f : (k : Key) → KeyVal k)

theorem noDraw_needNonce (msg : Bytes) (st : SimState) (ν : Index) : NoDraw (needNonce H pk n msg st ν) := by
  rw [needNonce]
  split
  · trivial
  · exact noDraw_bind (noDraw_call _) fun _ => trivial

set_option maxRecDepth 100000 in
theorem noDraw_needAttempts (S : Session) (st : SimState) (ν : Index) : NoDraw (needAttempts H pk n S st ν) := by
  rw [needAttempts]
  split
  · refine noDraw_bind (noDraw_needNonce H pk n _ _ _) fun st1 => noDraw_foldlM (fun st2 a => ?_) _ st1
    split
    · exact noDraw_bind (noDraw_call _) fun _ => trivial
    · trivial
  · trivial

set_option maxRecDepth 100000 in
theorem noDraw_simulatorE (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (st : SimState) :
    NoDraw (simulatorE H A pk t J n U Hd y st) := by
  unfold simulatorE
  refine noDraw_bind ?_ fun _ => trivial
  rcases y with S | S | S | ⟨S, m6⟩ | ⟨S, m7⟩ | ⟨S, m6, m8⟩
  · simp only [needValuesE]
    split
    · exact noDraw_foldlM (fun st1 ν => by split; exact noDraw_needNonce H pk n _ _ _; trivial) _ st
    · trivial
  · simp only [needValuesE]
    split
    · exact noDraw_bind (noDraw_foldlM (fun st1 ν => noDraw_needAttempts H pk n S st1 ν) _ st) fun _ => trivial
    · trivial
  all_goals trivial

/-- The host that reads the table `f`, as a function. -/
def tabStep (x : Listed.Ask) (L : Listed.State × Env.closed.σ) : x.Reply × (Listed.State × Env.closed.σ) :=
  ((lstep H A s J N pk t (ownOf f) x L.1).1, (lstep H A s J N pk t (ownOf f) x L.1).2, L.2)

/-- A step of the simulator with the item tags `Hd`, above the host that reads the table `f`. -/
def stepSim (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) :
    y.Reply × SimState × (Listed.State × Env.closed.σ) :=
  let r := evalPure (tabStep H A s J N pk t f) (simulatorE H A pk t J n U Hd y u.1) u.2
  (r.1.1, r.1.2, r.2)

/-- **A step of the simulator with its draws made at the start has one value.** -/
theorem simTab_pure (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (u : SimState × (Listed.State × Env.closed.σ)) :
    simTab H A s J N pk t n U f Hd y u = PMF.pure (stepSim H A s J N pk t n U f Hd y u) := by
  have e : hostTab H A s J N pk t f = fun x L => PMF.pure (tabStep H A s J N pk t f x L) := rfl
  rw [simTab, e, lawWith_evalPure _ (noDraw_simulatorE H A J pk t n U Hd y u.1), PMF.pure_map]
  rfl
end NoDraws

end Stateless.Sessions
