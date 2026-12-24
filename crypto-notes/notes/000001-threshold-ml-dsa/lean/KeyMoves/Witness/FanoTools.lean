import KeyMoves.Witness.Moves

/-! # Acts that read no entry of the table, and last reads on any table -/
namespace KeyMoves.Witness
open Finset Function Common
variable {T : Sorts} {σ α : Type}

/-- The value of a program that asks nothing. -/
def still : Tab T α → Option α | .ret a => some a | _ => none
/-- The state after acts that read no entry of the table. -/
def quiet (h : Act T → σ → Tab T (Reply T × σ)) : List (Act T) → σ → Option σ
  | [], s => some s
  | x :: xs, s => (still (h x s)).bind fun r => quiet h xs r.2
theorem quiet_val {h : Act T → σ → Tab T (Reply T × σ)} {xs s s'} (e : s' ∈ quiet h xs s) (t : Pos T → Val T) (A : Environment T α) :
    tabVal t ((making xs A).serve h s) = tabVal t (A.serve h s') := by
  induction xs generalizing s with
  | nil => cases e; rfl
  | cons x xs ih =>
    obtain ⟨r, e₁, e⟩ := Option.bind_eq_some_iff.1 e
    refine (tabVal_bind ..).trans ?_
    rcases e₂ : h x s with a | _ | _ <;> rw [e₂] at e₁ <;> cases e₁
    exact ih e

/-- The environment that makes these acts and tests the values that they show. -/
def asking : List (Act T) → (List (List (Val T)) → Prop) → Environment T Prop
  | [], φ => .ret (φ [])
  | x :: xs, φ => .ask x fun r => asking xs fun os => φ ((r.map (·.1)).getD [] :: os)
theorem asking_calls (o : Act T → Bool) (xs : List (Act T)) (φ) : Law.Calls o (asking xs φ) (xs.countP o) := by
  induction xs generalizing φ with
  | nil => trivial
  | cons x xs ih => refine ⟨?_, fun _ => ?_⟩ <;> cases e : o x <;> simp [e] <;> exact ih _
/-- The act shows the values `o` and keeps the state. -/
def Shows (h : Act T → σ → Tab T (Reply T × σ)) (t : Pos T → Val T) (s : σ) (x : Act T) (o : List (Val T)) : Prop :=
  ∃ L, tabVal t (h x s) = some (some (o, L), s)
theorem asking_val {h : Act T → σ → Tab T (Reply T × σ)} {t s xs os} (e : List.Forall₂ (Shows h t s) xs os) (φ) :
    tabVal t ((asking xs φ).serve h s) = some (φ os, s) := by
  induction e generalizing φ with
  | nil => rfl
  | cons a _ ih => obtain ⟨L, a⟩ := a; exact (tabVal_bind ..).trans (by rw [a]; exact ih _)

/-- The last acts of the adversary: it asks for a bare value, or it reads the table. -/
def lastAct : Act T → Bool | .bare .. | .look .. => true | _ => false
variable {D : Design T} {C : Picks T} {f : (ℕ → T.V) → Act T → State T → Step T} {t : Pos T → Val T} {x : Act T} {o : List (Val T)}
theorem run_shows {c : Code T α} {a : α} (e : val t c = some a) : tabVal t c.run = some (some a) := by
  unfold val at e; rcases h : tabVal t c.run with _ | _ | b <;> simp_all
theorem host_shows {logs : σ → Logs T} {g : Act T → σ → Code T (List (Val T) × σ)} {s s'} (e : val t (g x s) = some (o, s')) :
    tabVal t (host logs g x s) = some (some (o, logs s'), s') := (tabVal_bind ..).trans (by rw [run_shows e]; rfl)
theorem shows_real {z : State T × (ℕ → T.V)} (hx : lastAct x = true) (e : val t (f z.2 x z.1) = some (o, z.1)) : Shows (world f) t z x o := by
  refine ⟨z.1.logs, ?_⟩
  cases x <;> simp only [lastAct, reduceCtorEq] at hx <;>
    exact (tabVal_bind ..).trans (by rw [host_shows e]; rfl)
theorem shows_ideal {z : (State T × Named T) × (ℕ → T.V)} (hx : lastAct x = true) (e : val t (f 0 x z.1.1) = some (o, z.1.1)) :
    Shows (idealIn D C f) t z x o := by
  have e' : val t ((fun r => (r.1, r.2, z.1.2)) <$> f 0 x z.1.1) = some (o, z.1) := by rw [val_map, e]; rfl
  refine ⟨z.1.1.logs, ?_⟩
  cases x <;> simp only [lastAct, reduceCtorEq] at hx <;>
    exact (tabVal_bind ..).trans (by rw [host_shows (by exact e')]; rfl)

/-- These acts of the adversary show the values `os` and keep the state. -/
abbrev Read (g : Act T → State T → Step T) (t : Pos T → Val T) (st : State T) (xs : List (Act T)) (os : List (List (Val T))) : Prop :=
  List.Forall₂ (fun x o => lastAct x = true ∧ val t (g x st) = some (o, st)) xs os
/-- Acts that read no entry, and then reads whose test passes on each table in the real world and fails on each table in the ideal one. No call is counted. -/
theorem not_realizesIn_reads {g} {e₁ e₂ e₃ : ℝ} (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {xs ys : List (Act T)} (φ : List (List (Val T)) → Prop)
    (c : ∀ o ∈ [Act.opensCoin, Act.weighs, Act.tests], xs.countP o = 0 ∧ ys.countP o = 0) {z z'} (e : z ∈ quiet (world (g T D C)) xs ({}, 0))
    (e' : z' ∈ quiet (idealIn D C (g T D C)) xs (({}, {}), 0)) (yes : ∀ t, ∃ os, Read (g T D C z.2) t z.1 ys os ∧ φ os)
    (no : ∀ t, ∃ os, Read (g T D C 0) t z'.1.1 ys os ∧ ¬ φ os) : ¬ RealizesIn g := by
  have calls (o) (ho : o ∈ [Act.opensCoin, Act.weighs, Act.tests]) : Law.Calls o (making xs (asking ys φ)) 0 := by
    simpa [(c o ho).1, (c o ho).2] using making_calls o xs (asking_calls o ys φ)
  refine not_realizesIn (making xs (asking ys φ)) hD hC (calls _ (by simp)) (calls _ (by simp)) (calls _ (by simp)) (by simp) (fun t => ?_) fun t => ?_
  · obtain ⟨os, a, b⟩ := yes t
    exact ⟨_, (quiet_val e t _).trans (asking_val (a.imp fun _ _ x => shows_real x.1 x.2) _), b⟩
  · obtain ⟨os, a, b⟩ := no t
    exact ⟨_, (quiet_val e' t _).trans (asking_val (a.imp fun _ _ x => shows_ideal x.1 x.2) _), b⟩

variable (D) in
/-- The place at line `j` stores the point `v` under `R`, and it has admitted `su` with the members `ms` and the seeds `key`. -/
def Loads (st : State T) (p : Place) (R su : T.Name) (j : ℕ) (kind : Kind) (ms : List (Finset ℕ)) (key : Finset ℕ → Key T) (v : T.V) : Prop :=
  (D.named p = false ∧ (st.place p).gone = false) ∧ (st.place p).seat.map (·.2) = some j ∧ ((st.place p).rows.lookup R).map (·.point) = some v ∧
    ∃ s ∈ (st.place p).setups su, s.admitted = true ∧ s.kind = kind ∧ (D.forest s.K s.kind s.L).members = ms ∧ ∀ U ∈ ms, j ∉ U → s.node U = key U
instance (st : State T) (p R su j kind ms key v) : Decidable (Loads D st p R su j kind ms key v) := by unfold Loads; infer_instance
variable (D t) in
/-- The piece of the mask under the seed of `U`. -/
def piece (R su : T.Name) (key : Finset ℕ → Key T) (U : Finset ℕ) : Val T := t (some (key U), D.H (.seed su U (.shift R)))
variable (D) in
/-- `O(j) = S(j) - ϱ(j)` on the set-ups whose kind passes the test `ok`. -/
def barePointIf (ok : Kind → Prop) [DecidablePred ok] (st : State T) (p : Place) (R su : T.Name) : Code T T.V := do
  let (s, j, y) ← st.admitted D p su; let row ← some? ((st.place p).rows.lookup R)
  guard (ok s.kind)
  (row.point - ·) <$> s.drawn D (D.at p) su y j (.shift R) (·.1.1)
theorem barePointIf_val {ok : Kind → Prop} [DecidablePred ok] {st : State T} {p R su j kind ms key v} (h : Loads D st p R su j kind ms key v) (hk : ok kind) :
    val t (barePointIf D ok st p R su) = some (v - ((ms.filter (j ∉ ·)).map fun U => (D.at p).off U j • (piece D t R su key U).1.1).sum) := by
  obtain ⟨h₁, h₂, h₃, s, hs, ha, rfl, rfl, hn⟩ := h
  obtain ⟨⟨K, j'⟩, g₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
  obtain ⟨row, g₃, rfl⟩ := Option.map_eq_some_iff.1 h₃
  have := val_sumOver t ((D.forest s.K s.kind s.L).members.filter (j' ∉ ·))
    (fun U => (fun v => (D.at p).off U j' • v.1.1) <$> read D (s.node U) (.seed su U (.shift R)))
    (fun U => (D.at p).off U j' • (piece D t R su key U).1.1) fun U hU => by
      rw [val_map, val_read, hn U (List.mem_filter.1 hU).1 (by simpa using (List.mem_filter.1 hU).2)]; rfl
  simp only [barePointIf, State.admitted, State.seat, val_bind, val_guard, val_some?, val_pure, val_map, h₁, g₂, g₃, Option.mem_def.1 hs, ha, hk, and_self,
    if_true, Option.bind_some, Setup.drawn, this, Option.map_some]
theorem look_val {k} {st : State T} {key : Key T} {su U use} (h : st.Knows D key) :
    val t (step D C k (.look key (.seed su U use)) st) = some ([t (some key, D.H (.seed su U use))], st) := by
  simp [step, if_pos h]
/-- Members that hold the line add nothing. -/
theorem sum_filter_off (R : Rings T) (ms : List (Finset ℕ)) (j : ℕ) (r : Finset ℕ → T.V) :
    ((ms.filter (j ∉ ·)).map fun U => R.off U j • r U).sum = (ms.map fun U => R.off U j • r U).sum := by
  induction ms with
  | nil => rfl
  | cons U ms ih =>
    by_cases h : j ∈ U
    · have : R.off U j = 0 := prod_eq_zero h (by simp)
      rw [List.filter_cons_of_neg (by simpa using h), ih]; simp [this]
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [List.map_cons, List.sum_cons, ih]

end KeyMoves.Witness
