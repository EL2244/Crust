import MoulinMajority.Sealed.Adaptive.Moves.Witness.Steps
import MoulinMajority.Sealed.Witness.Eval
/-! # The network at a fixed table, with the machines that it has taken -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} (o : Tables G)

/-- The result of a program of the network. -/
def ran (p : Net T K G α) (w : Board T K G) : α × Board T K G := eval o (p.serve (modelOnBytes T K G).answer w)
theorem ran_mem (p : Net T K G α) (w) : ran o p w ∈ outcomes o p w := MoulinMajority.Sealed.Seen.eval_mem o _
theorem mem_of_ran {p : Net T K G α} {w a w'} (h : ran o p w = (a, w')) : (a, w') ∈ outcomes o p w := h ▸ ran_mem o p w
theorem ran_bind (p : Net T K G α) (f : α → Net T K G β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem ran_then {p : Net T K G α} {f : α → Net T K G β} {c a c'} (h : ran o p c = (a, c')) : ran o (p >>= f) c = ran o (f a) c' := by rw [ran_bind, h]
theorem ran_map (f : α → β) (p : Net T K G α) (c) : ran o (f <$> p) c = (f (ran o p c).1, (ran o p c).2) := ran_bind o p _ c
theorem ran_ask (x) (k : _ → Net T K G α) (w) : ran o (.ask x k) w = ran o (k (eval o ((modelOnBytes T K G).answer x w)).1) (eval o ((modelOnBytes T K G).answer x w)).2 := eval_bind ..
theorem ran_look (p : Octets G α) (w : Board T K G) : ran o (look T K p) w = (eval o p, w) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem ran_each {n : ℕ} {f : Fin n → Net T K G α} {v : Fin n → α} {c} (h : ∀ i, ran o (f i) c = (v i, c)) : ran o (each n f) c = (v, c) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, ran_then o (h 0), ran_then o (ih fun i => h i.succ)]; exact congrArg (·, c) (Fin.cons_self_tail v)
theorem ran_fall {w : Board T K G} {i} (h : ¬ w.log.Corrupt i) : ran o (fall T K i) w = (some (w.state i), { w with log := w.log.add (.corrupt i) }) := by
  rw [fall, ran_ask, Model.answer, eval_pure, if_pos ⟨trivial, h⟩]; rfl

/-- The machines that the network runs itself, and the game. -/
structure Both (T : Site) (K : MoulinMajority.Kem) (G : Setup) where (d : Party G → Option (Machine G)) (w : Board T K G)
/-- The result of a program behind the host that runs these machines. -/
def runs (p : Net T K G α) (z : Both T K G) : α × Both T K G := let y := ran o (p.serve (acting T K) z.d) z.w; (y.1.1, ⟨y.1.2, y.2⟩)
theorem runs_pure (a : α) (z : Both T K G) : runs o (pure a) z = (a, z) := rfl
theorem runs_bind (p : Net T K G α) (f : α → Net T K G β) (z) : runs o (p >>= f) z = runs o (f (runs o p z).1) (runs o p z).2 := by
  unfold runs; rw [show (p >>= f).serve (acting T K) z.d = p.serve (acting T K) z.d >>= fun r => (f r.1).serve (acting T K) r.2 from Prog.serve_bind .., ran_bind]
theorem runs_then {p : Net T K G α} {f : α → Net T K G β} {z a z'} (h : runs o p z = (a, z')) : runs o (p >>= f) z = runs o (f a) z' := by rw [runs_bind, h]
theorem runs_map (f : α → β) (p : Net T K G α) (z) : runs o (f <$> p) z = (f (runs o p z).1, (runs o p z).2) := runs_bind o p _ z
theorem runs_look (p : Octets G α) (z : Both T K G) : runs o (look T K p) z = (eval o p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem runs_each {n : ℕ} {f : Fin n → Net T K G α} {v : Fin n → α} {z} (h : ∀ i, runs o (f i) z = (v i, z)) : runs o (each n f) z = (v, z) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, runs_then o (h 0), runs_then o (ih fun i => h i.succ), runs_pure]; exact congrArg (·, z) (Fin.cons_self_tail v)
/-- The state of machine i, at the network or in the game. -/
def Both.held (z : Both T K G) (i : Party G) : Machine G := (z.d i).getD (z.w.state i)
/-- The state after a step of machine i. -/
def Both.after (z : Both T K G) (i : Party G) (x : Bid) : Both T K G := let y := stepAt T K o i (z.held i) (.inr x)
  if (z.d i).isSome then ⟨update z.d i (some y.2), z.w⟩ else ⟨z.d, z.w.log.add (.step i 0 (.inr x) y.1 []), update z.w.state i y.2, z.w.shared⟩
/-- The state after the fall of machine i. -/
def Both.fell (z : Both T K G) (i : Party G) : Both T K G := ⟨update z.d i (some (z.w.state i)), { z.w with log := z.w.log.add (.corrupt i) }⟩
/-- The network runs the machines that have fallen. -/
def Both.Taken (z : Both T K G) : Prop := ∀ i, z.w.log.Corrupt i ↔ (z.d i).isSome
variable {o} {z z' : Both T K G} {i j : Party G} {x : Bid}
theorem held_none (h : ¬ (z.d i).isSome) : z.held i = z.w.state i := by rw [Both.held, Option.not_isSome_iff_eq_none.1 h]; rfl
theorem Both.Taken.stands (h : z.Taken) (u : ¬ z.w.log.Corrupt i) : z.w.state i = z.held i := (held_none fun v => u ((h i).2 v)).symm
theorem runs_tell (h : z.Taken) : runs o (tell T K i x) z = ((stepAt T K o i (z.held i) (.inr x)).1, z.after o i x) := by
  have e : runs o (tell T K i x) z = (((ran o (acting T K (.step i 0 (.inr x)) z.d) z.w).1.1).elim {} (·.1),
      ⟨(ran o (acting T K (.step i 0 (.inr x)) z.d) z.w).1.2, (ran o (acting T K (.step i 0 (.inr x)) z.d) z.w).2⟩) := by
    unfold runs
    rw [show (tell T K i x).serve (acting T K) z.d = acting T K (.step i 0 (.inr x)) z.d >>= fun y => pure (y.1.elim {} (·.1), y.2) from rfl, ran_bind]; rfl
  rw [e, acting, Both.after, Both.held]
  cases hd : z.d i with
  | none => rw [Option.elim_none, ran_ask, answer_step, if_pos ⟨fun u => by simpa [hd] using (h i).1 u, nofun⟩]; rfl
  | some s => rw [Option.elim_some, ran_map, ran_look]; rfl
theorem runs_fall (h : ¬ z.w.log.Corrupt i) : runs o (fall T K i) z = (some (z.w.state i), z.fell i) := by
  unfold runs
  rw [show (fall T K i).serve (acting T K) z.d = acting T K (.corrupt i) z.d >>= fun y => pure (y.1, y.2) from rfl, ran_bind, acting, ran_map, ran_fall o h]; rfl
theorem held_fell (h : ¬ (z.d i).isSome) : (z.fell i).held j = z.held j := by
  by_cases u : j = i
  · subst u; rw [held_none h]; simp [Both.held, Both.fell]
  · simp only [Both.held, Both.fell, update_of_ne u]

/-! ## One step for each machine of a set -/
/-- The numbers that the answer y adds under rid. -/
def adds (y : Said G) (rid : Dig) : List ℕ := ((y.mark.filter (·.2.1 = rid)).map (·.2.2)).toList
theorem ages_step (w : Board T K G) (i run x y n st sh j rid) : ages (asRead (⟨w.log.add (.step i run x y n), st, sh⟩ : Board T K G)).log j rid = (if i = j then adds y rid else []) ++ ages (asRead w).log j rid := by
  show ages ((asRead w).log.add (.step i run (x.map id fun _ => .copy 0 0) y n)) j rid = _
  generalize (asRead w).log = l
  obtain ⟨_, _, _ | ⟨_, r, k⟩, _⟩ := y
  · simp [ages, Log.add, adds]
  · by_cases u : i = j <;> by_cases v : r = rid <;> simp [ages, Log.add, adds, u, v, Option.filter]
theorem ran_of_age {W : Gear G} {w : Log (layered W)} {i rid k} (m : k ∈ ages w i rid) : ∃ t, Ran w t rid := by
  obtain ⟨e, m, u⟩ := List.mem_filterMap.1 m
  rcases e with ⟨_, _, _, ⟨_, _, _ | ⟨t, r, n⟩, _⟩, _⟩ | _ <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some] at u
  exact ⟨t, _, _, _, _, n, _, m, u.1.2 ▸ rfl⟩
theorem read_step {w : Board T K G} {i run x y n} : .step i run x y n ∈ (asRead w).log.events ↔ ∃ x', .step i run x' y n ∈ w.log.events ∧ x = x'.map id fun _ => .copy 0 0 := by
  refine List.mem_map.trans ⟨fun ⟨e, m, u⟩ => ?_, fun ⟨_, m, u⟩ => ⟨_, m, u ▸ rfl⟩⟩
  rcases e with _ | _ <;> cases u
  exact ⟨_, m, rfl⟩
theorem read_bad {w : Board T K G} {i} : (asRead w).log.Corrupt i ↔ w.log.Corrupt i := by
  refine List.mem_map.trans ⟨fun ⟨e, m, u⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  rcases e with _ | _ <;> cases u
  exact m
theorem mem_fallen {w : Board T K G} {i} : i ∈ fallen w ↔ w.log.Corrupt i := by simp [fallen]
theorem read_fallen (w : Board T K G) : ({j | (asRead w).log.Corrupt j} : Finset (Party G)) = fallen w := by ext j; simp [fallen, read_bad]
/-- From z to z' the machines of s took the orders x, gave the answers y and went to the states d. -/
structure Went (s : Finset (Party G)) (x : Party G → Bid) (y : Words G) (d : Party G → Machine G) (z z' : Both T K G) : Prop where
  taken : z'.Taken
  held : ∀ i, z'.held i = if i ∈ s then d i else z.held i
  frozen : ∀ i, z.w.log.Corrupt i → z'.w.state i = z.w.state i
  shared : z'.w.shared = z.w.shared
  ages : ∀ i rid, ages (asRead z'.w).log i rid = (if i ∈ s ∧ ¬ z.w.log.Corrupt i then adds (y i) rid else []) ++ ages (asRead z.w).log i rid
  events : ∀ e, e ∈ z'.w.log.events ↔ e ∈ z.w.log.events ∨ ∃ i ∈ s, ¬ z.w.log.Corrupt i ∧ e = .step i 0 (.inr (x i)) (y i) []
theorem Went.corrupt {s x y d} (h : Went s x y d z z') (i) : z'.w.log.Corrupt i ↔ z.w.log.Corrupt i := by simp [Log.Corrupt, h.events]
theorem went_one (h : z.Taken) {x : Party G → Bid} (y : Party G → Said G × Machine G) (e : stepAt T K o i (z.held i) (.inr (x i)) = y i) :
    Went {i} x (fun j => (y j).1) (fun j => (y j).2) z (z.after o i (x i)) := by
  unfold Both.after; dsimp only
  rw [e]
  split_ifs with u
  · have c := (h i).2 u
    refine ⟨fun j => ?_, fun j => ?_, fun _ _ => rfl, rfl, fun j rid => by rw [if_neg fun v => v.2 (mem_singleton.1 v.1 ▸ c)]; rfl, fun e => by simp [c]⟩ <;> by_cases v : j = i
    · subst v; simp [c]
    · simpa only [update_of_ne v] using h j
    · subst v; simp [Both.held]
    · simp [Both.held, v]
  · have c : ¬ z.w.log.Corrupt i := fun v => u ((h i).1 v)
    refine ⟨fun j => by simpa [Log.Corrupt, Log.add] using h j, fun j => ?_, fun j v => update_of_ne (by rintro rfl; exact c v) .., rfl, fun j rid => ?_,
      fun e => by simp only [Log.add, List.mem_cons, mem_singleton, exists_eq_left, c, not_false_eq_true, true_and]; exact or_comm⟩
    · by_cases v : j = i
      · subst v; rw [held_none (by exact u), if_pos (mem_singleton_self _)]; exact update_self ..
      · simp [Both.held, v]
    · rw [ages_step]
      by_cases v : i = j
      · subst v; simp [c]
      · simp [v, Ne.symm v]
theorem runs_some (s : Finset (Party G)) (x : Party G → Bid) {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (z : Both T K G) (h : z.Taken) :
    let y := fun i => stepAt T K o i (z.held i) (.inr (x i))
    ∃ z', runs o (each n fun j => if e j ∈ s then tell T K (e j) (x (e j)) else pure {}) z = (fun j => if e j ∈ s then (y (e j)).1 else {}, z') ∧
      Went (s ∩ univ.image e) x (fun i => (y i).1) (fun i => (y i).2) z z' := by
  induction n generalizing z with
  | zero => exact ⟨z, Prod.ext (Subsingleton.elim _ _) rfl, h, by simp, fun _ _ => rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    intro y
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have out : e 0 ∉ s ∩ univ.image fun j : Fin n => e j.succ := fun m => by
      obtain ⟨j, -, u⟩ := mem_image.1 (mem_inter.1 m).2; exact ne j u
    have mem (i) : i ∈ s ∩ univ.image e ↔ i = e 0 ∧ e 0 ∈ s ∨ i ∈ s ∩ univ.image fun j : Fin n => e j.succ := by
      simp only [mem_inter, mem_image, mem_univ, true_and, Fin.exists_fin_succ]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun u => .inl ⟨u.symm, u ▸ a⟩) fun u => .inr ⟨a, u⟩, fun u => u.elim (fun u => ⟨u.1 ▸ u.2, .inl u.1.symm⟩) fun u => ⟨u.1, .inr u.2⟩⟩
    by_cases h0 : e 0 ∈ s
    · have w₀ := went_one (o := o) (i := e 0) (x := x) h y rfl
      have same (i) (u : i ≠ e 0) : (z.after o (e 0) (x (e 0))).held i = z.held i := by rw [w₀.held, if_neg (by simpa using u)]
      have off (i) (m : i ∈ s ∩ univ.image fun j : Fin n => e j.succ) : i ≠ e 0 := fun u => out (u ▸ m)
      obtain ⟨z', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) _ w₀.taken
      refine ⟨z', ?_, w.taken, fun i => ?_, fun i u => (w.frozen i ((w₀.corrupt i).2 u)).trans (w₀.frozen i u), w.shared.trans w₀.shared, fun i rid => ?_, fun ev => ?_⟩
      · rw [each_succ, if_pos h0, runs_then o (runs_tell h), runs_then o r, runs_pure]
        refine congrArg (·, z') (funext fun j => ?_)
        refine Fin.cases (if_pos h0).symm (fun j => ?_) j
        simp only [Fin.cons_succ, same _ (ne j), y]
      · rw [w.held]
        by_cases u : i = e 0
        · subst u; rw [if_neg out, if_pos ((mem _).2 (.inl ⟨rfl, h0⟩)), w₀.held, if_pos (mem_singleton_self _)]
        · simp only [mem, u, false_and, false_or, same i u, y]
      · rw [w.ages, w₀.ages, w₀.corrupt]
        by_cases u : i = e 0
        · subst u; simp only [out, false_and, if_false, (mem _).2 (.inl ⟨rfl, h0⟩), mem_singleton, true_and, List.nil_append, y]
        · simp only [mem, u, false_and, false_or, same i u, mem_singleton, if_false, List.nil_append, y]
      · rw [w.events, w₀.events, or_assoc]
        refine or_congr_right ⟨fun u => u.elim (fun ⟨i, a, b⟩ => ⟨i, (mem i).2 (.inl ⟨mem_singleton.1 a, h0⟩), b⟩) fun ⟨i, a, b, c⟩ =>
          ⟨i, (mem i).2 (.inr a), (w₀.corrupt i).not.1 b, by rw [c]; simp only [same i (off i a), y]⟩, fun ⟨i, a, b, c⟩ => ?_⟩
        rcases (mem i).1 a with ⟨rfl, -⟩ | a
        exacts [.inl ⟨_, mem_singleton_self _, b, c⟩, .inr ⟨i, a, (w₀.corrupt i).not.2 b, by rw [c]; simp only [same i (off i a), y]⟩]
    · obtain ⟨z', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) z h
      have : s ∩ univ.image e = s ∩ univ.image fun j : Fin n => e j.succ := ext fun i => by rw [mem]; simp [h0]
      refine ⟨z', ?_, this ▸ w⟩
      rw [each_succ, if_neg h0, runs_then o (runs_pure o _ z), runs_then o r, runs_pure]
      refine congrArg (·, z') (funext fun j => ?_)
      exact Fin.cases (if_neg h0).symm (fun j => rfl) j
theorem runs_toEach {s : Finset (Party G)} {x : Party G → Bid} (h : z.Taken) {y : Words G} {d} (e : ∀ i ∈ s, stepAt T K o i (z.held i) (.inr (x i)) = (y i, d i))
    (off : ∀ i ∉ s, y i = {}) : ∃ z', runs o (toEach T K s x) z = (y, z') ∧ Went s x y d z z' := by
  obtain ⟨z', r, w⟩ := runs_some (o := o) s x id injective_id z h
  rw [image_id, inter_univ] at w
  refine ⟨z', r.trans (congrArg (·, z') (funext fun i => ?_)), w.taken, fun i => (w.held i).trans (ite_congr rfl (fun u => congrArg Prod.snd (e i u)) fun _ => rfl), w.frozen, w.shared,
    fun i rid => (w.ages i rid).trans (congrArg (· ++ _) (ite_congr rfl (fun u => by dsimp only; rw [e i u.1]) fun _ => rfl)),
    fun ev => (w.events ev).trans (or_congr_right (exists_congr fun i => and_congr_right fun u => by dsimp only; rw [e i u]))⟩
  dsimp only [id]; split_ifs with u
  exacts [congrArg Prod.fst (e i u), (off i u).symm]

/-! ## Falls -/
/-- From z to z' the machines of F fell, and nothing else happened. -/
structure Fell (F : Party G → Prop) (z z' : Both T K G) : Prop where
  (taken : z'.Taken) (held : ∀ i, z'.held i = z.held i) (state : z'.w.state = z.w.state) (shared : z'.w.shared = z.w.shared)
  (ages : ∀ i rid, ages (asRead z'.w).log i rid = ages (asRead z.w).log i rid) (events : ∀ e, e ∈ z'.w.log.events ↔ e ∈ z.w.log.events ∨ ∃ i, F i ∧ e = .corrupt i)
theorem runs_falls (F : Party G → Prop) [DecidablePred F] {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (z : Both T K G) (h : z.Taken) (u : ∀ j, F (e j) → ¬ z.w.log.Corrupt (e j))
    {γ : Type} (f : Option (Machine G) → γ) (a : γ) : ∃ z', runs o (each n fun j => if F (e j) then f <$> fall T K (e j) else pure a) z =
      (fun j => if F (e j) then f (some (z.held (e j))) else a, z') ∧ Fell (fun i => F i ∧ ∃ j, e j = i) z z' := by
  induction n generalizing z with
  | zero => exact ⟨z, Prod.ext (Subsingleton.elim _ _) rfl, h, fun _ => rfl, rfl, rfl, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    by_cases h0 : F (e 0)
    · have c := u 0 h0
      have c' : ¬ (z.d (e 0)).isSome := fun v => c ((h _).2 v)
      have t : (z.fell (e 0)).Taken := fun j => by
        by_cases v : j = e 0
        · subst v; simp [Both.fell, Log.Corrupt, Log.add]
        · simpa [Both.fell, Log.Corrupt, Log.add, v] using h j
      obtain ⟨z', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) _ t fun j v m =>
        (List.mem_cons.1 m).elim (fun m => ne j (by injection m)) (u _ v)
      refine ⟨z', ?_, w.taken, fun i => (w.held i).trans (held_fell c'), w.state, w.shared, w.ages, fun ev => ?_⟩
      · rw [each_succ, if_pos h0, runs_bind, runs_map, runs_fall c, runs_then o r, runs_pure]
        refine congrArg (·, z') (funext fun j => ?_)
        refine Fin.cases (by rw [Fin.cons_zero, if_pos h0, held_none c']) (fun j => ?_) j
        simp only [Fin.cons_succ, held_fell c']
      · rw [w.events]
        simp only [Both.fell, Log.add, List.mem_cons, Fin.exists_fin_succ]
        constructor
        · rintro ((rfl | m) | ⟨i, ⟨a, b⟩, c⟩)
          exacts [.inr ⟨_, ⟨h0, .inl rfl⟩, rfl⟩, .inl m, .inr ⟨i, ⟨a, .inr b⟩, c⟩]
        · rintro (m | ⟨i, ⟨a, rfl | b⟩, c⟩)
          exacts [.inl (.inr m), .inl (.inl c), .inr ⟨i, ⟨a, b⟩, c⟩]
    · obtain ⟨z', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) z h fun j => u _
      refine ⟨z', ?_, w.taken, w.held, w.state, w.shared, w.ages, fun ev => (w.events ev).trans (or_congr_right (exists_congr fun i => and_congr_left fun _ =>
        and_congr_right fun a => ?_))⟩
      · rw [each_succ, if_neg h0, runs_then o (runs_pure o _ z), runs_then o r, runs_pure]
        refine congrArg (·, z') (funext fun j => ?_)
        exact Fin.cases (if_neg h0).symm (fun j => rfl) j
      · rw [Fin.exists_fin_succ]; exact ⟨.inr, fun v => v.resolve_left fun v => h0 (v ▸ a)⟩
theorem Fell.corrupt {F} (h : Fell F z z') (i) : z'.w.log.Corrupt i ↔ z.w.log.Corrupt i ∨ F i := by simp [Log.Corrupt, h.events]
theorem Fell.step {F} (h : Fell F z z') {i run x y n} : .step i run x y n ∈ z'.w.log.events ↔ .step i run x y n ∈ z.w.log.events := by simp [h.events]
theorem ran_falls (F : Finset (Party G)) {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (w : Board T K G) (u : ∀ j, ¬ w.log.Corrupt (e j)) :
    ∃ w', ran o (each n fun j => if e j ∈ F then fall T K (e j) else pure none) w = (fun j => if e j ∈ F then some (w.state (e j)) else none, w') ∧ w'.state = w.state ∧
      (∀ x, x ∈ w'.log.events ↔ x ∈ w.log.events ∨ ∃ j, e j ∈ F ∧ x = .corrupt (e j)) ∧ ∀ k rid, ages (asRead w').log k rid = ages (asRead w).log k rid := by
  induction n generalizing w with
  | zero => exact ⟨w, Prod.ext (Subsingleton.elim _ _) rfl, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    rw [each_succ]
    by_cases c : e 0 ∈ F
    · obtain ⟨w', r, a, b, g⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) { w with log := w.log.add (.corrupt (e 0)) }
        fun j m => (List.mem_cons.1 m).elim (fun m => ne j (by injection m)) (u _)
      refine ⟨w', ?_, a, fun x => by rw [b, Fin.exists_fin_succ]; simp only [Log.add, List.mem_cons, c, true_and]; tauto, g⟩
      rw [if_pos c, ran_then o (ran_fall o (u 0)), ran_then o r]
      exact congrArg (·, w') (funext fun j => Fin.cases (if_pos c).symm (fun _ => rfl) j)
    · obtain ⟨w', r, a, b, g⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) w fun j => u _
      refine ⟨w', ?_, a, fun x => by rw [b, Fin.exists_fin_succ]; simp [c], g⟩
      rw [if_neg c, ran_then o (a := none) (c' := w) rfl, ran_then o r]
      exact congrArg (·, w') (funext fun j => Fin.cases (if_neg c).symm (fun _ => rfl) j)

/-- While the network takes no machine, the host changes nothing. -/
theorem runs_idle (p : Net T K G α) (w : Board T K G) (h : ∀ i, ¬ ((runs o p ⟨fun _ => none, w⟩).2.d i).isSome) :
    ran o p w = ((runs o p ⟨fun _ => none, w⟩).1, (runs o p ⟨fun _ => none, w⟩).2.w) := by
  have step (x : Threshold.Move (onBytes T K G)) (k : x.Reply → Net T K G α) (z : Both T K G) : runs o (.ask x k) z =
      runs o (k (ran o (acting T K x z.d) z.w).1.1) ⟨(ran o (acting T K x z.d) z.w).1.2, (ran o (acting T K x z.d) z.w).2⟩ := by
    unfold runs; rw [show (Prog.ask x k).serve (acting T K) z.d = acting T K x z.d >>= fun y => (k y.1).serve (acting T K) y.2 from rfl, ran_bind]
  have keep (p : Net T K G α) : ∀ (z : Both T K G) i, (z.d i).isSome → ((runs o p z).2.d i).isSome := by
    induction p with
    | ret a => exact fun _ _ u => u
    | draw q k ih => exact ih _
    | ask x k ih =>
      intro z i u
      rw [step]; refine ih _ _ i ?_
      have up (j y) : (update z.d j (some y) i).isSome := by
        by_cases e : i = j
        · subst e; simp
        · rwa [update_of_ne e]
      cases x with
      | oracle y => exact u
      | ideal _ y => rw [show acting T K (.ideal _ y) z.d = .ask _ fun y => .ret (y, z.d) from rfl, ran_ask]; exact u
      | corrupt j =>
        rw [acting, ran_map]; dsimp only
        cases (ran o (fall T K j) z.w).1
        exacts [u, up ..]
      | step j run y =>
        rw [acting]
        cases z.d j
        · rw [Option.elim_none, ran_ask]; exact u
        · rw [Option.elim_some, ran_map]; exact up ..
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact ih _ _ h
  | ask x k ih =>
    rw [step] at h ⊢
    rw [ran_ask]
    cases x with
    | oracle y => exact ih _ _ h
    | ideal c y => rw [show acting T K (.ideal c y) (fun _ => none) = .ask _ fun y => .ret (y, fun _ => none) from rfl, ran_ask] at h ⊢; exact ih _ _ h
    | step j run y => rw [acting, Option.elim_none, ran_ask] at h ⊢; exact ih _ _ h
    | corrupt j =>
      rw [acting, ran_map, fall, ran_ask] at h ⊢
      generalize eval o ((modelOnBytes T K G).answer (.corrupt j) w) = y at h ⊢
      obtain ⟨_ | s, w'⟩ := y
      · exact ih _ _ h
      · exact (h j (keep _ _ j (by simp [ran, Prog.serve]))).elim
theorem ran_of_runs {p : Net T K G α} {w a} (e : runs o p ⟨fun _ => none, w⟩ = (a, z)) (t : z.Taken) (c : ∀ i, ¬ z.w.log.Corrupt i) : ran o p w = (a, z.w) := by
  rw [runs_idle p w (by rw [e]; exact fun i u => c i ((t i).2 u)), e]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
