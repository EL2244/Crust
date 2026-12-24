import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Falls
/-! # A network with fixed inputs at a fixed table, across the fall of one machine -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {N : Setting G V} (o : Tables G)

/-- The result of a program of the network. -/
def ran (p : Net N α) (w : Config (onBytes N)) : α × Config (onBytes N) := eval o (p.serve (modelOnBytes N).answer w)
theorem ran_mem (p : Net N α) (w) : ran o p w ∈ outcomes o p w := MoulinMajority.Sealed.Seen.eval_mem o _
theorem ran_bind (p : Net N α) (f : α → Net N β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (serve_seq ..)).trans (eval_bind ..)
theorem ran_map (f : α → β) (p : Net N α) (c) : ran o (f <$> p) c = (f (ran o p c).1, (ran o p c).2) := ran_bind o p _ c
theorem ran_oracles (p : Octets G α) (w : Config (onBytes N)) : ran o (p.via fun z => (.ask (.oracle z) .ret : Net N _)) w = (eval o p, w) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The machines that the network runs itself, and the game. -/
structure Both (N : Setting G V) where (d : Party G → Option (Store G × Desk G V)) (w : Config (onBytes N))
/-- The result of a program behind the host that runs these machines. -/
def runs (p : Net N α) (z : Both N) : α × Both N := let y := ran o (p.serve (acting N) z.d) z.w; (y.1.1, ⟨y.1.2, y.2⟩)
theorem runs_bind (p : Net N α) (f : α → Net N β) (z) : runs o (p >>= f) z = runs o (f (runs o p z).1) (runs o p z).2 := by
  unfold runs; rw [show (p >>= f).serve (acting N) z.d = p.serve (acting N) z.d >>= fun r => (f r.1).serve (acting N) r.2 from Prog.serve_bind .., ran_bind]
theorem runs_then {p : Net N α} {f : α → Net N β} {z a z'} (h : runs o p z = (a, z')) : runs o (p >>= f) z = runs o (f a) z' := by rw [runs_bind, h]
theorem runs_low (p : X α) (z : Both N) : runs o (p.via fun z => (.ask (.oracle (.inl z)) .ret : Net N _)) z = (eval (fun z => o (.inl z)) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The steps of machine j, newest first. -/
def stepsOf (z : Config (onBytes N)) (j : Party G) : List ((Command (types G V) ⊕ Bid) × Said G) :=
  z.log.events.filterMap fun | .step i _ x y _ => if i = j then some (x, y) else none | _ => none
theorem mem_steps {z : Config (onBytes N)} {j x y} : (x, y) ∈ stepsOf z j ↔ ∃ run n, .step j run x y n ∈ z.log.events := by
  rw [stepsOf, List.mem_filterMap]
  refine ⟨fun ⟨e, m, u⟩ => ?_, fun ⟨_, _, m⟩ => ⟨_, m, if_pos rfl⟩⟩
  rcases e with ⟨i, run, x', y', n⟩ | _
  · dsimp only at u; split_ifs at u with c; cases u; cases c; exact ⟨run, n, m⟩
  · cases u
theorem inputs_steps (z : Config (onBytes N)) (j) : inputs z j = (stepsOf z j).reverse.map (·.1) := by
  rw [inputs, stepsOf, ← List.filterMap_reverse, List.map_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with _ | _
  · dsimp only; split_ifs <;> rfl
  · rfl
theorem ages_steps (z : Config (onBytes N)) (j rid) : ages (asRead z).log j rid = (stepsOf z j).filterMap fun y => (y.2.2.filter (·.2.1 = rid)).map (·.2.2) := by
  rw [ages, stepsOf, List.filterMap_filterMap, show (asRead z).log.events = z.log.events.map _ from rfl, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨i, _, _, ⟨_, _ | ⟨_, r, _⟩⟩, _⟩ | _
  · by_cases u : i = j <;> simp [u]
  · by_cases u : i = j <;> by_cases v : r = rid <;> simp [u, v]
  · rfl

variable (N) (x : ℕ → Party G → Command (types G V) ⊕ Bid) (w₀ : Config (onBytes N))
/-- The state of machine j after its first k inputs. -/
def trail (j : Party G) : ℕ → Store G × Desk G V
  | 0 => w₀.state j
  | k + 1 => (stepOf N o j (trail j k) (x k j)).2
/-- What it says to input k. -/
def heard (j : Party G) (k : ℕ) : Said G := (stepOf N o j (trail N o x w₀ j k) (x k j)).1
theorem trail_store (j) : ∀ k, (trail N o x w₀ j k).1 = (w₀.state j).1
  | 0 => rfl
  | k + 1 => (stepOf_store ..).trans (trail_store j k)
variable (i : Party G) (n : ℕ)
/-- Machine j has taken c j inputs. If the flag is set, machine i has fallen after n inputs, and the network runs it. -/
structure Along (c : Party G → ℕ) (fell : Prop) (z : Both N) : Prop where
  held : ∀ j, (z.d j).getD (z.w.state j) = trail N o x w₀ j (c j)
  taken : ∀ j, (z.d j).isSome ↔ j = i ∧ fell
  bad : ∀ j, z.w.log.Corrupt j ↔ j = i ∧ fell
  frozen : fell → z.w.state i = trail N o x w₀ i n
  steps : ∀ j, stepsOf z.w j = ((List.range (if j = i ∧ fell then n else c j)).map fun k => (x k j, heard N o x w₀ j k)).reverse
  pub : z.w.log.pub = w₀.log.pub
variable {N o x w₀ i n} {c : Party G → ℕ} {fell : Prop} {z : Both N}
theorem Along.tell (one : ∀ j k k', (x k j).isLeft → (x k' j).isLeft → k = k') (h : Along N o x w₀ i n c fell z) (j) :
    ∃ z', runs o (tell N j 0 (x (c j) j)) z = ((heard N o x w₀ j (c j)).1, z') ∧ Along N o x w₀ i n (update c j (c j + 1)) fell z' := by
  have e : runs o (Witness.tell N j 0 (x (c j) j)) z = let y := ran o (acting N (.step j 0 (x (c j) j)) z.d) z.w; (y.1.1.elim .nothing (·.1.1), ⟨y.1.2, y.2⟩) := by
    unfold runs
    rw [show (Witness.tell N j 0 (x (c j) j)).serve (acting N) z.d = acting N (.step j 0 (x (c j) j)) z.d >>= fun y => pure (y.1.elim .nothing (·.1.1), y.2) from rfl, ran_bind]
    rfl
  have held := h.held j
  rw [e, acting]
  rcases hd : z.d j with _ | s <;> rw [hd] at held
  · have up : ¬ (j = i ∧ fell) := fun u => by simpa [hd] using (h.taken j).2 u
    have held : z.w.state j = _ := held
    have go : eval o ((modelOnBytes N).answer (.step j 0 (x (c j) j)) z.w) = _ := eval_of (fixed_step.trans (congrArg _ (if_pos ⟨(h.bad j).not.2 up, fun l t ⟨_, _, m⟩ => by
      have := mem_steps.2 ⟨_, _, m⟩
      rw [h.steps, if_neg up, List.mem_reverse, List.mem_map] at this
      obtain ⟨k, lt, u⟩ := this
      exact (List.mem_range.1 lt).ne (one j _ _ (by rw [(Prod.mk.inj u).1]; rfl) l)⟩)))
    refine ⟨⟨z.d, stepped o z.w j 0 (x (c j) j)⟩, ?_, fun a => ?_, h.taken, fun a => Iff.trans (by simp [stepped, Log.Corrupt, Log.add]) (h.bad a), fun u => ?_,
      fun a => ?_, h.pub⟩
    · rw [Option.elim_none, show ran o (.ask _ _) z.w = _ from (eval_bind ..).trans (by rw [go]), held]; rfl
    · by_cases u : a = j
      · subst u; simp only [hd, stepped, update_self, held]; rfl
      · simp only [stepped, update_of_ne u]; exact h.held a
    · exact (update_of_ne (fun v => up ⟨v.symm, u⟩) ..).trans (h.frozen u)
    · by_cases u : a = j
      · subst u
        have := h.steps a
        rw [if_neg up] at this
        rw [if_neg up, update_self, List.range_succ, List.map_append, List.reverse_append, ← this]
        simp [stepsOf, stepped, Log.add, held, heard]
      · rw [update_of_ne u, ← h.steps]; simp [stepsOf, stepped, Log.add, Ne.symm u]
  · obtain ⟨rfl, fl⟩ := (h.taken j).1 (by simp [hd])
    obtain rfl : s = _ := held
    refine ⟨⟨update z.d j (some (trail N o x w₀ j (c j + 1))), z.w⟩, by rw [Option.elim_some, ran_map, ran_oracles]; rfl, fun a => ?_, fun a => ?_, h.bad, h.frozen,
      fun a => ?_, h.pub⟩ <;> by_cases u : a = j
    · subst u; simp only [update_self]; rfl
    · simp only [update_of_ne u]; exact h.held a
    · subst u; simp [fl]
    · simp only [update_of_ne u]; exact h.taken a
    · subst u; simpa only [true_and, if_pos fl] using h.steps a
    · rw [update_of_ne u]; exact h.steps a
theorem Along.fall (h : Along N o x w₀ i n c False z) (e : c i = n) : ∃ y z', runs o (fall N i) z = (y, z') ∧ Along N o x w₀ i n c True z' := by
  have none (j) : z.d j = none := by simpa using h.taken j
  have held (j) : z.w.state j = trail N o x w₀ j (c j) := by simpa only [none, Option.getD_none] using h.held j
  have go : ran o (Witness.fall N i) z.w = (some (z.w.state i), { z.w with log := z.w.log.add (.corrupt i) }) :=
    (eval_bind ..).trans (by rw [answer_fall (by simp [h.bad])]; rfl)
  refine ⟨some (z.w.state i), ⟨update z.d i (some (z.w.state i)), { z.w with log := z.w.log.add (.corrupt i) }⟩, ?_, fun a => ?_, fun a => ?_, fun a => ?_,
    fun _ => e ▸ held i, fun a => ?_, h.pub⟩
  · unfold runs
    rw [show (Witness.fall N i).serve (acting N) z.d = acting N (.corrupt i) z.d >>= fun y => pure (y.1, y.2) from rfl, ran_bind, acting, ran_map, go]; rfl
  · by_cases u : a = i
    · subst u; simpa only [update_self, Option.getD_some] using held a
    · simp only [update_of_ne u]; exact h.held a
  · by_cases u : a = i
    · subst u; simp
    · simp [u, none]
  · have : Event.corrupt a ∉ z.w.log.events := by simpa [Log.Corrupt] using h.bad a
    simp [Log.Corrupt, Log.add, this]
  · have := h.steps a
    rw [if_neg (by simp)] at this
    refine Eq.trans (Eq.trans (by simp [stepsOf, Log.add]) this) (congrArg (fun m => ((List.range m).map _).reverse) ?_)
    split_ifs with u
    exacts [u.1 ▸ e, rfl]
theorem Along.tells (one : ∀ j k k', (x k j).isLeft → (x k' j).isLeft → k = k') {m k : ℕ} (e : Fin m → Party G) (inj : Injective e) (h : Along N o x w₀ i n c fell z)
    (at' : ∀ j, c (e j) = k) : ∃ z' c', runs o (each m fun j => Witness.tell N (e j) 0 (x k (e j))) z = (fun j => (heard N o x w₀ (e j) k).1, z') ∧
      Along N o x w₀ i n c' fell z' ∧ (∀ j, c' (e j) = k + 1) ∧ ∀ a, (∀ j, e j ≠ a) → c' a = c a := by
  induction m generalizing z c with
  | zero => exact ⟨z, c, Prod.ext (Subsingleton.elim _ _) rfl, h, nofun, fun _ _ => rfl⟩
  | succ m ih =>
    have ne (j : Fin m) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    obtain ⟨z₁, r₁, h₁⟩ := h.tell one (e 0)
    rw [at'] at r₁ h₁
    obtain ⟨z', c', r, h', a, b⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) h₁ fun j => (update_of_ne (ne j) ..).trans (at' _)
    refine ⟨z', c', ?_, h', Fin.cases ((b _ ne).trans (update_self ..)) a, fun y u => (b y fun j => u j.succ).trans (update_of_ne (u 0).symm ..)⟩
    rw [each_succ, runs_then o r₁, runs_then o r]
    exact congrArg (·, z') (funext (Fin.cases rfl fun _ => rfl))
/-- The first m turns, with the fall before turn n. -/
theorem along_turns (one : ∀ j k k', (x k j).isLeft → (x k' j).isLeft → k = k') (fresh : w₀.log.events = []) : ∀ m, ∃ z,
    runs o ((List.range m).mapM fun k => do
      if k = n then discard (fall N i)
      each G.n fun j => tell N j 0 (x k j)) ⟨fun _ => none, w₀⟩ = ((List.range m).map fun k j => (heard N o x w₀ j k).1, z) ∧
      Along N o x w₀ i n (fun _ => m) (n < m) z
  | 0 => ⟨⟨fun _ => none, w₀⟩, rfl, fun _ => rfl, by simp, by simp [Log.Corrupt, fresh], nofun, by simp [stepsOf, fresh], rfl⟩
  | m + 1 => by
    obtain ⟨z, r, h⟩ := along_turns one fresh m
    obtain ⟨z₁, r₁, h₁⟩ : ∃ z₁, (∀ p : Net N (Party G → Word G), runs o (if m = n then discard (fall N i) >>= fun _ => p else p) z = runs o p z₁) ∧
        Along N o x w₀ i n (fun _ => m) (n < m + 1) z₁ := by
      by_cases u : m = n
      · subst u
        obtain ⟨y, z₁, r₁, h₁⟩ := Along.fall (o := o) (x := x) (w₀ := w₀) (i := i) (n := m) (c := fun _ => m) (by simpa only [lt_self_iff_false] using h) rfl
        refine ⟨z₁, fun p => ?_, by simpa only [lt_add_one] using h₁⟩
        simp only [if_true]
        exact runs_then o (a := ()) ((runs_bind o _ _ z).trans (by rw [r₁]; rfl))
      · exact ⟨z, fun p => by rw [if_neg u], by simpa only [show n < m + 1 ↔ n < m by omega] using h⟩
    obtain ⟨z', c', r', h', a, -⟩ := h₁.tells one id injective_id (k := m) fun _ => rfl
    obtain rfl : c' = fun _ => m + 1 := funext a
    refine ⟨z', ?_, h'⟩
    rw [List.range_succ, List.mapM_append, runs_then o r, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, List.map_append]
    exact (runs_then o ((r₁ _).trans r')).trans rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
