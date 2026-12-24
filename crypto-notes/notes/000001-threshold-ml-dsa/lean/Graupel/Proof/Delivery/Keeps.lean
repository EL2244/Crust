import Graupel.Proof.Delivery.Plan
import Graupel.Proof.Top.OutKeys
open Common.Hop Graupel.Out Graupel.Proof.Sign.Table
/-! # Graupel: with the PRF's real keys, the reduction to the PRF plays the run of luck

The proof follows the PRF hop of the claim on forgery. The run of luck draws one key for each pair of parties. The
reduction's game draws the keys of pairs of honest parties, and the reduction draws the others. Mixed, they are one uniform
draw, and the two runs agree step by step but for the keys that the states store, which no call reads. -/
noncomputable section
namespace Graupel.Luck.Keep
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val)
open Common (via_ite)
open Graupel.Proof.Sign.Table (via_call via_self via_sample via_each)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_const map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open scoped ENNReal

theorem map_decide (p : PMF Prop) : p.map (fun b => decide b) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · intro b hb
    have : ¬ b := fun h => hb (eq_true h)
    simp [this]

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes)
  (a : Attempt)
/-- The last step of luck: some attempt is lucky. -/
def luckLast (κ : Keys) (r : Record) (g : Config (scheme F T N)) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => ∃ a, ok a) <$> each 56 (lucky F T N κ t r g)
/-- The program of luck. -/
def luckRun : Prog Oracle Oracle.Ans Prop := do
  let κ ← keyGen; let co ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let (r, g) ← (firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer
    ⟨⟨κ.table, C.toList.map .corrupt⟩, seated F T N κ co K, ()⟩
  luckLast F T N t κ r g
theorem luck_eq : luck F T N C t I msg = (Env.random Oracle.dist).Pr (luckRun F T N C t I msg) := rfl
theorem luck_lazy : luck F T N C t I msg =
    (lazy Oracle.dist ((fun b => decide b) <$> luckRun F T N C t I msg) (fun _ => none) true).toReal := by
  rw [luck_eq, Env.Pr, law_random, lazy_map, map_decide]
/-- The parts of the reduction's layer, with their types written out. -/
def firstD : Prog Calls Calls.Ans (Given E × (Conf F T N × Unit) × Keys) := (toPrf F T N C t a).first ()
def hostD (x : Move (scheme F T N)) (s : (Conf F T N × Unit) × Keys) :
    Prog Calls Calls.Ans (Move.Reply x × (Conf F T N × Unit) × Keys) := (toPrf F T N C t a).host x s
def lastD (r : Record) (s : (Conf F T N × Unit) × Keys) : Prog Calls Calls.Ans Bool := (toPrf F T N C t a).last r s
theorem run_eq : (toPrf F T N C t a).run (coordinator F T N t I msg) () =
    aside Oracle.dist (play (firstD F T N C t a) (hostD F T N C t a) (lastD F T N C t a) (coordinator F T N t I msg)) := rfl

/-! ## The run of luck as a play -/
/-- The keys of pairs with a corrupt party from K₀, the others from K. -/
def mixed (K₀ K : Party × Party → Key) : Party × Party → Key := fun c =>
  @ite _ (c.1 ∈ C ∨ c.2 ∈ C) (Classical.propDecidable _) (K₀ c) (K c)
/-- The dealer's draws of luck, with the keys of honest pairs fixed to K. -/
def firstL (K : Party × Party → Key) : Prog Oracle Oracle.Ans (Given E × Keys × Conf F T N) := do
  let κ ← keyGen; let co ← sample (unif (Fin (T - 1) → RQ)); let K₀ ← sample (unif (Party × Party → Key))
  let state := seated F T N κ co (mixed C K₀ K)
  pure ((κ.table, fun i => if i ∈ C then some (state i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩)
def hostL (x : Move (scheme F T N)) (s : Keys × Conf F T N) : Prog Oracle Oracle.Ans (x.Reply × Keys × Conf F T N) :=
  (fun r => (r.1, s.1, r.2)) <$> (model F T N).answer x s.2
def lastL (r : Record) (s : Keys × Conf F T N) : Prog Oracle Oracle.Ans Bool :=
  (fun b => decide b) <$> luckLast F T N t s.1 r s.2

set_option maxRecDepth 20000 in
theorem luck_play (g : (z : Oracle) → z.Ans) : fixed g ((fun b => decide b) <$> luckRun F T N C t I msg) true =
    avg (unif (Party × Party → Key)) fun K => fixed g (play (firstL F T N C K) (hostL F T N) (lastL F T N t)
      (coordinator F T N t I msg)) true := by
  have lhs : fixed g ((fun b => decide b) <$> luckRun F T N C t I msg) true =
      avg (fixed g keyGen) fun κ => avg (unif (Fin (T - 1) → RQ)) fun co => avg (unif (Party × Party → Key)) fun K =>
        fixed g ((firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer
          ⟨⟨κ.table, C.toList.map .corrupt⟩, seated F T N κ co K, ()⟩ >>= fun x => lastL F T N t x.1 (κ, x.2)) true := by
    simp only [luckRun, then_map, fixed_bind, fixed_sample, bind_true]
    rfl
  have rhs (K : Party × Party → Key) : fixed g (play (firstL F T N C K) (hostL F T N) (lastL F T N t)
      (coordinator F T N t I msg)) true =
      avg (fixed g keyGen) fun κ => avg (unif (Fin (T - 1) → RQ)) fun co => avg (unif (Party × Party → Key)) fun K₀ =>
        fixed g ((firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer
          ⟨⟨κ.table, C.toList.map .corrupt⟩, seated F T N κ co (mixed C K₀ K), ()⟩ >>= fun x => lastL F T N t x.1 (κ, x.2)) true := by
    have sc (κ : Keys) (cfg : Conf F T N) (p : Prog (Move (scheme F T N)) Move.Reply Record) :
        p.serve (hostL F T N) (κ, cfg) = (fun r => (r.1, κ, r.2)) <$> p.serve (model F T N).answer cfg :=
      serve_const (fun _ => (model F T N).answer) κ p cfg
    simp only [play, firstL, then_assoc, pure_then, fixed_bind, fixed_sample, bind_true, sc, fixed_map, avg_map]
    rfl
  rw [lhs]
  simp only [rhs]
  refine Eq.trans (congrArg _ (funext fun κ => congrArg _ (funext fun co =>
    (avg_mix (fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C) _).symm))) ?_
  simp only [Hyb.avg_comm (unif (Fin (T - 1) → RQ)) (unif (Party × Party → Key))]
  rw [Hyb.avg_comm (fixed g keyGen) (unif (Party × Party → Key))]
  rfl

/-! ## The relation between the runs -/
/-- The PRF's answers under the keys K. -/
def answers (K : Party × Party → Key) : (c : PrfCall) → c.Ans := fun c => F.prf (K c.1) c.2
/-- The reduction's state and the run's state agree on the log, and on each honest party's state but for its stored keys,
and the calls of honest parties get the same answers. Honest parties keep their numbers. -/
def Rel (K : Party × Party → Key) (s : (Conf F T N × Unit) × Keys) (u : Keys × Conf F T N) : Prop :=
  s.2 = u.1 ∧ Keyed F T N C K (u.2, ()) s.1 ∧ (∀ i ∉ C, (s.1.1.state i : State E).secrets.id = i) ∧
    ∀ i ∈ C, s.1.1.state i = u.2.state i

theorem pair_mem (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
  rcases le_total i j with h | h <;> simp [h, or_comm]
theorem keyGen_via (K : Party × Party → Key) :
    (keyGen.via fun (z : Oracle) => (call (Sum.inr z) : Prog Calls Calls.Ans (Oracle.Ans z))).via (settle (answers F K)) =
      keyGen := by
  rw [via_twice]
  exact Proof.Sign.Table.via_self keyGen
theorem first_le (K : Party × Party → Key) (g : (z : Oracle) → z.Ans) (G G')
    (le : ∀ i s u, Rel F T N C K s u → G (i, s) ≤ G' (i, u)) :
    avg (fixed g ((firstD F T N C t a).via (settle (answers F K)))) G ≤
      avg (fixed g (firstL F T N C K)) G' := by
  simp only [firstD, toPrf, firstL, Hop.via_bind, Proof.Sign.Table.via_sample, Hop.via_pure, keyGen_via, fixed_bind, fixed_sample, fixed_pure,
    Hyb.avg_bind', avg_pure]
  refine avg_le_avg fun κ _ => avg_le_avg fun co _ => avg_le_avg fun K₀ _ => ?_
  have corrupt (i : Party) (m : i ∈ C) : seated F T N κ co K₀ i = seated F T N κ co (mixed C K₀ K) i := by
    simp only [seated, dealt, mixed]
    congr 2; funext j
    rw [if_pos ((pair_mem C i j).2 (.inl m))]
  have given : (fun i => if i ∈ C then some (seated F T N κ co K₀ i) else none) =
      fun i => if i ∈ C then some (seated F T N κ co (mixed C K₀ K) i) else none := by
    funext i; split_ifs with m
    · rw [corrupt i m]
    · rfl
  rw [given]
  refine le _ _ _ ⟨rfl, ⟨rfl, fun i m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩, fun i m =>
    ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i _ => rfl, corrupt⟩
  rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
  simp only [primitives, Out.route, keyed, mixed, seated, dealt]
  have e := pair_mem C i j
  by_cases hj : j ∈ C
  · rw [if_pos hj, if_pos (e.2 (.inr hj))]
  · rw [if_neg hj, if_neg (fun h => (e.1 h).elim m hj)]
/-- The calls of honest parties, with the PRF of honest pairs answered under K. -/
def routedK (K : Party × Party → Key) (p : Secrets) (x : Call E) (u : Unit) : Prog Oracle Oracle.Ans (x.Ans × Unit) :=
  (·, u) <$> Out.route F C call (fun c => pure (answers F K c)) p x
theorem host_via (K : Party × Party → Key) (x : Move (scheme F T N)) (s : (Conf F T N × Unit) × Keys) :
    (hostD F T N C t a x s).via (settle (answers F K)) =
      (fun y => (y.1, y.2, s.2)) <$> hosting F T N call (routedK F C K) x s.1 := by
  simp only [hostD, toPrf]
  rw [Hop.via_map, hosting_via]
  congr 2
  all_goals first
    | (funext z; exact Proof.Sign.Table.via_call _ _)
    | (funext p x u; cases x <;> simp only [routedK, Out.route, Hop.via_map, Hop.via_pure, Proof.Sign.Table.via_call, keyed_via, settle])
/-- The keys of the two runs agree, with the direct run on the right, and honest parties keep their numbers. -/
def Kept' (K : Party × Party → Key) (s t : Conf F T N × Unit) : Prop :=
  Keyed F T N C K t s ∧ (∀ i ∉ C, (s.1.state i : State E).secrets.id = i) ∧ ∀ i ∈ C, s.1.state i = t.1.state i
theorem keyed_step' (K : Party × Party → Key) (g) (x : Move (scheme F T N)) (s t) (G G' : _ → ℝ≥0∞)
    (h : Kept' F T N C K s t) (le : ∀ r s' t', Kept' F T N C K s' t' → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (hosting F T N call (routedK F C K) x s)) G ≤ avg (fixed g (hosting F T N call (direct F) x t)) G' := by
  have same {r} : avg (.pure (r, s)) G ≤ avg (.pure (r, t)) G' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · obtain ⟨⟨log, bad, states⟩, ids, cor⟩ := id h
    obtain ⟨s, _⟩ := s; obtain ⟨t, _⟩ := t
    have ok : Allowed F T N s i n x ↔ Allowed F T N t i n x := by simp only [Allowed, show t.log = s.log from log]
    rw [hosting_step, hosting_step]
    by_cases a : Allowed F T N s i n x
    swap; rw [if_neg a, if_neg (mt ok.2 a)]; exact same
    have hi : i ∉ C := fun m => (ok.1 a).1 (bad i m)
    obtain ⟨p, k, run, batch, es, et, ans⟩ := states i hi
    have pid : p.id = i := by have := ids i hi; rwa [show s.state i = _ from es] at this
    have own : Out.moved ⟨p, run, batch⟩ n x = seat p <$> Out.moved ⟨p, run, batch⟩ n x := moved_keys p.keys p run batch n x
    rw [if_pos a, if_pos (ok.1 a), show s.state i = _ from es, show t.state i = _ from et]
    erw [own, moved_keys k p run batch n x, serve_kept (r := Out.route F C call _ p) fun _ => rfl,
      serve_kept (r := primitives F k) fun _ => rfl, funext ans]
    simp only [Hop.via_map, map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun y _ => le _ _ _ ⟨⟨by simp only [Out.after, seat, show t.log = s.log from log],
      fun j m => List.mem_cons_of_mem _ (bad j m), fun j m => ?_⟩, fun j m => ?_, fun j m => ?_⟩
    · by_cases e : j = i
      · subst e; exact ⟨p, k, _, _, update_self .., update_self .., ans⟩
      · obtain ⟨p, k, run, batch, es, et, ans⟩ := states j m
        exact ⟨p, k, run, batch, (update_of_ne e ..).trans es, (update_of_ne e ..).trans et, ans⟩
    · by_cases e : j = i
      · subst e
        exact (congrArg (fun st : State E => st.secrets.id) (Function.update_self (β := fun _ => State E) ..)).trans pid
      · exact (congrArg (fun st : State E => st.secrets.id) (Function.update_of_ne (β := fun _ => State E) e ..)).trans (ids j m)
    · have e : j ≠ i := fun e => hi (e ▸ m)
      exact (Function.update_of_ne (β := fun _ => State E) e ..).trans ((cor j m).trans (Function.update_of_ne (β := fun _ => State E) e ..).symm)
  · exact same
  · exact x.elim
theorem step_le (K : Party × Party → Key) (g : (z : Oracle) → z.Ans) (x : Move (scheme F T N)) (s u G G')
    (h : Rel F T N C K s u) (le : ∀ r s' u', Rel F T N C K s' u' → G (r, s') ≤ G' (r, u')) :
    avg (fixed g ((hostD F T N C t a x s).via (settle (answers F K)))) G ≤
      avg (fixed g (hostL F T N x u)) G' := by
  rw [host_via, hostL, fixed_map, fixed_map, avg_map, avg_map]
  have e' : avg (fixed g ((model F T N).answer x u.2)) (G' ∘ fun r => (r.1, u.1, r.2)) =
      avg (fixed g (hosting F T N call (direct F) x (u.2, ()))) fun r => G' (r.1, u.1, r.2.1) := by
    rw [answer_eq, avg_map]; rfl
  rw [e']
  obtain ⟨k, kept, ids, cor⟩ := h
  exact keyed_step' F T N C K g x s.1 (u.2, ()) _ _ ⟨kept, ids, cor⟩ fun r s' t' h' => le _ _ _ ⟨k, h'.1, h'.2.1, h'.2.2⟩
/-! ## The last step -/
theorem fixed_each' {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (u : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext (·.elim0))
  | succ n ih =>
    rw [each, fixed_bind, u, PMF.pure_bind, fixed_bind, ih (v := Fin.tail v) fun i => u i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
/-- The coins that the probe gets from the PRF of honest pairs under K, at signer j. -/
def gotOf (K : Party × Party → Key) (κ : Keys) (r : Record) (st : Party → State E) (c : Challenge) (j : Party) : Option Got :=
  match (st j).run 1 with
  | .told _ _ view live => match live a with
    | some (kept, _) =>
      let h := F.hash (.ciphertext (E.ctValue κ.table kept.block a.position c))
      let hl := lockHash F κ.table kept.block a c ((r.values a).getD 0)
      let h' := F.hash (.ciphertext (κ.table.ctResponse c))
      let view' := F.hash (.values view r.values)
      let x (u : Use) (y : Context) : PrfCall := ((j, j), PrfInput.coins j kept.string u y)
      some ⟨answers F K (x .narrowNoise ⟨r.rid, a, 0⟩), answers F K (x .valueNoise ⟨view, a, h⟩),
        answers F K (x .lockNoise ⟨view', a, hl⟩), answers F K (x .responseNoise ⟨view', a, h'⟩)⟩
    | none => none
  | _ => none
theorem fixed_probe (K : Party × Party → Key) (g : (z : Oracle) → z.Ans) (κ : Keys) (r : Record) (gc : Conf F T N) :
    fixed g ((probe F T N κ t r gc a).via (settle (answers F K))) = match r.picks a with
      | some (_, _, _, c) => (fixed g (lucky (withCoins F fun j => (gotOf F a K κ r gc.state c j).getD default) T N κ t r
          ⟨⟨gc.log.pub, []⟩, gc.state, gc.shared⟩ a)).map fun ok => decide ok
      | none => PMF.pure false := by
  unfold probe
  rcases hp : r.picks a with _ | ⟨w, k, ct, c⟩
  · rfl
  · simp only [Hop.via_bind, Hop.via_map, Proof.Sign.Table.via_each, fixed_bind, fixed_map]
    rw [fixed_each' (v := fun j => gotOf F a K κ r gc.state c j) fun j => ?_, PMF.pure_bind]
    · rw [via_twice]
      exact congrArg (fun p => (fixed g p).map _) (Proof.Sign.Table.via_self _)
    · unfold gotOf
      rcases (gc.state j).run 1 with _ | _ | _ | _ | _ | ⟨_, _, view, live⟩ <;> try rfl
      dsimp only
      rcases live a with _ | ⟨kept, _⟩ <;> rfl
theorem quiet_iff (s : Scene E) (p' : Party → Secrets) (F' : Primitives E) (hF : F'.hash = F.hash)
    (hp : ∀ j, phaseShare (p' j) = phaseShare (s.p j))
    (hv : ∀ j ∈ s.S, ({s with p := p'} : Scene E).coins F' j .valueNoise s.view
      (F.hash (.ciphertext (E.ctValue s.κ.table (E.eval s.κ.table s.α) s.a.position s.c))) =
        s.coins F j .valueNoise s.view (F.hash (.ciphertext (E.ctValue s.κ.table (E.eval s.κ.table s.α) s.a.position s.c))))
    (hl : ∀ j ∈ s.S, ({s with p := p'} : Scene E).coins F' j .lockNoise s.view'
      (lockHash F s.κ.table (E.eval s.κ.table s.α) s.a s.c s.v') =
        s.coins F j .lockNoise s.view' (lockHash F s.κ.table (E.eval s.κ.table s.α) s.a s.c s.v'))
    (hr : ∀ j ∈ s.S, ({s with p := p'} : Scene E).coins F' j .responseNoise s.view'
      (F.hash (.ciphertext (s.κ.table.ctResponse s.c))) =
        s.coins F j .responseNoise s.view' (F.hash (.ciphertext (s.κ.table.ctResponse s.c)))) :
    ({s with p := p'} : Scene E).Quiet F' ↔ s.Quiet F := by
  simp only [lockHash] at hl
  simp only [Scene.Quiet, Scene.block, hF, hp, lockValues]
  simp (config := { contextual := true }) only [hv, hl, hr]
theorem fits_iff (s : Scene E) (p' : Party → Secrets) (F' : Primitives E)
    (hp : ∀ j, phaseShare (p' j) = phaseShare (s.p j))
    (hn : ∀ j ∈ s.S, ({s with p := p'} : Scene E).coins F' j .narrowNoise s.rid 0 = s.coins F j .narrowNoise s.rid 0) :
    ({s with p := p'} : Scene E).Fits F' ↔ s.Fits F := by
  simp only [Scene.Fits, Scene.narrow, Scene.block, hp]
  simp (config := { contextual := true }) only [hn]
/-- The proposition that lucky decides, once the lock's matrices are read. -/
def cond (F0 : Primitives E) (κ : Keys) (r : Record) (st : Party → State E) (w : Rounded) (k : Fin 8192) (ct : Seed)
    (c : Challenge) (v' : Fin P4) (B : Fin 5 → LockMatrix) (kept : Party → Kept E) (α : Streams) (view : Digest) : Prop :=
  let s : Scene E := ⟨κ, t.signers, fun j => (st j).secrets, kept, α, r.rid, view, F0.hash (.values view r.values), a, w, k,
    c, v', B⟩
  (∀ j ∈ t.signers, (kept j).block = s.block ∧ ∃ live, (st j).run 1 = .told t r.rid view live ∧ live a = some (kept j, ct, c)) ∧
  s.Accepted ∧ s.Quiet F0 ∧ s.Fits F0
theorem lucky_fixed (F0 : Primitives E) (g : (z : Oracle) → z.Ans) (κ : Keys) (r : Record) (gc : Config (scheme F0 T N)) :
    fixed g (lucky F0 T N κ t r gc a) = PMF.pure (match r.picks a, r.values a with
      | some (w, k, ct, c), some v' => ∃ kept α view, cond t a F0 κ r gc.state w k ct c v'
          (fun j => g (Oracle.lockMatrix r.rid a ct (lockTag j v'))) kept α view
      | _, _ => False) := by
  unfold lucky
  rcases r.picks a with _ | ⟨w, k, ct, c⟩ <;> rcases r.values a with _ | v'
  · rfl
  · rfl
  · rfl
  · dsimp only
    rw [fixed_bind, fixed_each' (v := fun j => g (Oracle.lockMatrix r.rid a ct (lockTag j v'))) fun j => rfl, PMF.pure_bind]
    rfl
theorem key_eq (K : Party × Party → Key) (s u) (h : Rel F T N C K s u) (j : Party) (hj : j ∉ C) (y : PrfInput) :
    F.prf ((u.2.state j : State E).secrets.keys j) y = F.prf (K (j, j)) y := by
  obtain ⟨-, ⟨-, -, states⟩, ids, -⟩ := h
  obtain ⟨p, k, run, batch, es, et, ans⟩ := states j hj
  have pid : p.id = j := by have := ids j hj; rwa [show s.1.1.state j = _ from es] at this
  have e := ans (.prf j y)
  simp only [primitives, Out.route, keyed, if_neg hj, pid, min_self, max_self] at e
  rw [show (u.2.state j : State E) = _ from et]
  injection e
theorem same_state (K : Party × Party → Key) (s u) (h : Rel F T N C K s u) (j : Party) :
    ∃ k, (u.2.state j : State E) = ⟨{ (s.1.1.state j).secrets with keys := k }, (s.1.1.state j).run, (s.1.1.state j).batch⟩ := by
  obtain ⟨-, ⟨-, -, states⟩, -, cor⟩ := h
  by_cases hj : j ∈ C
  · exact ⟨_, (cor j hj).symm⟩
  · obtain ⟨p, k, run, batch, es, et, -⟩ := states j hj
    exact ⟨k, by rw [show (u.2.state j : State E) = _ from et, show s.1.1.state j = _ from es]⟩
theorem got_eq (K : Party × Party → Key) (κ : Keys) (r : Record) (st : Party → State E) (c : Challenge) (kept : Party → Kept E)
    (α : Streams) (view : Digest) (ct : Seed) (j : Party) (hb : (kept j).block = E.eval κ.table α) (live : ByAttempt (Kept E × Pick))
    (hr : (st j).run 1 = .told t r.rid view live) (hl : live a = some (kept j, ct, c)) : gotOf F a K κ r st c j = some
      ⟨F.prf (K (j, j)) (.coins j (kept j).string .narrowNoise ⟨r.rid, a, 0⟩),
        F.prf (K (j, j)) (.coins j (kept j).string .valueNoise
          ⟨view, a, F.hash (.ciphertext (E.ctValue κ.table (E.eval κ.table α) a.position c))⟩),
        F.prf (K (j, j)) (.coins j (kept j).string .lockNoise
          ⟨F.hash (.values view r.values), a, lockHash F κ.table (E.eval κ.table α) a c ((r.values a).getD 0)⟩),
        F.prf (K (j, j)) (.coins j (kept j).string .responseNoise
          ⟨F.hash (.values view r.values), a, F.hash (.ciphertext (κ.table.ctResponse c))⟩)⟩ := by
  unfold gotOf
  rw [hr]
  dsimp only
  rw [hl]
  dsimp only
  rw [hb]
  rfl
theorem transfer (K : Party × Party → Key) (honest : ∀ j ∈ t.signers, j ∉ C) (s u) (h : Rel F T N C K s u) (κ : Keys)
    (r : Record) (w k ct c v' B kept α view) (hv : r.values a = some v')
    (hc : cond t a (withCoins F fun j => (gotOf F a K κ r (s.1.1.state) c j).getD default) κ r (s.1.1.state) w k ct c v' B
      kept α view) : cond t a F κ r u.2.state w k ct c v' B kept α view := by
  have hp (j : Party) : phaseShare (s.1.1.state j : State E).secrets = phaseShare (u.2.state j : State E).secrets := by
    obtain ⟨k, e⟩ := same_state F T N C K s u h j; rw [e]; rfl
  have hrun (j : Party) : (u.2.state j : State E).run = (s.1.1.state j : State E).run := by
    obtain ⟨k, e⟩ := same_state F T N C K s u h j; rw [e]
  obtain ⟨clause, acc, quiet, fits⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hb, live, hr, hl⟩ := clause j hj
    exact ⟨hb, live, by rw [hrun j]; exact hr, hl⟩
  · exact acc
  · refine (quiet_iff F ⟨κ, t.signers, fun j => (u.2.state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a, w,
      k, c, v', B⟩ (fun j => (s.1.1.state j).secrets) (withCoins F fun j => (gotOf F a K κ r (s.1.1.state) c j).getD default)
      rfl (fun j => hp j) ?_ ?_ ?_).1 quiet
    · intro j hj
      obtain ⟨hb, live, hr, hl⟩ := clause j hj
      show ((gotOf F a K κ r (s.1.1.state) c j).getD default).value = _
      rw [got_eq F t a K κ r _ c kept α view ct j hb live hr hl, Option.getD_some]
      exact (key_eq F T N C K s u h j (honest j hj) _).symm
    · intro j hj
      obtain ⟨hb, live, hr, hl⟩ := clause j hj
      show ((gotOf F a K κ r (s.1.1.state) c j).getD default).lock = _
      rw [got_eq F t a K κ r _ c kept α view ct j hb live hr hl, Option.getD_some, hv, Option.getD_some]
      exact (key_eq F T N C K s u h j (honest j hj) _).symm
    · intro j hj
      obtain ⟨hb, live, hr, hl⟩ := clause j hj
      show ((gotOf F a K κ r (s.1.1.state) c j).getD default).response = _
      rw [got_eq F t a K κ r _ c kept α view ct j hb live hr hl, Option.getD_some]
      exact (key_eq F T N C K s u h j (honest j hj) _).symm
  · refine (fits_iff F ⟨κ, t.signers, fun j => (u.2.state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a, w,
      k, c, v', B⟩ (fun j => (s.1.1.state j).secrets) (withCoins F fun j => (gotOf F a K κ r (s.1.1.state) c j).getD default)
      (fun j => hp j) ?_).1 fits
    · intro j hj
      obtain ⟨hb, live, hr, hl⟩ := clause j hj
      show ((gotOf F a K κ r (s.1.1.state) c j).getD default).narrow = _
      rw [got_eq F t a K κ r _ c kept α view ct j hb live hr hl, Option.getD_some]
      exact (key_eq F T N C K s u h j (honest j hj) _).symm
theorem pure_le {P Q : Prop} (h : P → Q) : (PMF.pure P).map (fun b => decide b) true ≤ (PMF.pure Q).map (fun b => decide b) true := by
  rw [PMF.pure_map, PMF.pure_map]
  by_cases hP : P
  · simp [hP, h hP]
  · simp [hP]
theorem last_le (K : Party × Party → Key) (g : (z : Oracle) → z.Ans) (honest : ∀ j ∈ t.signers, j ∉ C) (r : Record) (s u)
    (h : Rel F T N C K s u) :
    fixed g ((lastD F T N C t a r s).via (settle (answers F K))) true ≤ fixed g (lastL F T N t r u) true := by
  have hk : s.2 = u.1 := h.1
  show fixed g ((probe F T N s.2 t r s.1.1 a).via (settle (answers F K))) true ≤
    fixed g ((fun b => decide b) <$> luckLast F T N t u.1 r u.2) true
  rw [fixed_probe, luckLast, fixed_map, fixed_map,
    fixed_each' fun a' => lucky_fixed (T := T) (N := N) (t := t) (a := a') (F0 := F) (g := g) (κ := u.1) (r := r) (gc := u.2),
    PMF.pure_map]
  rcases hp : r.picks a with _ | ⟨w, k, ct, c⟩
  · simp
  · dsimp only
    rw [lucky_fixed, ← hk]
    refine pure_le fun hD => ⟨a, ?_⟩
    rw [hp] at hD ⊢
    rcases hv : r.values a with _ | v'
    · rw [hv] at hD; exact hD.elim
    · rw [hv] at hD
      obtain ⟨kept, α, view, hc⟩ := hD
      exact ⟨kept, α, view, transfer F T N C t a K honest s u h s.2 r w k ct c v' _ kept α view hv hc⟩

theorem keeps_at (honest : ∀ j ∈ t.signers, j ∉ C) :
    (prf F true).chance (fun _ => (toPrf F T N C t a).run (coordinator F T N t I msg) ()) ≤ luck F T N C t I msg := by
  rw [prf_true, luck_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [run_eq, fixed_side]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  rw [fixed_bind, fixed_sample, bind_true, luck_play]
  refine avg_le_avg fun K _ => ?_
  rw [via_play]
  exact play_le g (Rel F T N C K) (first_le F T N C t a K g) (fun x s u G G' h le => step_le F T N C t a K g x s u G G' h le)
    (fun r s u h => last_le F T N C t a K g honest r s u h) _

theorem keeps : Keeps := fun _ F T N C t I msg _ _ honest _ _ a _ _ =>
  keeps_at F T N C t I msg a fun j m => (honest j m).2
end Graupel.Luck.Keep
