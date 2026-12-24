import Ml87.ShortLived.Proof.ManyStarts
import Ml87.ShortLived.Proof.Ahead
import Ml87.ShortLived.Proof.Defer
-- A copy of `ShortLived.Proof.ManyEmbed` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Game `j + 1` read as the game of `Env` for signer `j` -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many ShortLived.Steps Classical Function

variable (S : Signer) (W : Widths)

/-! ## Programs on the hash, read through a table -/
/-- A host that keeps its state and answers by a function of that state serves a program as that function does. -/
theorem serve_keeps {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (g : σ → (x : Q) → Prog Q' R' (R x)) (e : ∀ x s, h x s = (·, s) <$> g s x) (p : Prog Q R α) (s : σ) :
    p.serve h s = (·, s) <$> p.via (g s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, e, bind_map_left, _root_.map_bind, ih]

theorem look_call_eq (T : Bytes → Option Out) : (fun x => (call x : Prg Out).via (look T)) = look T := by
  funext x; exact via_call _ x

theorem onEnv_serve_step {β : Type} (a : Rho × Mat) (p : Prg β) (u : State S × (Bytes → Option Out)) :
    (onEnv S p).serve (Env.step S a) u = (·, u) <$> p.via (look u.2) := by
  rw [onEnv, serve_via]
  exact serve_keeps (fun s x => look s.2 x) (fun x s => by
    show (envHash S x).serve (Env.step S a) s = _
    unfold envHash; rw [serve_call]; obtain ⟨st, T⟩ := s; simp only [Env.step, stepWith, Functor.map_map]) p u

theorem onEnv_serve_sim {β : Type} (a : Rho × Mat) (q : Fixed) (p : Prg β) (u : Sim) :
    (onEnv S p).serve (Env.simHost S a q) u = (·, u) <$> p.via (look u.table) := by
  rw [onEnv, serve_via]
  exact serve_keeps (fun s x => look s.table x) (fun x s => by
    show (envHash S x).serve (Env.simHost S a q) s = _
    unfold envHash; rw [serve_call]; simp only [Env.simHost, simStep]) p u

theorem stepWith_via (h : Bytes → Prg Out) (a : Rho × Mat) (m : ShortLived.Move S.X S.Off) (st : State S) :
    (stepWith S call a m st).via h = stepWith S h a m st := by
  cases m with
  | hash x => simp [stepWith]
  | key r o => simp only [stepWith]; split <;> rfl
  | «open» k msg g o =>
    simp only [stepWith]
    split
    · split
      · simp only [via_bind, via_sample, via_digest', via_challengeOf', via_pure, via_call]
      · rfl
    · rfl
  | answer k => simp only [stepWith]; split <;> rfl

theorem refuse_via (h : Bytes → Prg Out) (m : ShortLived.Move S.X S.Off) : (refuse S call m).via h = refuse S h m := by
  cases m <;> simp [refuse]

theorem via_mapM' {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (f : α → Prog Q R β) (l : List α) : (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]

theorem winsWith_via (h : Bytes → Prg Out) (a : Rho × Mat) (out : Bytes × List Sig) (t sessions) :
    (winsWith S call a out t sessions).via h = winsWith S h a out t sessions := by
  unfold winsWith
  cases t with
  | none => rfl
  | some t =>
    simp only [points, via_bind, via_pure, via_mapM', via_accepts', via_digest', via_map, via_recompute', via_call]

/-! ## The other signers inside Env -/
theorem length_point (mu : Bytes) (hm : mu.length = 64) (w : Vec 8 (ZMod 16)) : (mu ++ w1Encode w).length = 1088 := by
  rw [List.length_append, hm, length_w1Encode]

/-- An ideal signer inside `Env` on the real signer's side acts as `simStep` on the table. -/
theorem idealStep_serve (a : Rho × Mat) (p : Fixed) (m : ShortLived.Move S.X S.Off) (t : Option (Vec 8 Fq × Vec 8 Fq))
    (ss : ℕ → Option Session) (st : State S) (T : Bytes → Option Out) :
    (idealStep S a p m t ss).serve (Env.step S a) (st, T) =
      (fun r => ((r.1, r.2.t, r.2.sessions), (st, r.2.table))) <$> simStep S a p m ⟨T, t, ss⟩ := by
  cases m with
  | hash x =>
    simp only [idealStep, simStep, envHash, serve_map, serve_call, Env.step, stepWith, Functor.map_map]
  | key r o => simp only [idealStep, simStep]; cases t <;> rfl
  | «open» k msg g o =>
    cases t with
    | none => simp [idealStep, simStep]
    | some t' =>
      cases h : ss k with
      | some e => simp [idealStep, simStep, h]
      | none =>
        by_cases hk : k < S.cap
        · simp only [idealStep, simStep, h, hk, if_true, serve_seq, onEnv_serve_step, bind_map_left, serve_call,
            Env.step, serve_pure, pure_bind]
          rw [via_digest', look_call_eq, _root_.map_bind]
          exact ShortLived.Steps.seq_congr (ShortLived.Plan.leaves_digest _ _ _) fun mu hm => by
            simp only [if_pos (length_point mu hm _), map_pure]
        · simp [idealStep, simStep, h, hk]
  | answer k =>
    cases h : ss k with
    | none => simp [idealStep, simStep, h]
    | some e => simp only [idealStep, simStep, h]; split <;> simp

/-- The same on the simulated signer's side. -/
theorem idealStep_serve_sim (a : Rho × Mat) (q p : Fixed) (m : ShortLived.Move S.X S.Off) (t : Option (Vec 8 Fq × Vec 8 Fq))
    (ss : ℕ → Option Session) (u : Sim) :
    (idealStep S a p m t ss).serve (Env.simHost S a q) u =
      (fun r => ((r.1, r.2.t, r.2.sessions), { u with table := r.2.table })) <$> simStep S a p m ⟨u.table, t, ss⟩ := by
  cases m with
  | hash x =>
    simp only [idealStep, simStep, envHash, serve_map, serve_call, Env.simHost, Functor.map_map]
  | key r o => simp only [idealStep, simStep]; cases t <;> rfl
  | «open» k msg g o =>
    cases t with
    | none => simp [idealStep, simStep]
    | some t' =>
      cases h : ss k with
      | some e => simp [idealStep, simStep, h]
      | none =>
        by_cases hk : k < S.cap
        · simp only [idealStep, simStep, h, hk, if_true, serve_seq, onEnv_serve_sim, bind_map_left, serve_call,
            Env.simHost, serve_pure, pure_bind]
          rw [via_digest', look_call_eq, _root_.map_bind]
          exact ShortLived.Steps.seq_congr (ShortLived.Plan.leaves_digest _ _ _) fun mu hm => by
            simp only [if_pos (length_point mu hm _), map_pure]
        · simp [idealStep, simStep, h, hk]
  | answer k =>
    cases h : ss k with
    | none => simp [idealStep, simStep, h]
    | some e => simp only [idealStep, simStep, h]; split <;> simp

theorem ahead_via_long {T : Bytes → Option Out} (hT : ShortLived.Plan.Long T) : (ahead S).via (look T) = ahead S := by
  simp only [ahead, via_bind, via_sample, via_each, via_map, via_call, via_pure, hT.look]

theorem makeAt_via_long (j i : ℕ) {T : Bytes → Option Out} (hT : ShortLived.Plan.Long T) :
    (makeAt S W j i).via (look T) = makeAt S W j i := by
  unfold makeAt
  split
  · simp only [realSlot, via_bind, via_sample, via_pure]
  · simp only [via_bind, via_sample, idealSlot, ahead_via_long S hT, via_pure]

/-! ## Game `j + 1` and the embedding over Env's real signer -/
/-- Env's real signer before it is made, with the share `b`, which is never read. -/
def st0 (b : Pair) : State S := ⟨b, none, 0, fun _ => none⟩
def Slot.other {S : Signer} : Slot S → Other S | .real st => .real st | .sim p t ss => .ideal p t ss
/-- The desk of game `j + 1` read as the embedding's state with Env's real signer. -/
def φR (b : Pair) (j : ℕ) (d : Desk S) : Outer S × (State S × (Bytes → Option Out)) :=
  (⟨fun i => if i = j then none else (d.slots i).map Slot.other, d.next⟩,
   ((match d.slots j with | some (.real st) => st | _ => st0 S b), d.table))
/-- The set points have the length of `μ ‖ w₁`, no signer beyond the next number exists, and signer `j` is real once made. -/
def InvR (j : ℕ) (d : Desk S) : Prop := ShortLived.Plan.Long d.table ∧ (∀ i, d.next ≤ i → d.slots i = none) ∧
  (j < d.next → ∃ st, d.slots j = some (.real st))
/-- The embedding served by Env's real signer. -/
def combR (U j : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (u : Outer S × (State S × (Bytes → Option Out))) :
    Prg (x.Reply × Outer S × (State S × (Bytes → Option Out))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (embedHost S W U j a x u.1).serve (Env.step S a) u.2

variable {S W} {U j : ℕ} (a : Rho × Mat)

theorem combR_hash (y : Bytes) (b : Pair) (d : Desk S) :
    combR S W U j a (.hash y) (φR S b j d) = (fun r => (r.1, φR S b j r.2)) <$> simHost S U a (makeAt S W (j + 1)) (.hash y) d := by
  simp only [combR, embedHost, simHost, envHash, serve_map, serve_call, Env.step, stepWith, Functor.map_map, φR]

theorem combR_signer (b : Pair) (i : ℕ) (m : ShortLived.Move S.X S.Off) (d : Desk S) (h : InvR S j d) :
    combR S W U j a (.signer i m) (φR S b j d) =
      (fun r => (r.1, φR S b j r.2)) <$> simHost S U a (makeAt S W (j + 1)) (.signer i m) d := by
  obtain ⟨hL, hN, hJ⟩ := h
  by_cases hij : i = j
  · subst hij
    by_cases hm : i < d.next
    · obtain ⟨st, hs⟩ := hJ hm
      simp only [combR, embedHost, φR, hm, and_self, if_true, serve_seq, serve_call, Env.step, hs, simHost,
        Functor.map_map, bind_map_left, serve_pure]
      simp only [bind_pure_comp, Functor.map_map, update_self]
      refine congrArg (fun f => f <$> stepWith S (look d.table) a m st) (funext fun r => ?_)
      simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
      funext i'
      split_ifs with hi
      · rfl
      · rw [update_of_ne hi]
    · have hs := hN i (by omega)
      simp only [combR, embedHost, φR, hm, and_false, if_false, if_true, onEnv_serve_step, simHost, hs,
        Functor.map_map, via_map, refuse_via]
  · have hne : ¬ (i = j ∧ j < d.next) := fun c => hij c.1
    cases hs : d.slots i with
    | none =>
      simp only [combR, embedHost, φR, hij, false_and, if_false, hs, Option.map_none, onEnv_serve_step, simHost,
        Functor.map_map, via_map, refuse_via]
    | some sl =>
      cases sl with
      | real st =>
        simp only [combR, embedHost, φR, hij, false_and, if_false, hs, Option.map_some, Slot.other, serve_map,
          onEnv_serve_step, simHost, Functor.map_map, stepWith_via]
        refine congrArg (fun f => f <$> stepWith S (look d.table) a m st) (funext fun r => ?_)
        simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
        refine ⟨funext fun i' => ?_, ?_⟩
        · by_cases h1 : i' = j
          · subst h1; simp [update_of_ne (Ne.symm hij)]
          · by_cases h2 : i' = i
            · subst h2; simp [h1, Slot.other]
            · simp [h1, update_of_ne h2]
        · rw [update_of_ne (Ne.symm hij)]
      | sim p t ss =>
        simp only [combR, embedHost, φR, hij, false_and, if_false, hs, Option.map_some, Slot.other, serve_map,
          idealStep_serve, simHost, Functor.map_map]
        refine congrArg (fun f => f <$> simStep S a p m ⟨d.table, t, ss⟩) (funext fun r => ?_)
        simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
        refine ⟨funext fun i' => ?_, ?_⟩
        · by_cases h1 : i' = j
          · subst h1; simp [update_of_ne (Ne.symm hij)]
          · by_cases h2 : i' = i
            · subst h2; simp [h1, Slot.other]
            · simp [h1, update_of_ne h2]
        · rw [update_of_ne (Ne.symm hij)]

theorem combR_new_full (b : Pair) (d : Desk S) (h : ¬ d.next < U) :
    combR S W U j a .new (φR S b j d) = (fun r => (r.1, φR S b j r.2)) <$> simHost S U a (makeAt S W (j + 1)) .new d := by
  simp [combR, embedHost, simHost, φR, h]

theorem combR_new_other (b : Pair) (d : Desk S) (hU : d.next < U) (hj : d.next ≠ j) (hL : ShortLived.Plan.Long d.table) :
    combR S W U j a .new (φR S b j d) = (fun r => (r.1, φR S b j r.2)) <$> simHost S U a (makeAt S W (j + 1)) .new d := by
  simp only [combR, embedHost, simHost, φR, hU, if_true, hj, if_false, serve_seq, onEnv_serve_step, bind_map_left,
    serve_pure, makeAt_via_long S W (j + 1) _ hL, _root_.map_bind, map_pure]
  refine congrArg (fun f => makeAt S W (j + 1) d.next >>= f) (funext fun m => ?_)
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · show Outer.mk _ _ = Outer.mk _ _
    congr 1
    funext i
    by_cases h1 : i = j
    · subst h1; simp [update_of_ne (Ne.symm hj)]
    · by_cases h2 : i = d.next
      · subst h2; rcases m with ⟨sl, sh⟩; cases sl <;> simp [h1, Slot.other]
      · simp [h1, update_of_ne h2]
  · show _ = _
    rw [update_of_ne (Ne.symm hj)]

theorem simHost_new_j (d : Desk S) (hU : j < U) (hn : d.next = j) :
    simHost S U a (makeAt S W (j + 1)) .new d = sample S.share >>= fun s =>
      pure (some j, ⟨d.table, update d.slots j (some (.real ⟨s, none, 0, fun _ => none⟩)), update d.shifts j 0, j + 1⟩) := by
  subst hn
  simp [simHost, hU, makeAt, realSlot]

theorem combR_new_j (d : Desk S) (hU : j < U) (hn : d.next = j) (h : InvR S j d) (b b' : Pair) :
    combR S W U j a .new (φR S b j d) =
      pure (some j, φR S b' j ⟨d.table, update d.slots j (some (.real ⟨b, none, 0, fun _ => none⟩)), update d.shifts j 0, j + 1⟩) := by
  have hs : d.slots j = none := h.2.1 j (by omega)
  subst hn
  simp only [combR, embedHost, φR, hU, if_true, serve_pure, map_pure, hs, st0]
  have e1 : (fun i => if i = d.next then none else Option.map Slot.other (d.slots i)) =
      fun i => if i = d.next then none else Option.map Slot.other
        (update d.slots d.next (some (Slot.real { s := b, t := none, r := 0, sessions := fun x => none })) i) := by
    funext i; by_cases h1 : i = d.next
    · simp [h1]
    · simp [h1]
  rw [e1, update_self]

open ShortLived.Steps in
theorem long_simStep (p : Fixed) (m : ShortLived.Move S.X S.Off) (u : Sim) (hL : ShortLived.Plan.Long u.table) :
    Leaves (fun r => ShortLived.Plan.Long r.2.table) (simStep S a p m u) := by
  cases m with
  | hash x => exact leaves_map _ fun _ => hL
  | key r o => simp only [simStep]; split <;> exact hL
  | «open» k msg g o =>
    simp only [simStep]
    split
    · split
      · exact leaves_seq (ShortLived.Plan.leaves_digest _ _ _) fun mu hm => hL.update hm _ _
      · exact hL
    · exact hL
  | answer k => simp only [simStep]; split
                · split <;> exact hL
                · exact hL

theorem makeAt_real (i : ℕ) : Leaves (fun m : Slot S × Vec 7 ℤ => ∃ st, m.1 = .real st) (makeAt S W (i + 1) i) := by
  simp only [makeAt, Nat.lt_succ_self, if_true, realSlot]
  exact fun s => ⟨_, rfl⟩

open ShortLived.Steps in
theorem invR_simHost (x : Move S.X S.Off) (d : Desk S) (h : InvR S j d) :
    Leaves (fun r => InvR S j r.2) (simHost S U a (makeAt S W (j + 1)) x d) := by
  obtain ⟨hL, hN, hJ⟩ := h
  cases x with
  | hash y => exact leaves_map _ fun _ => ⟨hL, hN, hJ⟩
  | new =>
    simp only [simHost]
    split
    · by_cases hj : d.next = j
      · subst hj
        exact leaves_seq (makeAt_real (S := S) (W := W) d.next) fun m ⟨st, hst⟩ => ⟨hL, fun i hi => by
            dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hN i (by omega),
          fun _ => ⟨st, by dsimp only; rw [update_self, ← hst]⟩⟩
      · exact leaves_seq' _ fun m => ⟨hL, fun i hi => by dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hN i (by omega),
          fun hjn => by
            dsimp only at hjn
            obtain ⟨st, hst⟩ := hJ (by omega)
            exact ⟨st, by dsimp only; rw [update_of_ne (Ne.symm hj)]; exact hst⟩⟩
    · exact ⟨hL, hN, hJ⟩
  | signer i m =>
    simp only [simHost]
    have hi : ∀ sl, d.slots i = some sl → i < d.next := fun sl hs => by
      by_contra c; rw [hN i (by omega)] at hs; cases hs
    split
    · rename_i st hs
      exact leaves_map _ fun r => ⟨hL, fun i' hi' => by
          dsimp only at hi' ⊢; rw [update_of_ne (by have := hi _ hs; omega)]; exact hN i' hi',
        fun hjn => by
          dsimp only at hjn ⊢
          by_cases hij : j = i
          · subst hij; exact ⟨r.2, update_self ..⟩
          · obtain ⟨st', hst⟩ := hJ hjn; exact ⟨st', by rw [update_of_ne hij]; exact hst⟩⟩
    · rename_i p t ss hs
      exact leaves_seq (long_simStep a p m ⟨d.table, t, ss⟩ hL) fun r hr => ⟨hr, fun i' hi' => by
          dsimp only at hi' ⊢; rw [update_of_ne (by have := hi _ hs; omega)]; exact hN i' hi',
        fun hjn => by
          dsimp only at hjn ⊢
          by_cases hij : j = i
          · subst hij; obtain ⟨st', hst⟩ := hJ hjn; rw [hst] at hs; cases hs
          · obtain ⟨st', hst⟩ := hJ hjn; exact ⟨st', by rw [update_of_ne hij]; exact hst⟩⟩
    · exact leaves_map _ fun _ => ⟨hL, hN, hJ⟩

/-! ## Continuations that agree on the leaves -/
theorem same_bind_leaves {Q β γ : Type} {R : Q → Type} {P : β → Prop} {q : Prog Q R β} {F G : β → Prog Q R γ}
    (hq : Leaves P q) (e : ∀ b, P b → (F b).Same (G b)) : (q >>= F).Same (q >>= G) := by
  induction q with
  | ret b => exact e b hq
  | draw l k ih => exact Prog.Same.right (sample l) fun b => ih b (hq b)
  | ask x k ih => exact Prog.Same.right (call x) fun r => ih r (hq r)

open ShortLived.Steps in
theorem along_map_of_leaves {Q' α σ τ : Type} {R' : Q' → Type} (φ : σ → τ) (I : σ → Prop) (q : Prog Q' R' (α × σ))
    (hq : Leaves (fun r => I r.2) q) :
    Along (fun s t => t = φ s ∧ I s) q ((fun r => (r.1, φ r.2)) <$> q) := fun F F' e => by
  rw [bind_map_left]
  exact same_bind_leaves hq fun r hr => e r.1 r.2 (φ r.2) ⟨rfl, hr⟩

/-! ## Signer `j` made at its turn -/
/-- The embedding over Env's real signer, whose share is the drawn value `v 0` from the making of signer `j` on. -/
def fillR (v : Fin 1 → Pair) : (x : Move S.X S.Off) → Outer S × (State S × (Bytes → Option Out)) →
    Prg (x.Reply × Outer S × (State S × (Bytes → Option Out)))
  | .new, u => if u.1.next = j ∧ j < U then combR S W U j a .new (u.1, ({ u.2.1 with s := v 0 }, u.2.2))
      else combR S W U j a .new u
  | x, u => combR S W U j a x u

open ShortLived.Steps in
theorem embedHost_next (x : Move S.X S.Off) (d : Outer S) :
    Leaves (fun r => d.next ≤ r.2.next) (embedHost S W U j a x d) := by
  cases x with
  | hash y => exact leaves_map _ fun _ => le_rfl
  | new =>
    simp only [embedHost]
    split
    · split
      · rename_i h; show d.next ≤ j + 1; omega
      · exact leaves_seq' _ fun _ => Nat.le_succ _
    · exact le_rfl
  | signer i m =>
    simp only [embedHost]
    split
    · exact leaves_seq' _ fun _ => le_rfl
    · split
      · exact leaves_map _ fun _ => le_rfl
      · exact leaves_map _ fun _ => le_rfl
      · simp only [onEnv, via_map]; exact leaves_map _ fun _ => le_rfl

theorem leaves_serve_fst' {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (hp : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact ShortLived.Steps.leaves_seq' (h x s) fun r => ih r.1 (hp r.1) r.2

theorem combR_next (x : Move S.X S.Off) (u : Outer S × (State S × (Bytes → Option Out))) :
    Leaves (fun r => u.1.next ≤ r.2.1.next) (combR S W U j a x u) :=
  ShortLived.Steps.leaves_seq (leaves_serve_fst' _ _ (embedHost_next a x u.1) _) fun _ hr => hr

open ShortLived.Steps in
theorem stage1 {β : Type} (p : Prog (Move S.X S.Off) Move.Reply β) (d0 : Desk S) (h0 : InvR S j d0)
    (fin : β × Desk S → Prg Prop) (fin' : β × (Outer S × (State S × (Bytes → Option Out))) → Prg Prop)
    (last : ∀ o d, InvR S j d → (fin (o, d)).Same (fin' (o, φR S 0 j d))) :
    (p.serve (simHost S U a (makeAt S W (j + 1))) d0 >>= fin).Same
      (sample (each 1 fun _ => S.share) >>= fun v => p.serve (fillR (W := W) (U := U) (j := j) a v) (φR S 0 j d0) >>= fin') := by
  refine ahead_same (Rel := fun s t => t = φR S 0 j s ∧ InvR S j s) (full := fun _ u => j < u.1.next)
    (fun _ => S.share) ?_ ?_ ?_ (fun o s t h => h.1 ▸ last o s h.2) p ⟨rfl, h0⟩
  · rintro x s t ⟨rfl, hI⟩
    cases x with
    | hash y =>
      refine .inl ⟨combR S W U j a (.hash y) (φR S 0 j s), fun v => rfl, ?_⟩
      rw [combR_hash]; exact along_map_of_leaves _ _ _ (invR_simHost a _ s hI)
    | signer i m =>
      refine .inl ⟨combR S W U j a (.signer i m) (φR S 0 j s), fun v => rfl, ?_⟩
      rw [combR_signer a 0 i m s hI]; exact along_map_of_leaves _ _ _ (invR_simHost a _ s hI)
    | new =>
      by_cases hU : s.next < U
      · by_cases hj : s.next = j
        · have hs : s.slots j = none := hI.2.1 j (by omega)
          refine .inr ⟨0, fun b => combR S W U j a .new (φR S b j s), fun v => ?_, fun b => ?_, ?_⟩
          · simp only [fillR, φR, hj, true_and, show j < U by omega, if_true, hs, st0]
          · show Leaves _ (combR S W U j a .new (φR S b j s))
            rw [combR_new_j a s (by omega) hj hI b 0]; show j < j + 1; omega
          · have hl := invR_simHost (U := U) (W := W) a .new s hI
            rw [simHost_new_j a s (by omega) hj] at hl ⊢
            refine Along.seq _ fun b => ?_
            rw [combR_new_j a s (by omega) hj hI b 0]
            exact Along.pure ⟨rfl, hl b⟩
        · refine .inl ⟨combR S W U j a .new (φR S 0 j s), fun v => ?_, ?_⟩
          · simp only [fillR, φR, hj, false_and, if_false]
          · rw [combR_new_other a 0 s hU hj hI.1]; exact along_map_of_leaves _ _ _ (invR_simHost a _ s hI)
      · refine .inl ⟨combR S W U j a .new (φR S 0 j s), fun v => ?_, ?_⟩
        · simp only [fillR]
          split_ifs with c
          · exact absurd (by have h1 : s.next = j := c.1; omega : s.next < U) hU
          · rfl
        · rw [combR_new_full a 0 s hU]; exact along_map_of_leaves _ _ _ (invR_simHost a _ s hI)
  · intro i v b x t ht
    cases x with
    | new => simp only [fillR, show ¬ t.1.next = j by omega, false_and, if_false]
    | _ => rfl
  · intro i v x t ht
    cases x with
    | new =>
      simp only [fillR]
      split_ifs
      · exact ShortLived.Plan.leaves_mono (combR_next a _ _) fun r hr => by dsimp only at hr ⊢; omega
      · exact ShortLived.Plan.leaves_mono (combR_next a _ _) fun r hr => by omega
    | hash y => exact ShortLived.Plan.leaves_mono (combR_next (W := W) (U := U) (j := j) a (.hash y) t) fun r hr => by omega
    | signer i' m => exact ShortLived.Plan.leaves_mono (combR_next (W := W) (U := U) (j := j) a (.signer i' m) t) fun r hr => by omega

open ShortLived.Steps in
theorem along_maps {Q' α σ τ : Type} {R' : Q' → Type} (φ φ' : σ → τ) (I : σ → Prop) (q : Prog Q' R' (α × σ))
    (hq : Leaves (fun r => I r.2) q) :
    Along (fun u u' => ∃ d, I d ∧ u = φ d ∧ u' = φ' d) ((fun r => (r.1, φ r.2)) <$> q) ((fun r => (r.1, φ' r.2)) <$> q) :=
  fun F F' e => by
    rw [bind_map_left, bind_map_left]
    exact same_bind_leaves hq fun r hr => e r.1 (φ r.2) (φ' r.2) ⟨r.2, hr, rfl, rfl⟩

theorem φR_made (b b' : Pair) (d : Desk S) (st : State S) (h : d.slots j = some (.real st)) :
    φR S b j d = φR S b' j d := by
  simp [φR, h]

open ShortLived.Steps in
theorem stage2 {β : Type} (p : Prog (Move S.X S.Off) Move.Reply β) (d0 : Desk S) (h0 : InvR S j d0) (v : Fin 1 → Pair)
    (fin' : β × (Outer S × (State S × (Bytes → Option Out))) → Prg Prop)
    (last : ∀ o d, InvR S j d → (fin' (o, φR S 0 j d)).Same (fin' (o, φR S (v 0) j d))) :
    (p.serve (fillR (W := W) (U := U) (j := j) a v) (φR S 0 j d0) >>= fin').Same
      (p.serve (combR S W U j a) (φR S (v 0) j d0) >>= fin') := by
  refine along_same (Rel := fun u u' => ∃ d, InvR S j d ∧ u = φR S 0 j d ∧ u' = φR S (v 0) j d) ?_
    (fun o s t ⟨d, hd, hs, ht⟩ => hs ▸ ht ▸ last o d hd) p ⟨d0, h0, rfl, rfl⟩
  rintro x s t ⟨d, hI, rfl, rfl⟩
  cases x with
  | hash y =>
    show Along _ (combR S W U j a (.hash y) (φR S 0 j d)) (combR S W U j a (.hash y) (φR S (v 0) j d))
    rw [combR_hash, combR_hash]; exact along_maps _ _ _ _ (invR_simHost a _ d hI)
  | signer i m =>
    show Along _ (combR S W U j a (.signer i m) (φR S 0 j d)) (combR S W U j a (.signer i m) (φR S (v 0) j d))
    rw [combR_signer a 0 i m d hI, combR_signer a (v 0) i m d hI]; exact along_maps _ _ _ _ (invR_simHost a _ d hI)
  | new =>
    by_cases hU : d.next < U
    · by_cases hj : d.next = j
      · have hs : d.slots j = none := hI.2.1 j (by omega)
        have e : fillR (W := W) (U := U) (j := j) a v .new (φR S 0 j d) = combR S W U j a .new (φR S (v 0) j d) := by
          simp only [fillR, φR, hj, true_and, show j < U by omega, if_true, hs, st0]
        rw [e, combR_new_j a d (by omega) hj hI (v 0) 0]
        have hl := invR_simHost (U := U) (W := W) a .new d hI
        rw [simHost_new_j a d (by omega) hj] at hl
        refine Along.pure ⟨_, hl (v 0), rfl, φR_made 0 (v 0) _ ⟨v 0, none, 0, fun _ => none⟩ (by simp)⟩
      · have e : fillR (W := W) (U := U) (j := j) a v .new (φR S 0 j d) = combR S W U j a .new (φR S 0 j d) := by
          simp only [fillR, φR, hj, false_and, if_false]
        rw [e, combR_new_other a 0 d hU hj hI.1, combR_new_other a (v 0) d hU hj hI.1]
        exact along_maps _ _ _ _ (invR_simHost a _ d hI)
    · have e : fillR (W := W) (U := U) (j := j) a v .new (φR S 0 j d) = combR S W U j a .new (φR S 0 j d) := by
        simp only [fillR]
        split_ifs with c
        · exact absurd (by have h1 : d.next = j := c.1; omega : d.next < U) hU
        · rfl
      rw [e, combR_new_full a 0 d hU, combR_new_full a (v 0) d hU]
      exact along_maps _ _ _ _ (invR_simHost a _ d hI)

/-! ## Embeds, first part -/
theorem winsWith_ofDigests (h : Bytes → Prg Out) (a : Rho × Mat) (out : Bytes × List Sig) (t : Option (Vec 8 Fq))
    (ss : ℕ → Option Session) : winsWith S h a out t (ofDigests (Env.digests ss)) = winsWith S h a out t ss := by
  unfold winsWith
  cases t with
  | none => rfl
  | some t =>
    have e : ∀ mu : Bytes, (Finset.range S.cap).filter (fun k => ∃ e ∈ ofDigests (Env.digests ss) k, e.mu = mu) =
        (Finset.range S.cap).filter (fun k => ∃ e ∈ ss k, e.mu = mu) := fun mu =>
      Finset.filter_congr fun k _ => by simp only [ofDigests, Env.digests]; cases ss k <;> simp
    simp only [e]

/-- The last test inside Env, read through the table. -/
def finR (i : ℕ) (a : Rho × Mat) : (ℕ × Bytes × List Sig) × (Outer S × (State S × (Bytes → Option Out))) → Prg Prop :=
  fun r => (test S i (a, r.1, r.2.1) r.2.2.1.t (Env.digests r.2.2.1.sessions)).via (look r.2.2.2)

theorem finR_eq (o : ℕ × Bytes × List Sig) (d : Desk S) (b : Pair) (hI : InvR S j d) :
    finR j a (o, φR S b j d) = winsOn S a (o, d) := by
  obtain ⟨hL, hN, hJ⟩ := hI
  have hj : d.slots j = none ∨ ∃ st, d.slots j = some (.real st) := by
    by_cases c : j < d.next
    · exact .inr (hJ c)
    · exact .inl (hN j (by omega))
  simp only [finR, test, winsOn, wins, φR]
  by_cases h : o.1 = j
  · simp only [h, if_true, winsWith_via, winsWith_ofDigests]
    rcases hj with hj | ⟨st, hj⟩
    · simp [hj, st0]
    · simp only [hj, Option.bind_some]; rfl
  · simp only [h, if_false, winsWith_via]
    cases d.slots o.1 with
    | none => rfl
    | some sl => cases sl <;> rfl

theorem each_one_same {Q γ β : Type} {R : Q → Type} (l : PMF β) (G : (Fin 1 → β) → Prog Q R γ) :
    (sample (each 1 fun _ => l) >>= G).Same (sample l >>= fun b => G fun _ => b) := by
  have e : (each 1 fun _ => l) = l.map fun b => fun _ => b := by
    ext v
    rw [each_apply, PMF.map_apply, Fin.prod_univ_one]
    rw [tsum_eq_single (v 0)]
    · rw [if_pos (funext fun i => by fin_cases i; rfl)]
    · intro b hb; rw [if_neg]; intro c; exact hb (by rw [c])
  rw [e]; exact Prog.Same.sample_map _ _ _

theorem invR_empty : InvR S j (Desk.empty (S := S)) := ⟨fun _ h => (h rfl).elim, fun _ _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩

theorem env_game_eq (𝒜 : Adversary S) (s : Pair) :
    ((embed S W U j 𝒜 a).serve (Env.step S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none) >>= fun r =>
      (test S j r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2)) =
    (𝒜 a).serve (combR S W U j a) (φR S s j Desk.empty) >>= finR j a := by
  have e0 : φR S s j (Desk.empty (S := S)) = (⟨fun _ => none, 0⟩, (⟨s, none, 0, fun _ => none⟩, fun _ => none)) := by
    simp only [φR, Desk.empty, Option.map_none, ite_self, st0]
  rw [e0, embed, serve_seq, serve_serve_pair, bind_map_left]
  simp only [LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl

variable (S W) in
/-- **Embeds, first part.** Game `j + 1` is the game of `Env` for the embedding of signer `j`. -/
theorem embeds_one (U j : ℕ) (𝒜 : Adversary S) :
    Pr (hyb S W U (j + 1) 𝒜) = Env.chance S (test S j) (embed S W U j 𝒜) := by
  unfold hyb Env.chance Env.game
  apply ShortLived.Steps.pr_of_same
  refine Prog.Same.right _ fun a => ?_
  simp only [played]
  rw [show (fun s => (embed S W U j 𝒜 a).serve (Env.step S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none) >>= fun r =>
      (test S j r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2)) =
      fun s => (𝒜 a).serve (combR S W U j a) (φR S s j Desk.empty) >>= finR j a from funext (env_game_eq a 𝒜)]
  refine ((stage1 a (𝒜 a) Desk.empty invR_empty (winsOn S a) (finR j a) fun o d hd => ?_).trans
    (Prog.Same.right _ fun v => stage2 a (𝒜 a) Desk.empty invR_empty v (finR j a) fun o d hd => ?_)).trans
    (each_one_same S.share _)
  · rw [finR_eq a o d 0 hd]
  · rw [finR_eq a o d 0 hd, finR_eq a o d (v 0) hd]
end ShortLived.Many.Plan
