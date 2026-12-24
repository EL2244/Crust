import Ml87.ShortLived.Proof.ManyEmbed
import Ml87.Common.KeyOnly.Proof.Top
-- A copy of `ShortLived.Proof.ManyEmbedSim` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Game `j` read as the game of Env with a simulated signer

The signer's fixed values are drawn with calls of `H` at the start of Env's game and at the making of signer `j` in game
`j`. Calls may not move across other calls under every host, so the comparison is made for each fixed function `g` for
`H`, where calls are values: then the values drawn are a sample, and the draw moves as in the first part. -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many ShortLived.Steps Classical Function

/-! ## The hash as a fixed function -/
/-- The calls of `H` answered by `g`. -/
def byG (g : Bytes → Out) (x : Bytes) : Prg Out := pure (g x)

theorem fixed_via_byG {α : Type} (g g' : Bytes → Out) (p : Prg α) :
    fixed (V := fun _ => Out) g' (p.via (byG g)) = fixed (V := fun _ => Out) g p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih (g x)

theorem via_byG_same {α : Type} (g : Bytes → Out) (p : Prg α) :
    (p.via (byG g)).Same (sample (fixed (V := fun _ => Out) g p)) := by
  induction p with
  | ret a => exact (Prog.Same.sample_pure a pure).symm.trans (by rfl)
  | draw l k ih =>
    show (sample l >>= fun b => (k b).via (byG g)).Same _
    refine (Prog.Same.right _ fun b => ih b).trans ?_
    exact (Prog.Same.sample_bind l _ pure).symm.trans (by simp only [bind_pure]; rfl)
  | ask x k ih => exact ih (g x)

theorem leaves_via {α : Type} {P : α → Prop} (h : Bytes → Prg Out) (p : Prg α) (hp : Leaves P p) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_seq' (h x) fun r => ih r (hp r)

theorem fixed_decide (q : PMF Prop) : q.map (fun P => decide P) true = q True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · intro P hP; rw [if_neg]; intro c; exact hP (by simpa using c.symm)

theorem fixed_map' {α β : Type} (g : Bytes → Out) (f : α → β) (p : Prg α) :
    fixed (V := fun _ => Out) g (f <$> p) = (fixed (V := fun _ => Out) g p).map f := by
  induction p with
  | ret a => show PMF.pure (f a) = PMF.map f (PMF.pure a); rw [PMF.pure_map]
  | draw l k ih => simp only [fixed] at ih ⊢; rw [PMF.map_bind]; exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih (g x)

/-- Two games with one distribution at each fixed function for `H` have one probability. -/
theorem pr_of_fixed {p p' : Prg Prop} (e : ∀ g, fixed (V := fun _ => Out) g p = fixed (V := fun _ => Out) g p') :
    Pr p = Pr p' := by
  have h1 := Common.KeyOnly.lazy_same (p := (fun P : Prop => decide P) <$> p) (p' := p) fun g => by
    rw [fixed_map', fixed_decide]
  have h2 := Common.KeyOnly.lazy_same (p := (fun P : Prop => decide P) <$> p) (p' := p') fun g => by
    rw [fixed_map', fixed_decide, e]
  rw [← h1, h2]

/-! ## Env's simulated signer with its values in the state -/
variable (S : Signer) (W : Widths)
/-- Env's simulated signer on the values `w.2` (or `p0` while it has none), which the steps keep. -/
def envSt (a : Rho × Mat) (p0 : Fixed) (z : Env.Move S.X S.Off) (w : Sim × Option Fixed) :
    Prg (z.Reply × (Sim × Option Fixed)) :=
  (fun r => (r.1, (r.2, w.2))) <$> Env.simHost S a (w.2.getD p0) z w.1

theorem serve_envSt {β : Type} (a : Rho × Mat) (p0 : Fixed) (q : EnvProg S β) (s : Sim) (o : Option Fixed) :
    q.serve (envSt S a p0) (s, o) = (fun r => (r.1, (r.2, o))) <$> q.serve (Env.simHost S a (o.getD p0)) s :=
  (serve_abs (fun s => (s, o)) (fun _ _ => rfl) q s).symm

/-- The embedding served by Env's simulated signer. -/
def combS (U j : ℕ) (a : Rho × Mat) (p0 : Fixed) (x : Move S.X S.Off) (u : Outer S × (Sim × Option Fixed)) :
    Prg (x.Reply × Outer S × (Sim × Option Fixed)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (embedHost S W U j a x u.1).serve (envSt S a p0) u.2
/-- A desk read as the embedding's state with Env's simulated signer, whose values are `o` before it is made. -/
def φS (o : Option Fixed) (j : ℕ) (d : Desk S) : Outer S × (Sim × Option Fixed) :=
  (⟨fun i => if i = j then none else (d.slots i).map Slot.other, d.next⟩,
   match d.slots j with
   | some (.sim p t ss) => (⟨d.table, t, ss⟩, some p)
   | _ => (⟨d.table, none, fun _ => none⟩, o))
def InvS (j : ℕ) (d : Desk S) : Prop := ShortLived.Plan.Long d.table ∧ (∀ i, d.next ≤ i → d.slots i = none) ∧
  (j < d.next → ∃ p t ss, d.slots j = some (.sim p t ss))

variable {S W} {U j : ℕ} (a : Rho × Mat) (p0 : Fixed) (mk : ℕ → Prg (Slot S × Vec 7 ℤ)) (mkj : Prg Fixed)

theorem φS_fst (o : Option Fixed) (d : Desk S) :
    (φS S o j d).1 = ⟨fun i => if i = j then none else (d.slots i).map Slot.other, d.next⟩ := rfl

theorem combS_hash (y : Bytes) (o : Option Fixed) (d : Desk S) :
    combS S W U j a p0 (.hash y) (φS S o j d) = (fun r => (r.1, φS S o j r.2)) <$> simHost S U a mk (.hash y) d := by
  cases h : d.slots j with
  | none => simp [combS, embedHost, simHost, envHash, φS, h, envSt, Env.simHost, simStep, Functor.map_map]
  | some sl => cases sl <;> simp [combS, embedHost, simHost, envHash, φS, h, envSt, Env.simHost, simStep, Functor.map_map]

theorem combS_signer (o : Option Fixed) (i : ℕ) (m : ShortLived.Move S.X S.Off) (d : Desk S) (h : InvS S j d) :
    combS S W U j a p0 (.signer i m) (φS S o j d) = (fun r => (r.1, φS S o j r.2)) <$> simHost S U a mk (.signer i m) d := by
  obtain ⟨hL, hN, hJ⟩ := h
  by_cases hij : i = j
  · subst hij
    by_cases hm : i < d.next
    · obtain ⟨p, t, ss, hs⟩ := hJ hm
      simp only [combS, embedHost, φS, hm, and_self, if_true, hs, serve_seq, serve_call, simHost, serve_pure]
      simp only [envSt, Option.getD_some, Env.simHost, bind_pure_comp, Functor.map_map, update_self]
      refine congrArg (fun f => f <$> simStep S a p m ⟨d.table, t, ss⟩) (funext fun r => ?_)
      simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
      funext i'
      split_ifs with hi
      · rfl
      · rw [update_of_ne hi]
    · have hs := hN i (by omega)
      simp only [combS, embedHost, φS, hm, and_false, if_false, if_true, hs, serve_envSt, onEnv_serve_sim, simHost,
        Functor.map_map, via_map, refuse_via]
  · have hjs : d.slots j = none ∨ ∃ p t ss, d.slots j = some (.sim p t ss) := by
      by_cases c : j < d.next
      · exact .inr (hJ c)
      · exact .inl (hN j (by omega))
    have upd : ∀ v : Slot S, update d.slots i (some v) j = d.slots j := fun v => update_of_ne (Ne.symm hij) _ _
    cases hs : d.slots i with
    | none =>
      rcases hjs with hj | ⟨p, t, ss, hj⟩ <;>
      simp [combS, embedHost, hij, hs, φS, hj, serve_envSt, onEnv_serve_sim, simHost, Functor.map_map, via_map, refuse_via]
    | some sl =>
      cases sl with
      | real st =>
        rcases hjs with hj | ⟨p, t, ss, hj⟩ <;>
        · simp only [combS, embedHost, hij, false_and, if_false, hs, Option.map_some, Slot.other, φS, hj, upd,
            serve_map, serve_envSt, onEnv_serve_sim, simHost, Functor.map_map, stepWith_via]
          refine congrArg (fun f => f <$> stepWith S (look d.table) a m st) (funext fun r => ?_)
          simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
          funext i'
          by_cases h1 : i' = j
          · subst h1; simp [update_of_ne (Ne.symm hij)]
          · by_cases h2 : i' = i
            · subst h2; simp [h1, Slot.other]
            · simp [h1, update_of_ne h2]
      | sim p' t' ss' =>
        rcases hjs with hj | ⟨p, t, ss, hj⟩ <;>
        · simp only [combS, embedHost, hij, false_and, if_false, hs, Option.map_some, Slot.other, φS, hj, upd,
            serve_map, serve_envSt, idealStep_serve_sim, simHost, Functor.map_map]
          refine congrArg (fun f => f <$> simStep S a p' m ⟨d.table, t', ss'⟩) (funext fun r => ?_)
          simp only [Prod.mk.injEq, Outer.mk.injEq, and_true, true_and]
          funext i'
          by_cases h1 : i' = j
          · subst h1; simp [update_of_ne (Ne.symm hij)]
          · by_cases h2 : i' = i
            · subst h2; simp [h1, Slot.other]
            · simp [h1, update_of_ne h2]

theorem combS_new_full (o : Option Fixed) (d : Desk S) (h : ¬ d.next < U) :
    combS S W U j a p0 .new (φS S o j d) = (fun r => (r.1, φS S o j r.2)) <$> simHost S U a mk .new d := by
  simp only [combS, embedHost, simHost, φS_fst, h, if_false, serve_pure, map_pure]
  rfl

theorem combS_new_other (o : Option Fixed) (d : Desk S) (hU : d.next < U) (hj : d.next ≠ j)
    (hL : ShortLived.Plan.Long d.table) (hmk : mk d.next = makeAt S W (j + 1) d.next) :
    combS S W U j a p0 .new (φS S o j d) = (fun r => (r.1, φS S o j r.2)) <$> simHost S U a mk .new d := by
  have e2 : ∃ tt ss q, (φS S o j d).2 = (⟨d.table, tt, ss⟩, q) := by simp only [φS]; split <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨tt, ss, q, e2⟩ := e2
  simp only [combS, e2, embedHost, φS_fst, simHost, hU, if_true, hj, if_false, serve_seq, serve_envSt,
    onEnv_serve_sim, bind_map_left, serve_pure, hmk, makeAt_via_long S W (j + 1) _ hL, _root_.map_bind, map_pure, Functor.map_map]
  refine congrArg (fun f => makeAt S W (j + 1) d.next >>= f) (funext fun m => ?_)
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show Outer.mk _ _ = Outer.mk _ _
    congr 1
    funext i
    by_cases h1 : i = j
    · subst h1; simp [update_of_ne (Ne.symm hj)]
    · by_cases h2 : i = d.next
      · subst h2; rcases m with ⟨sl, sh⟩; cases sl <;> simp [h1, Slot.other]
      · simp [h1, update_of_ne h2]
  · show _ = (φS S o j _).2
    simp only [φS, update_of_ne (Ne.symm hj)]
    simp only [φS] at e2
    split at e2 <;> simp_all

theorem simHost_new_j_sim (d : Desk S) (hU : j < U) (hn : d.next = j)
    (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj) :
    simHost S U a mk .new d = mkj >>= fun p =>
      pure (some j, ⟨d.table, update d.slots j (some (.sim p none fun _ => none)), update d.shifts j 0, j + 1⟩) := by
  subst hn
  simp only [simHost, hU, if_true, hmj, bind_map_left]

theorem combS_new_j (o o' : Option Fixed) (d : Desk S) (hU : j < U) (hn : d.next = j) (h : InvS S j d) (b : Fixed) :
    combS S W U j a p0 .new ((φS S o j d).1, ((φS S o j d).2.1, some b)) =
      pure (some j, φS S o' j ⟨d.table, update d.slots j (some (.sim b none fun _ => none)), update d.shifts j 0, j + 1⟩) := by
  have hs : d.slots j = none := h.2.1 j (by omega)
  subst hn
  simp only [combS, embedHost, φS, hU, if_true, serve_pure, map_pure, hs, update_self]
  have e1 : (fun i => if i = d.next then none else Option.map Slot.other (d.slots i)) =
      fun i => if i = d.next then none else Option.map Slot.other
        (update d.slots d.next (some (Slot.sim b none fun _ => none)) i) := by
    funext i; by_cases h1 : i = d.next
    · simp [h1]
    · simp [h1]
  rw [e1]

open ShortLived.Steps in
theorem invS_simHost (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj)
    (x : Move S.X S.Off) (d : Desk S) (h : InvS S j d) :
    Leaves (fun r => InvS S j r.2) (simHost S U a mk x d) := by
  obtain ⟨hL, hN, hJ⟩ := h
  cases x with
  | hash y => exact leaves_map _ fun _ => ⟨hL, hN, hJ⟩
  | new =>
    simp only [simHost]
    split
    · by_cases hj : d.next = j
      · subst hj; rw [hmj, bind_map_left]
        exact leaves_seq' _ fun p => ⟨hL, fun i hi => by
            dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hN i (by omega),
          fun _ => ⟨p, none, fun _ => none, by dsimp only; rw [update_self]⟩⟩
      · exact leaves_seq' _ fun m => ⟨hL, fun i hi => by dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hN i (by omega),
          fun hjn => by
            dsimp only at hjn
            obtain ⟨p, t, ss, hst⟩ := hJ (by omega)
            exact ⟨p, t, ss, by dsimp only; rw [update_of_ne (Ne.symm hj)]; exact hst⟩⟩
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
          · subst hij; obtain ⟨p, t, ss, hst⟩ := hJ hjn; rw [hst] at hs; cases hs
          · obtain ⟨p, t, ss, hst⟩ := hJ hjn; exact ⟨p, t, ss, by rw [update_of_ne hij]; exact hst⟩⟩
    · rename_i p t ss hs
      exact leaves_seq (long_simStep a p m ⟨d.table, t, ss⟩ hL) fun r hr => ⟨hr, fun i' hi' => by
          dsimp only at hi' ⊢; rw [update_of_ne (by have := hi _ hs; omega)]; exact hN i' hi',
        fun hjn => by
          dsimp only at hjn ⊢
          by_cases hij : j = i
          · subst hij; exact ⟨p, _, _, update_self ..⟩
          · obtain ⟨p', t', ss', hst⟩ := hJ hjn; exact ⟨p', t', ss', by rw [update_of_ne hij]; exact hst⟩⟩
    · exact leaves_map _ fun _ => ⟨hL, hN, hJ⟩

/-- The embedding over Env's simulated signer, whose values are the drawn `v 0` from the making of signer `j` on. -/
def fillS (v : Fin 1 → Fixed) : (x : Move S.X S.Off) → Outer S × (Sim × Option Fixed) →
    Prg (x.Reply × Outer S × (Sim × Option Fixed))
  | .new, u => if u.1.next = j ∧ j < U then combS S W U j a p0 .new (u.1, (u.2.1, some (v 0)))
      else combS S W U j a p0 .new u
  | x, u => combS S W U j a p0 x u

theorem combS_next (x : Move S.X S.Off) (u : Outer S × (Sim × Option Fixed)) :
    Leaves (fun r => u.1.next ≤ r.2.1.next) (combS S W U j a p0 x u) :=
  ShortLived.Steps.leaves_seq (leaves_serve_fst' _ _ (embedHost_next a x u.1) _) fun _ hr => hr

variable (g : Bytes → Out)

open ShortLived.Steps in
theorem stage1S (hmk : ∀ i, i ≠ j → mk i = makeAt S W (j + 1) i)
    (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj)
    {β : Type} (p : Prog (Move S.X S.Off) Move.Reply β) (d0 : Desk S) (h0 : InvS S j d0)
    (fin : β × Desk S → Prg Prop) (fin' : β × (Outer S × (Sim × Option Fixed)) → Prg Prop)
    (last : ∀ o d, InvS S j d → (fin (o, d)).Same (fin' (o, φS S none j d))) :
    (p.serve (fun x d => (simHost S U a mk x d).via (byG g)) d0 >>= fin).Same
      (sample (each 1 fun _ => fixed (V := fun _ => Out) g mkj) >>= fun v =>
        p.serve (fun x u => (fillS (W := W) (U := U) (j := j) a p0 v x u).via (byG g)) (φS S none j d0) >>= fin') := by
  refine ahead_same (Rel := fun s t => t = φS S none j s ∧ InvS S j s) (full := fun _ u => j < u.1.next)
    (fun _ => fixed (V := fun _ => Out) g mkj) ?_ ?_ ?_ (fun o s t h => h.1 ▸ last o s h.2) p ⟨rfl, h0⟩
  · rintro x s t ⟨rfl, hI⟩
    have lv := fun x : Move S.X S.Off => leaves_via (byG g) _ (invS_simHost (U := U) a mk mkj hmj x s hI)
    cases x with
    | hash y =>
      refine .inl ⟨(combS S W U j a p0 (.hash y) (φS S none j s)).via (byG g), fun v => rfl, ?_⟩
      rw [combS_hash a p0 mk, via_map]; exact along_map_of_leaves _ _ _ (lv _)
    | signer i m =>
      refine .inl ⟨(combS S W U j a p0 (.signer i m) (φS S none j s)).via (byG g), fun v => rfl, ?_⟩
      rw [combS_signer a p0 mk none i m s hI, via_map]; exact along_map_of_leaves _ _ _ (lv _)
    | new =>
      by_cases hU : s.next < U
      · by_cases hj : s.next = j
        · refine .inr ⟨0, fun b => (combS S W U j a p0 .new ((φS S none j s).1, ((φS S none j s).2.1, some b))).via (byG g),
            fun v => ?_, fun b => ?_, ?_⟩
          · simp only [fillS, φS_fst, hj, true_and, show j < U by omega, if_true]
          · show Leaves _ ((combS S W U j a p0 .new ((φS S none j s).1, ((φS S none j s).2.1, some b))).via (byG g))
            rw [combS_new_j a p0 none none s (by omega) hj hI b]; show j < j + 1; omega
          · rw [simHost_new_j_sim a mk mkj s (by omega) hj hmj, via_bind]
            refine Along.of_same (Prog.Same.left (via_byG_same g mkj) _) (Prog.Same.refl _) ?_
            refine Along.seq _ fun b => ?_
            rw [combS_new_j a p0 none none s (by omega) hj hI b]
            refine Along.pure ⟨rfl, hI.1, fun i hi => ?_, fun _ => ⟨b, none, fun _ => none, update_self ..⟩⟩
            dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hI.2.1 i (by omega)
        · refine .inl ⟨(combS S W U j a p0 .new (φS S none j s)).via (byG g), fun v => ?_, ?_⟩
          · simp only [fillS, φS_fst, hj, false_and, if_false]
          · rw [combS_new_other a p0 mk none s hU hj hI.1 (hmk _ hj), via_map]
            exact along_map_of_leaves _ _ _ (lv _)
      · refine .inl ⟨(combS S W U j a p0 .new (φS S none j s)).via (byG g), fun v => ?_, ?_⟩
        · simp only [fillS]
          rw [if_neg fun c => hU (by have h1 : (φS S none j s).1.next = j := c.1; rw [φS_fst] at h1; dsimp only at h1; have h2 := c.2; omega)]
        · rw [combS_new_full a p0 mk none s hU, via_map]; exact along_map_of_leaves _ _ _ (lv _)
  · intro i v b x t ht
    cases x with
    | new => simp only [fillS, show ¬ t.1.next = j by omega, false_and, if_false]
    | _ => rfl
  · intro i v x t ht
    cases x with
    | new =>
      simp only [fillS]
      split_ifs
      · exact leaves_via _ _ (ShortLived.Plan.leaves_mono (combS_next a p0 _ _) fun r hr => by dsimp only at hr ⊢; omega)
      · exact leaves_via _ _ (ShortLived.Plan.leaves_mono (combS_next a p0 _ _) fun r hr => by omega)
    | hash y => exact leaves_via _ _ (ShortLived.Plan.leaves_mono (combS_next (W := W) (U := U) (j := j) a p0 (.hash y) t) fun r hr => by omega)
    | signer i' m => exact leaves_via _ _ (ShortLived.Plan.leaves_mono (combS_next (W := W) (U := U) (j := j) a p0 (.signer i' m) t) fun r hr => by omega)

theorem φS_made (o o' : Option Fixed) (d : Desk S) {p t ss} (h : d.slots j = some (.sim p t ss)) :
    φS S o j d = φS S o' j d := by
  simp [φS, h]

theorem φS_fill (b : Fixed) (d : Desk S) (h : d.slots j = none) :
    ((φS S none j d).1, ((φS S none j d).2.1, some b)) = φS S (some b) j d := by
  simp [φS, h]

open ShortLived.Steps in
theorem stage2S (hmk : ∀ i, i ≠ j → mk i = makeAt S W (j + 1) i)
    (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj)
    {β : Type} (p : Prog (Move S.X S.Off) Move.Reply β) (d0 : Desk S) (h0 : InvS S j d0) (v : Fin 1 → Fixed)
    (fin' : β × (Outer S × (Sim × Option Fixed)) → Prg Prop)
    (last : ∀ o d, InvS S j d → (fin' (o, φS S none j d)).Same (fin' (o, φS S (some (v 0)) j d))) :
    (p.serve (fun x u => (fillS (W := W) (U := U) (j := j) a p0 v x u).via (byG g)) (φS S none j d0) >>= fin').Same
      (p.serve (fun x u => (combS S W U j a p0 x u).via (byG g)) (φS S (some (v 0)) j d0) >>= fin') := by
  refine along_same (Rel := fun u u' => ∃ d, InvS S j d ∧ u = φS S none j d ∧ u' = φS S (some (v 0)) j d) ?_
    (fun o s t ⟨d, hd, hs, ht⟩ => hs ▸ ht ▸ last o d hd) p ⟨d0, h0, rfl, rfl⟩
  rintro x s t ⟨d, hI, rfl, rfl⟩
  have lv := fun x : Move S.X S.Off => leaves_via (byG g) _ (invS_simHost (U := U) a mk mkj hmj x d hI)
  cases x with
  | hash y =>
    show Along _ ((combS S W U j a p0 (.hash y) (φS S none j d)).via _) ((combS S W U j a p0 (.hash y) (φS S (some (v 0)) j d)).via _)
    rw [combS_hash a p0 mk, combS_hash a p0 mk, via_map, via_map]; exact along_maps _ _ _ _ (lv _)
  | signer i m =>
    show Along _ ((combS S W U j a p0 (.signer i m) (φS S none j d)).via _)
      ((combS S W U j a p0 (.signer i m) (φS S (some (v 0)) j d)).via _)
    rw [combS_signer a p0 mk none i m d hI, combS_signer a p0 mk (some (v 0)) i m d hI, via_map, via_map]
    exact along_maps _ _ _ _ (lv _)
  | new =>
    by_cases hU : d.next < U
    · by_cases hj : d.next = j
      · have hs : d.slots j = none := hI.2.1 j (by omega)
        have e : fillS (W := W) (U := U) (j := j) a p0 v .new (φS S none j d) =
            combS S W U j a p0 .new ((φS S none j d).1, ((φS S none j d).2.1, some (v 0))) := by
          simp only [fillS]; exact if_pos ⟨hj, by omega⟩
        show Along _ ((fillS a p0 v .new (φS S none j d)).via _) ((combS S W U j a p0 .new (φS S (some (v 0)) j d)).via _)
        rw [e, ← φS_fill (v 0) d hs, combS_new_j a p0 none none d (by omega) hj hI (v 0)]
        refine Along.pure ⟨⟨d.table, update d.slots j (some (.sim (v 0) none fun _ => none)), update d.shifts j 0, j + 1⟩,
          ⟨hI.1, fun i hi => ?_, fun _ => ⟨v 0, none, fun _ => none, update_self ..⟩⟩, rfl,
          φS_made none (some (v 0)) _ (update_self ..)⟩
        dsimp only at hi ⊢; rw [update_of_ne (by omega)]; exact hI.2.1 i (by omega)
      · have e : fillS (W := W) (U := U) (j := j) a p0 v .new (φS S none j d) = combS S W U j a p0 .new (φS S none j d) := by
          simp only [fillS]; exact if_neg fun c => hj c.1
        show Along _ ((fillS a p0 v .new (φS S none j d)).via _) ((combS S W U j a p0 .new (φS S (some (v 0)) j d)).via _)
        rw [e, combS_new_other a p0 mk none d hU hj hI.1 (hmk _ hj), combS_new_other a p0 mk (some (v 0)) d hU hj hI.1 (hmk _ hj),
          via_map, via_map]
        exact along_maps _ _ _ _ (lv _)
    · have e : fillS (W := W) (U := U) (j := j) a p0 v .new (φS S none j d) = combS S W U j a p0 .new (φS S none j d) := by
        simp only [fillS]; exact if_neg fun c => hU (by have h1 : d.next = j := c.1; have h2 := c.2; omega)
      show Along _ ((fillS a p0 v .new (φS S none j d)).via _) ((combS S W U j a p0 .new (φS S (some (v 0)) j d)).via _)
      rw [e, combS_new_full a p0 mk none d hU, combS_new_full a p0 mk (some (v 0)) d hU, via_map, via_map]
      exact along_maps _ _ _ _ (lv _)

/-- The last test inside Env, read through the table of the simulated signer. -/
def finS (i : ℕ) (a : Rho × Mat) : (ℕ × Bytes × List Sig) × (Outer S × (Sim × Option Fixed)) → Prg Prop :=
  fun r => (test S i (a, r.1, r.2.1) (r.2.2.1.t.map (·.1)) (Env.digests r.2.2.1.sessions)).via (look r.2.2.1.table)

theorem finS_eq (out : ℕ × Bytes × List Sig) (d : Desk S) (o : Option Fixed) (hI : InvS S j d) :
    finS j a (out, φS S o j d) = winsOn S a (out, d) := by
  obtain ⟨hL, hN, hJ⟩ := hI
  have hj : d.slots j = none ∨ ∃ p t ss, d.slots j = some (.sim p t ss) := by
    by_cases c : j < d.next
    · exact .inr (hJ c)
    · exact .inl (hN j (by omega))
  rcases hj with hj | ⟨p, t, ss, hj⟩ <;> simp only [finS, test, winsOn, wins, φS, hj] <;> by_cases h : out.1 = j
  · simp only [h, if_true, winsWith_via, winsWith_ofDigests, hj]; rfl
  · simp only [h, if_false, winsWith_via]
    cases d.slots out.1 with
    | none => rfl
    | some sl => cases sl <;> rfl
  · simp only [h, if_true, winsWith_via, winsWith_ofDigests, hj]; rfl
  · simp only [h, if_false, winsWith_via]
    cases d.slots out.1 with
    | none => rfl
    | some sl => cases sl <;> rfl

theorem invS_empty : InvS S j (Desk.empty (S := S)) := ⟨fun _ h => (h rfl).elim, fun _ _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩

/-- Env's game with the simulated signer on the values `p`, for the embedding. -/
def envRun (𝒜 : Adversary S) (p : Fixed) : Prg Prop :=
  (embed S W U j 𝒜 a).serve (Env.simHost S a p) .empty >>= fun r =>
    (test S j r.1 (r.2.t.map (·.1)) (Env.digests r.2.sessions)).via (look r.2.table)

theorem envRun_eq (𝒜 : Adversary S) (p : Fixed) :
    envRun (W := W) (U := U) (j := j) a 𝒜 p = (𝒜 a).serve (combS S W U j a p0) (φS S (some p) j Desk.empty) >>= finS j a := by
  have e0 : φS S (some p) j (Desk.empty (S := S)) = (⟨fun _ => none, 0⟩, (Sim.empty, some p)) := by
    simp only [φS, Desk.empty, Option.map_none, ite_self, Sim.empty]
  have e1 : envRun (W := W) (U := U) (j := j) a 𝒜 p = (embed S W U j 𝒜 a).serve (envSt S a p0) (Sim.empty, some p) >>= fun r =>
      (test S j r.1 (r.2.1.t.map (·.1)) (Env.digests r.2.1.sessions)).via (look r.2.1.table) := by
    rw [serve_envSt, bind_map_left]; rfl
  rw [e1, e0, embed, serve_seq, serve_serve_pair, bind_map_left]
  simp only [LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl

/-- **The embedding with a simulated signer.** At each fixed function for `H`, the run with the maker `mk` and Env's run on
values drawn at the start have one distribution. -/
theorem embeds_sim (hmk : ∀ i, i ≠ j → mk i = makeAt S W (j + 1) i)
    (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj) (𝒜 : Adversary S) :
    fixed (V := fun _ => Out) g (played S U 𝒜 a mk >>= winsOn S a) =
      fixed (V := fun _ => Out) g (mkj >>= envRun (W := W) (U := U) (j := j) a 𝒜) := by
  let p0 : Fixed := ⟨fun o => (o, o), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  rw [← fixed_via_byG g g, ← fixed_via_byG g g (mkj >>= _)]
  refine Prog.Same.fixed_eq ?_ g
  rw [via_bind, via_bind, played, via_serve]
  refine ((stage1S a p0 mk mkj g hmk hmj (𝒜 a) Desk.empty invS_empty _ (fun r => (finS j a r).via (byG g)) fun o d hd => ?_).trans
    (Prog.Same.right _ fun v => stage2S a p0 mk mkj g hmk hmj (𝒜 a) Desk.empty invS_empty v _ fun o d hd => ?_)).trans
    ((each_one_same _ _).trans (Prog.Same.trans (Prog.Same.right _ fun p => ?_) (Prog.Same.left (via_byG_same g mkj) _).symm))
  · rw [finS_eq a o d none hd]
  · rw [finS_eq a o d none hd, finS_eq a o d (some (v 0)) hd]
  · rw [envRun_eq a p0, via_bind, via_serve]

theorem makeAt_succ {i : ℕ} (h : i ≠ j) : makeAt S W j i = makeAt S W (j + 1) i := by
  unfold makeAt
  by_cases c : i < j
  · rw [if_pos c, if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega)]

/-- The values of the signer of step `j`, on the challenge `b`. -/
def splitValues (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (b : Vec 8 Fq) (a : Rho × Mat) : Prg Fixed := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let x ← sample (copiedWith W S.B (Common.Ladder.gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => cs' k)
  let t := b + image a.2 x.1
  pure ⟨fun o => (t + o, t), outs, cs, cs', fun k => if hk : k < S.cap then x.2 ⟨k, hk⟩ else 0⟩

theorem toKey_fixed (σ0 : ℝ × ℝ) (𝒜 : Adversary S) (b : Vec 8 Fq) :
    fixed (V := fun _ => Out) g (Env.toKeyEnv (test S j) W σ0 (embed S W U j 𝒜) a b) =
      fixed (V := fun _ => Out) g (toKeyG W σ0 U j 𝒜 a b) := by
  have e : Env.toKeyEnv (test S j) W σ0 (embed S W U j 𝒜) a b =
      splitValues S W σ0 b a >>= envRun (W := W) (U := U) (j := j) a 𝒜 := by
    simp only [Env.toKeyEnv, splitValues, LawfulMonad.bind_assoc, pure_bind]; rfl
  rw [e]
  refine (embeds_sim a _ (splitValues S W σ0 b a) g (fun i hi => ?_) ?_ 𝒜).symm
  · unfold makeAt
    by_cases c : i < j
    · simp only [if_pos c, if_pos (show i < j + 1 by omega)]
    · simp only [if_neg c, if_neg hi, if_neg (show ¬ i < j + 1 by omega)]
  · simp only [lt_irrefl, if_false, if_true, splitSlot, splitValues, _root_.map_bind, map_pure]

/-- **Embeds.** -/
theorem embeds : Embeds := fun S W σ0 U j 𝒜 _ => by
  refine ⟨embeds_one S W U j 𝒜, ?_, ?_⟩
  · refine congrArg₂ (· - ·) ?_ ?_
    · refine (Ladder.rom_pr _).trans (Eq.trans (pr_of_fixed fun g => ?_) (Ladder.rom_pr _).symm)
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun s => toKey_fixed a g σ0 𝒜 _))
    · refine (Ladder.rom_pr _).trans (Eq.trans (pr_of_fixed fun g => ?_) (Ladder.rom_pr _).symm)
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun s => toKey_fixed a g σ0 𝒜 _))
  · refine pr_of_fixed fun g => congrArg (PMF.bind _) (funext fun a => ?_)
    refine (embeds_sim a (makeAt S W j) (Env.ideal S W a) g (fun i hi => makeAt_succ hi) ?_ 𝒜).symm
    simp only [makeAt, lt_irrefl, if_false, idealSlot, Env.ideal, _root_.map_bind, map_pure]
end ShortLived.Many.Plan
