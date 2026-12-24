import Graupel.Keygen.Joins.Proof.OneKey.Plan
import Graupel.Keygen.Joins.Proof.Staged.Over
import Common.Channels.Proof.KeysOrigin
/-! # A later game that uses the KEM keys again: the step back, proved -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels _root_.Graupel.Keygen.Joins
open MoulinUnaided hiding publicSide
open KeyChain (publicSide)

section
variable {Y D α τ : Type} {RY : Y → Type} (h : (y : Y) → τ → Prog Oracle Oracle.Ans (RY y × τ))
/-- The host of under. -/
def hosting : (y : Oracle ⊕ Y) → τ → Prog Oracle Oracle.Ans (Two Oracle.Ans RY y × τ) | .inl z, t => (·, t) <$> call z | .inr y, t => h y t
variable {F : Later (Oracle ⊕ Y) (Two Oracle.Ans RY) D α} {t₀ : τ} (T N C law)
theorem under_answer (x s) : (F.under h t₀).answer x s = (fun r => (r.1.1, r.1.2, r.2)) <$> (F.answer x s.1).serve (hosting h) s.2 := by
  refine congrArg (fun k => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.answer x s.1).serve k s.2) ?_
  funext y t; cases y <;> rfl
theorem under_last (a s) : (F.under h t₀).last a s = Prod.fst <$> (F.last a s.1).serve (hosting h) s.2 := by
  refine congrArg (fun k => Prod.fst <$> (F.last a s.1).serve k s.2) ?_
  funext y t; cases y <;> rfl
/-- The state of under is the state of the host beside that of the game. -/
theorem game_under {μ : PMF (F.under h t₀).S} (B : Ideal.Adversary ((F.under h t₀).drawn μ)) (t : τ) :
    Ideal.game T N C ((F.under h t₀).from (F.init, t)) call law (B.undrawn (F.init, t)) = Prod.fst <$>
      (Ideal.game T N C F (fun z => call (Sum.inl z)) law (retold (X := (F.under h t₀).drawn μ) id (fun _ => id) B)).serve (hosting h) t := by
  have keys : ((IdealKeygen.tiedKeys law).via fun z => (call (Sum.inl z) : Prog _ (Two Oracle.Ans RY) _)).serve (hosting h) t =
      (·, t) <$> (IdealKeygen.tiedKeys law).via call := by
    rw [serve_via, ← serve_still]
    exact congrArg (Prog.serve · _ _) (funext₂ fun z t => by rw [serve_call]; rfl)
  have play : Ideal.play T N C ((F.under h t₀).from (F.init, t)) call law (B.undrawn (F.init, t)) = (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$>
      (Ideal.play T N C F (fun z => call (Sum.inl z)) law (retold (X := (F.under h t₀).drawn μ) id (fun _ => id) B)).serve (hosting h) t := by
    simp only [Ideal.play, serve_seq, keys, bind_map_left, _root_.map_bind, serve_sample]
    refine bind_congr fun κ => bind_congr fun K => ?_
    unfold Ideal.Adversary.undrawn retold
    rw [serve_via, serve_via, serve_serve_pair, Functor.map_map]
    refine Eq.symm (serve_abs (fun u : (Ideal.Stage D × F.S) × τ => ((u.1.1, u.1.2, u.2) : Ideal.Stage D × (F.under h t₀).S)) ?_ (B _)
      ((.choosing κ, F.init), t))
    rintro x ⟨⟨s, g⟩, t⟩
    cases x with
    | later x =>
      refine Eq.trans ?_ (serve_call (Ideal.answer T N C ((F.under h t₀).from (F.init, _)) call K) (.later x) (s, g, t)).symm
      refine (congrArg (fun p => _ <$> _ <$> Prog.serve (hosting h) p t) (serve_call (Ideal.answer T N C F (fun z => call (Sum.inl z)) K) (.later x) (s, g))).trans ?_
      refine Eq.trans ?_ (congrArg ((fun r => (r.1, s, r.2)) <$> ·) (under_answer h x (g, t))).symm
      simp only [Ideal.answer, serve_map]
      generalize Prog.serve (hosting h) (F.answer x g) t = p
      induction p with
      | ret _ => rfl
      | draw _ _ ih => exact congrArg _ (funext ih)
      | ask _ _ ih => exact congrArg _ (funext ih)
    | oracle z => rfl
    | choose c => cases s <;> rfl
    | name d => cases s <;> rfl
    | store i =>
      cases s
      iterate 2 rfl
      rename_i κ' d S
      by_cases u : i ∈ Whole.honest N C ∧ i ∉ S
      · exact (congrArg (fun y : Ideal.Stage D × F.S => (pure ((), y.1, y.2, t) : Prog Oracle Oracle.Ans (Unit × Ideal.Stage D × (F.under h t₀).S))) (if_pos u)).trans
          (congrArg (fun y => pure ((), y)) (if_pos u)).symm
      · exact (congrArg (fun y : Ideal.Stage D × F.S => (pure ((), y.1, y.2, t) : Prog Oracle Oracle.Ans (Unit × Ideal.Stage D × (F.under h t₀).S))) (if_neg u)).trans
          (congrArg (fun y => pure ((), y)) (if_neg u)).symm
  rw [Ideal.game, play]
  refine (bind_map_left ..).trans ?_
  simp only [Ideal.game, serve_seq, _root_.map_bind, serve_map, Functor.map_map]
  refine bind_congr fun r => ?_
  exact (congrArg _ (under_last h ..)).trans (Functor.map_map ..)
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {α K₀ P : Type} {κ : Capsule K₀} {σ : Slots}
  {F : Opener κ σ P J.late.Hist α}
/-- The ideal key generation with the exchange left open. -/
def core {h} (B : Ideal.Adversary (keeping F h)) := Ideal.game T N C (offering F) (fun z => call (Sum.inl z)) Joins.seeds
  (retold (X := keeping F h) id (fun _ => id) B)
theorem chance_keeping {h} (B : Ideal.Adversary (keeping F h)) : Ideal.chance T N C (keeping F h) B = (Env.random Oracle.dist).Pr
    (sample (drawAll (κ := κ) (σ := σ)) >>= fun w => Prod.fst <$> (core B).serve (hosting h) (w, fun _ => none)) :=
  ((game_drawn T N C call Joins.seeds B).trans ((Prog.Same.sample_map _ _ _).trans (.right _ fun _ => .of_eq (game_under h T N C _ B _)))).pr _

abbrev Private (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) := Fin σ.n × Sender J κ × Fin σ.U × κ.CT → Option Key
/-- The table of the network and the table of the exchange, as one table. -/
def merged (t : Private J κ σ) (U : Origins κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) Key) :
    Origins κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) Key
  | .inr (a, .inl (.inl z, j, c)) => t (a, z, j, c) | x => U x
theorem merged_none : merged (P := P) (fun _ => none : Private J κ σ) (fun _ => none) = fun _ => none := by
  funext x; rcases x with _ | ⟨_, ⟨_ | _, _⟩ | _⟩ <;> rfl
abbrev Cells (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) (P : Type) :=
  Fin σ.n × κ.CT × κ.CT ⊕ Fin σ.n × KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)
theorem merged_left {_ : DecidableEq (Fin σ.n × Sender J κ × Fin σ.U × κ.CT)} {_ : DecidableEq (Cells J κ σ P)} (t : Private J κ σ) (U) (a z j c v) : merged (P := P) (update t (a, z, j, c) v) U =
    update (merged t U) (.inr (a, .inl (.inl z, j, c))) v := by
  funext x
  rcases x with _ | ⟨a', ⟨z' | _, j', c'⟩ | _⟩
  · rw [update_of_ne (by simp)]; rfl
  · by_cases e : (a', z', j', c') = (a, z, j, c)
    · cases e; rw [update_self]; exact update_self ..
    · rw [update_of_ne (fun u => e (by cases u; rfl))]; exact update_of_ne e ..
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
theorem merged_right {_ : DecidableEq (Cells J κ σ P)} (t : Private J κ σ) (U) (a) (p : P) (j c v) : merged t (update U (.inr (a, .inl (.inr p, j, c))) v) =
    update (merged t U) (.inr (a, .inl (.inr p, j, c))) v := by
  funext x
  by_cases e : x = .inr (a, .inl (.inr p, j, c))
  · cases e; rw [update_self]; exact update_self ..
  · rw [update_of_ne e]
    rcases x with _ | ⟨_, ⟨_ | _, _⟩ | _⟩ <;> first | rfl | exact update_of_ne e ..
theorem lookup_abs {X X' τ τ' O : Type} {RO : O → Type} {U : X → Option Key} {U' : X' → Option Key} {x x'} (e : U x = U' x')
    {f : (X → Option Key) → τ} {f' : (X' → Option Key) → τ'} (abs : τ → τ') (old : abs (f U) = f' U')
    (new : ∀ v, abs (f (update U x (some v))) = f' (update U' x' (some v))) :
    (fun r => (r.1, abs (f r.2))) <$> (Suite.lookup U x : Prog O RO _) = (fun r => (r.1, f' r.2)) <$> Suite.lookup U' x' := by
  unfold Suite.lookup
  rw [← e]
  cases U x with
  | none => simp only [Functor.map_map, new]
  | some y => simp only [map_pure, old]
theorem lookup_serve {X O O' τ : Type} {RO : O → Type} {RO' : O' → Type} (U : X → Option Key) (x) (h : (y : O) → τ → Prog O' RO' (RO y × τ)) (t) :
    (Suite.lookup U x).serve h t = (·, t) <$> Suite.lookup U x := by
  unfold Suite.lookup; cases U x <;> rfl
theorem lookup_via {X O O' : Type} {RO : O → Type} {RO' : O' → Type} (U : X → Option Key) (x) (h : (y : O) → Prog O' RO' (RO y)) :
    (Suite.lookup U x).via h = Suite.lookup U x := by
  unfold Suite.lookup; cases U x <;> rfl
theorem abs_not {Q O τ τ' : Type} {RQ : Q → Type} {RO : O → Type} (abs : τ → τ') {h : (x : Q) → τ → Prog O RO (RQ x × τ)}
    {h' : (x : Q) → τ' → Prog O RO (RQ x × τ')} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q RQ Prop) (s) :
    (fun r => ¬ r.1) <$> p.serve h s = Not <$> Prod.fst <$> p.serve h' (abs s) := by
  rw [← serve_abs abs e, Functor.map_map, Functor.map_map]

variable [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin N} {G : K₀ → Written.Input (OnKem.format J) κ → Key}
  {H : K₀ → P × Fin σ.U × κ.CT → Key} (B : Ideal.Adversary (ideal F party G H))
/-- The answers of the network, for the keys ek and the capsules ct. -/
def sorting (ek : Fin σ.U → κ.EK) (ct : Fin σ.n → κ.CT) : (y : Oracle ⊕ Channels.Public κ σ (Sender J κ ⊕ P)) → Private J κ σ →
    Prog (Oracle ⊕ Exchange κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P))) (Two Oracle.Ans (Exchange.Ans κ σ Key))
      (Two Oracle.Ans (Exchanged κ σ (Sender J κ ⊕ P)) y × Private J κ σ)
  | .inl z, t => (·, t) <$> .ask (.inl z) .ret
  | .inr .keys, t => pure (ek, t)
  | .inr (.send a), t => pure (ct a, t)
  | .inr (.half j c (.inr p)), t => (·, t) <$> .ask (.inr (.half j c (.inl (.inr p, j, c)))) .ret
  | .inr (.half j c (.inl z)), t => (slotOf ct j c none).elim ((·, t) <$> .ask (.inr (.half j c (.inl (.inl z, j, c)))) .ret)
      fun a => Suite.lookup t (a, z, j, c)
omit [Fintype K₀] [Inhabited K₀] in
theorem network_eq (ek) : network party G B ek = (each σ.n fun a => call (Sum.inr (Exchange.send a))) >>= fun ct =>
    (fun r => ¬ r.1) <$> (core B).serve (sorting ek ct) fun _ => none := by
  refine bind_congr fun ct => congrArg (fun k => (fun r : Prop × _ => ¬ r.1) <$> (core B).serve k fun _ => none) ?_
  funext y t; rcases y with _ | _ | _ | ⟨_, _, _ | _⟩ <;> rfl

abbrev Net (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) (P : Type) :=
  Prog (Oracle ⊕ Exchange κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P))) (Two Oracle.Ans (Exchange.Ans κ σ Key))
def atFirst (w : Drawn κ σ) : Kept J P κ σ := (w, fun _ => none)

omit [Fintype K₀] [Inhabited K₀] in
theorem ideal_eq : idealKeys (joint party G H) (network party G B) = Not <$> (sample (drawAll (κ := κ) (σ := σ)) >>= fun w => Prod.fst <$>
    (core B).serve (hosting fun y t => (fun r => (r.1, t.1, r.2)) <$> publicSide (joint party G H) t.1 y t.2) (atFirst w)) := by
  rw [idealKeys, _root_.map_bind]
  refine bind_congr fun ⟨keys, cap⟩ => ?_
  have all (ct dk U) {m : ℕ} (i : Fin m → Fin σ.n) : (each m fun a => (call (Sum.inr (Exchange.send (i a))) : Net J κ σ P κ.CT)).serve
      (byOrigin (RO := Oracle.Ans) (joint party G H) ct dk) U = pure (fun s => ct (i s), U) := by
    induction m with
    | zero => exact congrArg (fun x => Prog.ret (x, U)) (Subsingleton.elim _ _)
    | succ m ih =>
      simp only [each_succ, serve_seq, serve_call, byOrigin, pure_bind, ih, serve_pure]
      exact congrArg (fun x => Prog.ret (x, U)) (Fin.cons_self_tail fun s => ct (i s))
  dsimp only
  rw [network_eq, serve_seq]
  erw [all _ _ _ id]
  rw [pure_bind, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine (abs_not (fun u : Private J κ σ × Origins κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) Key =>
    (((keys, cap), merged u.1 u.2) : Kept J P κ σ)) ?_ (core B) (fun _ => none, fun _ => none)).trans
    (congrArg (fun U => Not <$> Prod.fst <$> (core B).serve _ ((keys, cap), U)) merged_none)
  rintro (z | _ | a | ⟨j, c, z | p⟩) ⟨t, U⟩
  · rfl
  · rfl
  · rfl
  · dsimp only [sorting, hosting, publicSide, byOrigin, id]
    rcases e : slotOf (fun s => (cap s).1) j c none with _ | a
    · dsimp only [Option.elim]
      erw [serve_map, serve_call]
      simp only [byOrigin, e, Option.elim, map_pure]
    · dsimp only [Option.elim]
      rw [lookup_serve, Functor.map_map, Functor.map_map]
      exact lookup_abs (U := t) (U' := merged t U) (x := (a, z, j, c)) (f := id) (f' := fun V => (((keys, cap), V) : Kept J P κ σ)) rfl
        (fun u => ((keys, cap), merged u U)) rfl
        fun v => congrArg _ (merged_left t U a z j c _)
  · dsimp only [sorting, hosting, publicSide, id]
    erw [serve_map, serve_call]
    simp only [byOrigin, Functor.map_map]
    cases slotOf (fun s => (cap s).1) j c none with
    | none => rfl
    | some a =>
      exact lookup_abs (U := U) (U' := merged t U) (x := .inr (a, .inl (.inr p, j, c))) (f := id) (f' := fun V => (((keys, cap), V) : Kept J P κ σ)) rfl
        (fun u => ((keys, cap), merged t u)) rfl
        fun v => congrArg _ (merged_right t U a p j c _)
omit [Fintype K₀] [Inhabited K₀] in
theorem real_eq : realKeys (joint party G H) (network party G B) = Not <$> (sample (drawAll (κ := κ) (σ := σ)) >>= fun w => Prod.fst <$>
    (core B).serve (hosting fun
      | .half j c (.inr p), t => pure (H (κ.decaps (t.1.1 j).2 c) (p, j, c), t)
      | y, t => (fun r => (r.1, t.1, r.2)) <$> publicSide (joint party G H) t.1 y t.2) (atFirst w)) := by
  rw [realKeys, _root_.map_bind]
  refine bind_congr fun ⟨keys, cap⟩ => ?_
  dsimp only
  rw [network_eq, via_bind, via_each]
  erw [each_pure (fun s => (cap s).1)]
  rw [pure_bind, via_map, via_serve]
  refine (abs_not (fun u : Private J κ σ => (((keys, cap), merged u fun _ => none) : Kept J P κ σ)) ?_ (core B) (fun _ => none)).trans
    (congrArg (fun U => Not <$> Prod.fst <$> (core B).serve _ ((keys, cap), U)) merged_none)
  rintro (z | _ | a | ⟨j, c, z | p⟩) t
  · rfl
  · rfl
  · rfl
  · dsimp only [sorting, hosting, publicSide, byOrigin, id]
    cases slotOf (fun s => (cap s).1) j c none with
    | none => rfl
    | some a =>
      dsimp only [Option.elim]
      rw [lookup_via]
      exact lookup_abs (U := t) (U' := merged t fun _ => none) (x := (a, z, j, c)) (f := id) (f' := fun V => (((keys, cap), V) : Kept J P κ σ)) rfl
        (fun u => ((keys, cap), merged u fun _ => none)) rfl
        fun v => congrArg _ (merged_left t _ a z j c _)
  · rfl

omit [AddCommGroup Key] in
theorem retold_calls {O O' D α : Type} {RO : O → Type} {RO' : O' → Type} {X : Later O RO D α} {Y : Later O' RO' D α} {ι : X.Q → Y.Q}
    {m : ∀ x, Y.R (ι x) → X.R x} (e : ∀ x, Y.isOracle (ι x) = X.isOracle x) {B : Ideal.Adversary X} {qH M} (h : Ideal.Counted B qH M) :
    Ideal.Counted (retold ι m B) qH M := fun t => by
  have one {o o'} (u : ∀ x, o' (.later (ι x)) = o (.later x)) (a : ∀ z, o' (.oracle z) = o (.oracle z)) (b : ∀ z, o' (.choose z) = o (.choose z))
      (c : ∀ z, o' (.name z) = o (.name z)) (d : ∀ z, o' (.store z) = o (.store z)) (p : Prog (Ideal.Call X) (Ideal.Call.Ans X) α) :
      ∀ k, Law.Calls o p k → Law.Calls o' (retold ι m (fun _ => p) t) k := by
    induction p with
    | ret _ => exact fun _ _ => trivial
    | draw _ _ ih => exact fun k h v s => ih v k (h v s)
    | ask x _ ih =>
      intro k h
      cases x <;> refine ⟨?_, fun r => ?_⟩ <;> simp only [u, a, b, c, d] <;> first | exact h.1 | exact ih _ _ (h.2 _)
  exact ⟨one (fun x => e x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h t).1,
    one (fun x => congrArg (!·) (e x)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h t).2⟩
omit [AddCommGroup Key] in
theorem back_le : Back := fun T N C R J α K₀ P κ σ F _ _ _ party G H B => by
  refine ⟨?_, fun _ _ => retold_calls (X := ideal F party G H) (Y := holding F party G H) fun _ => rfl⟩
  have same : core (F := F) (retold (X := ideal F party G H) (Y := holding F party G H) id (fun _ => id) B) = core B := by
    refine congrArg (Ideal.game T N C (offering F) _ _) (funext fun t => (via_via ..).trans (congrArg (Prog.via · (B t)) (funext fun x => ?_)))
    cases x <;> rfl
  have h := pairKeys _ _ _ _ _ κ σ (.random Oracle.dist) (joint party G H) (network party G B)
  rw [real_eq, ideal_eq, Env.pr_not, Env.pr_not] at h
  have a := chance_keeping B
  have b := chance_keeping (retold (X := ideal F party G H) (Y := holding F party G H) id (fun _ => id) B)
  rw [same] at b
  replace h : 1 - Ideal.chance T N C (holding F party G H) (retold (X := ideal F party G H) id (fun _ => id) B) ≤
      1 - Ideal.chance T N C (ideal F party G H) B + _ + _ + _ :=
    (congrArg (1 - ·) b).trans_le (h.trans_eq (congrArg (1 - · + _ + _ + _) a.symm))
  unfold back
  linarith
end Graupel.Keygen.Links.Joins.OneKey
