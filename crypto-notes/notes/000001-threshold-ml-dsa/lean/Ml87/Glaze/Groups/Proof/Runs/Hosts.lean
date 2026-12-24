import Ml87.Glaze.Groups.Proof.Honest.PoolLaw
import Ml87.Glaze.Groups.Proof.Runs.Able
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Hosts` for keys on small groups.
/-! # The honest run over the argument: the calls of a member, and rounds of steps over the check -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X α β γ σ τ : Type}

theorem cpl_same {Rel : α → β → Prop} (l : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ a, Rel (f a) (f' a)) : Cpl Rel (l.map f) (l.map f') :=
  Coupled.map (Cpl.imp (Coupled.refl l) fun a _ e => e ▸ h a)
/-- Two loops, step by step, where the later steps keep what ties the values of a step to the states. -/
theorem cpl_each₄ {n : ℕ} (m : Fin n → StateT σ PMF β) (m' : Fin n → StateT τ PMF γ) (Rel : ℕ → σ → τ → Prop) (Val : Fin n → β → γ → σ → τ → Prop)
    (Fr : Fin n → σ → τ → σ → τ → Prop) (step : ∀ (i : Fin n) s t, Rel i s t →
      Cpl (fun r r' => Val i r.1 r'.1 r.2 r'.2 ∧ Rel (i + 1) r.2 r'.2 ∧ Fr i s t r.2 r'.2) (m i s) (m' i t))
    (keep : ∀ i j a b s t s' t', i ≠ j → Fr i s t s' t' → Val j a b s t → Val j a b s' t') {s t} (h : Rel 0 s t) :
    Cpl (fun r r' => (∀ i, Val i (r.1 i) (r'.1 i) r.2 r'.2) ∧ Rel n r.2 r'.2) (each n m s) (each n m' t) := by
  induction n generalizing Rel s t with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    rw [each_succ_state, each_succ_state]
    refine (step 0 s t h).bind fun r r' e => Coupled.map ?_
    exact (ih _ _ (fun k s t => Rel (k + 1) s t ∧ Val 0 r.1 r'.1 s t) (fun i => Val i.succ) (fun i => Fr i.succ)
      (fun i s t h => (step i.succ s t h.1).imp fun _ _ e => ⟨e.1, ⟨e.2.1, keep _ _ _ _ _ _ _ _ (Fin.succ_ne_zero i) e.2.2 h.2⟩, e.2.2⟩)
      (fun i j _ _ _ _ _ _ ne => keep _ _ _ _ _ _ _ _ fun e => ne (Fin.succ_injective _ e)) ⟨e.2.1, e.1⟩).imp
      fun v v' e' => ⟨Fin.cases e'.2.2 e'.1, e'.2.1⟩
section Steps
variable {Z Z' : Type} {A : Host Γ Z} {A' : Host Γ Z'} {i : Party Γ.ρ}
/-- One step under two hosts. -/
theorem step_cpl {Rel : Z → Z' → Prop} (h : ∀ y z z', Rel z z' → Cpl (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (A y z) (A' y z')) (x s) {z z'}
    (e : Rel z z') : Cpl (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Rel r.2.2 r'.2.2) (step A i x s z) (step A' i x s z') := by
  rw [← step_eq, ← step_eq]
  exact Coupled.map ((cpl_run (fun y z z' _ => h y z z') _ (only_all _) e).imp fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩)
/-- A member says that it proved only after a proof that was taken. -/
theorem step_proved {id b k sum path seeds os s z ℓ} : ∀ r ∈ (step A i (.inr (.prove id b k sum path seeds os)) s z).support,
    r.1 = .proved ℓ → ∃ y x z', (true, r.2.2) ∈ (A (.inr (.prove id y x)) z').support := by
  intro r hr e
  obtain ⟨⟨⟨a, l⟩, v, z'⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain rfl : a = _ := e
  simp only [control] at m
  repeat' split at m
  any_goals cases mem_lawWith_pure.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  unfold Option.elim at m
  split at m
  swap; · cases mem_lawWith_pure.1 m
  beta_reduce at m
  split at m
  swap; · cases mem_lawWith_pure.1 m
  obtain ⟨⟨o, u⟩, m, e⟩ := mem_lawWith_map.1 m
  rw [op, lawWith_call] at m
  obtain ⟨_, m, e'⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨⟨ok, u'⟩, hm, rfl⟩ := mem_lawWith_map.1 m
  rw [call_ask] at hm
  cases ok <;> cases e' <;> cases e
  exact ⟨_, _, _, hm⟩
end Steps
/-- The call checks no proof. -/
def Unread : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inr (.inr (.verify ..)) | .inr (.inr (.verifyKey ..)) => False | _ => True
/-- With all proofs marked, no proof is checked. -/
theorem only_adapt (i pair y) (s : Rounds Γ) : Only Unread (adapt false i pair (fun _ => true) y s) := by
  have one {y} (h : Unread y := by trivial) : Only Unread (call (R := Two (Hashes₂ Γ) Ask₂.Ans) y) := ⟨h, fun _ => trivial⟩
  rcases y with (_ | _) | y
  iterate 2 exact only_bind one fun _ => trivial
  cases y
  case join id S B =>
    refine only_bind one fun | none => trivial | some _ => only_bind (only_loop fun _ => only_loop fun _ => ?_) fun _ => trivial
    split_ifs; exacts [one, trivial]
  case toss | name => simp only [adapt]; trivial
  all_goals simp only [adapt, Ask.pool]; cases s _
  any_goals trivial
  · exact fun _ _ => ⟨trivial, fun _ _ _ => ⟨trivial, fun _ => trivial⟩⟩
  · exact only_bind one fun _ => only_bind (only_loop fun _ => one) fun _ => trivial
  · exact only_bind (only_bind one fun _ => only_bind one fun _ => only_bind one fun _ => trivial) fun _ => only_bind one fun _ => trivial

/-! ## The host of a member -/
variable {V : Type} {bad : Teller Γ V} {g : Table₂ Γ} {R : Rig Γ X} {os os' : Proofs Γ} {i : Party Γ.ρ} {kp : Kept} {o o' : Option Evidence} {z : V} {x : X}
instance : Tabled g (low₃ bad g R os i) := ⟨fun y u => by simp only [low₃, lowCode, lawWith_map, lawWith_call, both, PMF.pure_map]⟩
instance {Y Z : Type} {L : Low Γ (Y × Z)} [Tabled g L] : Tabled g (spread L i) := ⟨fun _ _ => spread_pure (Tabled.hash ..)⟩
theorem low₃_take (id T B) : low₃ bad g R os i (.inr (.inl (.take id T B))) ((kp, o), z, x) = (bad.own i (.take id T B) z).map
    fun r => (r.1, ((if r.1 = none then kp.1 else update kp.1 id B.K, kp.2), o), r.2, x) := by
  simp only [low₃, lowCode, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
def Later₂ : Run Γ → Prop | .take .. => False | _ => True
theorem low₃_run (y) (h : Later₂ y) (u) : low₃ bad g R os i (.inr (.inl y)) u = (bad.own i y u.2.1).map fun r => (r.1, u.1, r.2, u.2.2) := by
  cases y
  · exact h.elim
  all_goals simp only [low₃, lowCode, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem low₃_commit (id B κ ν e) : low₃ bad g R os i (.inr (.inr (.commit id B κ ν e))) ((kp, o), z, x) =
    (R (.commit id i (kp.1 id) B (κ, ν) e) x).map fun r => (r.1.listed, ((kp.1, update kp.2 id (some r.1)), o), z, r.2) := by
  simp only [low₃, lowCode, uses, lawWith_map, lawWith_call, both, PMF.map_comp]; rfl
theorem low₃_prove (r c radius mine) : low₃ bad g R os i (.inr (.inr (.prove r c radius mine))) ((kp, o), z, x) =
    ((kp.2 r.1).elim (.pure (none, x)) fun m => R (.prove m i r (kp.1 r.1) c radius) x : PMF (Option (Trial × Opening) × X)).map fun a => (a.1.map (·.1), (kp, a.1.map fun o => .inl o.2), z, a.2) := by
  simp only [low₃, lowCode, lawWith_map]
  cases kp.2 r.1 <;> simp only [Option.elim, uses, lawWith_call, lawWith_pure, both, PMF.map_comp, PMF.pure_map]
  rfl
theorem low₃_proveKey (r c) : low₃ bad g R os i (.inr (.inr (.proveKey r c))) ((kp, o), z, x) =
    ((kp.2 r.1).elim (.pure (none, x)) fun m => R (.proveKey m i r c) x : PMF (Option (Proof .key) × X)).map fun a => (a.1.isSome, (kp, a.1.map .inr), z, a.2) := by
  simp only [low₃, lowCode, lawWith_map]
  cases kp.2 r.1 <;> simp only [Option.elim, uses, lawWith_call, lawWith_pure, both, PMF.map_comp, PMF.pure_map]
  rfl
theorem low₃_verify (r c u) : low₃ bad g R os i (.inr (.inr (.verify r c))) u = ((os r.2.1).bind Sum.getLeft?).elim (.pure (false, u)) fun y =>
    (R (.check (.block y r (u.1.1.1 r.1) c.shown)) u.2.2).map fun a => (decide a.1, u.1, u.2.1, a.2) := by
  simp only [low₃, lowCode]
  cases (os r.2.1).bind Sum.getLeft? <;> simp only [Option.elim, uses, lawWith_map, lawWith_call, lawWith_pure, both, PMF.map_comp, PMF.pure_map]
  rfl
theorem low₃_verifyKey (r c u) : low₃ bad g R os i (.inr (.inr (.verifyKey r c))) u = ((os r.2.1).bind Sum.getRight?).elim (.pure (false, u)) fun y =>
    (R (.check (.key y r c)) u.2.2).map fun a => (decide a.1, u.1, u.2.1, a.2) := by
  simp only [low₃, lowCode]
  cases (os r.2.1).bind Sum.getRight? <;> simp only [Option.elim, uses, lawWith_map, lawWith_call, lawWith_pure, both, PMF.map_comp, PMF.pure_map]
  rfl
theorem low₃_accept (id l y u) : low₃ bad g R os i (.inr (.inr (.accept id l y))) u = .pure ((), u) := PMF.pure_map ..
/-- The last proof is not read, and only a proof writes it. -/
theorem low₃_cpl {y} (ok : os = os' ∨ Unread y) (h : o = none ∨ o = o') {w} :
    Cpl (fun r r' => r.1 = r'.1 ∧ r.2.1.1 = r'.2.1.1 ∧ (r.2.1.2 = none ∨ r.2.1.2 = r'.2.1.2) ∧ r.2.2 = r'.2.2)
      (low₃ bad g R os i y ((kp, o), w)) (low₃ bad g R os' i y ((kp, o'), w)) := by
  obtain ⟨z, x⟩ := w
  rcases y with y | y | y
  · rw [Tabled.hash (L := low₃ bad g R os i), Tabled.hash (L := low₃ bad g R os' i)]
    exact Coupled.pure ⟨rfl, rfl, h, rfl⟩
  · cases y with
    | take => rw [low₃_take, low₃_take]; exact cpl_same _ fun _ => ⟨rfl, rfl, h, rfl⟩
    | _ => rw [low₃_run _ (by trivial), low₃_run _ (by trivial)]; exact cpl_same _ fun _ => ⟨rfl, rfl, h, rfl⟩
  cases y with
  | commit => rw [low₃_commit, low₃_commit]; exact cpl_same _ fun _ => ⟨rfl, rfl, h, rfl⟩
  | prove => rw [low₃_prove, low₃_prove]; exact cpl_same _ fun _ => ⟨rfl, rfl, .inr rfl, rfl⟩
  | proveKey => rw [low₃_proveKey, low₃_proveKey]; exact cpl_same _ fun _ => ⟨rfl, rfl, .inr rfl, rfl⟩
  | verify =>
    cases ok.resolve_right id
    rw [low₃_verify, low₃_verify]; cases (os _).bind _
    exacts [Coupled.pure ⟨rfl, rfl, h, rfl⟩, cpl_same _ fun _ => ⟨rfl, rfl, h, rfl⟩]
  | verifyKey =>
    cases ok.resolve_right id
    rw [low₃_verifyKey, low₃_verifyKey]; cases (os _).bind _
    exacts [Coupled.pure ⟨rfl, rfl, h, rfl⟩, cpl_same _ fun _ => ⟨rfl, rfl, h, rfl⟩]
  | _ => exact Coupled.map (Coupled.pure ⟨rfl, rfl, h, rfl⟩)

/-! ## Rounds of steps over the check -/
/-- The pools of all parties, what they keep for the argument, the session and the host of the uses. -/
abbrev Deep (Γ : Setting) (V X : Type) := (Party Γ.ρ → Rounds Γ) × (Party Γ.ρ → Own) × V × X
variable (bad g R) in
def deep (os : Proofs Γ) (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool) (i : Party Γ.ρ) : Host Γ (Deep Γ V X) :=
  spread (mid (spread (low₃ bad g R os i) i) i pair marked) i
def parted₃ (W : Seats Γ × V × X) (o : Proofs Γ) : Both Γ (Deep Γ V X) := (fun i => (W.1 i).1.1, fun i => (W.1 i).1.2, fun i => ((W.1 i).2, o i), W.2)
/-- The state of member `i` within the states of all, where an old proof may be kept. -/
def Near {Z : Type} (i : Party Γ.ρ) (Y : Party Γ.ρ → Own) (u : Own × Z) (u' : (Party Γ.ρ → Own) × Z) : Prop :=
  u.1.1 = (u'.1 i).1 ∧ (u.1.2 = none ∨ u.1.2 = (u'.1 i).2) ∧ u.2 = u'.2 ∧ ∀ j, j ≠ i → u'.1 j = Y j
theorem mid_cpl {pair marked Y} (ok : os = os' ∨ marked = fun _ => true) (y u u') (h : u.1 = u'.1 ∧ Near i Y u.2 u'.2) :
    Cpl (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Near i Y r.2.2 r'.2.2) (mid (low₃ bad g R os i) i pair marked y u)
      (mid (spread (low₃ bad g R os' i) i) i pair marked y u') := by
  obtain ⟨T, u⟩ := u; obtain ⟨_, u'⟩ := u'; obtain ⟨rfl, h⟩ := h
  refine Coupled.map ((cpl_run (ok := fun y => os = os' ∨ Unread y) (Rel := Near i Y) ?_ _ ?_ h).imp
    fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩)
  · rintro y ⟨⟨_, o⟩, _⟩ ⟨Y', z⟩ ok ⟨rfl, old, ⟨⟩, rest⟩
    exact Cpl.map_right ((low₃_cpl ok old).imp fun r r' e => ⟨e.1, by simpa using e.2.1, by simpa using e.2.2.1, e.2.2.2,
      fun j ne => (update_of_ne ne ..).trans (rest j ne)⟩)
  · rw [← via_self (adapt ..)]
    rcases ok with ok | rfl
    exacts [only_via (only_all _) fun _ _ => ⟨.inl ok, fun _ => trivial⟩, only_via (only_adapt ..) fun _ h => ⟨.inr h, fun _ => trivial⟩]
theorem mid_proved {pair marked id y r u u'} (h : (true, u') ∈ (mid (low₃ bad g R os i) i pair marked (.inr (.prove id y r)) u).support) : u'.2.1.2 ≠ none := by
  obtain ⟨T, ⟨kp, o⟩, z, x⟩ := u
  cases hp : T id with
  | none =>
    simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map] at h
    cases (PMF.mem_support_pure_iff ..).1 h
  | some p =>
    simp only [mid, under, adapt, Ask.pool, hp] at h
    rw [lawWith_seq, low_claim, PMF.pure_bind, lawWith_seq, low_post, low₃_prove] at h
    obtain ⟨_, h, e⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨_, a, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 a <;> cases mem_lawWith_pure.1 h <;> cases e
    nofun
/-- A round of steps over the check. -/
theorem round_deep {S : Finset (Party Γ.ρ)} {x x'} {W : Seats Γ × V × X} {o} {pair : Party Γ.ρ → Party Γ.ρ → B32} {marked} {F : Said Γ × State₂ Γ → Said₂ Γ}
    (e : ∀ i s, step₂ false i 0 x s = (fun r => (F r, r.2)) <$> inner false i 0 marked x' s) (hF : ∀ r, (F r).plain = r.1)
    (hp : ∀ i ∈ S, (W.1 i).1.1.2.2.pair = pair i) (ok : os = os' ∨ marked = fun _ => true) :
    Cpl (fun r r' => ∃ o', r'.2 = parted₃ r.2 o' ∧ ∀ i, (r.1 i).map (·.1.plain) = r'.1 i ∧ ((r.1 i).bind (·.2) = none ∨ (r.1 i).bind (·.2) = o' i) ∧
        ∀ id b k sum path seeds v ℓ, x' = .inr (.prove id b k sum path seeds v) → r'.1 i = some (.proved ℓ) → (r.1 i).bind (·.2) ≠ none)
      (each _ (stepBy (move₃ bad g R os x) S) W) (sweep (fun i => deep bad g R os' (pair i) marked i) S x' (parted₃ W o)) := by
  refine (cpl_each₄ _ _ (fun k u w => (∃ o, w = parted₃ u o) ∧ ∀ j : Party Γ.ρ, k ≤ j → u.1 j = W.1 j)
    (fun i y y' _ w => y.map (·.1.plain) = y' ∧ (y.bind (·.2) = none ∨ y.bind (·.2) = (w.2.2.1 i).2) ∧
      ∀ id b k sum path seeds v ℓ, x' = .inr (.prove id b k sum path seeds v) → y' = some (.proved ℓ) → y.bind (·.2) ≠ none)
    (fun i _ w _ w' => ∀ j, j ≠ i → w'.2.2.1 j = w.2.2.1 j) ?_ (fun i j _ _ _ _ _ _ ne fr h => fr j ne.symm ▸ h) ⟨⟨o, rfl⟩, fun _ _ => rfl⟩).imp
    fun r r' ⟨h, ⟨o, e⟩, _⟩ => ⟨o, e, fun i => by simpa only [e, parted₃] using h i⟩
  rintro i u _ ⟨⟨o, rfl⟩, old⟩
  unfold stepBy stepAt
  split_ifs with hi
  swap
  · exact Coupled.pure ⟨⟨rfl, .inl rfl, nofun⟩, ⟨⟨o, rfl⟩, fun j hj => old j (by omega)⟩, fun _ _ => rfl⟩
  rw [move₃, move_inner (e i _)]
  erw [step_spread]
  rw [show (u.1 i).1.1.2.2.pair = _ from old i le_rfl ▸ hp i hi, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((cpl_within (step_cpl (mid_cpl (Y := fun j => ((u.1 j).2, o j)) ok) x' _ ⟨rfl, rfl, .inl rfl, rfl, fun _ _ => rfl⟩)
    (P := fun r => ∀ id b k sum path seeds v ℓ, x' = .inr (.prove id b k sum path seeds v) → r.1 = .proved ℓ → r.2.2.2.1.2 ≠ none) ?_).imp ?_)
  · rintro r hr id b k sum path seeds v ℓ rfl e
    obtain ⟨_, _, _, h⟩ := step_proved r hr e
    exact mid_proved h
  rintro ⟨y, s, T, ⟨kp, a⟩, z⟩ ⟨_, _, _, Y, _⟩ ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, new, ⟨⟩, rest⟩, shown⟩
  refine ⟨⟨congrArg some (hF _), new, fun _ _ _ _ _ _ _ _ e h => shown _ _ _ _ _ _ _ _ e (Option.some.inj h)⟩, ⟨⟨fun j => (Y j).2, ?_⟩, fun j hj => ?_⟩, rest⟩
  · refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)) <;> by_cases c : j = i <;>
      simp [parted₃, c]
    exact (rest j c).trans (Prod.ext rfl (congrArg (·.2) (rest j c)).symm)
  · exact (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))

end Glaze.Game.Joined.Run
