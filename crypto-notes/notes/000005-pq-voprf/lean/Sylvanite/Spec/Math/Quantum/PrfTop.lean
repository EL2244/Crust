import Sylvanite.Spec.Lemmas.Math.Quantum.PrfTop
/-!
The POPRF simulator for slim quantum adversaries on strings. An operation of the adversary passes
through four layers: strings become typed queries, the extractor answers those of the client's
proof, `sim4` answers those of H1, H2 and the check hash as well as the calls of the servers, and the rest
goes to the simulator's oracle or to the random function.
-/
open ENNReal Matrix
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}

abbrev Tr (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) := Tri (C.suite N) u
abbrev Q₄ (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) := Suite.QPrf.Q₂ (C.suite N) u (QR C N)
abbrev R₄ (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) : Q₄ C N u → Type :=
  Suite.QPrf.R₂ (C.suite N) u (RR C N)

/-- The point of the random function. -/
noncomputable def enc (p : Tr C N u) : Triple := (p.1, T.W.tag p.2.1, T.W.input p.2.2)

section Route
variable {M : Reg (Q₂ C N)} (ks : List (Made C N)) (zo : Outs (C.suite N) u)

variable (u M) in
@[reducible] noncomputable def reg₅ : Reg (Q₂ C N ⊕ Triple) where
  W := (reg₂ u M).W
  dec := (reg₂ u M).dec
  D := M.D.image .inl ∪ (M.D.image htOf).image .inl ∪ Finset.univ.image fun p : Tr C N u => .inr (enc T p)
  init := (reg₂ u M).init

abbrev P₅ (u : ℕ) (M : Reg (Q₂ C N)) :=
  Quantum.Prog (SimR (R₂ C N)) (reg₅ T u M) (Q₂ C N ⊕ Triple) (SimR (R₂ C N))

/-- Outputs come from the random function; those of keys that were not made come from `zo`. -/
noncomputable def src : Q₄ C N u → Option (Q₂ C N ⊕ Triple)
  | .inl q => some (.inl q)
  | .inr p => if (key? ks p.1).isSome then some (.inr (enc T p)) else none

noncomputable def pull (H : ∀ q, SimR (R₂ C N) q) : ∀ q, R₄ C N u q
  | .inl q => H (.inl q)
  | .inr p => if (key? ks p.1).isSome then (H (.inr (enc T p))).bind (partialInv encD) else some (zo p)

noncomputable def routeQ (q : Query (R₄ C N u) (reg₂ u M)) : Query (SimR (R₂ C N)) (reg₅ T u M) where
  at' w := (q.at' w).bind (src T ks)
  σ H := q.σ (pull T ks zo H)
  dom w c h := by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    have := q.dom w x hx
    rcases x with x | p <;> simp only [src] at h
    · cases h; simpa [dom₂] using this
    · split_ifs at h; cases h; simp
  reads H H' w h := q.reads _ _ w fun c e => by
    rcases c with c | p
    · exact h (.inl c) (by simp [e, src])
    · simp only [pull]; split_ifs with k
      · rw [h (.inr (enc T p)) (by simp [e, src, k])]
      · rfl
  keeps H w := by rw [q.keeps]

noncomputable def ask₅ (q : Q₂ C N ⊕ Triple) : P₅ T u M (SimR (R₂ C N) q) :=
  ask (Q := Op (SimR (R₂ C N)) (reg₅ T u M) ⊕ (Q₂ C N ⊕ Triple)) (R := SumR OpR (SimR (R₂ C N))) (.inr q)

noncomputable def op₅ (o : Op (SimR (R₂ C N)) (reg₅ T u M)) : P₅ T u M (OpR o) :=
  ask (Q := Op (SimR (R₂ C N)) (reg₅ T u M) ⊕ (Q₂ C N ⊕ Triple)) (R := SumR OpR (SimR (R₂ C N))) (.inl o)

noncomputable def route : ∀ x : Op (R₄ C N u) (reg₂ u M) ⊕ Y (C.suite N) u (QR C N),
    P₅ T u M (SumR OpR (RY (C.suite N) u (RR C N)) x)
  | .inl (.act I) => op₅ T (.act I)
  | .inl (.query q) => op₅ T (.query (routeQ T ks zo q))
  | .inr (.inl (.inl q)) => ask₅ T (.inl q)
  | .inr (.inl (.inr p)) => if (key? ks p.1).isSome then
      (fun o : Option Bytes => o.bind (partialInv encD)) <$> ask₅ T (.inr (enc T p)) else pure (some (zo p))
  | .inr (.inr p) => pure (zo p)
end Route

/-- The stand-in key, the rule that picks preimages, the symbols of the keys, and how a key is
made. -/
structure Par (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) where
  d : (C.suite N).ServerKey
  Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F
  sy : List (Made C N) → Syms (C.suite N) u
  make : List (Made C N) → Comp (Q₂ C N) (R₂ C N) (Made C N)

/-- Real keys with their symbols. -/
noncomputable def Par.real (d : (C.suite N).ServerKey)
    (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F) : Par C N u :=
  ⟨d, Pt, fun ks => symsOf (sks u d ks), fun _ =>
    (typed T.W (attempts T.W) T.Good).make.subst (ask₂ C N)⟩

variable (X : QExtractor C N u) (V : Par C N u) (M : Reg (TQ C N))

abbrev PV (β : Type) := Quantum.Prog (RV C N) (regV T M) (VQ C N u) (VR C N u β)
/-- The tables of the first layer. -/
abbrev Tabs (_ : Setting C N) := Log (TQ C N) (TR C N) × Log (C.seeding N).Q (C.seeding N).R
/-- The states of the extractor and of `sim4`. -/
abbrev Back := X.τ × St (C.suite N) u × SS (C.suite N) u (RR C N)

variable {M}
/-- An operation or hash call on strings, over typed queries. -/
noncomputable def front {β} (x : Op (TR C N) M ⊕ TQ C N) (s : Tabs T) :
    PV T (u := u) M β (SumR OpR (TR C N) x × Tabs T) :=
  ((fun o => (o.1.1, o.1.2, o.2)) <$> ((lay C N).step x s.1).sim (toV C N).keep.step s.2).subst
    fun
    | .inl o => ask (Q := Op (RV C N) (regV T M) ⊕ VQ C N u) (R := SumR OpR (VR C N u β)) (.inl o)
    | .inr q => ask (Q := Op (RV C N) (regV T M) ⊕ VQ C N u) (R := SumR OpR (VR C N u β)) (.inr (.inl q))

noncomputable abbrev pubs (d : (C.suite N).ServerKey) (ks : List (Made C N)) : Fin u → (C.suite N).Pub := fun j => (sks u d ks j).pub

/-- Through the extractor and `sim4`. -/
noncomputable def mid (ks : List (Made C N)) {α} (c : PV T (u := u) M (Option (C.suite N).P.ClWit) α) (s : Back X) :
    SP u (RR C N) (X.reg (regV T M)) (α × Back X) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (c.sim (X.step (ctxOf (pubs (u := u) V.d ks))) s.1).sim
    (sim4 (keysOf (sks u V.d ks)) (V.sy ks) (X.reg (regV T M)) V.Pt).step s.2

/-- An accepted request: key, tag, ciphertext, witness. -/
abbrev Acc (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) :=
  Fin u × (C.suite N).H.Tag × (C.suite N).P.Ct × (C.suite N).P.ClWit

structure State where
  ks : List (Made C N) := []
  zo : Outs (C.suite N) u := fun _ => Classical.arbitrary _
  cs : List ℕ := []
  tabs : Tabs T := ([], [])
  back : Back X
  acc : Option (Acc C N u) := none

variable {T X}
noncomputable def State.run (s : State T X) {α} (c : PV T (u := u) M (Option (C.suite N).P.ClWit) α) :
    P₅ T u (X.reg (regV T M)) (α × State T X) :=
  (fun o => (o.1, { s with back := o.2 })) <$> (mid T X V s.ks c s.back).subst (route T s.ks s.zo)

noncomputable def State.hash (s : State T X) (x : Op (TR C N) M ⊕ TQ C N) :
    P₅ T u (X.reg (regV T M)) (SumR OpR (TR C N) x × State T X) :=
  (fun o => (o.1.1, { o.2 with tabs := o.1.2 })) <$> s.run V (front T x s.tabs)
variable (T X)

open Classical in
/-- Parses and verifies a request, and tests the witness. -/
noncomputable def check (ks : List (Made C N)) (i : ℕ) (t req : Bytes) :
    Comp (VQ C N u) (VR C N u (Option (C.suite N).P.ClWit)) (List ℕ × Option (Acc C N u)) :=
  (pos u ks i).elim (pure ([], none)) fun j =>
    match partialInv T.W.tag t, partialInv T.W.req (cut req) with
    | some t, some r => do
      let some h := (C.suite N).H.toH (← callT (pubs V.d ks j).kid t) | pure ([0], none)
      let some w : Option (C.suite N).P.ClWit ← callV ⟨(pubs V.d ks j).kid, t, h, r.ct⟩ r.π | pure ([0], none)
      pure ([0], if w.Short (sks u V.d ks j).full h r.ct then some (j, t, r.ct, w) else none)
    | _, _ => pure ([0], none)

/-- After the last key, the stand-ins for keys that were not made count as corrupt. -/
noncomputable def State.push {Q R} (s : State T X) (k : Made C N) : Comp Q R (State T X) :=
  let ks := s.ks ++ [k]
  if ks.length = u ∧ failed u ks ≠ [] then (fun zo =>
    { s with ks := ks, zo := zo, back := (s.back.1, { cor := (failed u ks).reverse }, s.back.2.2) }) <$>
    coin (PMF.uniformOfFintype (Outs (C.suite N) u))
  else pure { s with ks := ks }

noncomputable def simCall : ∀ q : SimQ, State T X →
    P₅ T u (X.reg (regV T M)) (q.Ans ℕ × State T X)
  | .key _, s => do
    let k ← (V.make s.ks).subst fun q => ask₅ T (.inl q)
    (([k.1], k.2.map fun k => (k.2, kref C k.1.1.kid)), ·) <$> s.push T X k
  | .corrupt i, s => (fun o => (o.1, { o.2 with cs := ((pos u s.ks i).map (·.1)).toList ++ s.cs })) <$>
      s.run V (liftR (transC T (pos u s.ks) (pubs V.d s.ks) (secs u s.ks) id (.corrupt i)))
  | .upkeep i, s => s.run V (liftR (transC T (pos u s.ks) (pubs V.d s.ks) (secs u s.ks) id (.upkeep i)))
  | .accept i t req, s => (fun o => ((o.1.1, o.1.2.isSome), { o.2 with acc := o.1.2 })) <$>
      s.run V (liftR (check T V s.ks i t req))
  | .respond .., s => s.acc.elim (pure ([], s)) fun a =>
      (fun o => ((Option.map T.W.resp o.1).getD [], o.2)) <$>
        s.run V (liftR (callP (.eval a.1 a.2.1 a.2.2.1 a.2.2.2)))
  | .permit i t len, s => (pos u s.ks i).elim (pure (([], false), s)) fun j =>
      (partialInv T.W.tag t).elim (pure (([0], false), s)) fun t =>
        if 65535 ≤ len then pure (([0], false), s) else
        (fun r : (C.suite N).H.RT => (([0], ((C.suite N).H.toH r).isSome), s)) <$>
          ask₅ T (.inl (.inl (.ht (pubs V.d s.ks j).kid t)))
  | .verdict .., s => pure ([], s)
  | .session .., s => pure (([], none, none, false), s)
  | .start .., s => pure (([], none), s)
  | .finish .., s => pure (([], false), s)

/-! ### Locality -/
section
variable {T X V} (hX : X.Physical)

theorem route_local {M : Reg (Q₂ C N)} {ks zo α} {K} {c : SP u (RR C N) M α} (h : c.Commutes K) :
    Prog.Commutes (M := reg₅ T u M) K (c.subst (route T ks zo)) := by
  induction h with
  | pure a => exact .pure _
  | sample p k _ ih => exact .sample p _ ih
  | op o k h _ ih =>
    refine Prog.Commutes.bind (f := fun r => (k r).subst _) ?_ ih
    cases o with
    | act I => exact .askOp h
    | query q => exact .askOp ⟨fun H => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩
  | call y k _ ih =>
    refine Prog.Commutes.bind (f := fun r => (k r).subst _) ?_ ih
    rcases y with (y | p) | p
    · exact .askCall _
    · simp only [route]; split_ifs; exacts [(Prog.Commutes.askCall _).map _, .pure _]
    · exact .pure _

theorem liftR_local' {M : Reg (Q₂ C N)} {α} (c : Comp (Q₂ C N) (R₂ C N) α) (K) :
    Prog.Commutes (M := reg₅ T u M) K (c.subst fun q => ask₅ T (.inl q)) := by
  induction c with
  | pure a => exact .pure _
  | query q k ih => exact .call _ _ ih
  | sample p k ih => exact .sample p _ ih

/-- Two extensions of a register, one after the other. -/
def compE {W Z W' Z' W'' : Type} (e : W' ≃ W × Z) (e' : W'' ≃ W' × Z') : W'' ≃ W × (Z × Z') :=
  (e'.trans (e.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

theorem onLeft_compE {W Z W' Z' W'' : Type} [DecidableEq Z] [DecidableEq Z'] (e : W' ≃ W × Z)
    (e' : W'' ≃ W' × Z') (K : Matrix W W ℂ) : onLeft (compE e e') K = onLeft e' (onLeft e K) := by
  ext v w
  simp only [onLeft, of_apply, compE, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

theorem init_compE {W Z W' Z' W'' : Type} [DecidableEq Z] [DecidableEq Z'] {e : W' ≃ W × Z}
    {e' : W'' ≃ W' × Z'} {φ : W → ℂ} {φ' : W' → ℂ} {φ'' : W'' → ℂ} {z z'}
    (h : ∀ w, φ' w = if (e w).2 = z then φ (e w).1 else 0)
    (h' : ∀ w, φ'' w = if (e' w).2 = z' then φ' (e' w).1 else 0) (w) :
    φ'' w = if (compE e e' w).2 = (z, z') then φ (compE e e' w).1 else 0 := by
  rw [h', h]
  simp only [compE, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

abbrev Anc (u : ℕ) (M : Reg (Q₂ C N)) := (C.suite N).H.RT × Db (R1 (C.suite N) u) (reg1 u M)
noncomputable instance (M : Reg (Q₂ C N)) : DecidableEq (Anc u M) := Classical.decEq _

variable (T M) in
/-- The joint register. -/
noncomputable def eTop : (reg₅ T u (X.reg (regV T M))).W ≃
    M.W × (hX.Z (regV T M) × Anc u (X.reg (regV T M))) := compE (hX.e (regV T M)) (e₂ u _)

theorem mid_local (ks) {α} {c : PV T (u := u) M (Option (C.suite N).P.ClWit) α} {K}
    (h : c.Commutes K) (s) : (mid T X V ks c s).Commutes
      (@onLeft _ _ _ (Classical.decEq _) (e₂ u _) (onLeft (hX.e (regV T M)) K)) := by
  have h₁ := (physX hX (ctxOf (pubs (u := u) V.d ks)) (regV T M)).sim_local h s.1
  rw [physX_step] at h₁
  exact ((sim4 (keysOf (sks u V.d ks)) (V.sy ks) (X.reg (regV T M)) V.Pt).sim_local h₁ s.2).map _

theorem run_local (s : State T X) {α} {c : PV T (u := u) M (Option (C.suite N).P.ClWit) α} {K}
    (h : c.Commutes K) : Prog.Commutes (M := reg₅ T u _) (onLeft (eTop T M hX) K) (s.run V c) :=
  (congrArg (fun K' => Prog.Commutes (M := reg₅ T u _) K' (s.run V c)) (onLeft_compE ..)).mpr
    ((route_local (mid_local hX s.ks h _)).map _)

theorem front_local {β} {x : Op (TR C N) M ⊕ TQ C N} {K}
    (h : Prog.Commutes (RY := TR C N) K (ask x)) (s) :
    Prog.Commutes (M := regV T M) K (front (u := u) (β := β) T x s) := by
  have h₁ := local_sim (lay C N) h s.1
  rw [sim_ask] at h₁
  have h₂ := (local_sim (toV C N).keep h₁ s.2).map fun o => (o.1.1, o.1.2, o.2)
  unfold front
  generalize (_ <$> _ : Quantum.Prog _ _ _ _ _) = c at h₂ ⊢
  induction h₂ with
  | pure a => exact .pure _
  | sample p k _ ih => exact .sample p _ ih
  | op o k h _ ih => exact .op o _ h ih
  | call y k _ ih => exact .call _ _ ih
end

variable (M) in
/-- **The simulator.** -/
noncomputable def prfSim (hX : X.Physical) : QSim (TR C N) (R₂ C N) M ℕ where
  Z := hX.Z (regV T M) × Anc u (X.reg (regV T M))
  reg := reg₅ T u (X.reg (regV T M))
  e := eTop T M hX
  z₀ := (hX.z₀ _, rt₀ _, fun _ => none)
  init_eq := init_compE (hX.init_eq _)
    (sim4 (RR := RR C N) (keysOf (sks u V.d [])) (V.sy []) _ V.Pt).init_eq
  σ := State T X
  init := { back := (X.init, {}, {}) }
  corrupt := State.cs
  wake := pure
  query q s := Prod.snd <$> s.hash V (.inl (.query q))
  call
    | .inl q, s => s.hash V (.inr q)
    | .inr q, s => simCall T X V q s
  wake_local _ _ := .pure _
  query_local q s K h := ((run_local hX s (front_local (.askOp h) _)).map _).map _
  call_local q s K := by
    have r := fun {α} (c : Comp _ _ α) => run_local (M := M) (V := V) hX s (liftR_local (M := regV T M) c K)
    rcases q with q | q
    · exact (run_local hX s (front_local (.askCall _) _)).map _
    cases q with
    | key =>
      refine (liftR_local' _ _).bind fun _ => Prog.Commutes.map ?_ _
      unfold State.push; dsimp only; split_ifs; exacts [(Prog.Commutes.coin _).map _, .pure _]
    | corrupt => exact (r _).map _
    | upkeep => exact r _
    | accept => exact (r _).map _
    | respond => simp only [simCall]; cases s.acc; exacts [.pure _, (r _).map _]
    | permit i t len =>
      simp only [simCall]
      cases pos u s.ks i; · exact .pure _
      cases partialInv T.W.tag t; · exact .pure _
      dsimp only [Option.elim]; split_ifs; exacts [.pure _, (Prog.Commutes.askCall _).map _]
    | _ => exact .pure _

end Sylvanite.Final.QPrf
