import Flurry.Proof.SettleCode
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # The steps of dealing other than Answer are calm, and the form of Answer -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
variable {G : Setting} {Q σ τ α β : Type} {R : Q → Type}

theorem calm_fips (A : Mat) (y : Bytes) : Calm (liftM ((dealing (G := G) A).callH y) : MidAct G Out) := by
  refine ⟨fun d s _ => ?_, fun s0 s hs => ?_⟩
  · rw [lift_run, lift_run]
    show _ <$> _ <$> fipsCall y = _ <$> _ <$> _ <$> fipsCall y
    simp only [Functor.map_map]; rfl
  · rw [lift_run]
    show Leaves _ (_ <$> _ <$> fipsCall y)
    rw [Functor.map_map]
    exact leaves_map' _ fun o => ⟨trivial, hs.2.note (x := .inr y) nofun (head o) rfl rfl⟩
theorem calm_H (A : Mat) (x : GIn G) (hx : ∀ b ct y, x ≠ .bind b ct y) : Calm ((dealing A).callG x) := by
  refine ⟨fun d s _ => ?_, fun s0 s hs => ?_⟩
  · show _ <$> own (.g x) = _ <$> _ <$> own (.g x)
    rw [Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    cases mark x v <;> rfl
  · refine leaves_map' (own (.g x)) fun v => ⟨trivial, ?_⟩
    cases mark x v with
    | none => exact hs.2
    | some d => exact hs.2.note (x := .inl x) (fun b ct y e => hx b ct y (Sum.inl.inj e)) d rfl rfl
theorem calm_byPair (m : Mem G) (i j x) : Calm (byPair m i j x : MidAct G _) := Calm.up _
theorem calm_base (m : Mem G) (k g sum) : Calm (baseOf m k g sum : MidAct G _) := by
  refine Calm.bind (Calm.each fun j => ?_) fun _ => Calm.pure _
  split_ifs; exacts [calm_byPair .., Calm.pure _]
theorem calm_shut (m : Mem G) (st x v) : Calm (shut m st x v) := by
  refine Calm.bind (Calm.up _) fun sd => Calm.bind (Calm.up _) fun o => Calm.bind ?_ fun _ => Calm.pure _
  refine Calm.modify _ (fun _ _ => ?_) fun _ _ h => ?_
  exacts [rfl, h.note (x := .inl (.commit st sd)) nofun o.1 rfl rfl]
theorem calm_points (m : Mem G) (grp i d) : Calm (pointsOf m grp i d) := by
  refine Calm.bind (Calm.each fun j => ?_) fun _ => Calm.bind ?_ fun _ => Calm.pure _
  · split_ifs; exacts [calm_byPair .., Calm.up _]
  · refine Calm.modify _ (fun _ _ => ?_) fun _ _ h => ?_
    exacts [rfl, h]
theorem calm_offer (A : Mat) (m : Mem G) (grp i) : Calm ((dealing A).offer m grp i) :=
  Calm.bind (Calm.up _) fun _ => Calm.bind (calm_shut ..) fun _ => Calm.bind (calm_points ..) fun _ => Calm.pure _
theorem calm_open (A : Mat) (m : Mem G) (o k) : Calm ((dealing A).open m o k) := by
  refine Calm.bind (Calm.modify _ (fun _ _ => ?_) fun _ _ h => ?_) fun _ => Calm.get (fun _ _ => ?_) fun _ => Calm.pure _
  exacts [rfl, h, rfl]
theorem calm_keep (A : Mat) (m : Mem G) (κ k r g s) : Calm ((dealing A).keep m κ k r g s) := by
  refine Calm.bind (calm_base ..) fun _ => Calm.bind (Calm.modify _ (fun _ _ => ?_) fun _ _ h => ?_) fun _ => calm_byPair ..
  exacts [rfl, h]
theorem calm_enter (A : Mat) (m : Mem G) (κ k r g s v) : Calm ((dealing A).enter m κ k r g s v) := by
  refine Calm.bind (calm_base ..) fun _ => Calm.get (fun _ _ => ?_) fun _ => Calm.bind (calm_byPair ..) fun _ =>
    Calm.bind (Calm.test _) fun _ => Calm.bind (Calm.modify _ (fun _ _ => ?_) fun _ _ h => ?_) fun _ => Calm.up _
  exacts [rfl, rfl, h]
theorem calm_reveal (A : Mat) (m : Mem G) (t k a ct) : Calm ((dealing A).reveal m t k a ct) := by
  refine Calm.get (fun _ _ => ?_) fun _ => Calm.pure _
  rfl
theorem calm_hooks (A : Mat) : Hooks (@CalmRel _ G (Plain G)) (dealing A) (dealing A) where
  H := calm_H A
  fips := calm_fips A
  offer := calm_offer A
  «open» := calm_open A
  keep := calm_keep A
  enter := calm_enter A
  commit _ _ := Calm.bind (Calm.up _) fun _ => calm_shut ..
  reveal := calm_reveal A
  give _ _ _ _ := calm_byPair ..
  take _ _ _ _ _ := Calm.bind (calm_byPair ..) fun _ => Calm.pure _
/-- No answer was added, and no Open was lost. -/
def Still (m0 m : Mem G) : Prop := m.answered = m0.answered ∧ m0.opened ⊆ m.opened
def CalmTop (m0 : Mem G) (p : Act (Mem G × Mid G) R α) : Prop :=
  Tame (fun s => Still m0 s.1) (fun d s => (s.1, owing d s.2)) (fun s0 s => Ext s0.2 s.2) p
abbrev TopRel (m0 : Mem G) (R : Q → Type) : ActRel (Mem G × Mid G) (Mem G × Mid G) R R := fun p _ => CalmTop m0 p
theorem calm_outer (m0 : Mem G) : Outer (@CalmRel Q G R) (@TopRel G Q m0 R) (Still m0) where
  laws := tame_laws fun s => Ext.refl s.2
  sec h := ⟨fun d s _ => by rw [sec_run, sec_run, h.1 d s.2 trivial, Functor.map_map, Functor.map_map], fun s0 s hs => by
    rw [sec_run, map_eq_pure_bind]
    exact leaves_bind' (h.2 s0.2 s.2 ⟨trivial, hs.2⟩) fun _ e => ⟨hs.1, e.2⟩⟩
  mem h := ⟨fun d s i => (h s.1 i).1 d s i, fun s0 s hs => (h s.1 hs.1).2 s0 s hs⟩
  put _ j := ⟨fun _ _ _ => rfl, fun _ _ hs => ⟨j, hs.2⟩⟩
  keeps _ _ j a o := ⟨a.trans j.1, List.Subset.trans j.2 o⟩
theorem calm_step (m0 : Mem G) (rho A) (x : Call G) (hx : ¬ IsAnswer x) : CalmTop m0 (step (guard (dealing A)) rho A x) := by
  refine step_laws (c' := guard (dealing A)) calm_laws (calm_outer m0) ((calm_hooks A).guard calm_laws) rho A
    (fun x => ⟨fun d s _ => ?_, fun s0 s hs => leaves_map' _ fun _ => hs⟩)
    (fun y => ⟨fun d s _ => ?_, fun s0 s hs => leaves_map' _ fun _ => hs⟩) x hx
  · show _ <$> own (.g x) = _ <$> _ <$> own (.g x)
    rw [Functor.map_map]
  · show _ <$> fipsCall y = _ <$> _ <$> fipsCall y
    rw [Functor.map_map]
theorem masked_step (rho A) (x : Call G) (hx : ¬ IsAnswer x) :
    step (guard (masked A)) rho A x = step (guard (dealing A)) rho A x := by
  cases x with
  | answer => exact (hx trivial).elim
  | _ => rfl

/-! ## Answer -/
/-- The calls of Answer up to c. -/
def front (c : Code G σ R) (A : Mat) (k : Key G) (ct : Request G) (sd : Party G → Seed) :
    Act σ R ((Party G → ZMod 512) × Bytes × Out) := do
  let pad ← c.pads ct.S k.token sd ct.L; let g ← c.spins ct
  let y := take 48 (← liftM (c.callH (point A k.row ct g pad))); let o ← liftM (c.callH y); pure (g, y, o)
theorem sec_bind (p : Act σ R α) (f : α → Act σ R β) : sec (G := G) (p >>= f) = sec p >>= fun a => sec (f a) := by
  funext s
  show (sec (p >>= f)).run s = (sec p >>= fun a => sec (f a)).run s
  rw [act_run_bind, sec_run, sec_run, act_run_bind, _root_.bind_map_left, _root_.map_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | a, s'⟩ <;> rfl
theorem mem_bind_run (f : Mem G → Act (Mem G × σ) R α) (s) : (mem >>= f).run s = (f s.1).run s := rfl
theorem put_bind_run (m : Mem G) (f : Unit → Act (Mem G × σ) R α) (s) : (put m >>= f).run s = (f ()).run (m, s.2) := rfl
theorem some_bind_run (a : α) (f : α → Act σ R β) (s) : (need (some a) >>= f).run s = (f a).run s := rfl
theorem none_bind_run (f : α → Act σ R β) (s) : (need none >>= f).run s = pure (none, s) := rfl
theorem sec_pure (a : α) : sec (G := G) (pure a : Act σ R α) = pure a := rfl
def taken (m : Mem G) (t : ℕ) : Mem G := { m with tokens := update m.tokens t none }
def replied (m : Mem G) (t κ : ℕ) (k : Key G) (ct : Request G) (e : Fin 256 → ℤ) : Mem G := { taken m t with
  keys := update m.keys κ (some { k with
    budget := fun j => k.budget j + (charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) - charge (G.load e j) (#ct.S - G.T + 1)) })
  answered := (k.i, ct) :: m.answered, charged := (k.i, ct, e) :: m.charged }
/-- The reply of Answer for the challenge e. -/
def reply (e : Fin 256 → ℤ) (β : Dig) (z : Share) : Option Share × Dig := (if G.Peak e then some z else none, β)
/-- The rest of Answer, from the digest of bind on. It gives the reply and the challenge. -/
def back (c : Code G σ R) (m : Mem G) (t : ℕ) (k : Key G) (a : Token G) (ct : Request G)
    (u : (Party G → ZMod 512) × Bytes × Out) : Act σ R ((Option Share × Dig) × (Fin 256 → ℤ)) := do
  let β ← c.callG (.bind k.row.b ct u.2.1); let z ← c.answer m t k a ct u.1 (G.clip (sampleInBall u.2.2)) β
  pure (reply (G := G) (sampleInBall u.2.2) β z, sampleInBall u.2.2)
def close' (m : Mem G) (t κ : ℕ) (k : Key G) (ct : Request G) (r : Option (α × (Fin 256 → ℤ)) × σ) : Option α × Mem G × σ :=
  (r.1.map (·.1), r.1.elim (taken m t) fun v => replied m t κ k ct v.2, r.2)
theorem answer_found (c : Code G σ R) (rho A) {m : Mem G} {t a ct k} (sd) (s : σ) (ha : m.tokens t = some a)
    (hc : a.bound = some ct) (hk : m.keys a.key = some k) : (step c rho A (.answer t sd)).run (m, s) =
      close' m t a.key k ct <$> (front c A k ct sd >>= back c m t k a ct).run s := by
  have e : (step c rho A (.answer t sd)).run (m, s) =
      (sec (front c A k ct sd >>= back c m t k a ct) >>= fun r => put (replied m t a.key k ct r.2) >>= fun _ => pure r.1).run
        (taken m t, s) := by
    simp only [step, front, back, sec_bind, sec_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rw [mem_bind_run, ha, some_bind_run, hc, some_bind_run, hk, some_bind_run, put_bind_run]
    rfl
  rw [e, act_run_bind, sec_run, _root_.bind_map_left, map_eq_pure_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | r, s'⟩ <;> rfl
theorem answer_lost (c : Code G σ R) (rho A) {m : Mem G} {t} (sd) (s : σ)
    (h : ∀ a ct k, m.tokens t = some a → a.bound = some ct → m.keys a.key ≠ some k) :
    (step c rho A (.answer t sd)).run (m, s) = pure (none, m, s) := by
  rw [step, mem_bind_run]
  cases ha : m.tokens t with
  | none => exact none_bind_run ..
  | some a =>
    rw [some_bind_run]
    cases hc : a.bound with
    | none => exact none_bind_run ..
    | some ct =>
      rw [some_bind_run]
      cases hk : m.keys a.key with
      | none => exact none_bind_run ..
      | some k => exact (h a ct k ha hc hk).elim
theorem calm_front (A : Mat) (k : Key G) (ct sd) : Calm (front (dealing A) A k ct sd) :=
  Calm.bind ((calm_hooks A).toHashes.pads calm_laws ..) fun _ => Calm.bind ((calm_hooks A).toHashes.spins calm_laws _) fun _ =>
    Calm.bind (calm_fips ..) fun _ => Calm.bind (calm_fips ..) fun _ => Calm.pure _
theorem sim_front {g} {W : Kernel (Beyond G) τ} (h : Sides g W) (A : Mat) (k : Key G) (ct sd) :
    Sim g W (front (dealing A) A k ct sd) (front (asking A) A k ct sd) :=
  have H := (sim_hooks h A).toHashes
  sim_laws.bind (H.pads sim_laws _ _ _ _) fun _ => sim_laws.bind (H.spins sim_laws _) fun _ =>
    sim_laws.bind (H.fips _) fun _ => sim_laws.bind (H.fips _) fun _ => sim_laws.pure _
end Flurry.Settle
