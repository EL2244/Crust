import Flurry.Proof.SettleCalm
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # Answer at fixed oracles: the challenge, the known part and the three forms of the response -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
variable {G : Setting} {τ α β : Type} (g : (z : Bytes ⊕ Own G) → Plain G z)

abbrev Log (G : Setting) := List ((GIn G ⊕ Bytes) × Dig)
def hAt (x : GIn G) : x.Ans := g (.inr (.g x))
def noted (K : Mid G) (x : GIn G ⊕ Bytes) (d : Dig) : Mid G := { K with log := (x, d) :: K.log }
theorem fx_H (A : Mat) (x : GIn G) (K : Mid G) : Common.fixed g (((dealing A).callG x).run K) =
    .pure (some (hAt g x), (mark x (hAt g x)).elim K (noted K (.inl x))) := by
  show Common.fixed g (_ <$> own (.g x)) = _
  rw [fx_map, own, fx_call, PMF.pure_map]; rfl
theorem fx_fips (A : Mat) (y : Bytes) (K : Mid G) : Common.fixed g ((liftM ((dealing (G := G) A).callH y) : MidAct G Out).run K) =
    .pure (some (g (.inl y)), noted K (.inr y) (head (g (.inl y)))) := by
  rw [lift_run]
  show Common.fixed g (_ <$> _ <$> fipsCall y) = _
  rw [fx_map, fx_map, fipsCall, fx_call, PMF.pure_map, PMF.pure_map]; rfl
theorem fx_act_bind (p : MidAct G α) (f : α → MidAct G β) (K : Mid G) : Common.fixed g ((p >>= f).run K) =
    (Common.fixed g (p.run K)).bind fun r => r.1.elim (.pure (none, r.2)) fun a => Common.fixed g ((f a).run r.2) := by
  rw [act_run_bind, fx_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | a, s⟩ <;> rfl

/-! ## What a value says of the log -/
def At (p : MidAct G α) (P : α → Log G → Prop) : Prop :=
  ∀ K, ∀ r ∈ (Common.fixed g (p.run K)).support, K.log ⊆ r.2.log ∧ ∀ v, r.1 = some v → P v r.2.log
def Rising (P : α → Log G → Prop) : Prop := ∀ v l l', l ⊆ l' → P v l → P v l'
variable {g}
theorem At.bind {p : MidAct G α} {f : α → MidAct G β} {P : α → Log G → Prop} {P' : α → β → Log G → Prop}
    {P'' : β → Log G → Prop} (hp : At g p P) (m : Rising P) (hf : ∀ a, At g (f a) (P' a))
    (h : ∀ a b l, P a l → P' a b l → P'' b l) : At g (p >>= f) P'' := by
  intro K r hr
  rw [fx_act_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨o, K'⟩, h1, h2⟩ := hr
  obtain ⟨l, e⟩ := hp K _ h1
  cases o with
  | none => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2; exact ⟨l, nofun⟩
  | some a =>
    obtain ⟨l', e'⟩ := hf a K' r h2
    exact ⟨List.Subset.trans l l', fun v hv => h a v _ (m _ _ _ l' (e a rfl)) (e' v hv)⟩
theorem At.need (o : Option α) : At g (need o) fun v _ => o = some v := by
  intro K r hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨List.Subset.refl _, fun _ h => h⟩
theorem At.pure (a : α) : At g (pure a) fun v _ => a = v := fun K r hr =>
  (At.need (some a) K r hr).imp id fun h v e => Option.some.inj (h v e)
theorem At.each {n : ℕ} {f : Fin n → MidAct G α} {P : Fin n → α → Log G → Prop} (h : ∀ i, At g (f i) (P i))
    (m : ∀ i, Rising (P i)) : At g (each n f) fun v l => ∀ i, P i (v i) l := by
  induction n with
  | zero => exact fun K r hr => (At.pure _ K r hr).imp id fun _ _ _ i => i.elim0
  | succ n ih =>
    refine At.bind (h 0) (m 0) (P' := fun a v l => v 0 = a ∧ ∀ i : Fin n, P i.succ (v i.succ) l) (fun a => ?_) ?_
    · refine At.bind (ih (fun i => h i.succ) fun i => m i.succ) (fun v l l' s p i => m _ _ _ _ s (p i)) (fun v => At.pure _) ?_
      rintro v _ l p rfl; exact ⟨rfl, p⟩
    · rintro a v l p ⟨rfl, p'⟩ i; exact Fin.cases p p' i
theorem at_H (A : Mat) (x : GIn G) :
    At g ((dealing A).callG x) fun v l => v = hAt g x ∧ ∀ d, mark x v = some d → (.inl x, d) ∈ l := by
  intro K r hr
  rw [fx_H] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  cases e : mark x (hAt g x) with
  | none => exact ⟨List.Subset.refl _, by rintro _ ⟨⟩; exact ⟨rfl, fun d h => by rw [e] at h; cases h⟩⟩
  | some d =>
    refine ⟨List.subset_cons_self .., ?_⟩
    rintro _ ⟨⟩; refine ⟨rfl, fun d' h => ?_⟩
    rw [e] at h; cases h; exact List.mem_cons_self
theorem at_fips (A : Mat) (y : Bytes) : At g (liftM ((dealing (G := G) A).callH y)) fun v _ => v = g (.inl y) := by
  intro K r hr
  rw [fx_fips] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨List.subset_cons_self .., by rintro _ ⟨⟩; rfl⟩
variable (g)
/-- The value c~ that the openings sd give in the contexts st. -/
def tilde (A : Mat) (ρ : Row) (ct : Request G) (st : Party G → Label G) (sd : Party G → Seed) : Bytes :=
  take 48 (g (.inl (point A ρ ct (byPlace ct.S (hAt g (.spin ct.kid ct.mu ct.salt ct.S ct.L)))
    fun j => if j ∈ ct.S then (hAt g (.commit (st j) (sd j))).2 else 0)))
/-- Each opening of S was read, and gave its digest. -/
def Read' (ct : Request G) (st : Party G → Label G) (sd : Party G → Seed) (l : Log G) : Prop :=
  ∀ j ∈ ct.S, (.inl (.commit (st j) (sd j)), ct.L j) ∈ l
theorem at_front (A : Mat) (k : Key G) (ct sd) : At g (front (dealing A) A k ct sd)
    fun u l => u.2.1 = tilde g A k.row ct k.token sd ∧ Read' ct k.token sd l := by
  have pads : At g ((dealing A).pads ct.S k.token sd ct.L) fun v l => ∀ j,
      v j = (if j ∈ ct.S then (hAt g (.commit (k.token j) (sd j))).2 else 0) ∧
      (j ∈ ct.S → (.inl (.commit (k.token j) (sd j)), ct.L j) ∈ l) := by
    refine At.each (P := fun j v (l : Log G) => v = (if j ∈ ct.S then (hAt g (.commit (k.token j) (sd j))).2 else 0) ∧
      (j ∈ ct.S → (Sum.inl (GIn.commit (k.token j) (sd j)), ct.L j) ∈ l)) (fun j => ?_) fun j v l l' s p => ⟨p.1, fun h => s (p.2 h)⟩
    by_cases hj : j ∈ ct.S
    · simp only [hj, if_true]
      refine At.bind (at_H A _) (fun v l l' s p => ⟨p.1, fun d h => s (p.2 d h)⟩)
        (P' := fun o v _ => o.1 = ct.L j ∧ o.2 = v) (fun o => At.bind (At.need _) (fun _ _ _ _ p => p) (fun _ => At.pure _) ?_) ?_
      · rintro _ _ l p rfl; exact ⟨by by_contra h; simp [h] at p, rfl⟩
      · rintro o v l ⟨rfl, p⟩ ⟨e, rfl⟩; exact ⟨rfl, fun _ => e ▸ p _ rfl⟩
    · simp only [hj, if_false]
      exact fun K r hr => (At.pure _ K r hr).imp id fun h v e => ⟨(h v e).symm, False.elim⟩
  have spins : At g ((dealing A).spins ct) fun v _ => v = byPlace ct.S (hAt g (.spin ct.kid ct.mu ct.salt ct.S ct.L)) := by
    rw [Code.spins, map_eq_pure_bind]
    refine At.bind (at_H A _) (fun v l l' s p => ⟨p.1, fun d h => s (p.2 d h)⟩) (fun _ => At.pure _) ?_
    rintro _ _ _ ⟨rfl, -⟩ rfl; rfl
  refine At.bind pads (fun v l l' s p j => ⟨(p j).1, fun h => s ((p j).2 h)⟩)
    (P' := fun pad u _ => u.2.1 = take 48 (g (.inl (point A k.row ct
      (byPlace ct.S (hAt g (.spin ct.kid ct.mu ct.salt ct.S ct.L))) pad)))) (fun pad => ?_) ?_
  · refine At.bind spins (fun _ _ _ _ p => p) (P' := fun w u _ => u.2.1 = take 48 (g (.inl (point A k.row ct w pad))))
      (fun w => At.bind (at_fips A _) (fun _ _ _ _ p => p) (P' := fun o u _ => u.2.1 = take 48 o)
        (fun o => At.bind (at_fips A _) (fun _ _ _ _ p => p) (fun _ => At.pure _) ?_) ?_) ?_
    · rintro _ _ _ _ rfl; rfl
    · rintro _ _ _ rfl p; exact p
    · rintro _ _ _ rfl p; exact p
  · rintro pad u l p e
    exact ⟨by rw [e, funext fun j => (p j).1]; rfl, fun j hj => (p j).2 hj⟩

/-! ## Acts with one value and no change of state -/
def Det (p : MidAct G α) (v : α) : Prop := ∀ K, Common.fixed g (p.run K) = .pure (some v, K)
variable {g}
theorem Det.each {n : ℕ} {f : Fin n → MidAct G α} {v : Fin n → α} (h : ∀ i, Det g (f i) (v i)) : Det g (each n f) v := by
  induction n with
  | zero => intro K; rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    intro K
    rw [each_succ_run, fx_act_bind, h 0, PMF.pure_bind, Option.elim_some, fx_act_bind, ih fun i => h i.succ, PMF.pure_bind]
    show PMF.pure (some (Fin.cons (v 0) (Fin.tail v)), K) = _
    rw [Fin.cons_self_tail]
variable (g)
def maskAt (m : Mem G) (k : Key G) (β : Dig) (j : Party G) : Share :=
  if j ∈ G.C then hAt g (.pair (m.named k.i j) (.mask k.kid β (min k.i j) (max k.i j)))
  else g (.inr (.hidden (min k.i j) (max k.i j) (.mask k.kid β (min k.i j) (max k.i j))))
theorem det_masks (m : Mem G) (k : Key G) (J β) :
    Det g (masksBy byPair m k J β) fun j => if j ∈ J then maskAt g m k β j else 0 := by
  refine Det.each fun j K => ?_
  by_cases hj : j ∈ J
  · simp only [hj, if_true, byPair, up_run, fx_map, maskAt]
    split_ifs <;> exact PMF.pure_map ..
  · simp only [hj, if_false]; rfl
theorem det_turns (k : Key G) : Det g (turnsOf k) (byPlace k.D (hAt g (.turn k.kid))) := fun K => by
  rw [turnsOf, act_run_map, up_run, fx_map, fx_map, own, fx_call, PMF.pure_map, PMF.pure_map]; rfl
/-- The part of a response before the masks. -/
def bare (t : ℕ) (k : Key G) (a : Token G) (ct : Request G) (w : Party G → ZMod 512) (c : Fin 256 → ℤ) (K : Mid G) : Share :=
  rot (w k.i) (modq (K.x t).1) + scale c (weight ct.S k.i • K.share a.key k (byPlace k.D (hAt g (.turn k.kid))))
def payAt (m : Mem G) (t : ℕ) (k : Key G) (a : Token G) (ct : Request G) (w : Party G → ZMod 512) (c : Fin 256 → ℤ) (β : Dig)
    (K : Mid G) : Share :=
  bare g t k a ct w c K + signed (ct.S ∩ G.C) k.i fun j => if j ∈ ct.S ∩ G.C then maskAt g m k β j else 0
variable (A : Mat) (m : Mem G) (t : ℕ) (k : Key G) (a : Token G) (ct : Request G) (w : Party G → ZMod 512) (c : Fin 256 → ℤ)
  (β' : Dig) (K : Mid G)
theorem fx_pay : Common.fixed g ((payOf m t k a ct w c β').run K) = .pure (some (payAt g m t k a ct w c β' K), K) := by
  rw [payOf, fx_act_bind, det_masks, PMF.pure_bind, Option.elim_some, fx_act_bind, det_turns, PMF.pure_bind]; rfl
theorem fx_dealt : Common.fixed g (((dealing A).answer m t k a ct w c β').run K) = .pure (some (bare g t k a ct w c K +
    signed ct.S k.i fun j => if j ∈ ct.S.erase k.i then maskAt g m k β' j else 0), K) := by
  show Common.fixed g ((masksBy byPair m k _ β' >>= _).run K) = _
  rw [fx_act_bind, det_masks, PMF.pure_bind, Option.elim_some, fx_act_bind, det_turns, PMF.pure_bind]; rfl
theorem fx_masked : Common.fixed g (((masked A).answer m t k a ct w c β').run K) =
    if Final ct.S k.i fun j => (j, ct) ∈ m.answered then .pure (some (payAt g m t k a ct w c β' K + K.debt ct), K)
    else (unif Share).map fun z =>
      (some z, owing (update K.debt ct (K.debt ct + payAt g m t k a ct w c β' K - z)) K) := by
  show Common.fixed g ((masksBy byPair m k _ β' >>= _).run K) = _
  rw [fx_act_bind, det_masks, PMF.pure_bind, Option.elim_some, fx_act_bind, det_turns, PMF.pure_bind, Option.elim_some]
  show Common.fixed g ((ite _ _ _ : MidAct G Share).run K) = _
  split_ifs
  · show PMF.pure (some (_ + K.debt ct + 0), K) = _
    rw [add_zero]; rfl
  · rw [fx_act_bind, up_run, fx_map, fx_sample, PMF.bind_map]; rfl
variable {g}
theorem run_asking {W : Kernel (Beyond G) τ} (h : Sides g W) (s : τ) :
    run W (((asking A).answer m t k a ct w c β').run K) s = if Fits K ct β' then
      (W (.inr ⟨(k.kid, β'), ct.S, k.i, payAt g m t k a ct w c β' K⟩) s).map fun r => ((r.1, K), r.2)
    else .pure ((none, { K with dead := True }), s) := by
  show run W ((((payOf m t k a ct w c β').via aside') >>= _).run K) s = _
  rw [act_run_bind, run_bind, sim_via h, fx_pay, PMF.pure_map, PMF.pure_bind]
  show run W ((ite _ _ _ : Act (Mid G) (Beyond G) Share).run K) s = _
  split_ifs
  · rw [act_run_bind, up_run, run_bind, run_map, run_call, PMF.bind_map]; rfl
  · rfl
end Flurry.Settle
