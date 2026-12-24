import Stateless.Steps.Proof.Realizes.HopChain
/-! # The ideal answers, written out, and their growth

Each ideal answer is a program on the tables and a change of what it keeps. What it keeps only grows, so a dead state stays dead. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64 FinalPair)

variable {P : Setup} {α β : Type} {J : Party} {held : Held P}
attribute [local irreducible] Fintype.decidablePiFintype

/-! ## The answers written out -/
/-- After a clash. -/
def clashed (g : Mem P) : Mem P := (g.1, { g.2 with clash := True })
/-- A clash unless `c` holds. -/
def unless' (c : Prop) (g : Mem P) : Mem P := if c then g else clashed g
/-- After the first message on a link. -/
def linked (g : Mem P) (c : Party × Party × B64) (b : Body P) : Mem P := (g.1, { g.2 with chan := update g.2.chan c (some b) })
/-- After a new hidden view. -/
def viewed (g : Mem P) (y : Place) (V : B64) (nm : Salt) (sh : Planes) : Mem P :=
  ({ g.1 with names := update g.1.names (.inl (y, V)) (some nm) }, { g.2 with prov := update g.2.prov (y, V) (some sh) })
/-- After the first MAC on masks of `J`. -/
def masked (g : Mem P) (V : B64) (η : Tops) : Mem P := ({ g.1 with etas := update g.1.etas V (some η) }, g.2)
theorem lift_run (p : OnBase P α) (g : Mem P) : (liftM p : Step P α).run g = (·, g) <$> p := st_lift g p
theorem unless_run (c : Prop) [Decidable c] (a : α) (g : Mem P) :
    (if c then (pure a : Step P α) else clash >>= fun _ => pure a).run g = pure (a, unless' c g) := by
  unfold unless'; split_ifs <;> rfl
theorem update_none {ι κ : Type} [DecidableEq ι] {f : ι → Option κ} {a b : ι} {v : κ} (h : update f a (some v) b = none) :
    b ≠ a ∧ f b = none := by
  have : b ≠ a := by rintro rfl; simp at h
  exact ⟨this, by rwa [update_of_ne this] at h⟩
theorem update_keeps {ι κ : Type} [DecidableEq ι] {f : ι → Option κ} {a b : ι} {v w : κ} (h : f a = none) (e : f b = some w) :
    update f a (some v) b = some w := by rwa [update_of_ne (by rintro rfl; simp [h] at e)]
theorem padOf_run {i l : Party} (h : ¬ (KeyName.pair s(i, l)).HeldBy J) (V : B64) (b : Body P) (g : Mem P) :
    (padOf J held i l V b).run g = (fun u => (u - (g.2.chan (i, l, V)).getD b, linked g (i, l, V) ((g.2.chan (i, l, V)).getD b))) <$>
      pt (.u i l V) := by
  rw [padOf, if_neg h, st_bind, lift_run, bind_map_left, ← bind_pure_comp]; rfl
theorem viewOf_run {k : KeyName} (h : ¬ k.HeldBy J) (y : Place) (V V₀ : B64) (sh : Planes) (g : Mem P) :
    (viewOf J held y V V₀ k sh).run g = cell (.salt (k, V₀)) >>= fun _ => (·,
      if g.1.names (.inl (y, V)) = none ∧ g.2.prov (y, V) = none then viewed g y V (k, V₀) sh
      else unless' (g.1.names (.inl (y, V)) = some (k, V₀) ∧ g.2.prov (y, V) = some sh) g) <$> pt (.vp y V) := by
  rw [viewOf, if_neg h, st_bind, lift_run, bind_map_left]
  refine congrArg _ (funext fun _ => ?_)
  rw [st_bind, lift_run, bind_map_left, ← bind_pure_comp]
  refine congrArg _ (funext fun _ => ?_)
  rw [st_bind, st_get, pure_bind]
  unfold unless'
  split_ifs <;> rfl
section Proofs
variable {k₁ k₂ : KeyName} {V₀ VP : B64} {T₁ T₂ T : Side} {g : Mem P} {ρ : Proof P}
theorem proveAt_kept (h : ¬ (k₁.HeldBy J ∧ k₂.HeldBy J)) (e : g.2.prf VP = some ρ) : (proveAt J held k₁ k₂ V₀ VP T₁ T₂).run g =
    pure ((ρ.ms, ρ.c), unless' (ρ.k₁ = k₁ ∧ ρ.k₂ = k₂ ∧ ρ.V₀ = V₀ ∧ ρ.T₁ = T₁ ∧ ρ.T₂ = T₂) g) := by
  rw [proveAt, if_neg h, st_bind, st_get, pure_bind]
  simp only [e]
  exact unless_run ..
theorem proveAt_new (h : ¬ (k₁.HeldBy J ∧ k₂.HeldBy J)) (e : g.2.prf VP = none) : (proveAt J held k₁ k₂ V₀ VP T₁ T₂).run g =
    if Fine T₁ T₂ ∧ Holds T₁ T₂ ∧ (k₁.HeldBy J ∨ k₂.HeldBy J) then
      if k₂.HeldBy J then (fun ρ => ((ρ.ms, ρ.c), kept g VP ρ)) <$> simTwo held k₁ k₂ V₀ VP T₁ T₂
      else (fun ρ => ((ρ.ms, ρ.c), kept (salted g VP (k₂, V₀)) VP ρ)) <$> simOne held k₁ k₂ V₀ VP T₁ T₂
    else pure (0, clashed g) := by
  rw [proveAt, if_neg h, st_bind, st_get, pure_bind]
  simp only [e]
  split_ifs
  · rw [st_bind, lift_run, bind_map_left, ← bind_pure_comp]; rfl
  · rw [st_bind, lift_run, bind_map_left, ← bind_pure_comp]; rfl
  · rfl
theorem firstAt_run {c : Coins P} (h : ¬ k₁.HeldBy J) : (firstAt J held k₁ VP c T).run g = pure ((g.2.prf VP).elim (0, clashed g)
    fun ρ => (ρ.pair, unless' (ρ.k₁ = k₁ ∧ ρ.c = c ∧ ρ.T₁ = T) g)) := by
  rw [firstAt, if_neg h, st_bind, st_get, pure_bind]
  cases g.2.prf VP
  exacts [rfl, unless_run ..]
theorem secondAt_run {ms : Levels P} (h : ¬ k₂.HeldBy J) : (secondAt J held k₂ V₀ VP ms T).run g =
    pure ((g.2.prf VP).elim (0, clashed g) fun ρ => ((ρ.pair, ρ.c), unless' (ρ.k₂ = k₂ ∧ ρ.V₀ = V₀ ∧ ρ.ms = ms ∧ ρ.T₂ = T) g)) := by
  rw [secondAt, if_neg h, st_bind, st_get, pure_bind]
  cases g.2.prf VP
  exacts [rfl, unless_run ..]
end Proofs
theorem issue_run {x : Mac P} (h : ¬ x.key.HeldBy J) (g : Mem P) : (answer J held (.issue x)).run g =
    (·, ({ g.1 with issued := insert x g.1.issued }, g.2)) <$> cell (.mac x) := by
  rw [answer, if_neg h, st_bind, lift_run, bind_map_left, ← bind_pure_comp]; rfl
theorem check_run {x : Mac P} (h : ¬ x.key.HeldBy J) (t : B32) (g : Mem P) : (answer J held (.check x t)).run g =
    (fun v => if x ∈ g.1.issued then (t = v, g) else (False, ({ g.1 with tests := (x, t) :: g.1.tests }, g.2))) <$> cell (.mac x) := by
  rw [answer, if_neg h, st_bind, lift_run, bind_map_left, ← bind_pure_comp]
  refine congrArg _ (funext fun _ => ?_)
  rw [st_bind, st_get, pure_bind]
  split_ifs <;> rfl
theorem etaMac_run (V : B64) (η : Tops) (g : Mem P) : (answer J held (.etaMac J V η)).run g =
    pt (.tag V) >>= fun t => (fun _ => (t, (g.1.etas V).elim (masked g V η) fun η₀ => unless' (η₀ = η) g)) <$> cell (.delta V) := by
  rw [answer, if_neg (by simp), st_bind, lift_run, bind_map_left]
  refine congrArg _ (funext fun _ => ?_)
  rw [st_bind, lift_run, bind_map_left, ← bind_pure_comp]
  refine congrArg _ (funext fun _ => ?_)
  rw [st_bind, st_get, pure_bind]
  cases g.1.etas V
  · dsimp only [Option.elim]; rw [st_bind, st_modify, pure_bind, st_pure, masked]
  · exact unless_run ..
theorem etaCheck_run (V : B64) (η : Tops) (t : P.F.E) (g : Mem P) : (answer J held (.etaCheck J V η t)).run g =
    (g.1.etas V).elim (pure (False, clashed g)) fun η₀ => if η₀ = η then (fun v => (t = v, g)) <$> pt (.tag V)
      else pure (False, ({ g.1 with etaTests := (V, η, t) :: g.1.etaTests }, g.2)) := by
  rw [answer, if_neg (by simp), st_bind, st_get, pure_bind]
  cases g.1.etas V with
  | none => rfl
  | some η₀ =>
    dsimp only [Option.elim]
    split_ifs
    · rw [← bind_pure_comp, st_bind, lift_run, bind_map_left, ← bind_pure_comp]; rfl
    · rfl

/-! ## Growth -/
/-- The salt of a hidden chain is kept with its proof. -/
def Keeps (g : Mem P) : Prop := ∀ VP, g.2.prf VP = none → g.1.names (.inr VP) = none
/-- What the ideal answers keep grows, and `Keeps` stays. -/
def Up (g g' : Mem P) : Prop := g.Le g' ∧ Keeps g'
/-- A step under which it does. -/
def Grows (m : Step P α) : Prop := ∀ g, Keeps g → Leaves (fun r => Up g r.2) (m.run g)
theorem leaves_map {Q : Type} {R : Q → Type} {A : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, A (f a)) : Leaves A (f <$> p) :=
  leaves_bind (leaves_all (A := fun _ => True) p fun _ => trivial) fun a _ => h a
theorem leaves_ite {Q : Type} {R : Q → Type} {A : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : Leaves A p)
    (hq : Leaves A q) : Leaves A (if c then p else q) := by split_ifs <;> assumption
theorem up_refl {g : Mem P} (h : Keeps g) : Up g g := ⟨.refl g, h⟩
theorem up_clashed {g : Mem P} (h : Keeps g) : Up g (clashed g) :=
  ⟨⟨fun _ => trivial, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩, h⟩
theorem up_unless {g : Mem P} (h : Keeps g) (c : Prop) : Up g (unless' c g) := by
  unfold unless'; split_ifs
  exacts [up_refl h, up_clashed h]
theorem up_kept {g : Mem P} (h : Keeps g) (VP : B64) (ρ : Proof P) : Up g (kept g VP ρ) := by
  refine ⟨?_, fun W e => by dsimp only [kept] at e ⊢; exact h W (update_none e).2⟩
  constructor <;> dsimp only [kept]
  exacts [id, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id]
theorem up_salted {g : Mem P} (h : Keeps g) {VP : B64} (e : g.2.prf VP = none) (nm : Salt) (ρ : Proof P) :
    Up g (kept (salted g VP nm) VP ρ) := by
  refine ⟨?_, fun W e => by
    dsimp only [kept, salted] at e ⊢
    exact (update_of_ne (fun c => (update_none e).1 (Sum.inr.inj c)) _ _).trans (h W (update_none e).2)⟩
  constructor <;> dsimp only [kept, salted]
  exacts [id, Salts.le_update (h VP e) nm, fun _ _ => id, fun _ => id, fun _ => id]
theorem up_masked {g : Mem P} (h : Keeps g) {V : B64} (e : g.1.etas V = none) (η : Tops) : Up g (masked g V η) := by
  refine ⟨?_, fun W c => h W c⟩
  constructor <;> dsimp only [masked]
  exacts [id, fun _ _ => id, fun _ _ => update_keeps e, fun _ => id, fun _ => id]
theorem up_etaTest {g : Mem P} (h : Keeps g) (x : B64 × Tops × P.F.E) : Up g ({ g.1 with etaTests := x :: g.1.etaTests }, g.2) :=
  ⟨⟨id, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => List.mem_cons_of_mem _⟩, h⟩
namespace Grows
theorem pure (a : α) : Grows (Pure.pure a : Step P α) := fun _ h => up_refl h
theorem lift (p : OnBase P α) : Grows (liftM p : Step P α) := fun g h => by
  rw [lift_run]; exact leaves_map p fun _ => up_refl h
theorem bind {m : Step P α} {f : α → Step P β} (a : Grows m) (b : ∀ x, Grows (f x)) : Grows (m >>= f) := fun g h =>
  leaves_bind (a g h) fun r hr => leaves_mono (b r.1 r.2 hr.2) fun _ e => ⟨hr.1.trans e.1, e.2⟩
theorem map {m : Step P α} (f : α → β) (a : Grows m) : Grows (f <$> m) := by
  rw [← bind_pure_comp]; exact a.bind fun _ => pure _
end Grows
theorem grows_padOf (i l : Party) (V : B64) (b : Body P) : Grows (padOf J held i l V b) := fun g h => by
  by_cases c : (KeyName.pair s(i, l)).HeldBy J
  · rw [padOf, if_pos c]; exact up_refl h
  · rw [padOf_run c]; exact leaves_map _ fun _ => ⟨⟨id, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩, h⟩
theorem grows_viewOf (y : Place) (V V₀ : B64) (k : KeyName) (sh : Planes) : Grows (viewOf J held y V V₀ k sh) := fun g h => by
  by_cases c : k.HeldBy J
  · rw [viewOf, if_pos c]; exact Grows.lift _ g h
  · rw [viewOf_run c]
    refine leaves_bind (leaves_all (A := fun _ => True) _ fun _ => trivial) fun _ _ => leaves_map _ fun _ => ?_
    dsimp only
    split_ifs with e
    · exact ⟨⟨id, Salts.le_update e.1 _, fun _ _ => id, fun _ => id, fun _ => id⟩, fun W e => by simpa [viewed] using h W e⟩
    · exact up_unless h _
theorem grows_proveAt (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : Grows (proveAt J held k₁ k₂ V₀ VP T₁ T₂) := fun g h => by
  by_cases c : k₁.HeldBy J ∧ k₂.HeldBy J
  · rw [proveAt, if_pos c]; exact Grows.lift _ g h
  cases e : g.2.prf VP with
  | some ρ => rw [proveAt_kept c e]; exact up_unless h _
  | none =>
    rw [proveAt_new c e]
    split_ifs
    exacts [leaves_map _ fun ρ => up_kept h VP ρ, leaves_map _ fun ρ => up_salted h e _ ρ, up_clashed h]
theorem grows_firstAt (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side) : Grows (firstAt J held k₁ VP c T) := fun g h => by
  by_cases e : k₁.HeldBy J
  · rw [firstAt, if_pos e]; exact Grows.lift _ g h
  · rw [firstAt_run e]
    cases g.2.prf VP
    exacts [up_clashed h, up_unless h _]
theorem grows_secondAt (k₂ : KeyName) (V₀ VP : B64) (ms : Levels P) (T : Side) : Grows (secondAt J held k₂ V₀ VP ms T) := fun g h => by
  by_cases e : k₂.HeldBy J
  · rw [secondAt, if_pos e]; exact Grows.lift _ g h
  · rw [secondAt_run e]
    cases g.2.prf VP
    exacts [up_clashed h, up_unless h _]
theorem grows_answer (x : Core P) : Grows (answer J held x) := by
  cases x with
  | ro x => exact .lift _
  | stream j V => rw [answer]; split_ifs; exacts [.lift _, .pure _]
  | issue x =>
    intro g h
    by_cases c : x.key.HeldBy J
    · rw [answer, if_pos c]; exact up_refl h
    · rw [issue_run c]; exact leaves_map _ fun _ => ⟨⟨id, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩, h⟩
  | check x t =>
    intro g h
    by_cases c : x.key.HeldBy J
    · rw [answer, if_pos c]; exact up_refl h
    · rw [check_run c]
      refine leaves_map _ fun _ => ?_
      split_ifs
      exacts [up_refl h, ⟨⟨id, fun _ _ => id, fun _ _ => id, fun _ => List.mem_cons_of_mem _, fun _ => id⟩, h⟩]
  | «seal» i l V b => exact (grows_padOf _ _ _ _).map _
  | «unseal» i l V b => exact (grows_padOf _ _ _ _).map _
  | etaMac j V η =>
    intro g h
    by_cases c : j = J
    · subst c
      rw [etaMac_run]
      refine leaves_bind (leaves_all (A := fun _ => True) _ fun _ => trivial) fun _ _ => leaves_map _ fun _ => ?_
      cases e : g.1.etas V with
      | some η₀ => exact up_unless h _
      | none => exact up_masked h e η
    · rw [answer, if_pos c]; exact up_refl h
  | etaCheck j V η t =>
    intro g h
    by_cases c : j = J
    · subst c
      rw [etaCheck_run]
      cases g.1.etas V with
      | none => exact up_clashed h
      | some η₀ =>
        dsimp only [Option.elim]
        exact leaves_ite (leaves_map _ fun _ => up_refl h) (up_etaTest h _)
    · rw [answer, if_pos c]; exact up_refl h
  | proveD => exact grows_proveAt _ _ _ _ _ _
  | proveE => exact (grows_viewOf _ _ _ _ _).bind fun _ => (grows_proveAt _ _ _ _ _ _).map _
  | first => exact grows_firstAt _ _ _ _
  | secondD => exact grows_secondAt _ _ _ _ _
  | secondE => exact (grows_viewOf _ _ _ _ _).bind fun _ => (grows_secondAt _ _ _ _ _).map _
/-- Under such a step what is kept and the tables grow. -/
theorem Grows.le {m : Step P α} (a : Grows m) (Cl : Table P → B64 → Inst P → Prop) {g : Mem P} (h : Keeps g) (b : Tabs P) :
    ∀ r ∈ (lawWith (base Cl) (m.run g) b).support, Up g r.1.2 ∧ TabsLe b r.2 :=
  fun r hr => ⟨lawWith_leaves (a g h) b r hr, base_le Cl _ b r hr⟩
end Stateless.Steps.Ops.Hop
