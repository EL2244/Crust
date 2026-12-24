import Flurry.Proof.BaseFrame
import Common.Prog
import Common.Oracle
import Common.Dist
import Common.Tools.Mean
import Common.Basic
import Common.MLDSA
import Common.Laws
/-! # A relation on the states of two codes that reads no history, and the code with a log on two oracles -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z Z' σ τ α β : Type} {V : Z → Type} {V' : Z' → Type}
variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {S : σ → τ → Prop}

/-- Two acts give equal results and keep S. -/
def Alike (g : (z : Z) → V z) (g' : (z : Z') → V' z) (S : σ → τ → Prop) (p : Act σ V α) (p' : Act τ V' α) : Prop :=
  ALe g g' S p p' fun _ => S
theorem Alike.bind {p : Act σ V α} {p' : Act τ V' α} {f : α → Act σ V β} {f' : α → Act τ V' β} (h : Alike g g' S p p')
    (hf : ∀ a, Alike g g' S (f a) (f' a)) : Alike g g' S (p >>= f) (p' >>= f') := ALe.bind h hf fun _ _ h => h
theorem Alike.pure (a : α) : Alike g g' S (pure a) (pure a) := ALe.pure a fun _ _ h => h
theorem Alike.need (o : Option α) : Alike g g' S (need o) (need o) := ALe.need o fun _ _ h => h
theorem Alike.test (p : Prop) : Alike g g' S (test p) (test p) := .need _
theorem Alike.sample (l : PMF α) : Alike g g' S (up (sample l)) (up (sample l)) := ALe.sample l fun _ _ _ _ h => h
theorem Alike.up {p : Prog Z V α} {p' : Prog Z' V' α} (e : Common.fixed g p = Common.fixed g' p') :
    Alike g g' S (up p) (up p') := ALe.up e fun _ _ _ _ h => h
theorem Alike.ite (c : Prop) [Decidable c] {p q : Act σ V α} {p' q' : Act τ V' α} (h : Alike g g' S p p')
    (h' : Alike g g' S q q') : Alike g g' S (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem Alike.each {n : ℕ} {f : Fin n → Act σ V α} {f' : Fin n → Act τ V' α} (h : ∀ i, Alike g g' S (f i) (f' i)) :
    Alike g g' S (each n f) (each n f') := ALe.each h
theorem Alike.map {p : Act σ V α} {p' : Act τ V' α} (e : α → β) (h : Alike g g' S p p') :
    Alike g g' S (e <$> p) (e <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Alike.modify {e : σ → σ} {e' : τ → τ} (h : ∀ s t, S s t → S (e s) (e' t)) :
    Alike g g' S (modify e : Act σ V PUnit) (modify e' : Act τ V' PUnit) := fun s t hst F F' _ hF => by
  simpa using hF _ _ _ (h s t hst)
/-- Both acts end by reading a value off their states. -/
theorem Alike.read {e : σ → α} {e' : τ → α} (h : ∀ s t, S s t → e s = e' t) :
    Alike g g' S (get >>= fun s => Pure.pure (e s)) (get >>= fun t => Pure.pure (e' t)) := fun s t hst F F' _ hF => by
  simpa [act_run_bind, h s t hst] using hF _ _ _ hst
theorem Alike.act {p : σ → Prog Z V α} {p' : τ → Prog Z' V' α} {e : α → σ → σ} {e' : α → τ → τ}
    (h : ∀ s t, S s t → Common.fixed g (p s) = Common.fixed g' (p' t)) (k : ∀ a s t, S s t → S (e a s) (e' a t)) :
    Alike g g' S (OptionT.mk fun s => (fun a => (some a, e a s)) <$> p s)
      (OptionT.mk fun t => (fun a => (some a, e' a t)) <$> p' t) := fun s t hst F F' _ hF => by
  show mean (Common.fixed g (_ <$> p s)) F ≤ mean (Common.fixed g' (_ <$> p' t)) F'
  rw [fx_map, fx_map, mean_map, mean_map, h s t hst]
  exact mean_mono _ fun a _ => hF _ _ _ (k a s t hst)
theorem Alike.lift_bind {p : StateT σ (Prog Z V) α} {p' : StateT τ (Prog Z' V') α} {f : α → StateT σ (Prog Z V) β}
    {f' : α → StateT τ (Prog Z' V') β} (h : Alike g g' S (liftM p) (liftM p'))
    (hf : ∀ a, Alike g g' S (liftM (f a)) (liftM (f' a))) : Alike g g' S (liftM (p >>= f)) (liftM (p' >>= f')) := by
  rw [Flurry.lift_bind, Flurry.lift_bind]; exact h.bind hf
theorem Alike.lift_pure (a : α) : Alike g g' S (liftM (Pure.pure a : StateT σ (Prog Z V) α))
    (liftM (Pure.pure a : StateT τ (Prog Z' V') α)) := .pure a

/-- Each part of the two codes gives equal results and keeps S. -/
structure Uniform (g : (z : Z) → V z) (g' : (z : Z') → V' z) (S : σ → τ → Prop) (c : Code G σ V) (c' : Code G τ V') : Prop where
  h : ∀ x s t, S s t → Common.fixed g (c.g x s) = Common.fixed g' (c'.g x t)
  f : ∀ y s t, S s t → Common.fixed g (c.h y s) = Common.fixed g' (c'.h y t)
  note : ∀ y d s t, S s t → S (c.note y d s) (c'.note y d t)
  offer : ∀ m grp i, Alike g g' S (c.offer m grp i) (c'.offer m grp i)
  «open» : ∀ m o k, Alike g g' S (c.open m o k) (c'.open m o k)
  keep : ∀ m κ k r w sum, Alike g g' S (c.keep m κ k r w sum) (c'.keep m κ k r w sum)
  enter : ∀ m κ k r w sum v, Alike g g' S (c.enter m κ k r w sum v) (c'.enter m κ k r w sum v)
  commit : ∀ m k, Alike g g' S (c.commit m k) (c'.commit m k)
  reveal : ∀ m n k a ct, Alike g g' S (c.reveal m n k a ct) (c'.reveal m n k a ct)
  answer : ∀ m n k a ct w e d, Alike g g' S (c.answer m n k a ct w e d) (c'.answer m n k a ct w e d)
  give : ∀ m k j x, Alike g g' S (c.give m k j x) (c'.give m k j x)
  take : ∀ m k j x tag, Alike g g' S (c.take m k j x tag) (c'.take m k j x tag)
variable {c : Code G σ V} {c' : Code G τ V'} (u : Uniform g g' S c c')
include u
theorem Uniform.H (x : GIn G) : Alike g g' S (c.callG x) (c'.callG x) :=
  .act (u.h x) fun v s t h => by cases mark x v; exacts [h, u.note _ _ s t h]
theorem Uniform.fips (y : Bytes) : Alike g g' S (liftM (c.callH y)) (liftM (c'.callH y)) := fun s t hst F F' _ hF => by
  simp only [lift_run, Code.callH, fx_map, mean_map, u.f y s t hst]
  exact mean_mono _ fun a _ => hF _ _ _ (u.note _ _ s t hst)
theorem Uniform.pads (T st sd d) : Alike g g' S (c.pads T st sd d) (c'.pads T st sd d) :=
  .each fun _ => .ite _ ((u.H _).bind fun _ => (Alike.test _).bind fun _ => .pure _) (.pure _)
theorem Uniform.inner (rho A m) (x : Call G) : Alike g g' S (inner c rho A m x) (inner c' rho A m x) := by
  cases x with
  | g x =>
    intro s t hst F F' _ hF
    show mean (Common.fixed g (_ <$> c.g x s)) F ≤ mean (Common.fixed g' (_ <$> c'.g x t)) F'
    rw [fx_map, fx_map, mean_map, mean_map, u.h x s t hst]; exact mean_mono _ fun a _ => hF _ _ _ hst
  | h y =>
    intro s t hst F F' _ hF
    show mean (Common.fixed g (_ <$> c.h y s)) F ≤ mean (Common.fixed g' (_ <$> c'.h y t)) F'
    rw [fx_map, fx_map, mean_map, mean_map, u.f y s t hst]; exact mean_mono _ fun a _ => hF _ _ _ hst
  | name i p => exact .pure _
  | peek => exact .pure _
  | offer grp i => exact (Alike.test _).bind fun _ => (u.offer _ _ _).bind fun _ => .pure _
  | «open» o e sum =>
    exact (Alike.need _).bind fun _ => (Alike.test _).bind fun _ => (u.H _).bind fun _ => (u.open _ _ _).bind fun _ => .pure _
  | finish κ sp sum =>
    refine (Alike.need _).bind fun k => ?_
    cases k.done with
    | none => exact (u.pads _ _ _ _).bind fun _ => (Alike.map _ (u.H _)).bind fun _ => (u.keep _ _ _ _ _ _).bind fun _ => .pure _
    | some d => exact .pure _
  | agree κ j => exact (Alike.need _).bind fun _ => (Alike.test _).bind fun _ => (u.give _ _ _ _).bind fun _ => .pure _
  | vouch κ => exact (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (Alike.test _).bind fun _ => .pure _
  | check κ tag =>
    exact (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (Alike.test _).bind fun _ =>
      (Alike.each fun _ => .ite _ (u.take _ _ _ _ _) (.pure _)).bind fun _ => (Alike.test _).bind fun _ => .pure _
  | commit κ => exact (Alike.need _).bind fun _ => (u.commit _ _).bind fun _ => .pure _
  | reveal κ n salt T L sum msg =>
    refine (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (Alike.test _).bind fun _ =>
      Alike.bind ?_ fun _ => (u.reveal _ _ _ _ _).bind fun _ => .pure _
    rw [lift_muOf, lift_muOf]; exact (u.fips _).bind fun _ => (u.fips _).bind fun _ => .pure _
  | answer n sd =>
    exact (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (Alike.need _).bind fun _ => (u.pads _ _ _ _).bind fun _ =>
      (Alike.map _ (u.H _)).bind fun _ => (u.fips _).bind fun _ => (u.fips _).bind fun _ => (u.H _).bind fun _ =>
      (u.answer _ _ _ _ _ _ _ _).bind fun _ => .pure _
  | enter grp i r ds sum v =>
    exact (Alike.test _).bind fun _ => (Alike.map _ (u.H _)).bind fun _ => (u.enter _ _ _ _ _ _ _).bind fun _ => .pure _
  | give κ j nu γ => exact (Alike.need _).bind fun _ => (Alike.test _).bind fun _ => (u.give _ _ _ _).bind fun _ => .pure _
  | take κ J γ tag =>
    exact (Alike.need _).bind fun _ => (Alike.need _).bind fun _ =>
      (Alike.each fun _ => .ite _ (u.take _ _ _ _ _) (.pure _)).bind fun _ => .pure _
/-- A run of the adversary keeps S with equal histories. -/
theorem Uniform.worth (rho A) {fin : α → Mem G × σ → ℝ≥0∞} {fin' : α → Mem G × τ → ℝ≥0∞}
    (last : ∀ a m s t, S s t → fin a (m, s) ≤ fin' a (m, t)) (p : Prog (Call G) Call.Reply α) (m s t) (h : S s t) :
    worth (atFixed g c rho A) fin p (m, s) ≤ worth (atFixed g' c' rho A) fin' p (m, t) := by
  refine worth_le_of_rel (fun x y => x.1 = y.1 ∧ S x.2 y.2) ?_ ?_ p _ _ ⟨rfl, h⟩
  · rintro a ⟨m, s⟩ ⟨_, t⟩ ⟨rfl, h⟩; exact last a m s t h
  · rintro x ⟨m, s⟩ ⟨_, t⟩ F F' ⟨rfl, h⟩ hF
    simp only [atFixed, step_run, fx_map, mean_map]
    exact u.inner rho A m x s t h _ _ (fun _ _ h => h.elim) fun a s' t' h' => hF _ _ _ ⟨rfl, h'⟩
/-- The last checks give equal verdicts and keep S. -/
theorem Uniform.ends (A rho f m s t) {W : Forgery G → Prop → Read → Mem G → σ → Prop}
    {W' : Forgery G → Prop → Read → Mem G → τ → Prop} (hW : ∀ ok x s t, S s t → W f ok x m s → W' f ok x m t) (h : S s t) :
    ends g c A W rho f (m, s) ≤ ends g' c' A W' rho f (m, t) := by
  have e {Z σ : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Code G σ V) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (s : σ) :
      Flurry.ends g c A W rho f (m, s) = mean (Common.fixed g ((liftM (verify c.callH f.pk f.msg f.sig) >>= fun ok =>
        liftM (recompute c.callH f.pk f.msg f.sig) >>= fun x => pure (ok, x) : Act σ V _).run s)) fun r =>
        r.1.elim 0 fun a => ind (W f (a.1 ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) a.2 m r.2) := by
    simp only [act_run_bind, lift_run, fx_bind, fx_map, mean_bind, mean_map, act_run_pure, fx_pure, mean_pure, Flurry.ends]
    show mean (Common.fixed g (verify c.callH f.pk f.msg f.sig s >>= fun r => recompute c.callH f.pk f.msg f.sig r.2 >>= fun r' =>
      pure (_, r'.2))) _ = _
    simp only [fx_bind, mean_bind, fx_pure, mean_pure]
    rfl
  have rc : Alike g g' S (liftM (recompute c.callH f.pk f.msg f.sig)) (liftM (recompute c'.callH f.pk f.msg f.sig)) := by
    unfold recompute digest
    exact .lift_bind (.lift_bind (u.fips _) fun _ => .lift_bind (u.fips _) fun _ => .lift_pure _) fun _ =>
      .lift_bind (u.fips _) fun _ => .lift_pure _
  have vf : Alike g g' S (liftM (verify c.callH f.pk f.msg f.sig)) (liftM (verify c'.callH f.pk f.msg f.sig)) := by
    unfold verify
    exact .lift_bind rc fun _ => .lift_bind (u.fips _) fun _ => .lift_pure _
  rw [e, e]
  refine (vf.bind fun _ => rc.bind fun _ => .pure _) s t h _ _ (fun _ _ h => h.elim) fun a s' t' h' => ?_
  cases a with
  | none => exact le_rfl
  | some a => exact ind_mono (hW _ _ s' t' h')
end Flurry.PairHide
