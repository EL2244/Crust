import Flurry.Proof.Base
import Common.Prog
import Common.MLDSA
import Common.Laws
import Common.Basic
import Common.Oracle
/-! # Relations between acts that are closed under the monad's distributions, and the steps other than Answer -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
variable {G : Setting} {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

abbrev ActRel (σ τ : Type) (R : Q → Type) (R' : Q' → Type) := ∀ {α : Type}, Act σ R α → Act τ R' α → Prop
structure Laws (Rel : ActRel σ τ R R') : Prop where
  pure : ∀ {α : Type} (a : α), Rel (pure a) (pure a)
  bind : ∀ {α β : Type} {p : Act σ R α} {p' : Act τ R' α} {f : α → Act σ R β} {f' : α → Act τ R' β},
    Rel p p' → (∀ a, Rel (f a) (f' a)) → Rel (p >>= f) (p' >>= f')
  need : ∀ {α : Type} (o : Option α), Rel (need o) (need o)
variable {Rel : ActRel σ τ R R'} {α β : Type}
theorem Laws.test (L : Laws @Rel) (p : Prop) : Rel (test p) (test p) := L.need _
theorem Laws.map (L : Laws @Rel) {p : Act σ R α} {p' : Act τ R' α} (f : α → β) (h : Rel p p') : Rel (f <$> p) (f <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact L.bind h fun _ => L.pure _
theorem Laws.ite (c : Prop) [Decidable c] {p q : Act σ R α} {p' q' : Act τ R' α} (h : Rel p p') (h' : Rel q q') :
    Rel (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem Laws.each (L : Laws @Rel) {n : ℕ} {f : Fin n → Act σ R α} {f' : Fin n → Act τ R' α} (h : ∀ i, Rel (f i) (f' i)) :
    Rel (each n f) (each n f') := by
  induction n with
  | zero => exact L.pure _
  | succ n ih => exact L.bind (h 0) fun _ => L.bind (ih fun i => h i.succ) fun _ => L.pure _

/-- The parties' calls of the hashes are related. -/
structure Hashes (Rel : ActRel σ τ R R') (c : Code G σ R) (c' : Code G τ R') : Prop where
  H : ∀ x, (∀ b ct y, x ≠ .bind b ct y) → Rel (c.callG x) (c'.callG x)
  fips : ∀ y, Rel (liftM (c.callH y)) (liftM (c'.callH y))
/-- So are all hooks but answer. -/
structure Hooks (Rel : ActRel σ τ R R') (c : Code G σ R) (c' : Code G τ R') : Prop extends Hashes @Rel c c' where
  offer : ∀ m grp i, Rel (c.offer m grp i) (c'.offer m grp i)
  «open» : ∀ m o k, Rel (c.open m o k) (c'.open m o k)
  keep : ∀ m κ k r g s, Rel (c.keep m κ k r g s) (c'.keep m κ k r g s)
  enter : ∀ m κ k r g s v, Rel (c.enter m κ k r g s v) (c'.enter m κ k r g s v)
  commit : ∀ m k, Rel (c.commit m k) (c'.commit m k)
  reveal : ∀ m t k a ct, Rel (c.reveal m t k a ct) (c'.reveal m t k a ct)
  give : ∀ m k j x, Rel (c.give m k j x) (c'.give m k j x)
  take : ∀ m k j x tag, Rel (c.take m k j x tag) (c'.take m k j x tag)
variable {c : Code G σ R} {c' : Code G τ R'}
theorem Hooks.guard (L : Laws @Rel) (h : Hooks @Rel c c') : Hooks @Rel (guard c) (guard c') where
  H := h.H
  fips := h.fips
  offer := h.offer
  «open» m o k := L.bind (L.test _) fun _ => h.open m o k
  keep := h.keep
  enter m κ k r g s v := L.bind (L.test _) fun _ => L.bind (h.enter m κ k r g s v) fun _ => L.bind (L.test _) fun _ => L.pure _
  commit := h.commit
  reveal m t k a ct := L.bind (L.test _) fun _ => h.reveal m t k a ct
  give := h.give
  take m k j x tag := L.bind (h.take m k j x tag) fun _ => L.pure _
theorem Hashes.pads (L : Laws @Rel) (h : Hashes @Rel c c') (S st sd d) : Rel (c.pads S st sd d) (c'.pads S st sd d) :=
  L.each fun _ => Laws.ite _ (L.bind (h.H _ nofun) fun _ => L.bind (L.test _) fun _ => L.pure _) (L.pure _)
theorem Hashes.turns (L : Laws @Rel) (h : Hashes @Rel c c') (k) : Rel (c.turns k) (c'.turns k) := L.map _ (h.H _ nofun)
theorem Hashes.spins (L : Laws @Rel) (h : Hashes @Rel c c') (ct) : Rel (c.spins ct) (c'.spins ct) := L.map _ (h.H _ nofun)
theorem Hashes.mu (L : Laws @Rel) (h : Hashes @Rel c c') (pk msg) :
    Rel (liftM (muOf c.callH pk msg)) (liftM (muOf c'.callH pk msg)) := by
  simp only [muOf, liftM_bind, liftM_pure]
  exact L.bind (h.fips _) fun _ => L.bind (h.fips _) fun _ => L.pure _
/-- The calls of the last check. -/
def checks (c : Code G σ R) (f : Forgery G) : StateT σ (Prog Q R) (Prop × Read) := do
  let ok ← verify c.callH f.pk f.msg f.sig; let x ← recompute c.callH f.pk f.msg f.sig; pure (ok, x)
theorem reading_eq (c : Code G σ R) (A rho) (W : Forgery G → Prop → Read → Mem G → σ → α) (f : Forgery G) (s : σ) :
    reading c A W rho f s = (fun r => (W f (r.1.1 ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) r.1.2, r.2)) <$>
      checks c f s := by
  have : reading c A W rho f = (fun r => W f (r.1 ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) r.2) <$> checks c f := by
    rw [reading, checks, _root_.map_bind]
    refine congrArg _ (funext fun _ => ?_)
    rw [_root_.map_bind]; rfl
  rw [this]; exact StateT.run_map ..
theorem Hashes.checks (L : Laws @Rel) (h : Hashes @Rel c c') (f : Forgery G) :
    Rel (liftM (checks c f)) (liftM (checks c' f)) := by
  simp only [Settle.checks, verify, recompute, digest, liftM_bind, liftM_pure]
  repeat' first | exact L.pure _ | exact h.fips _ | refine L.bind ?_ fun _ => ?_

/-- How a relation on whole states comes from one on the codes' states. J is a property of the public states. -/
structure Outer (Rel : ActRel σ τ R R') (Top : ActRel (Mem G × σ) (Mem G × τ) R R') (J : Mem G → Prop) : Prop where
  laws : Laws @Top
  sec : ∀ {α : Type} {p : Act σ R α} {p' : Act τ R' α}, Rel p p' → Top (sec p) (sec p')
  mem : ∀ {α : Type} {f : Mem G → Act (Mem G × σ) R α} {f' : Mem G → Act (Mem G × τ) R' α},
    (∀ s, J s → Top (f s) (f' s)) → Top (mem >>= f) (mem >>= f')
  put : ∀ m, J m → Top (put m) (put m)
  keeps : ∀ s s', J s → s'.answered = s.answered → s.opened ⊆ s'.opened → J s'
def IsAnswer : Call G → Prop | .answer .. => True | _ => False
theorem step_laws {Top : ActRel (Mem G × σ) (Mem G × τ) R R'} {J : Mem G → Prop} (L : Laws @Rel) (O : Outer @Rel @Top J)
    (h : Hooks @Rel c c') (rho A) (hh : ∀ x, Top (step c rho A (.g x)) (step c' rho A (.g x)))
    (hf : ∀ y, Top (step c rho A (.h y)) (step c' rho A (.h y))) (x : Call G) (hx : ¬ IsAnswer x) :
    Top (step c rho A x) (step c' rho A x) := by
  have T := O.laws
  have put : ∀ s s' : Mem G, J s → s'.answered = s.answered → s.opened ⊆ s'.opened → Top (put s') (put s') :=
    fun s s' j a o => O.put _ (O.keeps s s' j a o)
  have sub : ∀ s : Mem G, s.opened ⊆ s.opened := fun _ => List.Subset.refl _
  cases x with
  | g x => exact hh x
  | h y => exact hf y
  | answer => exact (hx trivial).elim
  | name i p => exact O.mem fun s j => put s _ j rfl (sub s)
  | peek => have := O.mem (f := pure) (f' := pure) fun s _ => T.pure s; rw [bind_pure, bind_pure] at this; exact this
  | offer grp i =>
    exact O.mem fun s j => T.bind (T.test _) fun _ => T.bind (O.sec (h.offer ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | «open» o e sum =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.test _) fun _ => T.bind (O.sec (h.H _ nofun)) fun _ =>
      T.bind (O.sec (h.open ..)) fun _ => T.bind (put s _ j rfl (List.subset_cons_self ..)) fun _ => T.pure _
  | finish κ sp sum =>
    refine O.mem fun s j => T.bind (T.need _) fun k => ?_
    cases k.done with
    | some d => exact T.pure _
    | none =>
      exact T.bind (O.sec (h.pads L ..)) fun _ => T.bind (O.sec (h.turns L _)) fun _ => T.bind (O.sec (h.keep ..)) fun _ =>
        T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | agree κ j' =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.test _) fun _ => T.bind (O.sec (h.give ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | vouch κ =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.need _) fun _ => T.bind (T.test _) fun _ => put s _ j rfl (sub s)
  | check κ tag =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.need _) fun _ => T.bind (T.test _) fun _ =>
      T.bind (O.sec (L.each fun _ => Laws.ite _ (h.take ..) (L.pure _))) fun _ => T.bind (T.test _) fun _ => put s _ j rfl (sub s)
  | commit κ =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (O.sec (h.commit ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | reveal κ t salt S l sum msg =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.need _) fun _ => T.bind (T.need _) fun _ =>
      T.bind (T.test _) fun _ => T.bind (O.sec (h.mu L ..)) fun _ => T.bind (O.sec (h.reveal ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | enter grp i r ds sum v =>
    exact O.mem fun s j => T.bind (T.test _) fun _ => T.bind (O.sec (h.turns L _)) fun _ => T.bind (O.sec (h.enter ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | give κ j' nu γ =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.test _) fun _ => T.bind (O.sec (h.give ..)) fun _ =>
      T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
  | take κ J' γ tag =>
    exact O.mem fun s j => T.bind (T.need _) fun _ => T.bind (T.need _) fun _ =>
      T.bind (O.sec (L.each fun _ => Laws.ite _ (h.take ..) (L.pure _))) fun _ => T.bind (put s _ j rfl (sub s)) fun _ => T.pure _
end Flurry.Settle
