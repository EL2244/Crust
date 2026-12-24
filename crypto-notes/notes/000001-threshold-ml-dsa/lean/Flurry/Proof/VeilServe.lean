import Flurry.Proof.Base
import Common.Prog
import Common.Laws
import Common.Basic
import Common.Oracle
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
/-! # A host below a code: its state joins the code's state -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {Q Q' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type}
  (h : (x : Q) → τ → Prog Q' R' (R x × τ))

/-- The act with its calls answered by the host h, whose state stands beside the act's. -/
def Act.serve (p : Act σ R α) : Act (σ × τ) R' α :=
  OptionT.mk fun s => (fun r => (r.1.1, r.1.2, r.2)) <$> (p.run s.1).serve h s.2
theorem Act.serve_run (p : Act σ R α) (s : σ × τ) :
    (p.serve h).run s = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.run s.1).serve h s.2 := rfl
theorem served_bind (p : Prog Q R α) (f : α → Prog Q R β) (t : τ) :
    (p >>= f).serve h t = p.serve h t >>= fun r => (f r.1).serve h r.2 := Law.serve_bind p f t
theorem served_map (f : α → β) (p : Prog Q R α) (t : τ) : (f <$> p).serve h t = (fun r => (f r.1, r.2)) <$> p.serve h t := by
  rw [map_eq_pure_bind, served_bind, map_eq_pure_bind]; rfl
theorem act_ext {p p' : Act σ R α} (e : ∀ s, p.run s = p'.run s) : p = p' := funext e
theorem Act.serve_pure (a : α) : (pure a : Act σ R α).serve h = pure a := rfl
theorem Act.serve_need (o : Option α) : (need o : Act σ R α).serve h = need o := rfl
theorem Act.serve_test (p : Prop) : (test p : Act σ R Unit).serve h = test p := rfl
theorem Act.serve_bind (p : Act σ R α) (f : α → Act σ R β) :
    (p >>= f).serve h = p.serve h >>= fun a => (f a).serve h := act_ext fun s => by
  rw [Act.serve_run, act_run_bind, act_run_bind, served_bind, Act.serve_run, _root_.map_bind, bind_map_left]
  congr 1; funext r; rcases r with ⟨⟨_ | a, s'⟩, t⟩ <;> rfl
theorem Act.serve_map (f : α → β) (p : Act σ R α) : (f <$> p).serve h = f <$> p.serve h := by
  rw [map_eq_pure_bind, Act.serve_bind, map_eq_pure_bind]; rfl
theorem Act.serve_ite (c : Prop) [Decidable c] (p p' : Act σ R α) :
    (if c then p else p').serve h = if c then p.serve h else p'.serve h := by split_ifs <;> rfl
theorem Act.serve_each {n : ℕ} (f : Fin n → Act σ R α) : Act.serve h (each n f) = each n fun i => (f i).serve h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each_succ_run, each_succ_run, Act.serve_bind]; simp only [Act.serve_bind, ih]; rfl
/-- The code over the host. -/
def Code.serve (c : Code G σ R) : Code G (σ × τ) R' where
  g x s := Prod.fst <$> (c.g x s.1).serve h s.2
  h y s := Prod.fst <$> (c.h y s.1).serve h s.2
  note x d s := (c.note x d s.1, s.2)
  offer m grp i := (c.offer m grp i).serve h
  «open» m o k := (c.open m o k).serve h
  keep m κ k r g s := (c.keep m κ k r g s).serve h
  enter m κ k r g s v := (c.enter m κ k r g s v).serve h
  commit m k := (c.commit m k).serve h
  reveal m n k a ct := (c.reveal m n k a ct).serve h
  answer m n k a ct g e b := (c.answer m n k a ct g e b).serve h
  give m k j x := (c.give m k j x).serve h
  take m k j x tag := (c.take m k j x tag).serve h
/-- The host keeps its state at the code's calls of the hashes. -/
def Unmoved (c : Code G σ R) : Prop := (∀ x s t, (c.g x s).serve h t = (·, t) <$> Prod.fst <$> (c.g x s).serve h t) ∧
  ∀ y s t, (c.h y s).serve h t = (·, t) <$> Prod.fst <$> (c.h y s).serve h t
theorem guard_serve (c : Code G σ R) : (guard c).serve h = guard (c.serve h) := by
  simp only [Code.serve, guard, Act.serve_bind, Act.serve_test, Act.serve_pure]
variable {h} {c : Code G σ R} (hs : Unmoved h c)
include hs
theorem serve_H (x : GIn G) : (c.callG x).serve h = (c.serve h).callG x := act_ext fun s => by
  show _ <$> (_ <$> c.g x s.1).serve h s.2 = _ <$> Prod.fst <$> (c.g x s.1).serve h s.2
  rw [served_map, hs.1]
  simp only [Functor.map_map]
  congr 1; funext r; cases mark x r.1 <;> rfl
theorem serve_fips (y : Bytes) (s : σ) (t : τ) : (c.callH y s).serve h t =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> (c.serve h).callH y (s, t) := by
  show (_ <$> c.h y s).serve h t = _ <$> _ <$> Prod.fst <$> (c.h y s).serve h t
  rw [served_map, hs.2]
  simp only [Functor.map_map]; rfl
theorem serve_lift_fips (y : Bytes) : (liftM (c.callH y) : Act σ R Out).serve h = liftM ((c.serve h).callH y) :=
  act_ext fun s => by
    rw [Act.serve_run, lift_run, lift_run, served_map, serve_fips hs]; simp only [Functor.map_map]
theorem serve_mu (pk msg : Bytes) :
    (liftM (muOf c.callH pk msg) : Act σ R Bytes).serve h = liftM (muOf (c.serve h).callH pk msg) := by
  simp only [muOf, monadLift_bind, monadLift_pure, liftM, Act.serve_bind, Act.serve_pure]
  simp only [← serve_lift_fips hs, liftM]
theorem serve_pads (S st sd d) : (c.pads S st sd d).serve h = (c.serve h).pads S st sd d := by
  simp only [Code.pads, Act.serve_each, Act.serve_ite, Act.serve_bind, Act.serve_test, Act.serve_pure, serve_H hs]
theorem serve_turns (k) : (c.turns k).serve h = (c.serve h).turns k := by
  rw [Code.turns, Act.serve_map, serve_H hs]; rfl
theorem serve_spins (ct) : (c.spins ct).serve h = (c.serve h).spins ct := by
  rw [Code.spins, Act.serve_map, serve_H hs]; rfl
omit hs in
/-- The act p over the host is the act p' on the joined state. -/
def Joined (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (p : Act (Mem G × σ) R α) (p' : Act (Mem G × σ × τ) R' α) : Prop :=
  ∀ m s t, (p.run (m, s)).serve h t = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> p'.run (m, s, t)
omit hs in
theorem Joined.bind {p : Act (Mem G × σ) R α} {p' : Act (Mem G × σ × τ) R' α} {f : α → Act (Mem G × σ) R β}
    {f' : α → Act (Mem G × σ × τ) R' β} (e : Joined h p p') (e' : ∀ a, Joined h (f a) (f' a)) :
    Joined h (p >>= f) (p' >>= f') := fun m s t => by
  rw [act_run_bind, act_run_bind, served_bind, e, _root_.map_bind, bind_map_left]
  congr 1; funext r; rcases r with ⟨_ | a, m', s', t'⟩
  · rfl
  · exact e' a m' s' t'
omit hs in
theorem Joined.sec {p : Act σ R α} {p' : Act (σ × τ) R' α} (e : p.serve h = p') : Joined (G := G) h (sec p) (sec p') :=
  fun m s t => by subst e; rw [sec_run, sec_run, served_map, Act.serve_run]; simp only [Functor.map_map]
theorem step_serve (rho A) (x : Call G) : Joined h (step c rho A x) (step (c.serve h) rho A x) := by
  have pu {γ : Type} (a : γ) : Joined (G := G) (σ := σ) h (pure a) (pure a) := fun _ _ _ => rfl
  have ne {γ : Type} (a : Option γ) : Joined (G := G) (σ := σ) h (need a) (need a) := fun _ _ _ => rfl
  have te (a : Prop) : Joined (G := G) (σ := σ) h (test a) (test a) := fun _ _ _ => rfl
  have me : Joined (G := G) (σ := σ) h mem mem := fun _ _ _ => rfl
  have pt (m : Mem G) : Joined (σ := σ) h (put m) (put m) := fun _ _ _ => rfl
  cases x with
  | g x =>
    intro m s t
    show (_ <$> c.g x s).serve h t = _ <$> _ <$> Prod.fst <$> (c.g x s).serve h t
    rw [served_map, hs.1]; simp only [Functor.map_map]
  | h y =>
    intro m s t
    show (_ <$> c.h y s).serve h t = _ <$> _ <$> Prod.fst <$> (c.h y s).serve h t
    rw [served_map, hs.2]; simp only [Functor.map_map]
  | name i p => exact me.bind fun _ => pt _
  | peek => exact me
  | offer grp i => exact me.bind fun _ => (te _).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | «open» o e sum =>
    exact me.bind fun _ => (ne _).bind fun _ => (te _).bind fun _ => (Joined.sec (serve_H hs _)).bind fun _ =>
      (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | finish κ sp sum =>
    refine me.bind fun _ => (ne _).bind fun k => ?_
    cases k.done with
    | some d => exact pu _
    | none =>
      exact (Joined.sec (serve_pads hs ..)).bind fun _ => (Joined.sec (serve_turns hs _)).bind fun _ =>
        (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | agree κ j =>
    exact me.bind fun _ => (ne _).bind fun _ => (te _).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | vouch κ => exact me.bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (te _).bind fun _ => pt _
  | check κ tag =>
    refine me.bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (te _).bind fun _ => (Joined.sec ?_).bind fun _ =>
      (te _).bind fun _ => pt _
    simp only [Act.serve_each, Act.serve_ite, Act.serve_pure]; rfl
  | commit κ => exact me.bind fun _ => (ne _).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | reveal κ n salt S L sum msg =>
    exact me.bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (te _).bind fun _ =>
      (Joined.sec (serve_mu hs ..)).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | answer n sd =>
    exact me.bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (pt _).bind fun _ =>
      (Joined.sec (serve_pads hs ..)).bind fun _ => (Joined.sec (serve_spins hs _)).bind fun _ =>
      (Joined.sec (serve_lift_fips hs _)).bind fun _ => (Joined.sec (serve_lift_fips hs _)).bind fun _ =>
      (Joined.sec (serve_H hs _)).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | enter grp i r ds sum v =>
    exact me.bind fun _ => (te _).bind fun _ => (Joined.sec (serve_turns hs _)).bind fun _ =>
      (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | give κ j nu γ =>
    exact me.bind fun _ => (ne _).bind fun _ => (te _).bind fun _ => (Joined.sec rfl).bind fun _ => (pt _).bind fun _ => pu _
  | take κ J γ tag =>
    refine me.bind fun _ => (ne _).bind fun _ => (ne _).bind fun _ => (Joined.sec ?_).bind fun _ => (pt _).bind fun _ => pu _
    simp only [Act.serve_each, Act.serve_ite, Act.serve_pure]; rfl
theorem serve_run_step {φ : Type} (rho A) (p : Prog (Call G) Call.Reply φ) : ∀ m s t,
    (p.serve (fun x => (step c rho A x).run) (m, s)).serve h t = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$>
      p.serve (fun x => (step (c.serve h) rho A x).run) (m, s, t) := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun m s t => congrArg (Prog.draw q) (funext fun b => ih b m s t)
  | ask x k ih =>
    intro m s t
    show ((step c rho A x).run (m, s) >>= _).serve h t = _ <$> ((step (c.serve h) rho A x).run (m, s, t) >>= _)
    rw [served_bind, step_serve hs, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih _ _ _ _)
omit hs in
/-- The same for programs on the code's state that never refuse. -/
def Beneath (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (p : StateT σ (Prog Q R) α) (p' : StateT (σ × τ) (Prog Q' R') α) :
    Prop := ∀ s t, (p s).serve h t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p' (s, t)
omit hs in
theorem Beneath.bind {p : StateT σ (Prog Q R) α} {p' : StateT (σ × τ) (Prog Q' R') α} {f : α → StateT σ (Prog Q R) β}
    {f' : α → StateT (σ × τ) (Prog Q' R') β} (e : Beneath h p p') (e' : ∀ a, Beneath h (f a) (f' a)) :
    Beneath h (p >>= f) (p' >>= f') := fun s t => by
  show (p s >>= fun r => f r.1 r.2).serve h t = _ <$> (p' (s, t) >>= fun r => f' r.1 r.2)
  rw [served_bind, e, _root_.map_bind, bind_map_left]
  exact congrArg _ (funext fun r => e' _ _ _)
theorem beneath_recompute (pk msg sig) : Beneath h (recompute c.callH pk msg sig) (recompute (c.serve h).callH pk msg sig) :=
  have f (y) : Beneath h (c.callH y) ((c.serve h).callH y) := serve_fips hs y
  ((f _).bind fun _ => (f _).bind fun _ _ _ => rfl).bind fun _ => (f _).bind fun _ _ _ => rfl
theorem beneath_verify (pk msg sig) : Beneath h (verify c.callH pk msg sig) (verify (c.serve h).callH pk msg sig) :=
  (beneath_recompute hs pk msg sig).bind fun _ => Beneath.bind (serve_fips hs _) fun _ _ _ => rfl
theorem serve_play (A) (s : σ) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (V : τ → Prop) (𝒜 : Attacker G) (t : τ) :
    (fun r => r.1 ∨ V r.2) <$> (play c A s 𝒜 (reading c A W)).serve h t = play (c.serve h) A (s, t) 𝒜
      (reading (c.serve h) A fun f ok x m s => W f ok x m s.1 ∨ V s.2) := by
  refine congrArg (Prog.draw _) (funext fun rho => ?_)
  show _ <$> ((𝒜 rho A).serve _ _ >>= _).serve h t = (𝒜 rho A).serve _ _ >>= _
  rw [served_bind, serve_run_step hs, _root_.map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  show _ <$> ((verify c.callH _ _ _ _ >>= _) >>= _).serve h _ = (verify (c.serve h).callH _ _ _ _ >>= _) >>= _
  rw [served_bind, served_bind, beneath_verify hs, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r' => ?_)
  show (recompute c.callH _ _ _ _ >>= _).serve h _ >>= _ = (recompute (c.serve h).callH _ _ _ _ >>= _) >>= _
  rw [served_bind, beneath_recompute hs, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  rfl
omit hs in
/-- A game over the host is the game of the code over the host. -/
theorem serve_game {c : Mat → Code G σ R} (hs : ∀ A, Unmoved h (c A)) (g : (z : Q') → R' z) (s : σ) (W) (V : τ → Prop)
    (𝒜 : Attacker G) (t : τ) : (mean (Common.fixed g ((game c (pure s) W 𝒜).serve h t)) fun r => ind (r.1 ∨ V r.2)) =
      mean (Common.fixed g (game (fun A => (c A).serve h) (pure (s, t)) (fun f ok x m s => W f ok x m s.1 ∨ V s.2) 𝒜)) ind := by
  rw [← mean_map (f := fun r : Prop × τ => r.1 ∨ V r.2) (g := ind), ← fx_map]
  show mean ((unif Mat).bind fun A => (PMF.pure s).bind fun s => Common.fixed g (_ <$> (play (c A) A s 𝒜 _).serve h t)) ind =
    mean ((unif Mat).bind fun A => (PMF.pure (s, t)).bind fun s => Common.fixed g (play ((c A).serve h) A s 𝒜 _)) ind
  simp only [PMF.pure_bind, serve_play (hs _)]
end Flurry
